/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.CubicTaylor
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Regular $C^2$ Convergence under Uniform Third-Derivative Bounds

Pointwise-to-uniform equicontinuous convergence on totally bounded sets, finite-dimensional
basis-projection boundedness, multilinear operator-to-Frobenius norm bridges on `ℝ^D`, pointwise
first-derivative and Hessian boundedness via Taylor remainders and polarization, the Banach-valued
derivative sandwich theorem, and global/local regular $C^2$ convergence of `C^3` sequences.

## Main declarations

* `UniformEquicontinuousOn.tendstoUniformlyOn_of_totallyBounded`,
  `UniformEquicontinuous.tendstoUniformly_of_totallyBounded`,
  `Equicontinuous.tendstoUniformly_of_tendsto`,
  `Metric.tendstoUniformlyOn_of_equicontinuous_of_totallyBounded`,
  `Metric.tendstoUniformly_of_equicontinuous_of_totallyBounded`,
  `Metric.tendstoUniformlyOn_of_equiLipschitzOn_of_totallyBounded`.
* `Module.Basis.isBounded_of_forall_apply_bddAbove`,
  `OrthonormalBasis.norm_le_of_forall_abs_inner_le`,
  `InnerProductSpace.norm_le_of_forall_abs_inner_le`,
  `InnerProductSpace.isBounded_of_forall_inner_bddAbove`,
  `InnerProductSpace.exists_norm_le_of_forall_inner_bddAbove`.
* `ContDiff.equiLipschitzOn_iteratedFDeriv_of_uniformlyBounded`,
  `ContDiff.equiLipschitzOn_of_uniformlyBounded_fderiv`,
  `ContDiff.equiLipschitzOn_fderiv_of_uniformlyBounded_fderiv_two`,
  `ContDiff.equiLipschitzOn_fderiv_two_of_uniformlyBounded_fderiv_three`,
  `ContinuousMultilinearMap.norm_le_sqrt_sum_single`,
  `ContinuousMultilinearMap.sqrt_sum_single_le_norm`,
  `ContDiff.coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt`,
  `ContDiff.norm_iteratedFDeriv_two_le_frobenius`, `ContDiff.frobenius_le_norm_iteratedFDeriv_two`,
  `ContDiff.norm_iteratedFDeriv_three_le_frobenius`,
  `ContDiff.frobenius_le_norm_iteratedFDeriv_three`,
  `ContDiff.norm_iteratedFDeriv_two_le_frobenius_coordinateDeriv`,
  `ContDiff.frobenius_coordinateDeriv_le_norm_iteratedFDeriv_two`,
  `ContDiff.norm_iteratedFDeriv_three_le_frobenius_coordinateDeriv`,
  `ContDiff.frobenius_coordinateDeriv_le_norm_iteratedFDeriv_three`.
* `ContDiff.pointwiseBounded_fderiv_of_uniformlyBounded_fderiv_two`,
  `ContDiff.pointwiseBounded_fderiv_two_of_uniformlyBounded_fderiv_three`,
  `ContDiff.exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv_banach`,
  `ContDiff.exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv`,
  `ContDiff.equiLipschitzOn_and_uniformlyBounded_of_contDiffOn_three`,
  `ContDiff.regular_convergence_of_contDiffOn_three`,
  `ContDiff.regular_convergence_on_compact_of_isOpen`,
  `ContDiff.regular_convergence_planar_ball_witness`,
  `ContDiff.not_tendstoUniformlyOn_fderiv_two_oscillatory_witness`.

## References

* Jeffrey W. Miller, *Asymptotic normality, concentration, and coverage of generalized
  posteriors*, arXiv:1907.09611 (2019) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Module
open scoped Topology Uniformity ContDiff InnerProductSpace NNReal

/-! ### 1. Equicontinuous convergence on totally bounded and compact sets -/

section EquicontinuousTotallyBounded

/-- **Pointwise-to-uniform convergence on a totally bounded set under uniform equicontinuity**: if
`h : ι → E → F` is uniformly equicontinuous on a totally bounded set `S ⊆ E` and converges
pointwise on `S` along `l` to `g`, then `h` converges uniformly on `S` along `l` to `g`. -/
theorem UniformEquicontinuousOn.tendstoUniformlyOn_of_totallyBounded {ι E F : Type*}
    [UniformSpace E] [UniformSpace F] {h : ι → E → F} {g : E → F} {S : Set E} {l : Filter ι}
    (heq : UniformEquicontinuousOn h S) (hS : TotallyBounded S)
    (hpt : ∀ x ∈ S, Tendsto (fun i ↦ h i x) l (𝓝 (g x))) : TendstoUniformlyOn h g l S := by
  rcases l.eq_or_neBot with rfl | hl
  · intro u _; simp
  intro U hU; obtain ⟨V, hV, hVsymm, hVU⟩ := comp_comp_symm_mem_uniformity_sets hU
  have hg_uc := Filter.Tendsto.uniformContinuousOn_of_uniformEquicontinuousOn hpt heq
  have hboth : ∀ᶠ xy : E × E in 𝓤 E ⊓ 𝓟 (S ×ˢ S),
      (g xy.1, g xy.2) ∈ V ∧ ∀ i, (h i xy.2, h i xy.1) ∈ V := by
    filter_upwards [hg_uc hV, heq V hV] with xy hgxy hhxy
    exact ⟨hgxy, fun i ↦ SetRel.symm V (hhxy i)⟩
  obtain ⟨t, htS, ht_fin, hcover⟩ := hS.exists_subset (Filter.mem_inf_principal.mp hboth)
  have hev : ∀ᶠ i in l, ∀ y ∈ t, (g y, h i y) ∈ V := ht_fin.eventually_all.mpr fun y hy ↦
    ((UniformSpace.hasBasis_nhds (g y)).tendsto_right_iff.mp (hpt y (htS hy)) V
      ⟨hV, hVsymm⟩).mono fun _ hiy ↦ SetRel.symm V hiy
  filter_upwards [hev] with i hi x hx
  obtain ⟨y, hyt, hxyW⟩ := Set.mem_iUnion₂.mp (hcover hx); obtain ⟨hgxy, hhxy⟩ := hxyW ⟨hx, htS hyt⟩
  exact hVU (SetRel.prodMk_mem_comp (SetRel.prodMk_mem_comp hgxy (hi y hyt)) (hhxy i))

/-- **Global pointwise-to-uniform convergence on a totally bounded uniform space**. -/
theorem UniformEquicontinuous.tendstoUniformly_of_totallyBounded {ι E F : Type*}
    [UniformSpace E] [UniformSpace F] {h : ι → E → F} {g : E → F} {l : Filter ι}
    (heq : UniformEquicontinuous h) (hE : TotallyBounded (Set.univ : Set E))
    (hpt : ∀ x, Tendsto (fun i ↦ h i x) l (𝓝 (g x))) : TendstoUniformly h g l :=
  tendstoUniformlyOn_univ.mp <|
    (heq.uniformEquicontinuousOn Set.univ).tendstoUniformlyOn_of_totallyBounded hE fun x _ ↦ hpt x

/-- **Global pointwise-to-uniform convergence on a compact space under equicontinuity**. -/
theorem Equicontinuous.tendstoUniformly_of_tendsto {ι E F : Type*}
    [TopologicalSpace E] [CompactSpace E] [UniformSpace F] {h : ι → E → F} {g : E → F}
    {l : Filter ι} (heq : Equicontinuous h) (hpt : ∀ x, Tendsto (fun i ↦ h i x) l (𝓝 (g x))) :
    TendstoUniformly h g l :=
  tendstoUniformlyOn_univ.mp <|
    (heq.equicontinuousOn Set.univ).tendstoUniformlyOn_of_tendsto isCompact_univ fun x _ ↦ hpt x

namespace Metric

/-- **Metric-normed equicontinuous convergence on a totally bounded set**: if `S ⊆ E` is totally
bounded in a pseudometric space `E`, `F` is a seminormed group, `h : ℕ → E → F` satisfies the
uniform `ε`-`δ` equicontinuity condition on `S`, and `h n x → g x` for every `x ∈ S`, then
`TendstoUniformlyOn h g atTop S`. -/
theorem tendstoUniformlyOn_of_equicontinuous_of_totallyBounded {E F : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup F] {S : Set E} {h : ℕ → E → F} {g : E → F}
    (hS : TotallyBounded S)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ‖h n x - h n y‖ < ε)
    (hpt : ∀ x ∈ S, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x))) : TendstoUniformlyOn h g atTop S := by
  refine UniformEquicontinuousOn.tendstoUniformlyOn_of_totallyBounded (fun U hU ↦ ?_) hS hpt
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU; obtain ⟨δ, hδ, H⟩ := heq ε hε
  rw [Filter.eventually_inf_principal]
  refine Metric.mem_uniformity_dist.mpr ⟨δ, hδ, fun {x y} hxy ⟨hx, hy⟩ n ↦ hεU ?_⟩
  rw [dist_eq_norm]; exact H n x hx y hy hxy

/-- **Global metric-normed equicontinuous convergence on a totally bounded space**. -/
theorem tendstoUniformly_of_equicontinuous_of_totallyBounded {E F : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup F] {h : ℕ → E → F} {g : E → F}
    (hE : TotallyBounded (Set.univ : Set E))
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x y : E, dist x y < δ → ‖h n x - h n y‖ < ε)
    (hpt : ∀ x : E, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x))) : TendstoUniformly h g atTop :=
  tendstoUniformlyOn_univ.mp <| tendstoUniformlyOn_of_equicontinuous_of_totallyBounded hE
    (fun ε hε ↦ let ⟨δ, hδ, H⟩ := heq ε hε; ⟨δ, hδ, fun n x _ y _ hxy ↦ H n x y hxy⟩)
    (fun x _ ↦ hpt x)

/-- **Equi-Lipschitz pointwise-to-uniform convergence on a totally bounded set**. -/
theorem tendstoUniformlyOn_of_equiLipschitzOn_of_totallyBounded {E F : Type*}
    [PseudoMetricSpace E] [SeminormedAddCommGroup F] {S : Set E} {h : ℕ → E → F} {g : E → F}
    (hS : TotallyBounded S)
    (hLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ S, ∀ y ∈ S, ‖h n x - h n y‖ ≤ L * dist x y)
    (hpt : ∀ x ∈ S, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x))) : TendstoUniformlyOn h g atTop S := by
  obtain ⟨L, hL0, hL⟩ := hLip
  refine tendstoUniformlyOn_of_equicontinuous_of_totallyBounded hS (fun ε hε ↦ ?_) hpt
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun n x hx y hy hxy ↦ ?_⟩
  calc ‖h n x - h n y‖ ≤ L * dist x y := hL n x hx y hy
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL0
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

end Metric
end EquicontinuousTotallyBounded

/-! ### 2. Finite-dimensional basis-projection and operator boundedness -/

section BasisProjectionBound

/-- **Operator-norm boundedness from boundedness on a finite basis**: if `b : Basis ι ℝ V` is a
finite basis of a real normed space `V` and `S : Set (V →L[ℝ] F)` has bounded evaluations at each
`b i`, then `S` is metrically bounded in `V →L[ℝ] F`. -/
theorem Module.Basis.isBounded_of_forall_apply_bddAbove {ι V F : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Basis ι ℝ V) {S : Set (V →L[ℝ] F)}
    (hbdd : ∀ i, BddAbove ((fun L : V →L[ℝ] F ↦ ‖L (b i)‖) '' S)) : Bornology.IsBounded S := by
  cases nonempty_fintype ι; classical
  choose C hC using hbdd; let M : ℝ := Finset.univ.fold max 0 C
  have hM0 : 0 ≤ M := by rw [Finset.le_fold_max]; exact Or.inl le_rfl
  have hCM : ∀ i, C i ≤ M := fun i ↦ by
    rw [Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨Fintype.card ι • ‖b.equivFunL.toContinuousLinearMap‖ * M, fun L hL ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact b.opNorm_le hM0 fun i ↦ (hC i ⟨L, hL, rfl⟩).trans (hCM i)

/-- **Quantitative norm bound from inner products against a finite orthonormal basis**. -/
theorem OrthonormalBasis.norm_le_of_forall_abs_inner_le {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {x : V} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |⟪b i, x⟫_ℝ| ≤ M) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * M := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hM)
  rw [← b.sum_sq_inner_right x, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i, ⟪b i, x⟫_ℝ ^ 2 ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = Fintype.card ι * M ^ 2 := by simp

namespace InnerProductSpace
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Quantitative norm bound from inner products against a finite basis**. -/
theorem norm_le_of_forall_abs_inner_le [Fintype ι] (b : Basis ι ℝ V) {x : V} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, |⟪b i, x⟫_ℝ| ≤ M) :
    ‖x‖ ≤ Fintype.card ι • ‖b.equivFunL.toContinuousLinearMap‖ * M := by
  rw [← (toDualMap ℝ V).norm_map x]; refine b.opNorm_le hM fun i ↦ ?_
  rw [Real.norm_eq_abs, toDualMap_apply_apply, real_inner_comm]; exact h i

/-- **Finite-dimensional basis-projection boundedness**: if `b : Basis ι ℝ V` is a finite basis of
a real inner product space `V` and `{|⟪b i, x⟫_ℝ| : x ∈ S}` is bounded above for every `i`, then
`Bornology.IsBounded S`. -/
theorem isBounded_of_forall_inner_bddAbove [Finite ι] (b : Basis ι ℝ V) {S : Set V}
    (hbdd : ∀ i, BddAbove ((fun x ↦ |⟪b i, x⟫_ℝ|) '' S)) : Bornology.IsBounded S := by
  have hdual : Bornology.IsBounded ((fun x ↦ toDualMap ℝ V x) '' S) :=
    b.isBounded_of_forall_apply_bddAbove fun i ↦ by
      obtain ⟨C, hC⟩ := hbdd i; refine ⟨C, ?_⟩; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; dsimp only
      rw [Real.norm_eq_abs, toDualMap_apply_apply, real_inner_comm]; exact hC ⟨x, hx, rfl⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hdual
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun x hx ↦ ?_⟩
  simpa [Metric.mem_closedBall, (toDualMap ℝ V).norm_map] using hR ⟨x, hx, rfl⟩

/-- Norm-bound reformulation of `InnerProductSpace.isBounded_of_forall_inner_bddAbove`. -/
theorem exists_norm_le_of_forall_inner_bddAbove [Finite ι] (b : Basis ι ℝ V) {S : Set V}
    (hbdd : ∀ i, BddAbove ((fun x ↦ |⟪b i, x⟫_ℝ|) '' S)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ‖x‖ ≤ C := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_of_forall_inner_bddAbove b hbdd)
  exact ⟨max R 0, le_max_right R 0, fun x hx ↦
    (by simpa [Metric.mem_closedBall] using hR hx : ‖x‖ ≤ R).trans (le_max_left R 0)⟩
end InnerProductSpace
end BasisProjectionBound

/-! ### 3. Equi-Lipschitz lower derivatives and Frobenius tensor bridges on `ℝ^D` -/

section FrobeniusBridges
variable {D : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
private lemma sum_prod_sq_eq_prod_norm_sq {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin D)) :
    (∑ r : Fin k → Fin D, (∏ m : Fin k, v m (r m)) ^ 2) = ∏ m : Fin k, ‖v m‖ ^ 2 := by
  simp_rw [← Finset.prod_pow]; rw [← Fintype.prod_sum (fun m (j : Fin D) ↦ v m j ^ 2)]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Sharp Frobenius upper bound on the multilinear operator norm over `ℝ^D`**. -/
theorem ContinuousMultilinearMap.norm_le_sqrt_sum_single {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) F) :
    ‖M‖ ≤ Real.sqrt (∑ r : Fin k → Fin D, ‖M fun m ↦ EuclideanSpace.single (r m) 1‖ ^ 2) := by
  classical
  set S : ℝ := ∑ r : Fin k → Fin D, ‖M fun m ↦ EuclideanSpace.single (r m) 1‖ ^ 2
  refine M.opNorm_le_bound (Real.sqrt_nonneg S) fun v ↦ ?_
  have hv : v = fun m ↦ ∑ j : Fin D, v m j • EuclideanSpace.single j (1 : ℝ) := funext fun m ↦ by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin D) ℝ).sum_repr (v m)).symm
  have hval : M v = ∑ r : Fin k → Fin D,
      (∏ m : Fin k, v m (r m)) • M (fun m ↦ EuclideanSpace.single (r m) 1) := by
    conv_lhs => rw [hv]
    rw [M.map_sum]; exact Finset.sum_congr rfl fun r _ ↦ M.map_smul_univ _ _
  rw [hval]
  have htri : ‖∑ r : Fin k → Fin D,
        (∏ m : Fin k, v m (r m)) • M (fun m ↦ EuclideanSpace.single (r m) 1)‖ ≤
      ∑ r : Fin k → Fin D,
        |∏ m : Fin k, v m (r m)| * ‖M (fun m ↦ EuclideanSpace.single (r m) 1)‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  have hcs_sq : (∑ r : Fin k → Fin D,
        |∏ m : Fin k, v m (r m)| * ‖M (fun m ↦ EuclideanSpace.single (r m) 1)‖) ^ 2 ≤
      (Real.sqrt S * ∏ m : Fin k, ‖v m‖) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin D))
      (fun r ↦ |∏ m : Fin k, v m (r m)|) (fun r ↦ ‖M (fun m ↦ EuclideanSpace.single (r m) 1)‖)
    simp_rw [sq_abs] at hcs; exact hcs.trans_eq <| by
      rw [sum_prod_sq_eq_prod_norm_sq v, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.prod_pow, mul_comm]
  exact htri.trans <| le_of_sq_le_sq hcs_sq
    (mul_nonneg (Real.sqrt_nonneg S) (Finset.prod_nonneg fun m _ ↦ norm_nonneg (v m)))

/-- **Reverse Frobenius bound for continuous `k`-linear maps on `ℝ^D`**. -/
theorem ContinuousMultilinearMap.sqrt_sum_single_le_norm {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) F) :
    Real.sqrt (∑ r : Fin k → Fin D, ‖M fun m ↦ EuclideanSpace.single (r m) 1‖ ^ 2) ≤
      Real.sqrt ((D : ℝ) ^ k) * ‖M‖ := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg M), ?_⟩
  calc ∑ r : Fin k → Fin D, ‖M fun m ↦ EuclideanSpace.single (r m) 1‖ ^ 2
      ≤ ∑ _r : Fin k → Fin D, ‖M‖ ^ 2 := Finset.sum_le_sum fun r _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((M.le_opNorm _).trans (by simp)) 2
    _ = (Real.sqrt ((D : ℝ) ^ k) * ‖M‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg D) k)]; simp

end FrobeniusBridges

namespace ContDiff

/-- Local germ version of `TauCeti.coordinateDeriv_eq_iteratedFDeriv` at a `C^|α|` point. -/
theorem coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt {D : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : List (Fin D))
    {f : EuclideanSpace ℝ (Fin D) → F} {x : EuclideanSpace ℝ (Fin D)}
    (hf : ContDiffAt ℝ α.length f x) : TauCeti.coordinateDeriv α f x =
      iteratedFDeriv ℝ α.length f x fun i ↦ EuclideanSpace.single (α.get i) 1 := by
  induction α generalizing x with
  | nil => simp
  | cons j js ih =>
    have hf' : ContDiffAt ℝ (js.length + 1 : ℕ) f x := hf
    have hev : TauCeti.coordinateDeriv js f =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ js.length f y fun i ↦ EuclideanSpace.single (js.get i) 1 :=
      ((hf'.of_le (by exact_mod_cast Nat.le_succ _)).eventually (by simp)).mono fun _ hy ↦ ih hy
    rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply
      (hf'.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self _))]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x) (n := js.length)
      fun i ↦ EuclideanSpace.single ((j :: js).get i) 1).symm
section EquiLipschitzAndFrobenius
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Uniform `k`-th derivative bound implies equi-Lipschitz `(k - 1)`-st derivatives** on an open
convex set `E ⊆ V` (`1 ≤ k`). -/
theorem equiLipschitzOn_iteratedFDeriv_of_uniformlyBounded {E : Set V} {k : ℕ} {f : ℕ → V → F}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hk : 1 ≤ k) (hf : ∀ n, ContDiffOn ℝ k (f n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
      ‖iteratedFDeriv ℝ (k - 1) (f n) x - iteratedFDeriv ℝ (k - 1) (f n) y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hbound; refine ⟨max C 0, le_max_right C 0, fun n x hx y hy ↦ ?_⟩
  have hlt : ((k - 1 : ℕ) : ℕ∞ω) < k := by exact_mod_cast Nat.sub_lt hk zero_lt_one
  refine hE_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((hf n).contDiffAt (hE_open.mem_nhds hz)).differentiableAt_iteratedFDeriv hlt)
    (fun z hz ↦ ?_) hy hx
  rw [norm_fderiv_iteratedFDeriv, Nat.sub_add_cancel hk]; exact (hC n z hz).trans (le_max_left C 0)

/-- `k = 1` specialization of `equiLipschitzOn_iteratedFDeriv_of_uniformlyBounded`. -/
theorem equiLipschitzOn_of_uniformlyBounded_fderiv {E : Set V} {f : ℕ → V → F}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hf : ∀ n, ContDiffOn ℝ 1 (f n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖fderiv ℝ (f n) x‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E, ‖f n x - f n y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨L, hL0, hL⟩ := equiLipschitzOn_iteratedFDeriv_of_uniformlyBounded hE_open hE_conv le_rfl
    hf ⟨C, fun n x hx ↦ by rw [← norm_fderiv_one_eq_norm_iteratedFDeriv]; exact hC n x hx⟩
  refine ⟨L, hL0, fun n x hx y hy ↦ ?_⟩; have h0 := hL n x hx y hy
  rwa [Nat.sub_self, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map] at h0

/-- `k = 2` specialization of `equiLipschitzOn_iteratedFDeriv_of_uniformlyBounded`. -/
theorem equiLipschitzOn_fderiv_of_uniformlyBounded_fderiv_two {E : Set V} {f : ℕ → V → F}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hf : ∀ n, ContDiffOn ℝ 2 (f n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖fderiv ℝ (fderiv ℝ (f n)) x‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
      ‖fderiv ℝ (f n) x - fderiv ℝ (f n) y‖ ≤ L * ‖x - y‖ :=
  equiLipschitzOn_of_uniformlyBounded_fderiv hE_open hE_conv
    (fun n ↦ (hf n).fderiv_of_isOpen hE_open (by norm_num)) hbound

/-- `k = 3` specialization of `equiLipschitzOn_iteratedFDeriv_of_uniformlyBounded`. -/
theorem equiLipschitzOn_fderiv_two_of_uniformlyBounded_fderiv_three {E : Set V} {f : ℕ → V → F}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hf : ∀ n, ContDiffOn ℝ 3 (f n) E)
    (hbound : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
      ‖fderiv ℝ (fderiv ℝ (f n)) x - fderiv ℝ (fderiv ℝ (f n)) y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hbound
  exact equiLipschitzOn_of_uniformlyBounded_fderiv hE_open hE_conv
    (fun n ↦ ((hf n).fderiv_of_isOpen hE_open (m := 2) (by norm_num)).fderiv_of_isOpen hE_open
      (by norm_num))
    ⟨C, fun n x hx ↦ by rw [norm_fderiv_three_eq_norm_iteratedFDeriv]; exact hC n x hx⟩

private lemma frobenius_two_sum_eq {D : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin D)) F) :
    (∑ r : Fin 2 → Fin D, ‖M fun m ↦ EuclideanSpace.single (r m) 1‖ ^ 2) = ∑ i : Fin D, ∑ j : Fin D,
      ‖M ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ^ 2 := by
  let e : (Fin D × Fin D) ≃ (Fin 2 → Fin D) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun r ↦ (r 0, r 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun r ↦ by ext m; fin_cases m <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 3; ext m k; fin_cases m <;> rfl

private lemma frobenius_three_sum_eq {D : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin D)) F) :
    (∑ r : Fin 3 → Fin D, ‖M fun m ↦ EuclideanSpace.single (r m) 1‖ ^ 2) =
      ∑ i : Fin D, ∑ j : Fin D, ∑ l : Fin D,
        ‖M ![EuclideanSpace.single i 1, EuclideanSpace.single j 1,
          EuclideanSpace.single l 1]‖ ^ 2 := by
  let e : (Fin D × Fin D × Fin D) ≃ (Fin 3 → Fin D) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun r ↦ (r 0, r 1, r 2),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun r ↦ by ext m; fin_cases m <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 3; ext m k; fin_cases m <;> rfl

private lemma frobenius_two_coord_eq {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → F}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) :
    Real.sqrt (∑ i : Fin D, ∑ j : Fin D,
        ‖iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ^ 2) =
      Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ‖TauCeti.coordinateDeriv [i, j] f x‖ ^ 2) := by
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [i, j] hf]
  have harg : (fun m : Fin [i, j].length ↦ EuclideanSpace.single ([i, j].get m) (1 : ℝ)) =
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by ext m k; fin_cases m <;> rfl
  rw [harg]; rfl

private lemma frobenius_three_coord_eq {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → F}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 3 f x) :
    Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ∑ l : Fin D,
        ‖iteratedFDeriv ℝ 3 f x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1,
            EuclideanSpace.single l 1]‖ ^ 2) =
      Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ∑ l : Fin D,
        ‖TauCeti.coordinateDeriv [i, j, l] f x‖ ^ 2) := by
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt [i, j, l] hf]
  have harg : (fun m : Fin [i, j, l].length ↦ EuclideanSpace.single ([i, j, l].get m) (1 : ℝ)) =
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, EuclideanSpace.single l 1] := by
    ext m k; fin_cases m <;> rfl
  rw [harg]; rfl

/-- **Second-order operator-to-Frobenius upper bound on `ℝ^D`**. -/
theorem norm_iteratedFDeriv_two_le_frobenius {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → F)
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ Real.sqrt (∑ i : Fin D, ∑ j : Fin D,
      ‖iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ^ 2) := by
  simpa only [frobenius_two_sum_eq] using (iteratedFDeriv ℝ 2 f x).norm_le_sqrt_sum_single

/-- **Second-order Frobenius-to-operator bound on `ℝ^D`**. -/
theorem frobenius_le_norm_iteratedFDeriv_two {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → F)
    (x : EuclideanSpace ℝ (Fin D)) :
    Real.sqrt (∑ i : Fin D, ∑ j : Fin D,
      ‖iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ^ 2) ≤
      D * ‖iteratedFDeriv ℝ 2 f x‖ := by
  simpa only [frobenius_two_sum_eq, Real.sqrt_sq (Nat.cast_nonneg D)] using
    (iteratedFDeriv ℝ 2 f x).sqrt_sum_single_le_norm

/-- **Third-order operator-to-Frobenius upper bound on `ℝ^D`**. -/
theorem norm_iteratedFDeriv_three_le_frobenius {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → F)
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖iteratedFDeriv ℝ 3 f x‖ ≤ Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ∑ l : Fin D,
      ‖iteratedFDeriv ℝ 3 f x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1,
          EuclideanSpace.single l 1]‖ ^ 2) := by
  simpa only [frobenius_three_sum_eq] using (iteratedFDeriv ℝ 3 f x).norm_le_sqrt_sum_single

/-- **Third-order Frobenius-to-operator bound on `ℝ^D`**. -/
theorem frobenius_le_norm_iteratedFDeriv_three {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → F)
    (x : EuclideanSpace ℝ (Fin D)) :
    Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ∑ l : Fin D,
      ‖iteratedFDeriv ℝ 3 f x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1,
          EuclideanSpace.single l 1]‖ ^ 2) ≤
      Real.sqrt ((D : ℝ) ^ 3) * ‖iteratedFDeriv ℝ 3 f x‖ := by
  simpa only [frobenius_three_sum_eq] using (iteratedFDeriv ℝ 3 f x).sqrt_sum_single_le_norm

/-- Coordinate-partial-derivative form of `norm_iteratedFDeriv_two_le_frobenius` at a `C²` point. -/
theorem norm_iteratedFDeriv_two_le_frobenius_coordinateDeriv {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → F} {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤
      Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ‖TauCeti.coordinateDeriv [i, j] f x‖ ^ 2) :=
  frobenius_two_coord_eq hf ▸ norm_iteratedFDeriv_two_le_frobenius f x

/-- Coordinate-partial-derivative form of `frobenius_le_norm_iteratedFDeriv_two` at a `C²` point. -/
theorem frobenius_coordinateDeriv_le_norm_iteratedFDeriv_two {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → F} {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) :
    Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ‖TauCeti.coordinateDeriv [i, j] f x‖ ^ 2) ≤
      D * ‖iteratedFDeriv ℝ 2 f x‖ :=
  frobenius_two_coord_eq hf ▸ frobenius_le_norm_iteratedFDeriv_two f x

/-- Coordinate-partial-derivative form of `norm_iteratedFDeriv_three_le_frobenius`. -/
theorem norm_iteratedFDeriv_three_le_frobenius_coordinateDeriv {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → F} {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 3 f x) :
    ‖iteratedFDeriv ℝ 3 f x‖ ≤ Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ∑ l : Fin D,
      ‖TauCeti.coordinateDeriv [i, j, l] f x‖ ^ 2) :=
  frobenius_three_coord_eq hf ▸ norm_iteratedFDeriv_three_le_frobenius f x

/-- Coordinate-partial-derivative form of `frobenius_le_norm_iteratedFDeriv_three`. -/
theorem frobenius_coordinateDeriv_le_norm_iteratedFDeriv_three {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → F} {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 3 f x) :
    Real.sqrt (∑ i : Fin D, ∑ j : Fin D, ∑ l : Fin D,
      ‖TauCeti.coordinateDeriv [i, j, l] f x‖ ^ 2) ≤
      Real.sqrt ((D : ℝ) ^ 3) * ‖iteratedFDeriv ℝ 3 f x‖ :=
  frobenius_three_coord_eq hf ▸ frobenius_le_norm_iteratedFDeriv_three f x
end EquiLipschitzAndFrobenius

/-! ### 4. Pointwise boundedness of derivatives and Hessians -/

section PointwiseDerivHessianBounds
private lemma step_smul_mem_ball_of_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x d : V) {r h : ℝ} (hr : 0 < r) (hh0 : 0 ≤ h) (hh : h ≤ r / (2 * (‖d‖ + 1))) :
    x + h • d ∈ Metric.ball x r ∧ x - h • d ∈ Metric.ball x r := by
  have hnorm : ‖h • d‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hh0]
    calc h * ‖d‖ ≤ r / (2 * (‖d‖ + 1)) * ‖d‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg d)
      _ < r / (2 * (‖d‖ + 1)) * (2 * (‖d‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg d]) (div_pos hr (by positivity))
      _ = r := div_mul_cancel₀ r (by positivity)
  exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hnorm,
    by simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hnorm⟩

private lemma norm_sub_fderiv_smul_le_of_ball {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {E : Set V} {u : V → F} {x d : V} {r h C : ℝ} (hE : IsOpen E) (hu : ContDiffOn ℝ 2 u E)
    (hball : Metric.ball x r ⊆ E) (hr : 0 < r) (hh0 : 0 ≤ h) (hx_step : x + h • d ∈ Metric.ball x r)
    (hC : ∀ z ∈ E, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C) :
    ‖u (x + h • d) - u x - h • fderiv ℝ u x d‖ ≤ (max C 0 / 2) * h ^ 2 * ‖d‖ ^ 2 := by
  have hseg := ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hx_step).trans hball
  have ht := Convex.norm_taylorRemainder_le_of_segment hE hu hseg (M := max C 0)
    (fun z hz ↦ (hC z (hseg hz)).trans (le_max_left C 0))
  rw [Convex.taylorRemainder_def, add_sub_cancel_left, map_smul, norm_smul,
    Real.norm_of_nonneg hh0] at ht
  exact ht.trans_eq (by ring)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Pointwise boundedness of first derivatives**: if `E ⊆ V` is open in a finite-dimensional real
normed space `V`, `f : ℕ → V → ℝ` is `C²` and pointwise bounded on `E`, and
`fderiv ℝ (fderiv ℝ (f n))` is uniformly bounded on `E`, then `‖fderiv ℝ (f n) x‖` is bounded in `n`
for every `x ∈ E`. -/
theorem pointwiseBounded_fderiv_of_uniformlyBounded_fderiv_two {E : Set V} {f : ℕ → V → ℝ}
    (hE : IsOpen E) (hf : ∀ n, ContDiffOn ℝ 2 (f n) E)
    (hf_bdd : ∀ x ∈ E, BddAbove (Set.range fun n ↦ |f n x|))
    (hf2 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖fderiv ℝ (fderiv ℝ (f n)) x‖ ≤ C) :
    ∀ x ∈ E, BddAbove (Set.range fun n ↦ ‖fderiv ℝ (f n) x‖) := by
  intro x hx; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hE x hx; obtain ⟨C, hC⟩ := hf2
  let b := Module.finBasis ℝ V
  have hdir_bdd : ∀ i, BddAbove
      ((fun L : V →L[ℝ] ℝ ↦ ‖L (b i)‖) '' Set.range (fun n ↦ fderiv ℝ (f n) x)) := fun i ↦ by
    set h := r / (2 * (‖b i‖ + 1)); have hh : 0 < h := div_pos hr (by positivity)
    have hx_pos_ball := (step_smul_mem_ball_of_le x (b i) hr hh.le le_rfl).1
    obtain ⟨B₀, hB₀⟩ := hf_bdd x hx; obtain ⟨B₁, hB₁⟩ := hf_bdd (x + h • b i) (hball hx_pos_ball)
    refine ⟨(B₁ + B₀) / h + (max C 0 / 2) * h * ‖b i‖ ^ 2, ?_⟩; rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    have hrem := norm_sub_fderiv_smul_le_of_ball hE (hf n) hball hr hh.le hx_pos_ball (hC n)
    rw [Real.norm_eq_abs, smul_eq_mul] at hrem
    have h1 : |h * fderiv ℝ (f n) x (b i)| ≤
        |f n (x + h • b i) - f n x| + |f n (x + h • b i) - f n x - h * fderiv ℝ (f n) x (b i)| := by
      calc |h * fderiv ℝ (f n) x (b i)| = |(f n (x + h • b i) - f n x) -
            (f n (x + h • b i) - f n x - h * fderiv ℝ (f n) x (b i))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos hh] at h1
    have hlin : h * |fderiv ℝ (f n) x (b i)| ≤ B₁ + B₀ + (max C 0 / 2) * h ^ 2 * ‖b i‖ ^ 2 := by
      linarith [abs_sub (f n (x + h • b i)) (f n x), hB₀ ⟨n, rfl⟩, hB₁ ⟨n, rfl⟩]
    rw [Real.norm_eq_abs]; exact ((le_div_iff₀' hh).mpr hlin).trans_eq (by field_simp [hh.ne'])
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (b.isBounded_of_forall_apply_bddAbove hdir_bdd)
  exact ⟨R, by rintro _ ⟨n, rfl⟩; simpa [Metric.mem_closedBall] using hR ⟨n, rfl⟩⟩

/-- **Pointwise boundedness of Hessians via symmetric second differences and polarization**: if
`E ⊆ V` is open in a finite-dimensional real normed space `V`, `f : ℕ → V → ℝ` is `C³` and
pointwise bounded on `E`, and `iteratedFDeriv ℝ 3 (f n)` is uniformly bounded on `E`, then
`‖fderiv ℝ (fderiv ℝ (f n)) x‖` is bounded in `n` for every `x ∈ E`. -/
theorem pointwiseBounded_fderiv_two_of_uniformlyBounded_fderiv_three {E : Set V} {f : ℕ → V → ℝ}
    (hE : IsOpen E) (hf : ∀ n, ContDiffOn ℝ 3 (f n) E)
    (hf_bdd : ∀ x ∈ E, BddAbove (Set.range fun n ↦ |f n x|))
    (hf3 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ C) :
    ∀ x ∈ E, BddAbove (Set.range fun n ↦ ‖fderiv ℝ (fderiv ℝ (f n)) x‖) := by
  intro x hx; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hE x hx
  obtain ⟨L, hL0, hLip⟩ := equiLipschitzOn_fderiv_two_of_uniformlyBounded_fderiv_three
    Metric.isOpen_ball (convex_ball x r) (fun n ↦ (hf n).mono hball)
    (let ⟨C, hC⟩ := hf3; ⟨C, fun n z hz ↦ hC n z (hball hz)⟩)
  have hquad_bdd : ∀ d : V, ∃ K : ℝ, ∀ n, |fderiv ℝ (fderiv ℝ (f n)) x d d| ≤ K := fun d ↦ by
    set h := r / (2 * (‖d‖ + 1)); have hh : 0 < h := div_pos hr (by positivity)
    obtain ⟨hx_pos_ball, hx_neg_ball⟩ := step_smul_mem_ball_of_le x d hr hh.le le_rfl
    obtain ⟨B₀, hB₀⟩ := hf_bdd x hx; obtain ⟨B₁, hB₁⟩ := hf_bdd (x + h • d) (hball hx_pos_ball)
    obtain ⟨B₂, hB₂⟩ := hf_bdd (x - h • d) (hball hx_neg_ball)
    refine ⟨(B₁ + B₂ + 2 * B₀) / h ^ 2 + L * h * ‖d‖ ^ 3, fun n ↦ ?_⟩
    have hrem_step : ∀ v : V, x + v ∈ Metric.ball x r →
        |taylorRemainder2 (f n) x v| ≤ (1 / 2 : ℝ) * (L * ‖v‖) * ‖v‖ ^ 2 := fun v hv ↦ by
      have hseg := (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hv
      simpa [Real.norm_eq_abs] using norm_taylorRemainder2_le_of_contDiffOn hE
        ((hf n).of_le (by norm_num)) (hseg.trans hball) (M := L * ‖v‖) fun t ht ↦ by
          have hxt : x + t • v ∈ Metric.ball x r :=
            hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
          refine (hLip n (x + t • v) hxt x (Metric.mem_ball_self hr)).trans ?_
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg v) ht.2) hL0
    have hr_pos := hrem_step (h • d) hx_pos_ball
    have hr_neg := hrem_step (-(h • d)) (by simpa [sub_eq_add_neg] using hx_neg_ball)
    rw [norm_smul, Real.norm_of_nonneg hh.le] at hr_pos
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hh.le] at hr_neg
    have hpos_eq := eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real (f n) x (h • d)
    have hneg_eq := eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real (f n) x (-(h • d))
    rw [← sub_eq_add_neg] at hneg_eq
    have hsum : h ^ 2 * fderiv ℝ (fderiv ℝ (f n)) x d d =
        (f n (x + h • d) + f n (x - h • d) - 2 * f n x) -
          taylorRemainder2 (f n) x (h • d) - taylorRemainder2 (f n) x (-(h • d)) := by
      rw [hpos_eq, hneg_eq]; simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul]; ring
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
    have habs : |h ^ 2 * fderiv ℝ (fderiv ℝ (f n)) x d d| ≤ |f n (x + h • d)| + |f n (x - h • d)| +
        2 * |f n x| + |taylorRemainder2 (f n) x (h • d)| +
        |taylorRemainder2 (f n) x (-(h • d))| := by
      rw [hsum]; have htri1 := abs_sub (f n (x + h • d) + f n (x - h • d)) (2 * f n x)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
      linarith [abs_sub ((f n (x + h • d) + f n (x - h • d) - 2 * f n x) -
        taylorRemainder2 (f n) x (h • d)) (taylorRemainder2 (f n) x (-(h • d))),
        abs_sub (f n (x + h • d) + f n (x - h • d) - 2 * f n x)
          (taylorRemainder2 (f n) x (h • d)), abs_add_le (f n (x + h • d)) (f n (x - h • d))]
    rw [abs_mul, abs_of_pos hh2] at habs
    have hbound_h2 : h ^ 2 * |fderiv ℝ (fderiv ℝ (f n)) x d d| ≤
        (B₁ + B₂ + 2 * B₀) + L * h ^ 3 * ‖d‖ ^ 3 := by
      nlinarith [hB₀ ⟨n, rfl⟩, hB₁ ⟨n, rfl⟩, hB₂ ⟨n, rfl⟩]
    exact ((le_div_iff₀' hh2).mpr hbound_h2).trans_eq (by field_simp [hh.ne'])
  have hbilin_bdd : ∀ u v : V, ∃ K : ℝ, ∀ n, |fderiv ℝ (fderiv ℝ (f n)) x u v| ≤ K := fun u v ↦ by
    obtain ⟨Kuv, hKuv⟩ := hquad_bdd (u + v); obtain ⟨Ku, hKu⟩ := hquad_bdd u
    obtain ⟨Kv, hKv⟩ := hquad_bdd v; refine ⟨(Kuv + Ku + Kv) / 2, fun n ↦ ?_⟩
    have hsymm := (((hf n).contDiffAt (hE.mem_nhds hx)).of_le (m := 2)
      (by norm_num)).isSymmSndFDerivAt (by simp)
    have hexp : fderiv ℝ (fderiv ℝ (f n)) x (u + v) (u + v) =
        fderiv ℝ (fderiv ℝ (f n)) x u u + fderiv ℝ (fderiv ℝ (f n)) x u v +
          fderiv ℝ (fderiv ℝ (f n)) x v u + fderiv ℝ (fderiv ℝ (f n)) x v v := by
      simp only [map_add, add_apply]; ring
    have hpol : fderiv ℝ (fderiv ℝ (f n)) x u v = (fderiv ℝ (fderiv ℝ (f n)) x (u + v) (u + v) -
        fderiv ℝ (fderiv ℝ (f n)) x u u - fderiv ℝ (fderiv ℝ (f n)) x v v) / 2 := by
      rw [hexp, hsymm.eq v u]; ring
    rw [hpol, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_sub (fderiv ℝ (fderiv ℝ (f n)) x (u + v) (u + v) -
        fderiv ℝ (fderiv ℝ (f n)) x u u) (fderiv ℝ (fderiv ℝ (f n)) x v v),
      abs_sub (fderiv ℝ (fderiv ℝ (f n)) x (u + v) (u + v)) (fderiv ℝ (fderiv ℝ (f n)) x u u),
      hKuv n, hKu n, hKv n]
  let b := Module.finBasis ℝ V
  have hrow_bdd : ∀ i, BddAbove ((fun H : V →L[ℝ] V →L[ℝ] ℝ ↦ ‖H (b i)‖) ''
      Set.range (fun n ↦ fderiv ℝ (fderiv ℝ (f n)) x)) := fun i ↦ by
    have hcol : ∀ j, BddAbove ((fun L : V →L[ℝ] ℝ ↦ ‖L (b j)‖) ''
        Set.range (fun n ↦ fderiv ℝ (fderiv ℝ (f n)) x (b i))) := fun j ↦ by
      obtain ⟨Kij, hKij⟩ := hbilin_bdd (b i) (b j)
      exact ⟨Kij, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; dsimp only; rw [Real.norm_eq_abs]; exact hKij n⟩
    obtain ⟨Ri, hRi⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
      (b.isBounded_of_forall_apply_bddAbove hcol)
    exact ⟨Ri, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; simpa [Metric.mem_closedBall] using hRi ⟨n, rfl⟩⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (b.isBounded_of_forall_apply_bddAbove hrow_bdd)
  exact ⟨R, by rintro _ ⟨n, rfl⟩; simpa [Metric.mem_closedBall] using hR ⟨n, rfl⟩⟩
end PointwiseDerivHessianBounds

/-! ### 5. Banach-valued derivative sandwich theorem -/

section DerivativeSandwich
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Banach-valued derivative sandwich theorem**: if `E ⊆ V` is open, convex, and bounded in a
finite-dimensional real normed space `V`, `f : ℕ → V → F` is `C²` on `E` into a real Banach space
`F`, `f n x → g x` pointwise on `E`, and `fderiv ℝ (fderiv ℝ (f n))` is uniformly bounded on `E`,
then `g` is Fréchet differentiable on `E`, `fderiv ℝ g` is continuous on `E`, and
`fderiv ℝ (f n) → fderiv ℝ g` uniformly on `E`. -/
theorem exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv_banach {E : Set V} {f : ℕ → V → F}
    {g : V → F} (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) E) (hconv : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hf2 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖fderiv ℝ (fderiv ℝ (f n)) x‖ ≤ C) :
    (∀ x ∈ E, HasFDerivAt g (fderiv ℝ g x) x) ∧ ContinuousOn (fderiv ℝ g) E ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) (fderiv ℝ g) atTop E := by
  obtain ⟨C, hC⟩ := hf2; set C' : ℝ := max C 0; let b := Module.finBasis ℝ V
  have hcauchy : ∀ x ∈ E, CauchySeq (fun n ↦ fderiv ℝ (f n) x) := fun x hx ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hE_open x hx
    have hdir_cauchy : ∀ i, CauchySeq (fun n ↦ fderiv ℝ (f n) x (b i)) := fun i ↦ by
      rw [Metric.cauchySeq_iff]; intro ε hε
      let h := min (r / (2 * (‖b i‖ + 1))) (ε / (4 * (C' * ‖b i‖ ^ 2 + 1)))
      have hh_pos : 0 < h := lt_min (div_pos hr (by positivity)) (div_pos hε (by positivity))
      have hx_step_ball := (step_smul_mem_ball_of_le x (b i) hr hh_pos.le (min_le_left _ _)).1
      have hrem : ∀ n, ‖f n (x + h • b i) - f n x - h • fderiv ℝ (f n) x (b i)‖ ≤
          (C' / 2) * h ^ 2 * ‖b i‖ ^ 2 := fun n ↦
        norm_sub_fderiv_smul_le_of_ball hE_open (hf n) hball hr hh_pos.le hx_step_ball (hC n)
      have herr_lt : C' * h * ‖b i‖ ^ 2 < ε / 2 := by
        have hne : C' * ‖b i‖ ^ 2 + 1 ≠ 0 := by positivity
        calc C' * h * ‖b i‖ ^ 2 = (C' * ‖b i‖ ^ 2) * h := by ring
          _ ≤ (C' * ‖b i‖ ^ 2) * (ε / (4 * (C' * ‖b i‖ ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ < (C' * ‖b i‖ ^ 2 + 1) * (ε / (4 * (C' * ‖b i‖ ^ 2 + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
          _ = ε / 4 := by field_simp [hne]
          _ < ε / 2 := by linarith
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp
        (hconv (x + h • b i) (hball hx_step_ball)).cauchySeq (ε * h / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp (hconv x hx).cauchySeq (ε * h / 4) (by positivity)
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hd1 := hN₁ m ((le_max_left N₁ N₂).trans hm) n ((le_max_left N₁ N₂).trans hn)
      have hd2 := hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
      rw [dist_eq_norm] at hd1 hd2
      let rm := f m (x + h • b i) - f m x - h • fderiv ℝ (f m) x (b i)
      let rn := f n (x + h • b i) - f n x - h • fderiv ℝ (f n) x (b i)
      have hdecomp : h • (fderiv ℝ (f m) x (b i) - fderiv ℝ (f n) x (b i)) =
          ((f m (x + h • b i) - f n (x + h • b i)) - (f m x - f n x)) - (rm - rn) := by
        simp only [rm, rn, smul_sub]; abel
      have hscaled : h * ‖fderiv ℝ (f m) x (b i) - fderiv ℝ (f n) x (b i)‖ < h * ε := by
        calc h * ‖fderiv ℝ (f m) x (b i) - fderiv ℝ (f n) x (b i)‖
            = ‖h • (fderiv ℝ (f m) x (b i) - fderiv ℝ (f n) x (b i))‖ := by
              rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
          _ ≤ ‖f m (x + h • b i) - f n (x + h • b i)‖ + ‖f m x - f n x‖ + ‖rm‖ + ‖rn‖ := by
              rw [hdecomp]; linarith [norm_sub_le
                ((f m (x + h • b i) - f n (x + h • b i)) - (f m x - f n x)) (rm - rn),
                norm_sub_le (f m (x + h • b i) - f n (x + h • b i)) (f m x - f n x),
                norm_sub_le rm rn]
          _ < ε * h / 4 + ε * h / 4 + (C' / 2) * h ^ 2 * ‖b i‖ ^ 2 +
                (C' / 2) * h ^ 2 * ‖b i‖ ^ 2 := by linarith [hrem m, hrem n]
          _ = h * (ε / 2 + C' * h * ‖b i‖ ^ 2) := by ring
          _ < h * (ε / 2 + ε / 2) := mul_lt_mul_of_pos_left (by linarith) hh_pos
          _ = h * ε := by ring
      exact lt_of_mul_lt_mul_left hscaled hh_pos.le
    rw [Metric.cauchySeq_iff]; intro ε hε
    let K : ℝ := Fintype.card (Fin (Module.finrank ℝ V)) • ‖b.equivFunL.toContinuousLinearMap‖ + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hall : ∀ i, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ‖(fderiv ℝ (f m) x - fderiv ℝ (f n) x) (b i)‖ ≤ ε / (2 * K) := fun i ↦ by
      obtain ⟨Ni, hNi⟩ := Metric.cauchySeq_iff.mp (hdir_cauchy i) (ε / (2 * K)) (by positivity)
      exact ⟨Ni, fun m hm n hn ↦ by simpa [sub_apply, dist_eq_norm] using (hNi m hm n hn).le⟩
    choose N hN using hall; refine ⟨Finset.univ.fold max 0 N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hle_op := b.opNorm_le (by positivity) fun i ↦ hN i m
      ((by rw [Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩ :
        N i ≤ _).trans hm) n
      ((by rw [Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩ :
        N i ≤ _).trans hn)
    calc ‖fderiv ℝ (f m) x - fderiv ℝ (f n) x‖
        ≤ (K - 1) * (ε / (2 * K)) := by simpa [K] using hle_op
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  let G : V → V →L[ℝ] F := fun x ↦ limUnder atTop (fun n ↦ fderiv ℝ (f n) x)
  obtain ⟨L, hL0, hLip⟩ := equiLipschitzOn_fderiv_of_uniformlyBounded_fderiv_two hE_open hE_conv hf
    ⟨C, hC⟩
  have hE_tb : TotallyBounded E :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hE_bdd.closure).totallyBounded.subset
      subset_closure
  have hunif_G : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) G atTop E :=
    Metric.tendstoUniformlyOn_of_equiLipschitzOn_of_totallyBounded hE_tb
      ⟨L, hL0, fun n x hx y hy ↦ by rw [dist_eq_norm]; exact hLip n x hx y hy⟩
      (fun x hx ↦ (hcauchy x hx).tendsto_limUnder)
  have hhas_G : ∀ x ∈ E, HasFDerivAt g (G x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn hE_open hunif_G
      (fun n z hz ↦ (((hf n).contDiffAt (hE_open.mem_nhds hz)).differentiableAt
        (by norm_num)).hasFDerivAt) hconv hx
  have hG_eq : EqOn G (fderiv ℝ g) E := fun x hx ↦ ((hhas_G x hx).fderiv).symm
  have hunif := hunif_G.congr_right hG_eq
  exact ⟨fun x hx ↦ hG_eq hx ▸ hhas_G x hx,
    hunif.continuousOn <| (Filter.Eventually.of_forall fun n ↦
      (hf n).continuousOn_fderiv_of_isOpen hE_open (by norm_num)).frequently, hunif⟩

/-- **Real-valued derivative sandwich**: specialization of
`exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv_banach` to scalar maps `f : ℕ → V → ℝ`. -/
theorem exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv {E : Set V} {f : ℕ → V → ℝ} {g : V → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) E) (hconv : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hf2 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖fderiv ℝ (fderiv ℝ (f n)) x‖ ≤ C) :
    (∀ x ∈ E, HasFDerivAt g (fderiv ℝ g x) x) ∧ ContinuousOn (fderiv ℝ g) E ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) (fderiv ℝ g) atTop E :=
  exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv_banach hE_open hE_conv hE_bdd hf hconv hf2
end DerivativeSandwich

/-! ### 6. Global and local regular $C^2$ convergence theorems -/

section RegularConvergence
private lemma uniformlyBounded_of_equiLipschitzOn_of_bddAbove_at {V G : Type*}
    [NormedAddCommGroup V] [SeminormedAddCommGroup G] {E : Set V} {h : ℕ → V → G} {x₀ : V} {L : ℝ}
    (hE_bdd : Bornology.IsBounded E) (hx₀ : x₀ ∈ E) (hL0 : 0 ≤ L)
    (hLip : ∀ n, ∀ x ∈ E, ∀ y ∈ E, ‖h n x - h n y‖ ≤ L * ‖x - y‖)
    (hbdd₀ : BddAbove (Set.range fun n ↦ ‖h n x₀‖)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ E, ‖h n x‖ ≤ M := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hE_bdd
  obtain ⟨B₀, hB₀⟩ := hbdd₀; have hR0 : 0 ≤ R := by simpa [Metric.mem_closedBall] using hR hx₀
  refine ⟨B₀ + L * R, add_nonneg ((norm_nonneg (h 0 x₀)).trans (hB₀ ⟨0, rfl⟩)) (mul_nonneg hL0 hR0),
    fun n x hx ↦ ?_⟩
  have hxR : ‖x - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hx
  calc ‖h n x‖ = ‖h n x₀ + (h n x - h n x₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖h n x₀‖ + ‖h n x - h n x₀‖ := norm_add_le _ _
    _ ≤ B₀ + L * ‖x - x₀‖ := add_le_add (hB₀ ⟨n, rfl⟩) (hLip n x hx x₀ hx₀)
    _ ≤ B₀ + L * R := by gcongr

private lemma tendstoUniformlyOn_compact_of_balls {V W : Type*} [PseudoMetricSpace V]
    [UniformSpace W] {K : Set V} (hK : IsCompact K) (r : ∀ x ∈ K, ℝ)
    (hr_pos : ∀ x (hx : x ∈ K), 0 < r x hx) {F_seq : ℕ → V → W} {G_lim : V → W}
    (hballs : ∀ x (hx : x ∈ K), TendstoUniformlyOn F_seq G_lim atTop (Metric.ball x (r x hx))) :
    TendstoUniformlyOn F_seq G_lim atTop K := by
  obtain ⟨t, hcover⟩ := hK.elim_nhds_subcover' (fun x hx ↦ Metric.ball x (r x hx))
    (fun x hx ↦ Metric.ball_mem_nhds x (hr_pos x hx))
  intro U hU
  filter_upwards [Filter.eventually_all.mpr fun x : t ↦
    hballs x.val.val x.val.property U hU] with n hn y hyK
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (hcover hyK); exact hn ⟨x, hxt⟩ y hyx

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Regular convergence theorem, Part (1) (equi-Lipschitz continuity and uniform boundedness)**:
if `E ⊆ V` is open, convex, and bounded, `f : ℕ → V → ℝ` is `C³` and pointwise bounded on `E`,
and `iteratedFDeriv ℝ 3 (f n)` is uniformly bounded on `E`, then `f`, `fderiv ℝ ∘ f`, and
`fderiv ℝ ∘ fderiv ℝ ∘ f` are all equi-Lipschitz and uniformly bounded on `E`. -/
theorem equiLipschitzOn_and_uniformlyBounded_of_contDiffOn_three {E : Set V} {f : ℕ → V → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (hf : ∀ n, ContDiffOn ℝ 3 (f n) E) (hf_bdd : ∀ x ∈ E, BddAbove (Set.range fun n ↦ |f n x|))
    (hf3 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ C) :
    (∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E, |f n x - f n y| ≤ L₀ * ‖x - y‖) ∧
      (∃ L₁ : ℝ, 0 ≤ L₁ ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
        ‖fderiv ℝ (f n) x - fderiv ℝ (f n) y‖ ≤ L₁ * ‖x - y‖) ∧
      (∃ L₂ : ℝ, 0 ≤ L₂ ∧ ∀ n, ∀ x ∈ E, ∀ y ∈ E,
        ‖fderiv ℝ (fderiv ℝ (f n)) x - fderiv ℝ (fderiv ℝ (f n)) y‖ ≤ L₂ * ‖x - y‖) ∧
      (∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ n, ∀ x ∈ E, |f n x| ≤ M₀) ∧
      (∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ n, ∀ x ∈ E, ‖fderiv ℝ (f n) x‖ ≤ M₁) ∧
      (∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ n, ∀ x ∈ E, ‖fderiv ℝ (fderiv ℝ (f n)) x‖ ≤ M₂) := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨⟨0, le_rfl, by simp⟩, ⟨0, le_rfl, by simp⟩, ⟨0, le_rfl, by simp⟩,
      ⟨0, le_rfl, by simp⟩, ⟨0, le_rfl, by simp⟩, ⟨0, le_rfl, by simp⟩⟩
  obtain ⟨L₂, hL₂0, hLip₂⟩ :=
    equiLipschitzOn_fderiv_two_of_uniformlyBounded_fderiv_three hE_open hE_conv hf hf3
  obtain ⟨M₂, hM₂0, hUnif₂⟩ := uniformlyBounded_of_equiLipschitzOn_of_bddAbove_at hE_bdd hx₀ hL₂0
    hLip₂ (pointwiseBounded_fderiv_two_of_uniformlyBounded_fderiv_three hE_open hf hf_bdd hf3
      x₀ hx₀)
  have hf2 : ∀ n, ContDiffOn ℝ 2 (f n) E := fun n ↦ (hf n).of_le (by norm_num)
  obtain ⟨L₁, hL₁0, hLip₁⟩ := equiLipschitzOn_fderiv_of_uniformlyBounded_fderiv_two hE_open hE_conv
    hf2 ⟨M₂, hUnif₂⟩
  obtain ⟨M₁, hM₁0, hUnif₁⟩ := uniformlyBounded_of_equiLipschitzOn_of_bddAbove_at hE_bdd hx₀ hL₁0
    hLip₁ (pointwiseBounded_fderiv_of_uniformlyBounded_fderiv_two hE_open hf2 hf_bdd ⟨M₂, hUnif₂⟩
      x₀ hx₀)
  obtain ⟨L₀, hL₀0, hLip₀⟩ := equiLipschitzOn_of_uniformlyBounded_fderiv hE_open hE_conv
    (fun n ↦ (hf n).of_le (by norm_num)) ⟨M₁, hUnif₁⟩
  obtain ⟨M₀, hM₀0, hUnif₀⟩ := uniformlyBounded_of_equiLipschitzOn_of_bddAbove_at hE_bdd hx₀ hL₀0
    hLip₀ (by simpa only [Real.norm_eq_abs] using hf_bdd x₀ hx₀)
  refine ⟨⟨L₀, hL₀0, fun n x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hLip₀ n x hx y hy⟩,
    ⟨L₁, hL₁0, hLip₁⟩, ⟨L₂, hL₂0, hLip₂⟩,
    ⟨M₀, hM₀0, fun n x hx ↦ by simpa only [Real.norm_eq_abs] using hUnif₀ n x hx⟩,
    ⟨M₁, hM₁0, hUnif₁⟩, ⟨M₂, hM₂0, hUnif₂⟩⟩

/-- **Regular convergence theorem**: if `E ⊆ V` is open, convex, and bounded in a finite-dimensional
real normed space `V`, `f : ℕ → V → ℝ` is `C³` on `E`, `f n x → g x` pointwise on `E`, and
`iteratedFDeriv ℝ 3 (f n)` is uniformly bounded on `E`, then `g` is `C²` on `E` and `f`,
`fderiv ℝ ∘ f`, and `fderiv ℝ ∘ fderiv ℝ ∘ f` converge uniformly on `E` to `g`, `fderiv ℝ g`, and
`fderiv ℝ (fderiv ℝ g)` respectively. -/
theorem regular_convergence_of_contDiffOn_three {E : Set V} {f : ℕ → V → ℝ} {g : V → ℝ}
    (hE_open : IsOpen E) (hE_conv : Convex ℝ E) (hE_bdd : Bornology.IsBounded E)
    (hf : ∀ n, ContDiffOn ℝ 3 (f n) E) (hconv : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hf3 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ C) :
    ContDiffOn ℝ 2 g E ∧ TendstoUniformlyOn f g atTop E ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) (fderiv ℝ g) atTop E ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (fderiv ℝ (f n)) x)
        (fderiv ℝ (fderiv ℝ g)) atTop E := by
  have hf_bdd : ∀ x ∈ E, BddAbove (Set.range fun n ↦ |f n x|) := fun x hx ↦
    ((continuous_abs.tendsto (g x)).comp (hconv x hx)).bddAbove_range
  obtain ⟨⟨L₀, hL₀0, hLip₀⟩, _, _, _, _, ⟨M₂, _, hUnif₂⟩⟩ :=
    equiLipschitzOn_and_uniformlyBounded_of_contDiffOn_three hE_open hE_conv hE_bdd hf hf_bdd hf3
  have hE_tb : TotallyBounded E :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hE_bdd.closure).totallyBounded.subset
      subset_closure
  have hunif₀ : TendstoUniformlyOn f g atTop E :=
    Metric.tendstoUniformlyOn_of_equiLipschitzOn_of_totallyBounded hE_tb
      ⟨L₀, hL₀0, fun n x hx y hy ↦ by
        rw [Real.norm_eq_abs, dist_eq_norm]; exact hLip₀ n x hx y hy⟩ hconv
  obtain ⟨hhas₁, _, hunif₁⟩ := exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv hE_open hE_conv
    hE_bdd (fun n ↦ (hf n).of_le (by norm_num)) hconv ⟨M₂, hUnif₂⟩
  obtain ⟨C, hC⟩ := hf3
  obtain ⟨hhas₂, hcont₂, hunif₂⟩ := exists_hasFDerivAt_and_tendstoUniformlyOn_fderiv_banach hE_open
    hE_conv hE_bdd (f := fun n x ↦ fderiv ℝ (f n) x) (g := fderiv ℝ g)
    (fun n ↦ (hf n).fderiv_of_isOpen hE_open (by norm_num)) (fun x hx ↦ hunif₁.tendsto_at hx)
    ⟨C, fun n x hx ↦ by rw [norm_fderiv_three_eq_norm_iteratedFDeriv]; exact hC n x hx⟩
  have hcd₁ : ContDiffOn ℝ 1 (fderiv ℝ g) E := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hE_open]
    exact ⟨fun x hx ↦ (hhas₂ x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hcont₂⟩
  have hcd₂ : ContDiffOn ℝ 2 g E := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hE_open]
    exact ⟨fun x hx ↦ (hhas₁ x hx).differentiableAt.differentiableWithinAt, by simp, hcd₁⟩
  exact ⟨hcd₂, hunif₀, hunif₁, hunif₂⟩

/-- **Local regular convergence theorem on arbitrary open sets**: if `E ⊆ V` is open (not assumed
convex or bounded) in a finite-dimensional real normed space `V`, `f : ℕ → V → ℝ` is `C³` on `E`,
`f n x → g x` pointwise on `E`, and `iteratedFDeriv ℝ 3 (f n)` is uniformly bounded on `E`, then
`ContDiffOn ℝ 2 g E` and `f`, `fderiv ℝ ∘ f`, and `fderiv ℝ ∘ fderiv ℝ ∘ f` converge uniformly on
every compact subset `K ⊆ E`. -/
theorem regular_convergence_on_compact_of_isOpen {E : Set V} {f : ℕ → V → ℝ} {g : V → ℝ}
    (hE_open : IsOpen E) (hf : ∀ n, ContDiffOn ℝ 3 (f n) E)
    (hconv : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hf3 : ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ C) :
    ContDiffOn ℝ 2 g E ∧ ∀ K ⊆ E, IsCompact K →
      TendstoUniformlyOn f g atTop K ∧
        TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) (fderiv ℝ g) atTop K ∧
        TendstoUniformlyOn (fun n x ↦ fderiv ℝ (fderiv ℝ (f n)) x)
          (fderiv ℝ (fderiv ℝ g)) atTop K := by
  obtain ⟨C, hC⟩ := hf3
  have hball_reg : ∀ x ∈ E, ∃ r > 0, Metric.ball x r ⊆ E ∧ ContDiffOn ℝ 2 g (Metric.ball x r) ∧
      TendstoUniformlyOn f g atTop (Metric.ball x r) ∧
      TendstoUniformlyOn (fun n z ↦ fderiv ℝ (f n) z) (fderiv ℝ g) atTop (Metric.ball x r) ∧
      TendstoUniformlyOn (fun n z ↦ fderiv ℝ (fderiv ℝ (f n)) z)
        (fderiv ℝ (fderiv ℝ g)) atTop (Metric.ball x r) := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hE_open x hx
    have hreg := regular_convergence_of_contDiffOn_three Metric.isOpen_ball (convex_ball x r)
      Metric.isBounded_ball (fun n ↦ (hf n).mono hsub) (fun z hz ↦ hconv z (hsub hz))
      ⟨C, fun n z hz ↦ hC n z (hsub hz)⟩
    exact ⟨r, hr, hsub, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩
  refine ⟨fun x hx ↦ let ⟨r, hr, _, hcd_ball, _, _, _⟩ := hball_reg x hx
    (hcd_ball.contDiffAt (Metric.ball_mem_nhds x hr)).contDiffWithinAt, fun K hKE hK ↦ ?_⟩
  choose r hr_pos _ _ hu0 hu1 hu2 using fun x (hx : x ∈ K) ↦ hball_reg x (hKE hx)
  exact ⟨tendstoUniformlyOn_compact_of_balls hK r hr_pos hu0,
    tendstoUniformlyOn_compact_of_balls hK r hr_pos hu1,
    tendstoUniformlyOn_compact_of_balls hK r hr_pos hu2⟩
end RegularConvergence

/-! ### 7. Planar positive witness and third-derivative sharpness counterexample -/

section Witnesses
private abbrev Planar2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_proj_zero_le_one : ‖(EuclideanSpace.proj (0 : Fin 2) : Planar2 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [EuclideanSpace.coe_proj] using PiLp.norm_apply_le v 0

private lemma smul_smulRight_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : ℝ) (L : Planar2 →L[ℝ] ℝ) (M : W) : (a • L).smulRight M = a • L.smulRight M := by
  ext v; simp [mul_smul]

private lemma norm_bilin_e0_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : Planar2 →L[ℝ] Planar2 →L[ℝ] W) :
    ‖D (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)‖ ≤ ‖D‖ := by
  set e₀ : Planar2 := EuclideanSpace.single 0 1
  have he0 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  exact ((D e₀).le_opNorm e₀).trans ((mul_le_mul_of_nonneg_right (D.le_opNorm e₀)
    (norm_nonneg e₀)).trans_eq (by rw [he0]; ring))

private lemma tendstoUniformlyOn_zero_of_norm_le {X W : Type*} [SeminormedAddCommGroup W]
    {S : Set X} {F_seq : ℕ → X → W} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hF : ∀ n, ∀ x ∈ S, ‖F_seq n x‖ ≤ a n) : TendstoUniformlyOn F_seq 0 atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ha ε hε] with n hn x hx
  rw [Pi.zero_apply, dist_zero_left]; rw [Real.dist_eq, sub_zero] at hn
  exact (hF n x hx).trans_lt (lt_of_le_of_lt (le_abs_self _) hn)

private lemma fderiv_sin_proj_zero (c k : ℝ) :
    let L : Planar2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let φ : Planar2 → ℝ := fun x ↦ c * Real.sin (k * x 0)
    (fderiv ℝ φ = fun x ↦ (c * k * Real.cos (k * x 0)) • L) ∧
      (fderiv ℝ (fderiv ℝ φ) = fun x ↦ (-c * k ^ 2 * Real.sin (k * x 0)) • L.smulRight L) ∧
      (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) =
        fun x ↦ (-c * k ^ 3 * Real.cos (k * x 0)) • L.smulRight (L.smulRight L)) := by
  intro L φ
  have h1 : ∀ x : Planar2, HasFDerivAt φ ((c * k * Real.cos (k * x 0)) • L) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ c * Real.sin (k * t)) (c * k * Real.cos (k * x 0))
        (L x) := by
      convert (((hasDerivAt_id' (L x)).const_mul k).sin).const_mul c using 1
      change c * k * Real.cos (k * x 0) = c * (Real.cos (k * x 0) * (k * 1)); ring
    exact hd1.comp_hasFDerivAt x L.hasFDerivAt
  have hf1 : fderiv ℝ φ = fun x ↦ (c * k * Real.cos (k * x 0)) • L := funext fun x ↦ (h1 x).fderiv
  have h2 : ∀ x : Planar2, HasFDerivAt (fderiv ℝ φ)
      ((-c * k ^ 2 * Real.sin (k * x 0)) • L.smulRight L) x := fun x ↦ by
    rw [hf1, ← smul_smulRight_eq]
    have hd2 : HasDerivAt (fun t : ℝ ↦ c * k * Real.cos (k * t))
        (-c * k ^ 2 * Real.sin (k * x 0)) (L x) := by
      convert (((hasDerivAt_id' (L x)).const_mul k).cos).const_mul (c * k) using 1
      change -c * k ^ 2 * Real.sin (k * x 0) = c * k * (-Real.sin (k * x 0) * (k * 1)); ring
    exact (hd2.comp_hasFDerivAt x L.hasFDerivAt).smul_const L
  have hf2 : fderiv ℝ (fderiv ℝ φ) =
      fun x ↦ (-c * k ^ 2 * Real.sin (k * x 0)) • L.smulRight L := funext fun x ↦ (h2 x).fderiv
  have h3 : ∀ x : Planar2, HasFDerivAt (fderiv ℝ (fderiv ℝ φ))
      ((-c * k ^ 3 * Real.cos (k * x 0)) • L.smulRight (L.smulRight L)) x := fun x ↦ by
    rw [hf2, ← smul_smulRight_eq]
    have hd3 : HasDerivAt (fun t : ℝ ↦ -c * k ^ 2 * Real.sin (k * t))
        (-c * k ^ 3 * Real.cos (k * x 0)) (L x) := by
      convert (((hasDerivAt_id' (L x)).const_mul k).sin).const_mul (-c * k ^ 2) using 1
      change -c * k ^ 3 * Real.cos (k * x 0) = -c * k ^ 2 * (Real.cos (k * x 0) * (k * 1)); ring
    exact (hd3.comp_hasFDerivAt x L.hasFDerivAt).smul_const (L.smulRight L)
  exact ⟨hf1, hf2, funext fun x ↦ (h3 x).fderiv⟩

private lemma fderiv_three_norm_sq_eq_zero :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x : Planar2 ↦ ‖x‖ ^ 2))) = 0 := by
  let A : Planar2 →L[ℝ] Planar2 →L[ℝ] ℝ :=
    (2 : ℝ) • (InnerProductSpace.toDualMap ℝ Planar2).toContinuousLinearMap
  have hf1 : fderiv ℝ (fun x : Planar2 ↦ ‖x‖ ^ 2) = A := by
    ext x y; rw [show (fun z : Planar2 ↦ ‖z‖ ^ 2) = fun z ↦ ⟪id z, id z⟫_ℝ from
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm,
      fderiv_inner_apply (𝕜 := ℝ) differentiableAt_id differentiableAt_id]
    simp only [id_eq, (hasFDerivAt_id x).fderiv, ContinuousLinearMap.id_apply, real_inner_comm y x,
      A, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      InnerProductSpace.toDualMap_apply_apply, smul_eq_mul]; ring
  have hf2 : fderiv ℝ (fderiv ℝ (fun x : Planar2 ↦ ‖x‖ ^ 2)) = fun _ ↦ A := by
    rw [hf1]; exact funext fun x ↦ A.hasFDerivAt.fderiv
  rw [hf2]; exact funext fun x ↦ (hasFDerivAt_const A x).fderiv

/-- **Positive planar witness for regular $C^2$ convergence**: on the open unit ball
`Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`, the sequence
`f n x = ‖x‖ ^ 2 + (n + 1 : ℝ)⁻¹ * Real.sin (x 0)` satisfies all hypotheses of
`regular_convergence_of_contDiffOn_three` with non-constant limit `g x = ‖x‖ ^ 2`. -/
theorem regular_convergence_planar_ball_witness :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun n x ↦ ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹ * Real.sin (x 0)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    (∀ n, ContDiffOn ℝ 3 (f n) E) ∧ (∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ 1) ∧
      g 0 ≠ g (EuclideanSpace.single 0 (1 / 2)) ∧ ContDiffOn ℝ 2 g E ∧
      TendstoUniformlyOn f g atTop E ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) (fderiv ℝ g) atTop E ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (fderiv ℝ (f n)) x)
        (fderiv ℝ (fderiv ℝ g)) atTop E := by
  intro E f g; let L : Planar2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcd_g : ContDiff ℝ 3 g := contDiff_norm_sq ℝ
  have hcd_sin : ∀ n : ℕ, ContDiff ℝ 3 (fun x : Planar2 ↦ ((n : ℝ) + 1)⁻¹ * Real.sin (x 0)) :=
    fun n ↦ contDiff_const.mul (Real.contDiff_sin.comp L.contDiff)
  have hcd_f : ∀ n, ContDiffOn ℝ 3 (f n) E := fun n ↦ (hcd_g.add (hcd_sin n)).contDiffOn
  have hbound3 : ∀ n : ℕ, ∀ x : Planar2, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ 1 := fun n x ↦ by
    have hiter_g : iteratedFDeriv ℝ 3 g x = 0 := norm_eq_zero.mp <| by
      rw [← norm_fderiv_three_eq_norm_iteratedFDeriv, fderiv_three_norm_sq_eq_zero]; simp
    rw [show f n = g + fun z : Planar2 ↦ ((n : ℝ) + 1)⁻¹ * Real.sin (z 0) from rfl,
      iteratedFDeriv_add_apply hcd_g.contDiffAt (hcd_sin n).contDiffAt, hiter_g, zero_add,
      ← norm_fderiv_three_eq_norm_iteratedFDeriv]
    have hd3 := congrFun (fderiv_sin_proj_zero (((n : ℝ) + 1)⁻¹) 1).2.2 x
    simp only [one_mul, mul_one, one_pow] at hd3; rw [hd3, norm_smul, Real.norm_eq_abs]
    have hL2 : ‖L.smulRight L‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      nlinarith [norm_proj_zero_le_one, norm_nonneg L]
    have hnormL3 : ‖L.smulRight (L.smulRight L)‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      nlinarith [norm_proj_zero_le_one, hL2, norm_nonneg L, norm_nonneg (L.smulRight L)]
    have hcoef : |-((n : ℝ) + 1)⁻¹ * Real.cos (x 0)| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith [Real.abs_cos_le_one (x 0), abs_nonneg (Real.cos (x 0))]
    nlinarith [norm_nonneg (L.smulRight (L.smulRight L))]
  have hpt : ∀ x ∈ E, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := fun x _ ↦ by
    have hzero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * Real.sin (x 0)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (Real.sin (x 0))
    simpa [f, g] using tendsto_const_nhds.add hzero
  have hreg := regular_convergence_of_contDiffOn_three Metric.isOpen_ball (convex_ball 0 1)
    Metric.isBounded_ball hcd_f hpt ⟨1, fun n x _ ↦ hbound3 n x⟩
  have hne : g 0 ≠ g (EuclideanSpace.single 0 (1 / 2)) := by simp [g, PiLp.norm_single]; norm_num
  exact ⟨hcd_f, fun n x _ ↦ hbound3 n x, hne, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩

/-- **Sharpness counterexample (necessity of uniform third-derivative boundedness)**: on the open
unit ball `E = Metric.ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`, the smooth sequence
`f n x = ((n + 1 : ℝ) ^ (-2 : ℝ)) * Real.sin ((n + 1 : ℝ) * x 0)` converges uniformly to `0` (with
`fderiv ℝ ∘ f` also converging uniformly to `0`), yet its third derivatives are not uniformly
bounded on `E` and `fderiv ℝ (fderiv ℝ (f n))` fails to converge uniformly on `E` to any limit map
`H` (in particular to `fderiv ℝ (fderiv ℝ 0) = 0`). -/
theorem not_tendstoUniformlyOn_fderiv_two_oscillatory_witness :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun n x ↦ ((n + 1 : ℝ) ^ (-2 : ℝ)) * Real.sin ((n + 1 : ℝ) * x 0)
    (∀ n, ContDiffOn ℝ 3 (f n) E) ∧ TendstoUniformlyOn f 0 atTop E ∧
      TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) 0 atTop E ∧
      (¬ ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ C) ∧
      (∀ H : EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        ¬ TendstoUniformlyOn (fun n x ↦ fderiv ℝ (fderiv ℝ (f n)) x) H atTop E) := by
  intro E f; let L : Planar2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : Planar2 := EuclideanSpace.single 0 1
  have hrpow : ∀ n : ℕ, ((n + 1 : ℝ) ^ (-2 : ℝ)) = (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hcd : ∀ n, ContDiffOn ℝ 3 (f n) E := fun n ↦
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul L.contDiff))).contDiffOn
  have hunif0 : TendstoUniformlyOn f 0 atTop E :=
    tendstoUniformlyOn_zero_of_norm_le (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))) fun n x _ ↦ by
      rw [Real.norm_eq_abs]; dsimp [f]; rw [hrpow n, abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
  have hunif1 : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x) 0 atTop E :=
    tendstoUniformlyOn_zero_of_norm_le (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) fun n x _ ↦ by
      have hf1 := congrFun (fderiv_sin_proj_zero ((n + 1 : ℝ) ^ (-2 : ℝ)) ((n : ℝ) + 1)).1 x
      have hkn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hcoef : ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by
        rw [hrpow n]; field_simp [hkn]
      have hfx : fderiv ℝ (f n) x = (((n : ℝ) + 1)⁻¹ * Real.cos (((n : ℝ) + 1) * x 0)) • L := by
        simpa only [f, hcoef] using hf1
      rw [hfx, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), mul_assoc]
      have hc1 : |Real.cos (((n : ℝ) + 1) * x 0)| * ‖L‖ ≤ 1 := by
        nlinarith [Real.abs_cos_le_one (((n : ℝ) + 1) * x 0), norm_proj_zero_le_one, norm_nonneg L]
      exact (mul_le_mul_of_nonneg_left hc1 (by positivity)).trans_eq (mul_one _)
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hproj0 : (EuclideanSpace.proj (0 : Fin 2) : Planar2 →L[ℝ] ℝ) e₀ = 1 := by simp [e₀]
  have hunbdd3 : ¬ ∃ C : ℝ, ∀ n, ∀ x ∈ E, ‖iteratedFDeriv ℝ 3 (f n) x‖ ≤ C := by
    rintro ⟨C, hC⟩; obtain ⟨n, hn⟩ := exists_nat_gt C
    have hd3 := congrFun (fderiv_sin_proj_zero ((n + 1 : ℝ) ^ (-2 : ℝ)) ((n : ℝ) + 1)).2.2 0
    have hkn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hval : fderiv ℝ (fderiv ℝ (fderiv ℝ (f n))) 0 e₀ e₀ e₀ = -((n : ℝ) + 1) := by
      dsimp only [f]; rw [hd3]
      simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, mul_one, smul_apply,
        ContinuousLinearMap.smulRight_apply, hproj0, smul_eq_mul, hrpow n]; field_simp [hkn]
    set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ (f n))) 0
    have hle_op : |D3 e₀ e₀ e₀| ≤ ‖D3‖ := by
      calc |D3 e₀ e₀ e₀| = ‖D3 e₀ e₀ e₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖D3 e₀ e₀‖ * ‖e₀‖ := (D3 e₀ e₀).le_opNorm e₀
        _ = ‖D3 e₀ e₀‖ := by rw [he0_norm, mul_one]
        _ ≤ ‖D3‖ := norm_bilin_e0_le D3
    rw [hval, abs_neg, abs_of_pos (by positivity),
      norm_fderiv_three_eq_norm_iteratedFDeriv] at hle_op
    linarith [hC n 0 (Metric.mem_ball_self zero_lt_one)]
  have hnot_unif2 : ∀ H : Planar2 → Planar2 →L[ℝ] Planar2 →L[ℝ] ℝ,
      ¬ TendstoUniformlyOn (fun n x ↦ fderiv ℝ (fderiv ℝ (f n)) x) H atTop E := by
    intro H hH
    have hH_zero : ∀ x ∈ E, H x = 0 := fun x hx ↦
      (hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hH
        (fun n z hz ↦ ((((hcd n).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
        (fun z hz ↦ hunif1.tendsto_at hz) hx).unique (hasFDerivAt_const 0 x)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hH (1 / 2) (by norm_num))
    let n : ℕ := max N 2
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 2
    let xn : Planar2 := EuclideanSpace.single 0 (Real.pi / (2 * ((n : ℝ) + 1)))
    have hxn_mem : xn ∈ E := by
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact (div_lt_one (by positivity)).mpr (by linarith [Real.pi_le_four])
    have hdist_lt := hN n (le_max_left N 2) xn hxn_mem
    rw [hH_zero xn hxn_mem, dist_zero_left] at hdist_lt
    have hd2 := congrFun (fderiv_sin_proj_zero ((n + 1 : ℝ) ^ (-2 : ℝ)) ((n : ℝ) + 1)).2.1 xn
    have hkn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hval2 : fderiv ℝ (fderiv ℝ (f n)) xn e₀ e₀ = -1 := by
      dsimp only [f]; rw [hd2]
      have hxn0 : ((n : ℝ) + 1) * xn 0 = Real.pi / 2 := by
        simp only [xn, PiLp.single_apply, ↓reduceIte]; field_simp [hkn]
      simp only [hxn0, Real.sin_pi_div_two, mul_one, smul_apply,
        ContinuousLinearMap.smulRight_apply, hproj0, smul_eq_mul, hrpow n]; field_simp [hkn]
    have hge1 : (1 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ (f n)) xn‖ := by
      have hb := norm_bilin_e0_le (fderiv ℝ (fderiv ℝ (f n)) xn)
      change ‖fderiv ℝ (fderiv ℝ (f n)) xn e₀ e₀‖ ≤ ‖fderiv ℝ (fderiv ℝ (f n)) xn‖ at hb
      rwa [Real.norm_eq_abs, hval2, abs_neg, abs_one] at hb
    linarith
  exact ⟨hcd, hunif0, hunif1, hunbdd3, hnot_unif2⟩
end Witnesses
end ContDiff
