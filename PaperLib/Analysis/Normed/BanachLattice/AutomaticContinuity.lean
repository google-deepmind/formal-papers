module


public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Automatic Continuity of Positive Linear Maps and the Incomplete `c_{00}` Counterexample

This module establishes the Abramovich–Aliprantis–Meyer-Nieberg automatic boundedness and
continuity theorem for positive `ℝ`-linear maps out of Banach lattices into normed Riesz spaces,
together with the sharpness counterexample showing that completeness of the domain is essential:
the supremum-normed finitely supported sequence space `WithLp ⊤ (ℕ →₀ ℝ)` is an incomplete normed
Riesz space carrying the discontinuous unbounded positive linear functional
`u ↦ ∑ n ∈ u.support, n * u n`.

## Main declarations

- `PositiveLinearMap.exists_norm_apply_le_of_completeSpace`,
  `PositiveLinearMap.continuous_of_completeSpace`,
  `PositiveLinearMap.toContinuousLinearMapOfCompleteSpace`,
  `PositiveLinearMap.toContinuousLinearMapOfCompleteSpace_def`,
  `PositiveLinearMap.toContinuousLinearMapOfCompleteSpace_apply`,
  `PositiveLinearMap.coe_toContinuousLinearMapOfCompleteSpace`: automatic boundedness, continuity,
  and promotion of positive linear maps from Banach lattices into normed Riesz spaces.
- `LinearMap.exists_norm_apply_le_of_nonneg`, `LinearMap.continuous_of_nonneg`: unbundled
  `LinearMap` versions of automatic boundedness and continuity for positive operators.
- `Finsupp.toZeroAtInftyAddHom`, `Finsupp.toZeroAtInftyAddHom_def`,
  `Finsupp.toZeroAtInftyAddHom_apply`, `Finsupp.instWithLpTopNormedAddCommGroup`,
  `Finsupp.instWithLpTopNormedSpace`, `Finsupp.instWithLpTopHasSolidNorm`,
  `Finsupp.norm_withLp_top_eq_iSup`, `Finsupp.norm_withLp_top_eq_sup`,
  `Finsupp.norm_withLp_top_single`, `Finsupp.not_completeSpace_withLp_top_nat`: supremum-norm
  Banach-lattice infrastructure and incompleteness of `WithLp ⊤ (ℕ →₀ ℝ)`.
- `Finsupp.coordWeightPositiveLinearMap`, `Finsupp.coordWeightPositiveLinearMap_apply`,
  `Finsupp.coordWeightPositiveLinearMap_single`,
  `Finsupp.unbounded_coordWeightPositiveLinearMap`,
  `Finsupp.not_continuous_coordWeightPositiveLinearMap`: unbounded discontinuous positive linear
  functional on `WithLp ⊤ (ℕ →₀ ℝ)`.

## References

* Eduard Emelyanov, *Equi-bounded on order intervals families of semi-norms*, arXiv:2507.18659
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal ZeroAtInfty

/-! ### Abramovich–Aliprantis–Meyer-Nieberg Automatic Continuity -/

namespace PositiveLinearMap

section AutomaticContinuity

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- **Abramovich–Aliprantis–Meyer-Nieberg automatic boundedness**: every positive `ℝ`-linear
map from a Banach lattice `E` into a normed Riesz space `F` satisfies `‖T x‖ ≤ C * ‖x‖` for
some `C ≥ 0`. -/
theorem exists_norm_apply_le_of_completeSpace (T : E →ₚ[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ := by
  have habs : ∀ x : E, |T x| ≤ T |x| := fun x ↦
    sup_le (OrderHomClass.mono T (le_abs_self x))
      (map_neg T x ▸ OrderHomClass.mono T (neg_le_abs x))
  suffices hball : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : E, 0 ≤ x → ‖x‖ ≤ 1 → ‖T x‖ ≤ C by
    obtain ⟨C, hC0, hC⟩ := hball
    refine ⟨C, hC0, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ = 0
    · rw [hx, mul_zero, norm_eq_zero.mp hx, map_zero, norm_zero]
    · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
      have hunorm : ‖‖x‖⁻¹ • |x|‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), norm_abs_eq_norm,
          inv_mul_cancel₀ hx]
      have hbound := hC _ (smul_nonneg (inv_nonneg.mpr hxpos.le) (abs_nonneg x)) hunorm
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
        inv_mul_le_iff₀ hxpos, mul_comm] at hbound
      exact (HasSolidNorm.solid
        ((habs x).trans_eq (abs_of_nonneg (T.map_nonneg (abs_nonneg x))).symm)).trans hbound
  by_contra! h_unb
  choose x hx0 hxnorm hxT using fun n : ℕ ↦
    h_unb (((n : ℝ) + 1) * (2 : ℝ) ^ n) (by positivity)
  let term : ℕ → E := fun n ↦ ((2 : ℝ)⁻¹) ^ n • x n
  have hinv_nonneg : ∀ n : ℕ, 0 ≤ ((2 : ℝ)⁻¹) ^ n := fun n ↦ pow_nonneg (by norm_num) n
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ smul_nonneg (hinv_nonneg n) (hx0 n)
  have hsummable : Summable term := by
    refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
    dsimp [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv_nonneg n)]
    simpa only [one_div] using mul_le_of_le_one_right (hinv_nonneg n) (hxnorm n)
  let s : E := ∑' n, term n
  have hle_s : ∀ n : ℕ, term n ≤ s := fun n ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
        atTop (𝓝 (s - term n)) :=
      (hsummable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
    have hnonneg_mem : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : E | 0 ≤ z} := fun N ↦ by
      change 0 ≤ _
      have hmem : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    exact sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto hlim (Eventually.of_forall hnonneg_mem))
  obtain ⟨N, hN⟩ := exists_nat_gt ‖T s‖
  have hle_Ts : ‖T (term N)‖ ≤ ‖T s‖ :=
    norm_le_norm_of_nonneg_of_le (T.map_nonneg (hterm_nonneg N)) (OrderHomClass.mono T (hle_s N))
  have hgt : (N : ℝ) + 1 < ‖T (term N)‖ := by
    dsimp [term]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hinv_nonneg N), inv_pow]
    exact (lt_inv_mul_iff₀' (by positivity)).mpr (hxT N)
  linarith

/-- Every positive `ℝ`-linear map out of a Banach lattice into a normed Riesz space is
continuous. -/
theorem continuous_of_completeSpace (T : E →ₚ[ℝ] F) : Continuous T := by
  obtain ⟨C, _, hC⟩ := exists_norm_apply_le_of_completeSpace T
  exact (T.toLinearMap.mkContinuous C hC).continuous

/-- Promote a positive `ℝ`-linear map out of a Banach lattice to a `ContinuousLinearMap`. -/
@[expose]
noncomputable def toContinuousLinearMapOfCompleteSpace (T : E →ₚ[ℝ] F) : E →L[ℝ] F :=
  { T.toLinearMap with cont := continuous_of_completeSpace T }

/-- Definitional equation for `PositiveLinearMap.toContinuousLinearMapOfCompleteSpace`. -/
theorem toContinuousLinearMapOfCompleteSpace_def (T : E →ₚ[ℝ] F) :
    T.toContinuousLinearMapOfCompleteSpace =
      { T.toLinearMap with cont := continuous_of_completeSpace T } := rfl

/-- Applying `T.toContinuousLinearMapOfCompleteSpace` agrees with applying `T`. -/
@[simp, grind =] theorem toContinuousLinearMapOfCompleteSpace_apply (T : E →ₚ[ℝ] F) (x : E) :
    T.toContinuousLinearMapOfCompleteSpace x = T x := rfl

/-- The underlying linear map of `T.toContinuousLinearMapOfCompleteSpace` is `T.toLinearMap`. -/
@[simp, grind =] theorem coe_toContinuousLinearMapOfCompleteSpace (T : E →ₚ[ℝ] F) :
    (T.toContinuousLinearMapOfCompleteSpace : E →ₗ[ℝ] F) = T.toLinearMap := rfl

end AutomaticContinuity

end PositiveLinearMap

namespace LinearMap

section AutomaticContinuity

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- Every positive `ℝ`-linear map `T : E →ₗ[ℝ] F` from a Banach lattice `E` into a normed
Riesz space `F` is bounded. -/
theorem exists_norm_apply_le_of_nonneg (T : E →ₗ[ℝ] F)
    (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ C * ‖x‖ :=
  PositiveLinearMap.exists_norm_apply_le_of_completeSpace
    (PositiveLinearMap.mk₀ T fun _ hx ↦ hT hx)

/-- Every positive `ℝ`-linear map `T : E →ₗ[ℝ] F` from a Banach lattice `E` into a normed
Riesz space `F` is automatically continuous. -/
theorem continuous_of_nonneg (T : E →ₗ[ℝ] F) (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    Continuous T :=
  PositiveLinearMap.continuous_of_completeSpace (PositiveLinearMap.mk₀ T fun _ hx ↦ hT hx)

end AutomaticContinuity

end LinearMap

/-! ### Incomplete `c_{00}(ℕ, ℝ)` Counterexample -/

namespace Finsupp

section IncompleteCounterexample

/-- Canonical additive group embedding of `WithLp ⊤ (ι →₀ E)` into `C₀(ι, E)`. -/
def toZeroAtInftyAddHom {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] : WithLp ⊤ (ι →₀ E) →+ C₀(ι, E) where
  toFun u := ZeroAtInftyContinuousMap.mkOfDiscrete u.ofLp <|
    tendsto_const_nhds.congr' <|
      eventually_cofinite.2 <|
        u.ofLp.support.finite_toSet.subset fun _ hi ↦ Finsupp.mem_support_iff.2 (Ne.symm hi)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- Definitional equation for `Finsupp.toZeroAtInftyAddHom`. -/
theorem toZeroAtInftyAddHom_def {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] (u : WithLp ⊤ (ι →₀ E)) :
    toZeroAtInftyAddHom u = ZeroAtInftyContinuousMap.mkOfDiscrete u.ofLp
      (tendsto_const_nhds.congr' <| eventually_cofinite.2 <|
        u.ofLp.support.finite_toSet.subset fun _ hi ↦
          Finsupp.mem_support_iff.2 (Ne.symm hi)) := by rfl

/-- Evaluation of `Finsupp.toZeroAtInftyAddHom u` at `i` is `u.ofLp i`. -/
@[simp, grind =]
theorem toZeroAtInftyAddHom_apply {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] (u : WithLp ⊤ (ι →₀ E)) (i : ι) :
    toZeroAtInftyAddHom u i = u.ofLp i := by simp [toZeroAtInftyAddHom]

/-- Supremum `NormedAddCommGroup` structure on `WithLp ⊤ (ι →₀ E)` over discrete `ι`. -/
noncomputable scoped instance instWithLpTopNormedAddCommGroup {ι E : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [NormedAddCommGroup E] : NormedAddCommGroup (WithLp ⊤ (ι →₀ E)) :=
  NormedAddCommGroup.induced (WithLp ⊤ (ι →₀ E)) C₀(ι, E) toZeroAtInftyAddHom
    (fun _ _ h ↦ WithLp.ofLp_injective ⊤ <| Finsupp.ext fun i ↦ by
      simpa using DFunLike.congr_fun h i)

private lemma norm_withLp_top_eq_norm_toZeroAtInftyAddHom {ι E : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [NormedAddCommGroup E] (u : WithLp ⊤ (ι →₀ E)) :
    ‖u‖ = ‖toZeroAtInftyAddHom u‖ := rfl

/-- Supremum `NormedSpace` structure on finitely supported functions `WithLp ⊤ (ι →₀ E)`. -/
noncomputable scoped instance instWithLpTopNormedSpace {ι 𝕜 E : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (WithLp ⊤ (ι →₀ E)) where
  norm_smul_le c u := by
    rw [norm_withLp_top_eq_norm_toZeroAtInftyAddHom, norm_withLp_top_eq_norm_toZeroAtInftyAddHom]
    have h : toZeroAtInftyAddHom (c • u) = c • toZeroAtInftyAddHom u := by ext; simp
    rw [h, norm_smul]

/-- Solid norm instance on finitely supported functions `WithLp ⊤ (ι →₀ E)`. -/
scoped instance instWithLpTopHasSolidNorm {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] :
    HasSolidNorm (WithLp ⊤ (ι →₀ E)) where
  solid x y h := by
    rw [norm_withLp_top_eq_norm_toZeroAtInftyAddHom, norm_withLp_top_eq_norm_toZeroAtInftyAddHom,
      ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]
    intro i
    have hi : ‖toZeroAtInftyAddHom x i‖ ≤ ‖y.ofLp i‖ := by
      simpa using HasSolidNorm.solid (h i)
    exact hi.trans (by simpa using
      ZeroAtInftyContinuousMap.norm_coe_le_norm (toZeroAtInftyAddHom y) i)

/-- The supremum norm on `WithLp ⊤ (ι →₀ E)` equals `⨆ i, ‖u.ofLp i‖`. -/
theorem norm_withLp_top_eq_iSup {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] (u : WithLp ⊤ (ι →₀ E)) : ‖u‖ = ⨆ i, ‖u.ofLp i‖ := by
  rw [norm_withLp_top_eq_norm_toZeroAtInftyAddHom, ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
  simp only [toZeroAtInftyAddHom_apply]

/-- The supremum norm on `WithLp ⊤ (ι →₀ E)` equals the finite maximum over `u.ofLp.support`.
-/
theorem norm_withLp_top_eq_sup {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] (u : WithLp ⊤ (ι →₀ E)) :
    ‖u‖ = ((u.ofLp.support.sup fun i ↦ ‖u.ofLp i‖₊ : ℝ≥0) : ℝ) := by
  rw [norm_withLp_top_eq_norm_toZeroAtInftyAddHom,
    ZeroAtInftyContinuousMap.norm_eq_sup_of_forall_eq_zero (s := u.ofLp.support)
      (f := toZeroAtInftyAddHom u) fun _ hi ↦ by
        rw [toZeroAtInftyAddHom_apply]; exact Finsupp.notMem_support_iff.mp hi]
  simp only [toZeroAtInftyAddHom_apply]

/-- The supremum norm of a single-coordinate function `WithLp.toLp ⊤ (Finsupp.single i x)` is
`‖x‖`. -/
@[simp, grind =]
theorem norm_withLp_top_single {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] (i : ι) (x : E) :
    ‖WithLp.toLp ⊤ (Finsupp.single i x)‖ = ‖x‖ := by
  classical
  rw [norm_withLp_top_eq_norm_toZeroAtInftyAddHom]
  have h : toZeroAtInftyAddHom (WithLp.toLp ⊤ (Finsupp.single i x)) =
      ZeroAtInftyContinuousMap.single i x := by
    ext j; by_cases hij : j = i <;> simp [hij, ZeroAtInftyContinuousMap.single_apply]
  rw [h, ZeroAtInftyContinuousMap.norm_single]

/-- The normed Riesz space `WithLp ⊤ (ℕ →₀ ℝ)` of finitely supported real sequences with the
supremum norm is incomplete. -/
theorem not_completeSpace_withLp_top_nat : ¬ CompleteSpace (WithLp ⊤ (ℕ →₀ ℝ)) := by
  intro hcomp
  have hiso : Isometry (toZeroAtInftyAddHom (ι := ℕ) (E := ℝ)) :=
    Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_withLp_top_eq_norm_toZeroAtInftyAddHom]
  have hclosed := hiso.isUniformInducing.isComplete_range.isClosed
  have hdense : Dense (range (toZeroAtInftyAddHom (ι := ℕ) (E := ℝ))) := by
    refine ZeroAtInftyContinuousMap.dense_setOf_finite_support.mono fun f hf ↦ ?_
    exact ⟨WithLp.toLp ⊤ (Finsupp.onFinset hf.toFinset f fun _ h ↦ hf.mem_toFinset.2 h),
      by ext n; simp⟩
  have hrange : range (toZeroAtInftyAddHom (ι := ℕ) (E := ℝ)) = univ :=
    hclosed.closure_eq ▸ hdense.closure_eq
  let g : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) <| by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨u, hu⟩ : g ∈ range (toZeroAtInftyAddHom (ι := ℕ) (E := ℝ)) :=
    hrange ▸ mem_univ g
  have hfin : (Function.support g).Finite := by
    refine u.ofLp.support.finite_toSet.subset fun n hn ↦ Finsupp.mem_support_iff.2 ?_
    rwa [show u.ofLp n = g n by simpa using DFunLike.congr_fun hu n]
  have hsupp : Function.support g = univ := by
    ext n; simp only [Function.mem_support, mem_univ, iff_true]
    rw [show g n = ((n : ℝ) + 1)⁻¹ by simp [g]]; positivity
  exact (hsupp ▸ infinite_univ) hfin

/-- Positive `ℝ`-linear functional `u ↦ ∑ n ∈ u.support, n * u n` on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
noncomputable def coordWeightPositiveLinearMap : WithLp ⊤ (ℕ →₀ ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun u ↦ u.ofLp.sum fun n r ↦ (n : ℝ) * r
      map_add' := fun u v ↦
        Finsupp.sum_add_index' (f := u.ofLp) (g := v.ofLp)
          (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        change (c • u.ofLp).sum _ = _
        rw [Finsupp.sum_smul_index (fun _ ↦ mul_zero _), Finsupp.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by simp; ring }
    fun u hu ↦ Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (hu n)

/-- Evaluation formula for `coordWeightPositiveLinearMap` as a finite weighted sum over support. -/
theorem coordWeightPositiveLinearMap_apply (u : WithLp ⊤ (ℕ →₀ ℝ)) :
    coordWeightPositiveLinearMap u = ∑ n ∈ u.ofLp.support, (n : ℝ) * u.ofLp n := by rfl

/-- Evaluation of `coordWeightPositiveLinearMap` on a single-coordinate sequence `n ↦ r`. -/
@[simp, grind =]
theorem coordWeightPositiveLinearMap_single (n : ℕ) (r : ℝ) :
    coordWeightPositiveLinearMap (WithLp.toLp ⊤ (Finsupp.single n r)) = (n : ℝ) * r :=
  Finsupp.sum_single_index (mul_zero _)

/-- `coordWeightPositiveLinearMap` is unbounded on the closed unit ball of
`WithLp ⊤ (ℕ →₀ ℝ)`. -/
theorem unbounded_coordWeightPositiveLinearMap :
    ∀ C : ℝ, ∃ u : WithLp ⊤ (ℕ →₀ ℝ),
      0 ≤ u ∧ ‖u‖ ≤ 1 ∧ C < coordWeightPositiveLinearMap u := by
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  refine ⟨WithLp.toLp ⊤ (Finsupp.single n 1), by change 0 ≤ Finsupp.single n (1 : ℝ); simp,
    by rw [norm_withLp_top_single, norm_one], ?_⟩
  rw [coordWeightPositiveLinearMap_single, mul_one]
  exact (le_max_left C 0).trans_lt hn

/-- `coordWeightPositiveLinearMap` is discontinuous on `WithLp ⊤ (ℕ →₀ ℝ)`. -/
theorem not_continuous_coordWeightPositiveLinearMap :
    ¬ Continuous coordWeightPositiveLinearMap := by
  intro hcont
  let L : StrongDual ℝ (WithLp ⊤ (ℕ →₀ ℝ)) :=
    { coordWeightPositiveLinearMap.toLinearMap with cont := hcont }
  obtain ⟨u, _, hu1, hgt⟩ := unbounded_coordWeightPositiveLinearMap ‖L‖
  have hLu : L u = coordWeightPositiveLinearMap u := rfl
  linarith [hLu, (Real.le_norm_self (L u)).trans
    ((L.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg L) hu1))]

end IncompleteCounterexample

end Finsupp

end
