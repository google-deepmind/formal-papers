module

public import PaperLib.Analysis.OperatorIdeal.WeakTraceClass
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Weak Schatten Classes $\mathcal{S}_{p,\infty}$ and Asymptotic Functionals

Foundational theory of weak Schatten classes $\mathcal{S}_{p,\infty}$ ($p > 0$), their separable
subspaces $\mathcal{S}_{p,\infty}^0$, Birman–Solomyak asymptotic functionals, Gram singular value
identities, and Hilbert-space symmetries on `ContinuousLinearMap.singularValue` and
`WeakTraceClass`.

## Main declarations
- **Gram singular values**: `singularValue_adjoint_comp_self`, `singularValue_self_comp_adjoint`.
- **Weak Schatten quasi-gauge and class**: `weakSchattenENorm`, `weakSchattenNorm`,
  `MemWeakSchatten`, `weakSchattenENorm_one`, `memWeakSchatten_one_iff`,
  `weakSchattenENorm_eq_iSup_mul_singularValueCount`, `weakSchattenENorm_rpow_le_of_forall`.
- **Asymptotic functionals and $\mathcal{S}_{p,\infty}^0$**: `limsupWeakSchattenENorm`,
  `liminfWeakSchattenENorm`, `limsupWeakSchatten`, `liminfWeakSchatten`, `MemWeakSchattenZero`,
  `limsupWeakSchattenENorm_eq_limsup_singularValueCount`,
  `liminfWeakSchattenENorm_eq_liminf_singularValueCount`, `memWeakSchattenZero_iff_tendsto_zero`.
- **Hilbert symmetries**: `weakSchattenENorm_adjoint`, `weakSchattenENorm_modulus`,
  `weakSchattenENorm_adjoint_comp_self`, `limsupWeakSchattenENorm_adjoint_comp_self`,
  `liminfWeakSchattenENorm_adjoint_comp_self`.
-/

public section
noncomputable section
open Filter Set Topology
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Singular values of Gram operators -/
section GramSingularValues
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem sq_singularValue_le_adjoint_comp_self (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n ^ 2 ≤ (T† ∘L T).singularValue n := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have : Nonempty {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
  rw [singularValue_eq_iInf_nnnorm_comp_orthogonal] at hr
  obtain ⟨⟨V, hV⟩, hVr⟩ := exists_lt_of_ciInf_lt hr
  have hT : ‖T ∘L Vᗮ.subtypeL‖₊ ^ 2 ≤ r := by
    rw [sq, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm]
    have hnorm : ‖T ∘L Vᗮ.subtypeL‖ ≤ Real.sqrt (r : ℝ) :=
      opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ by
        have hsq : ‖T x‖ ^ 2 ≤ (r : ℝ) * ‖x‖ ^ 2 := calc
          ‖T x‖ ^ 2 = RCLike.re ⟪(x : E), (T† ∘L T) x⟫_𝕜 := by
            rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), comp_apply, adjoint_inner_right]
          _ ≤ ‖(x : E)‖ * ‖((T† ∘L T) ∘L Vᗮ.subtypeL) x‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖x‖ * (‖(T† ∘L T) ∘L Vᗮ.subtypeL‖ * ‖x‖) := by
            change ‖x‖ * _ ≤ _; gcongr; exact ((T† ∘L T) ∘L Vᗮ.subtypeL).le_opNorm x
          _ ≤ ‖x‖ * ((r : ℝ) * ‖x‖) := by gcongr; exact_mod_cast hVr.le
          _ = (r : ℝ) * ‖x‖ ^ 2 := by ring
        exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt r.coe_nonneg]) (by positivity)
    exact (mul_le_mul hnorm hnorm (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt r.coe_nonneg)
  exact (pow_le_pow_left (T.singularValue_le_nnnorm_comp_orthogonal hV) 2).trans hT

section CFCGram
attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

private theorem adjoint_comp_self_singularValue_le_sq (T : E →L[𝕜] F) (n : ℕ) :
    (T† ∘L T).singularValue n ≤ T.singularValue n ^ 2 := by
  refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
  set s : ℝ := Real.sqrt (u : ℝ)
  have hsu : s ^ 2 = (u : ℝ) := Real.sq_sqrt u.coe_nonneg
  have hTs : (T.singularValue n : ℝ) < s := by
    have hsq : (T.singularValue n : ℝ) ^ 2 < s ^ 2 := by rw [hsu]; exact_mod_cast hu
    nlinarith [(T.singularValue n).coe_nonneg, Real.sqrt_nonneg (u : ℝ)]
  set P : E →L[𝕜] E := T.modulus
  have hP_sa : IsSelfAdjoint P := T.isSelfAdjoint_modulus
  have hPid : P = cfc (fun t : ℝ ↦ t) P := (cfc_id' ℝ P hP_sa).symm
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (max (t ^ 2 - s ^ 2) 0)
  have hg_cont : Continuous g :=
    Real.continuous_sqrt.comp (((continuous_pow 2).sub continuous_const).max continuous_const)
  set R : E →L[𝕜] E := cfc g P
  have hR_sa : IsSelfAdjoint R := (cfc_nonneg (a := P) fun _ _ ↦ Real.sqrt_nonneg _).isSelfAdjoint
  have hgsq (t : ℝ) : g t ^ 2 = max (t ^ 2 - s ^ 2) 0 := Real.sq_sqrt (le_max_right _ _)
  have hrsmul (r : ℝ) (A : E →L[𝕜] E) (y : E) : ((r • A) y : E) = (algebraMap ℝ 𝕜 r) • (A y) := by
    rw [← smul_one_smul 𝕜 r A, smul_apply, Algebra.smul_def, mul_one]
  have hRR : R ∘L R = cfc (fun t : ℝ ↦ g t ^ 2) P := by
    change R * R = _; rw [← cfc_mul g g P hg_cont.continuousOn hg_cont.continuousOn]
    exact cfc_congr fun t _ ↦ (sq (g t)).symm
  have hPR_norm (y : E) :
      ‖P (R y)‖ ^ 2 = RCLike.re ⟪y, cfc (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P y⟫_𝕜 := by
    have hPR : (P ∘L R)† ∘L (P ∘L R) = cfc (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P := by
      rw [adjoint_comp, T.adjoint_modulus, hR_sa.adjoint_eq]; change R * P * (P * R) = _
      have h1 : R * P = cfc (fun t : ℝ ↦ g t * t) P := by
        conv_lhs => rw [hPid]
        exact (cfc_mul g (fun t : ℝ ↦ t) P hg_cont.continuousOn continuous_id.continuousOn).symm
      have h2 : P * R = cfc (fun t : ℝ ↦ t * g t) P := by
        conv_lhs => rw [hPid]
        exact (cfc_mul (fun t : ℝ ↦ t) g P continuous_id.continuousOn hg_cont.continuousOn).symm
      rw [h1, h2, ← cfc_mul (fun t : ℝ ↦ g t * t) (fun t : ℝ ↦ t * g t) P
        (hg_cont.mul continuous_id).continuousOn (continuous_id.mul hg_cont).continuousOn]
      exact cfc_congr fun t _ ↦ by ring
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← comp_apply P R,
      ← adjoint_inner_right (P ∘L R), ← comp_apply ((P ∘L R)†) (P ∘L R), hPR]
  have hR_norm (y : E) : s ^ 2 * ‖R y‖ ^ 2 =
      RCLike.re ⟪y, cfc (fun t : ℝ ↦ s ^ 2 * g t ^ 2) P y⟫_𝕜 := by
    have hsc : cfc (fun t : ℝ ↦ s ^ 2 * g t ^ 2) P = (s ^ 2 : ℝ) • (R ∘L R) := by
      rw [hRR, ← cfc_const_mul (s ^ 2) (fun t : ℝ ↦ g t ^ 2) P (hg_cont.pow 2).continuousOn]
    rw [hsc, hrsmul, RCLike.algebraMap_eq_ofReal, inner_smul_right, RCLike.re_ofReal_mul]
    congr 1; rw [comp_apply, ← inner_self_eq_norm_sq (𝕜 := 𝕜)]; congr 1
    rw [← adjoint_inner_right R y (R y), hR_sa.adjoint_eq]
  have hcoerc (y : E) : s * ‖R y‖ ≤ ‖T (R y)‖ := by
    have hle_op : cfc (fun t : ℝ ↦ s ^ 2 * g t ^ 2) P ≤ cfc (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P := by
      refine (cfc_le_iff (fun t : ℝ ↦ s ^ 2 * g t ^ 2) (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P
        (continuous_const.mul (hg_cont.pow 2)).continuousOn
        ((continuous_pow 2).mul (hg_cont.pow 2)).continuousOn hP_sa).mpr fun t _ ↦ ?_
      rw [hgsq]; rcases le_or_gt (t ^ 2) (s ^ 2) with hts | hst
      · rw [max_eq_right (sub_nonpos.mpr hts)]; simp
      · rw [max_eq_left (sub_nonneg.mpr hst.le)]
        exact mul_le_mul_of_nonneg_right hst.le (sub_nonneg.mpr hst.le)
    have hre := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle_op)).re_inner_nonneg_right y
    rw [sub_apply, inner_sub_right, map_sub, sub_nonneg, ← hR_norm y, ← hPR_norm y,
      T.norm_modulus_apply] at hre
    exact le_of_sq_le_sq (by simpa [mul_pow] using hre) (norm_nonneg _)
  set W : Submodule 𝕜 E := LinearMap.range (R : E →ₗ[𝕜] E)
  have hW_rank : Module.rank 𝕜 W ≤ n := by
    by_contra hgt
    exact hTs.not_ge (T.le_singularValue_of_lt_rank (not_le.mp hgt) fun z ⟨y, hy⟩ ↦ hy ▸ hcoerc y)
  have hker (x : E) (hx : x ∈ Wᗮ) : R x = 0 := inner_self_eq_zero.mp <| by
    have horth := (Submodule.mem_orthogonal W x).mp hx (R (R x)) ⟨R x, rfl⟩
    rw [← adjoint_inner_right, hR_sa.adjoint_eq, ← inner_conj_symm, horth, map_zero]
  refine ((T† ∘L T).singularValue_le_nnnorm_comp_orthogonal hW_rank).trans ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← hsu]
  refine opNorm_le_bound _ (sq_nonneg s) fun x ↦ ?_
  have hA_sq : ((T† ∘L T) ∘L (T† ∘L T)) = cfc (fun t : ℝ ↦ t ^ 4) P := by
    rw [← T.modulus_comp_modulus]; change P * P * (P * P) = _
    have hP2 : P * P = cfc (fun t : ℝ ↦ t * t) P := by
      conv_lhs => rw [hPid]
      exact (cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) P
        continuous_id.continuousOn continuous_id.continuousOn).symm
    rw [hP2, ← cfc_mul (fun t : ℝ ↦ t * t) (fun t : ℝ ↦ t * t) P
      (continuous_id.mul continuous_id).continuousOn (continuous_id.mul continuous_id).continuousOn]
    exact cfc_congr fun t _ ↦ by ring
  obtain ⟨M, hM⟩ := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ)
    (p := IsSelfAdjoint) P).isBounded.subset_closedBall 0
  have hle_cfc : cfc (fun t : ℝ ↦ t ^ 4) P ≤
      cfc (fun t : ℝ ↦ s ^ 4 + (M ^ 2 + s ^ 2) * g t ^ 2) P := by
    refine (cfc_le_iff (fun t : ℝ ↦ t ^ 4) (fun t : ℝ ↦ s ^ 4 + (M ^ 2 + s ^ 2) * g t ^ 2) P
      (continuous_pow 4).continuousOn
      (continuous_const.add (continuous_const.mul (hg_cont.pow 2))).continuousOn hP_sa).mpr
      fun t ht ↦ ?_
    have htM : t ^ 2 ≤ M ^ 2 := by
      have hnorm : |t| ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ht
      nlinarith [abs_nonneg t, sq_abs t]
    rw [hgsq]; rcases le_or_gt (t ^ 2) (s ^ 2) with hts | hst
    · nlinarith [sq_nonneg t, sq_nonneg s, mul_nonneg (add_nonneg (sq_nonneg M) (sq_nonneg s))
        (le_max_right (t ^ 2 - s ^ 2) 0)]
    · rw [max_eq_left (sub_nonneg.mpr hst.le)]; nlinarith [sub_nonneg.mpr hst.le]
  have hdecomp : cfc (fun t : ℝ ↦ s ^ 4 + (M ^ 2 + s ^ 2) * g t ^ 2) P =
      (s ^ 4 : ℝ) • (1 : E →L[𝕜] E) + (M ^ 2 + s ^ 2 : ℝ) • (R ∘L R) := by
    rw [cfc_add (f := fun _ : ℝ ↦ s ^ 4) (g := fun t : ℝ ↦ (M ^ 2 + s ^ 2) * g t ^ 2) (a := P)
        continuous_const.continuousOn (continuous_const.mul (hg_cont.pow 2)).continuousOn,
      cfc_const (s ^ 4) P,
      cfc_const_mul (M ^ 2 + s ^ 2) (fun t : ℝ ↦ g t ^ 2) P (hg_cont.pow 2).continuousOn,
      hRR, Algebra.algebraMap_eq_smul_one]
  have hre := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle_cfc)).re_inner_nonneg_right (x : E)
  have hone : ((1 : E →L[𝕜] E) (x : E) : E) = (x : E) := rfl
  rw [sub_apply, inner_sub_right, map_sub, sub_nonneg, hdecomp, add_apply, hrsmul, hrsmul,
    RCLike.algebraMap_eq_ofReal, inner_add_right, map_add, inner_smul_right, inner_smul_right,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, hone, inner_self_eq_norm_sq, comp_apply,
    hker x x.property, map_zero, inner_zero_right, map_zero, mul_zero, add_zero, ← hA_sq] at hre
  have hnorm_sq : ‖(T† ∘L T) x‖ ^ 2 = RCLike.re ⟪(x : E), ((T† ∘L T) ∘L (T† ∘L T)) x⟫_𝕜 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← adjoint_inner_right,
      T.isPositive_adjoint_comp_self.isSelfAdjoint.adjoint_eq]; rfl
  rw [← hnorm_sq] at hre
  exact le_of_sq_le_sq (by simpa [mul_pow, ← pow_mul] using hre) (by positivity)
end CFCGram

/-- The approximation numbers of `T† ∘L T` equal `aₙ(T)²`. -/
@[simp] theorem singularValue_adjoint_comp_self (T : E →L[𝕜] F) (n : ℕ) :
    (T† ∘L T).singularValue n = T.singularValue n ^ 2 :=
  (adjoint_comp_self_singularValue_le_sq T n).antisymm (sq_singularValue_le_adjoint_comp_self T n)

/-- The approximation numbers of `T ∘L T†` equal `aₙ(T)²`. -/
@[simp] theorem singularValue_self_comp_adjoint (T : E →L[𝕜] F) (n : ℕ) :
    (T ∘L T†).singularValue n = T.singularValue n ^ 2 := by
  have h := singularValue_adjoint_comp_self (T†) n
  rwa [adjoint_adjoint, singularValue_adjoint] at h
end GramSingularValues

/-! ### Weak Schatten quasi-gauge and membership -/
section WeakSchattenDef
variable {𝕜 E F G H E' F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Extended weak Schatten quasi-gauge `sup_{n ≥ 0} (n + 1)^{1/p} aₙ(T)` for `p > 0` (`⊤` else). -/
def weakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  if 0 < p then ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞) else ⊤

theorem weakSchattenENorm_def (p : ℝ) (T : E →L[𝕜] F) : T.weakSchattenENorm p =
    if 0 < p then ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞) else ⊤ := by
  rw [weakSchattenENorm]

theorem weakSchattenENorm_of_pos {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) : T.weakSchattenENorm p =
    ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞) := by
  rw [weakSchattenENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

@[simp, grind =] theorem weakSchattenENorm_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    T.weakSchattenENorm p = ⊤ := by
  rw [weakSchattenENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)]

/-- Real-valued weak Schatten quasi-norm `(T.weakSchattenENorm p).toReal` (`0` if `= ⊤`). -/
def weakSchattenNorm (p : ℝ) (T : E →L[𝕜] F) : ℝ := (T.weakSchattenENorm p).toReal

theorem weakSchattenNorm_def (p : ℝ) (T : E →L[𝕜] F) :
    T.weakSchattenNorm p = (T.weakSchattenENorm p).toReal := by rw [weakSchattenNorm]

theorem weakSchattenNorm_nonneg (p : ℝ) (T : E →L[𝕜] F) : 0 ≤ T.weakSchattenNorm p :=
  ENNReal.toReal_nonneg

@[simp] theorem weakSchattenNorm_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    T.weakSchattenNorm p = 0 := by simp [weakSchattenNorm_def, hp]

/-- Membership in the **weak Schatten class** $\mathcal{S}_{p,\infty}$ ($p > 0$). -/
def MemWeakSchatten (p : ℝ) (T : E →L[𝕜] F) : Prop := 0 < p ∧ T.weakSchattenENorm p ≠ ⊤

theorem memWeakSchatten_def (p : ℝ) (T : E →L[𝕜] F) :
    T.MemWeakSchatten p ↔ 0 < p ∧ T.weakSchattenENorm p ≠ ⊤ := by rw [MemWeakSchatten]

@[simp, grind =] theorem memWeakSchatten_iff {p : ℝ} {T : E →L[𝕜] F} :
    T.MemWeakSchatten p ↔ 0 < p ∧ T.weakSchattenENorm p ≠ ⊤ := memWeakSchatten_def p T

theorem MemWeakSchatten.pos {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p) : 0 < p := hT.1

theorem MemWeakSchatten.weakSchattenENorm_ne_top {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : T.weakSchattenENorm p ≠ ⊤ := hT.2

theorem MemWeakSchatten.weakSchattenENorm_lt_top {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : T.weakSchattenENorm p < ⊤ := lt_top_iff_ne_top.mpr hT.2

theorem memWeakSchatten_iff_weakSchattenENorm_ne_top (p : ℝ) (T : E →L[𝕜] F) :
    T.MemWeakSchatten p ↔ T.weakSchattenENorm p ≠ ⊤ := by
  by_cases hp : 0 < p <;> simp [hp, not_lt.mp]

theorem memWeakSchatten_iff_weakSchattenENorm_lt_top (p : ℝ) (T : E →L[𝕜] F) :
    T.MemWeakSchatten p ↔ T.weakSchattenENorm p < ⊤ := by
  rw [memWeakSchatten_iff_weakSchattenENorm_ne_top, lt_top_iff_ne_top]

theorem not_memWeakSchatten_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    ¬ T.MemWeakSchatten p := fun h ↦ (not_lt.mpr hp) h.pos

theorem mul_singularValue_le_weakSchattenENorm {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞) ≤ T.weakSchattenENorm p := by
  rw [weakSchattenENorm_of_pos hp]
  exact le_iSup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) n

theorem weakSchattenENorm_le_iff {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F} {C : ℝ≥0∞} :
    T.weakSchattenENorm p ≤ C ↔
      ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞) ≤ C := by
  rw [weakSchattenENorm_of_pos hp, iSup_le_iff]

@[simp] theorem weakSchattenENorm_one (T : E →L[𝕜] F) :
    T.weakSchattenENorm 1 = T.weakTraceENorm := by
  rw [weakSchattenENorm_of_pos zero_lt_one, weakTraceENorm_def]; simp

@[simp] theorem weakSchattenNorm_one (T : E →L[𝕜] F) :
    T.weakSchattenNorm 1 = T.weakTraceNorm := by simp [weakSchattenNorm_def, weakTraceNorm_def]

theorem memWeakSchatten_one_iff (T : E →L[𝕜] F) :
    T.MemWeakSchatten 1 ↔ T.IsWeakTraceClass := by simp

theorem weakSchattenENorm_zero {p : ℝ} (hp : 0 < p) : (0 : E →L[𝕜] F).weakSchattenENorm p = 0 := by
  simp [weakSchattenENorm_of_pos hp]

theorem weakSchattenNorm_zero (p : ℝ) : (0 : E →L[𝕜] F).weakSchattenNorm p = 0 := by
  by_cases hp : 0 < p <;> simp [weakSchattenNorm_def, weakSchattenENorm_zero, hp, not_lt.mp]

theorem memWeakSchatten_zero {p : ℝ} (hp : 0 < p) : (0 : E →L[𝕜] F).MemWeakSchatten p := by
  rw [memWeakSchatten_iff_weakSchattenENorm_ne_top, weakSchattenENorm_zero hp]
  exact ENNReal.zero_ne_top

theorem enorm_le_weakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) : ‖T‖ₑ ≤ T.weakSchattenENorm p := by
  by_cases hp : 0 < p
  · simpa [eNorm_eq_nnNorm] using T.mul_singularValue_le_weakSchattenENorm hp 0
  · rw [weakSchattenENorm_of_nonpos (not_lt.mp hp)]; exact le_top

theorem norm_le_weakSchattenNorm {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p) :
    ‖T‖ ≤ T.weakSchattenNorm p := by
  simpa [weakSchattenNorm_def, toReal_eNorm] using
    ENNReal.toReal_mono hT.weakSchattenENorm_ne_top (T.enorm_le_weakSchattenENorm p)

theorem weakSchattenENorm_eq_zero_iff_enorm_zero {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.weakSchattenENorm p = 0 ↔ ‖T‖ₑ = 0 :=
  ⟨fun h ↦ le_antisymm (h ▸ T.enorm_le_weakSchattenENorm p) bot_le,
   fun h ↦ le_antisymm ((weakSchattenENorm_le_iff hp).mpr fun n ↦ by
     have hnn : ‖T‖₊ = 0 := ENNReal.coe_eq_zero.mp (by rwa [← eNorm_eq_nnNorm])
     simp [le_antisymm ((T.singularValue_le_nnnorm n).trans_eq hnn) zero_le]) zero_le⟩

theorem weakSchattenENorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).weakSchattenENorm p = ‖c‖ₑ * T.weakSchattenENorm p := by
  rw [weakSchattenENorm_of_pos hp, weakSchattenENorm_of_pos hp, ENNReal.mul_iSup]
  congr 1; ext n; rw [singularValue_smul, ENNReal.coe_mul, eNorm_eq_nnNorm]; ring

theorem weakSchattenNorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).weakSchattenNorm p = ‖c‖ * T.weakSchattenNorm p := by
  rw [weakSchattenNorm_def, weakSchattenENorm_smul hp, ENNReal.toReal_mul, toReal_eNorm,
    weakSchattenNorm_def]

theorem MemWeakSchatten.smul {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p) (c : 𝕜) :
    (c • T).MemWeakSchatten p := by
  rw [memWeakSchatten_iff_weakSchattenENorm_ne_top, weakSchattenENorm_smul hT.pos]
  exact ENNReal.mul_ne_top eNorm_ne_top hT.weakSchattenENorm_ne_top

@[simp, grind =] theorem weakSchattenENorm_neg (p : ℝ) (T : E →L[𝕜] F) :
    (-T).weakSchattenENorm p = T.weakSchattenENorm p := by
  by_cases hp : 0 < p
  · rw [← neg_one_smul 𝕜 T, weakSchattenENorm_smul hp, eNorm_neg, eNorm_one, one_mul]
  · simp [not_lt.mp hp]

@[simp] theorem weakSchattenNorm_neg (p : ℝ) (T : E →L[𝕜] F) :
    (-T).weakSchattenNorm p = T.weakSchattenNorm p := by simp [weakSchattenNorm_def]

theorem MemWeakSchatten.neg {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p) :
    (-T).MemWeakSchatten p := by
  simpa only [memWeakSchatten_iff_weakSchattenENorm_ne_top, weakSchattenENorm_neg] using hT

theorem weakSchattenENorm_comp_comp_le {p : ℝ} (hp : 0 < p) (A : G →L[𝕜] H) (T : F →L[𝕜] G)
    (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).weakSchattenENorm p ≤ ‖A‖ₑ * T.weakSchattenENorm p * ‖B‖ₑ :=
  (weakSchattenENorm_le_iff hp).mpr fun n ↦ calc
    ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * ((A ∘L T ∘L B).singularValue n : ℝ≥0∞)
        ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (‖A‖ₑ * (T.singularValue n : ℝ≥0∞) * ‖B‖ₑ) := by
          gcongr; simpa [eNorm_eq_nnNorm, ENNReal.coe_mul] using
            ENNReal.coe_le_coe.mpr (singularValue_comp_comp_le A T B n)
    _ = ‖A‖ₑ * (((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) * ‖B‖ₑ := by ring
    _ ≤ ‖A‖ₑ * T.weakSchattenENorm p * ‖B‖ₑ := by
          gcongr; exact T.mul_singularValue_le_weakSchattenENorm hp n

theorem MemWeakSchatten.comp_comp (A : G →L[𝕜] H) {p : ℝ} {T : F →L[𝕜] G}
    (hT : T.MemWeakSchatten p) (B : E →L[𝕜] F) : (A ∘L T ∘L B).MemWeakSchatten p :=
  (memWeakSchatten_iff_weakSchattenENorm_ne_top p _).mpr <|
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top
      hT.weakSchattenENorm_ne_top) eNorm_ne_top) (weakSchattenENorm_comp_comp_le hT.pos A T B)

theorem weakSchattenENorm_comp_le_right {p : ℝ} (hp : 0 < p) (A : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (A ∘L T).weakSchattenENorm p ≤ ‖A‖ₑ * T.weakSchattenENorm p := by
  have hid : ‖ContinuousLinearMap.id 𝕜 E‖ₑ ≤ 1 := by rw [eNorm_eq_nnNorm]; exact_mod_cast norm_id_le
  simpa using (show (A ∘L T ∘L .id 𝕜 E).weakSchattenENorm p ≤ _ from
    (weakSchattenENorm_comp_comp_le hp A T _).trans (mul_le_mul_right hid _))

theorem weakSchattenENorm_comp_le_left {p : ℝ} (hp : 0 < p) (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (T ∘L B).weakSchattenENorm p ≤ T.weakSchattenENorm p * ‖B‖ₑ := by
  have hid : ‖ContinuousLinearMap.id 𝕜 G‖ₑ ≤ 1 := by rw [eNorm_eq_nnNorm]; exact_mod_cast norm_id_le
  calc (T ∘L B).weakSchattenENorm p = (.id 𝕜 G ∘L T ∘L B).weakSchattenENorm p := by simp
    _ ≤ ‖ContinuousLinearMap.id 𝕜 G‖ₑ * T.weakSchattenENorm p * ‖B‖ₑ :=
        weakSchattenENorm_comp_comp_le hp _ T B
    _ ≤ 1 * T.weakSchattenENorm p * ‖B‖ₑ := by gcongr
    _ = T.weakSchattenENorm p * ‖B‖ₑ := by rw [one_mul]

@[simp] theorem weakSchattenENorm_comp_linearIsometryEquiv (p : ℝ) (T : E →L[𝕜] F)
    (e : E' ≃ₗᵢ[𝕜] E) :
    (T ∘L e.toLinearIsometry.toContinuousLinearMap).weakSchattenENorm p =
      T.weakSchattenENorm p := by
  have h (n : ℕ) : (T ∘L e.toLinearIsometry.toContinuousLinearMap).singularValue n =
      T.singularValue n := by
    have h0 := singularValue_comp_linearIsometryEquiv T e (LinearIsometryEquiv.refl 𝕜 F) n
    rwa [show (LinearIsometryEquiv.refl 𝕜 F).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.toLinearIsometry.toContinuousLinearMap =
        T ∘L e.toLinearIsometry.toContinuousLinearMap by ext x; simp] at h0
  simp only [weakSchattenENorm_def, h]

@[simp] theorem weakSchattenENorm_linearIsometryEquiv_comp (p : ℝ) (T : E →L[𝕜] F)
    (f : F ≃ₗᵢ[𝕜] F') :
    (f.toLinearIsometry.toContinuousLinearMap ∘L T).weakSchattenENorm p =
      T.weakSchattenENorm p := by
  have h (n : ℕ) : (f.toLinearIsometry.toContinuousLinearMap ∘L T).singularValue n =
      T.singularValue n := by
    have h0 := singularValue_comp_linearIsometryEquiv T (LinearIsometryEquiv.refl 𝕜 E) f n
    rwa [show f.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (LinearIsometryEquiv.refl 𝕜 E).toLinearIsometry.toContinuousLinearMap =
        f.toLinearIsometry.toContinuousLinearMap ∘L T by ext x; simp] at h0
  simp only [weakSchattenENorm_def, h]

theorem weakSchattenENorm_antitone {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (T : E →L[𝕜] F) :
    T.weakSchattenENorm q ≤ T.weakSchattenENorm p :=
  (weakSchattenENorm_le_iff (hp.trans_le hpq)).mpr fun n ↦
    (mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      (one_div_le_one_div_of_le hp hpq)) _).trans
      (T.mul_singularValue_le_weakSchattenENorm hp n)

theorem MemWeakSchatten.mono {p q : ℝ} (hpq : p ≤ q) {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p) :
    T.MemWeakSchatten q :=
  (memWeakSchatten_iff_weakSchattenENorm_ne_top q T).mpr <|
    ne_top_of_le_ne_top hT.weakSchattenENorm_ne_top (T.weakSchattenENorm_antitone hT.pos hpq)

theorem weakSchattenENorm_le_of_rank_le {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) {r : ℕ}
    (hT : T.rank ≤ r) : T.weakSchattenENorm p ≤ (r : ℝ≥0∞) ^ (1 / p) * ‖T‖ₑ :=
  (weakSchattenENorm_le_iff hp).mpr fun n ↦ by
    rcases lt_or_ge n r with hnr | hrn
    · rw [eNorm_eq_nnNorm]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (by exact_mod_cast hnr) (one_div_nonneg.mpr hp.le))
        (ENNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm n))
    · rw [singularValue_eq_zero_of_rank_le (hT.trans (Nat.cast_le.mpr hrn))]; simp

theorem weakSchattenENorm_eq_enorm_of_rank_le_one {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F}
    (hT : T.rank ≤ 1) : T.weakSchattenENorm p = ‖T‖ₑ :=
  le_antisymm (by simpa using T.weakSchattenENorm_le_of_rank_le hp (r := 1) (by simpa using hT))
    (T.enorm_le_weakSchattenENorm p)

@[simp] theorem weakSchattenENorm_smulRight {p : ℝ} (hp : 0 < p) (f : StrongDual 𝕜 E) (y : F) :
    (f.smulRight y).weakSchattenENorm p = ‖f‖ₑ * ‖y‖ₑ := by
  have hr : (f.smulRight y).rank ≤ 1 := (Submodule.rank_mono (by
    rintro z ⟨x, rfl⟩; exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton y)))).trans
    (by simpa using rank_span_le ({y} : Set F))
  rw [weakSchattenENorm_eq_enorm_of_rank_le_one hp hr]
  simp [eNorm_eq_nnNorm, nnNorm_smulRight_apply]

/-- **Counting-function upper bound:** `t * N(t; T)^{1/p} ≤ ‖T‖_{p,∞}`. -/
theorem mul_singularValueCount_rpow_le_weakSchattenENorm {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F)
    (t : ℝ≥0) :
    (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p) ≤ T.weakSchattenENorm p := by
  have hp1 : 0 < 1 / p := one_div_pos.mpr hp
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne (T.singularValueCount (t : ℝ)) ⊤ with htop | hfin
  · rw [htop, ENat.toENNReal_top, ENNReal.top_rpow_of_pos hp1,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ht0), top_le_iff, eq_top_iff,
      ← ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ht0), ← ENNReal.top_rpow_of_pos hp1,
      ← ENNReal.iSup_natCast, (ENNReal.monotone_rpow_of_nonneg hp1.le).map_iSup_of_continuousAt
        ENNReal.continuous_rpow_const.continuousAt (by simp [hp]), ENNReal.mul_iSup]
    refine iSup_le fun n ↦ ?_
    have hle : (t : ℝ≥0∞) ≤ (T.singularValue n : ℝ≥0∞) := ENNReal.coe_le_coe.mpr
      (NNReal.coe_le_coe.mp (lt_singularValueCount_iff.mp (htop ▸ ENat.natCast_lt_top n)).le)
    calc (t : ℝ≥0∞) * (n : ℝ≥0∞) ^ (1 / p)
          ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (t : ℝ≥0∞) := by
            rw [mul_comm]; gcongr; exact_mod_cast Nat.le_succ n
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞) := by gcongr
      _ ≤ T.weakSchattenENorm p := T.mul_singularValue_le_weakSchattenENorm hp n
  · lift T.singularValueCount (t : ℝ) to ℕ using hfin with k hk
    cases k with
    | zero =>
      rw [Nat.cast_zero, ENat.toENNReal_zero, ENNReal.zero_rpow_of_pos hp1, mul_zero]; exact zero_le
    | succ m =>
      have hle : (t : ℝ≥0∞) ≤ (T.singularValue m : ℝ≥0∞) := ENNReal.coe_le_coe.mpr
        (NNReal.coe_le_coe.mp
          (lt_singularValueCount_iff.mp (by rw [← hk]; exact_mod_cast Nat.lt_succ_self m)).le)
      calc (t : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p)
            = ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (t : ℝ≥0∞) := mul_comm _ _
        _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue m : ℝ≥0∞) := by gcongr
        _ ≤ T.weakSchattenENorm p := T.mul_singularValue_le_weakSchattenENorm hp m

/-- **Counting-function equivalence for `weakSchattenENorm`:**
`‖T‖_{p,∞} = sup_{t > 0} t * N(t; T)^{1/p}` in `ℝ≥0∞`. -/
theorem weakSchattenENorm_eq_iSup_mul_singularValueCount {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.weakSchattenENorm p =
      ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p) := by
  have hp1 : 0 < 1 / p := one_div_pos.mpr hp
  refine le_antisymm ((weakSchattenENorm_le_iff hp).mpr fun n ↦ ?_)
    (iSup₂_le fun t _ ↦ T.mul_singularValueCount_rpow_le_weakSchattenENorm hp t)
  rcases eq_or_ne (T.singularValue n) 0 with h0 | _; · simp [h0]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  set c : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p)
  have hc0 : c ≠ 0 := by simp [c, ENNReal.rpow_eq_zero_iff]
  have hctop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp1.le (ENNReal.natCast_ne_top (n + 1))
  obtain ⟨t, hlt₁, hlt₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    ((ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).mpr (by rwa [mul_comm] at ha))
  have hcnt : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (T.singularValueCount (t : ℝ) : ℝ≥0∞) := by
    exact_mod_cast Order.add_one_le_of_lt (lt_singularValueCount_iff.mpr
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt₂)))
  exact (((ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).mp hlt₁).le.trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow hcnt hp1.le) _)).trans
    (le_iSup₂_of_le t (ENNReal.coe_pos.mp ((zero_le : 0 ≤ a / c).trans_lt hlt₁)) le_rfl)

/-- **Weak Schatten $p$-th power characterization:** `t^p * N(t; T) ≤ ‖T‖_{p,∞}^p`. -/
theorem rpow_mul_singularValueCount_le_weakSchattenENorm_rpow {p : ℝ} (hp : 0 < p)
    (T : E →L[𝕜] F) (t : ℝ≥0) :
    (t : ℝ≥0∞) ^ p * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ≤ T.weakSchattenENorm p ^ p := by
  have h := ENNReal.rpow_le_rpow (T.mul_singularValueCount_rpow_le_weakSchattenENorm hp t) hp.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one] at h

/-- Bound `‖T‖_{p,∞}^p ≤ C` from the uniform counting bound `t^p * N(t; T) ≤ C` for `t > 0`. -/
theorem weakSchattenENorm_rpow_le_of_forall {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F}
    {C : ℝ≥0∞} (h : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) ^ p * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ≤ C) :
    T.weakSchattenENorm p ^ p ≤ C := by
  rw [weakSchattenENorm_eq_iSup_mul_singularValueCount hp,
    (ENNReal.monotone_rpow_of_nonneg hp.le).map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (by simp [hp])]
  refine iSup_le fun t ↦ ?_
  rw [(ENNReal.monotone_rpow_of_nonneg hp.le).map_iSup_of_continuousAt
    ENNReal.continuous_rpow_const.continuousAt (by simp [hp])]
  refine iSup_le fun ht ↦ ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]
  exact h t ht
end WeakSchattenDef

/-! ### Asymptotic weak Schatten functionals and $\mathcal{S}_{p,\infty}^0$ -/
section AsymptoticDef
variable {𝕜 E F G H E' F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Upper asymptotic weak Schatten functional `limsup (n + 1)^{1/p} aₙ(T)` for `p > 0` (`⊤` else).
Its $p$-th power coincides with Birman–Solomyak's $\mathsf{G}_p(T)$. -/
def limsupWeakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  if 0 < p then
    Filter.limsup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) atTop
  else ⊤

/-- Lower asymptotic weak Schatten functional `liminf (n + 1)^{1/p} aₙ(T)` for `p > 0` (`⊤` else).
Its $p$-th power coincides with Birman–Solomyak's $\mathsf{g}_p(T)$. -/
def liminfWeakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  if 0 < p then
    Filter.liminf (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) atTop
  else ⊤

/-- Real-valued upper asymptotic weak Schatten functional `(T.limsupWeakSchattenENorm p).toReal`. -/
def limsupWeakSchatten (p : ℝ) (T : E →L[𝕜] F) : ℝ := (T.limsupWeakSchattenENorm p).toReal

/-- Real-valued lower asymptotic weak Schatten functional `(T.liminfWeakSchattenENorm p).toReal`. -/
def liminfWeakSchatten (p : ℝ) (T : E →L[𝕜] F) : ℝ := (T.liminfWeakSchattenENorm p).toReal

/-- Membership in the **separable weak Schatten class** $\mathcal{S}_{p,\infty}^0$ ($p > 0$). -/
def MemWeakSchattenZero (p : ℝ) (T : E →L[𝕜] F) : Prop :=
  0 < p ∧ T.limsupWeakSchattenENorm p = 0

theorem limsupWeakSchattenENorm_def (p : ℝ) (T : E →L[𝕜] F) : T.limsupWeakSchattenENorm p =
    if 0 < p then
      Filter.limsup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) atTop
    else ⊤ := by rw [limsupWeakSchattenENorm]

theorem liminfWeakSchattenENorm_def (p : ℝ) (T : E →L[𝕜] F) : T.liminfWeakSchattenENorm p =
    if 0 < p then
      Filter.liminf (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) atTop
    else ⊤ := by rw [liminfWeakSchattenENorm]

theorem limsupWeakSchattenENorm_of_pos {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.limsupWeakSchattenENorm p = Filter.limsup
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) atTop := by
  rw [limsupWeakSchattenENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

theorem liminfWeakSchattenENorm_of_pos {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.liminfWeakSchattenENorm p = Filter.liminf
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) atTop := by
  rw [liminfWeakSchattenENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

@[simp, grind =] theorem limsupWeakSchattenENorm_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    T.limsupWeakSchattenENorm p = ⊤ := by
  rw [limsupWeakSchattenENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)]

@[simp, grind =] theorem liminfWeakSchattenENorm_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    T.liminfWeakSchattenENorm p = ⊤ := by
  rw [liminfWeakSchattenENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)]

theorem limsupWeakSchatten_def (p : ℝ) (T : E →L[𝕜] F) :
    T.limsupWeakSchatten p = (T.limsupWeakSchattenENorm p).toReal := by rw [limsupWeakSchatten]

theorem liminfWeakSchatten_def (p : ℝ) (T : E →L[𝕜] F) :
    T.liminfWeakSchatten p = (T.liminfWeakSchattenENorm p).toReal := by rw [liminfWeakSchatten]

theorem limsupWeakSchatten_nonneg (p : ℝ) (T : E →L[𝕜] F) : 0 ≤ T.limsupWeakSchatten p :=
  ENNReal.toReal_nonneg

theorem liminfWeakSchatten_nonneg (p : ℝ) (T : E →L[𝕜] F) : 0 ≤ T.liminfWeakSchatten p :=
  ENNReal.toReal_nonneg

theorem memWeakSchattenZero_def (p : ℝ) (T : E →L[𝕜] F) :
    T.MemWeakSchattenZero p ↔ 0 < p ∧ T.limsupWeakSchattenENorm p = 0 := by rw [MemWeakSchattenZero]

@[simp, grind =] theorem memWeakSchattenZero_iff {p : ℝ} {T : E →L[𝕜] F} :
    T.MemWeakSchattenZero p ↔ 0 < p ∧ T.limsupWeakSchattenENorm p = 0 := memWeakSchattenZero_def p T

theorem MemWeakSchattenZero.pos {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchattenZero p) : 0 < p :=
  hT.1

theorem MemWeakSchattenZero.limsupWeakSchattenENorm_eq_zero {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchattenZero p) : T.limsupWeakSchattenENorm p = 0 := hT.2

theorem liminfWeakSchattenENorm_le_limsupWeakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) :
    T.liminfWeakSchattenENorm p ≤ T.limsupWeakSchattenENorm p := by
  by_cases hp : 0 < p
  · rw [liminfWeakSchattenENorm_of_pos hp, limsupWeakSchattenENorm_of_pos hp]
    exact liminf_le_limsup
  · simp [not_lt.mp hp]

theorem limsupWeakSchattenENorm_le_weakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) :
    T.limsupWeakSchattenENorm p ≤ T.weakSchattenENorm p := by
  by_cases hp : 0 < p
  · rw [limsupWeakSchattenENorm_of_pos hp, weakSchattenENorm_of_pos hp]; exact limsup_le_iSup
  · simp [not_lt.mp hp]

theorem liminfWeakSchattenENorm_le_weakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) :
    T.liminfWeakSchattenENorm p ≤ T.weakSchattenENorm p :=
  (T.liminfWeakSchattenENorm_le_limsupWeakSchattenENorm p).trans
    (T.limsupWeakSchattenENorm_le_weakSchattenENorm p)

theorem MemWeakSchatten.limsupWeakSchattenENorm_ne_top {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : T.limsupWeakSchattenENorm p ≠ ⊤ :=
  ne_top_of_le_ne_top hT.weakSchattenENorm_ne_top (T.limsupWeakSchattenENorm_le_weakSchattenENorm p)

theorem MemWeakSchatten.liminfWeakSchattenENorm_ne_top {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : T.liminfWeakSchattenENorm p ≠ ⊤ :=
  ne_top_of_le_ne_top hT.weakSchattenENorm_ne_top (T.liminfWeakSchattenENorm_le_weakSchattenENorm p)

theorem MemWeakSchatten.liminfWeakSchatten_le_limsupWeakSchatten {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : T.liminfWeakSchatten p ≤ T.limsupWeakSchatten p :=
  ENNReal.toReal_mono hT.limsupWeakSchattenENorm_ne_top
    (T.liminfWeakSchattenENorm_le_limsupWeakSchattenENorm p)

theorem MemWeakSchatten.limsupWeakSchatten_le_weakSchattenNorm {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : T.limsupWeakSchatten p ≤ T.weakSchattenNorm p :=
  ENNReal.toReal_mono hT.weakSchattenENorm_ne_top (T.limsupWeakSchattenENorm_le_weakSchattenENorm p)

theorem memWeakSchatten_iff_limsupWeakSchattenENorm_ne_top (p : ℝ) (T : E →L[𝕜] F) :
    T.MemWeakSchatten p ↔ T.limsupWeakSchattenENorm p ≠ ⊤ := by
  refine ⟨fun hT ↦ hT.limsupWeakSchattenENorm_ne_top, fun hne ↦ ?_⟩
  have hp : 0 < p := by
    by_contra hle; exact hne (T.limsupWeakSchattenENorm_of_nonpos (not_lt.mp hle))
  rw [memWeakSchatten_iff_weakSchattenENorm_ne_top]; rw [limsupWeakSchattenENorm_of_pos hp] at hne
  obtain ⟨c, hcl, hct⟩ := exists_between (lt_top_iff_ne_top.mpr hne)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hcl)
  set M : ℝ≥0∞ := max c (Finset.sup (Finset.range N)
    fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞))
  have hM_lt : M < ⊤ := max_lt hct <| (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun n _ ↦
    ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) (ENNReal.natCast_ne_top _))
      ENNReal.coe_lt_top
  refine ne_top_of_le_ne_top hM_lt.ne ((weakSchattenENorm_le_iff hp).mpr fun n ↦ ?_)
  rcases lt_or_ge n N with hn | hn
  · exact (Finset.le_sup (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) *
      (T.singularValue n : ℝ≥0∞)) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · exact (hN n hn).le.trans (le_max_left _ _)

theorem MemWeakSchattenZero.memWeakSchatten {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchattenZero p) : T.MemWeakSchatten p := by
  rw [memWeakSchatten_iff_limsupWeakSchattenENorm_ne_top, hT.2]; exact ENNReal.zero_ne_top

theorem limsupWeakSchattenENorm_zero {p : ℝ} (hp : 0 < p) :
    (0 : E →L[𝕜] F).limsupWeakSchattenENorm p = 0 := by simp [limsupWeakSchattenENorm_of_pos hp]

theorem liminfWeakSchattenENorm_zero {p : ℝ} (hp : 0 < p) :
    (0 : E →L[𝕜] F).liminfWeakSchattenENorm p = 0 := by simp [liminfWeakSchattenENorm_of_pos hp]

theorem memWeakSchattenZero_zero {p : ℝ} (hp : 0 < p) : (0 : E →L[𝕜] F).MemWeakSchattenZero p :=
  ⟨hp, limsupWeakSchattenENorm_zero hp⟩

private theorem map_limsup_const_mul {α : Type*} {f : Filter α} [f.NeBot] {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (u : α → ℝ≥0∞) : f.limsup (fun x ↦ a * u x) = a * f.limsup u :=
  (Monotone.map_limsup_of_continuousAt (f := (a * ·)) (fun _ _ h ↦ mul_le_mul_right h a) u
    (ENNReal.continuous_const_mul ha).continuousAt).symm

private theorem map_liminf_const_mul {α : Type*} {f : Filter α} [f.NeBot] {a : ℝ≥0∞}
    (ha : a ≠ ⊤) (u : α → ℝ≥0∞) : f.liminf (fun x ↦ a * u x) = a * f.liminf u :=
  (Monotone.map_liminf_of_continuousAt (f := (a * ·)) (fun _ _ h ↦ mul_le_mul_right h a) u
    (ENNReal.continuous_const_mul ha).continuousAt).symm

theorem limsupWeakSchattenENorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).limsupWeakSchattenENorm p = ‖c‖ₑ * T.limsupWeakSchattenENorm p := by
  rw [limsupWeakSchattenENorm_of_pos hp, limsupWeakSchattenENorm_of_pos hp,
    ← map_limsup_const_mul eNorm_ne_top]
  congr 1; ext n; rw [singularValue_smul, ENNReal.coe_mul, eNorm_eq_nnNorm]; ring

theorem liminfWeakSchattenENorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).liminfWeakSchattenENorm p = ‖c‖ₑ * T.liminfWeakSchattenENorm p := by
  rw [liminfWeakSchattenENorm_of_pos hp, liminfWeakSchattenENorm_of_pos hp,
    ← map_liminf_const_mul eNorm_ne_top]
  congr 1; ext n; rw [singularValue_smul, ENNReal.coe_mul, eNorm_eq_nnNorm]; ring

@[simp, grind =] theorem limsupWeakSchattenENorm_neg (p : ℝ) (T : E →L[𝕜] F) :
    (-T).limsupWeakSchattenENorm p = T.limsupWeakSchattenENorm p := by
  by_cases hp : 0 < p
  · rw [← neg_one_smul 𝕜 T, limsupWeakSchattenENorm_smul hp, eNorm_neg, eNorm_one, one_mul]
  · simp [not_lt.mp hp]

@[simp, grind =] theorem liminfWeakSchattenENorm_neg (p : ℝ) (T : E →L[𝕜] F) :
    (-T).liminfWeakSchattenENorm p = T.liminfWeakSchattenENorm p := by
  by_cases hp : 0 < p
  · rw [← neg_one_smul 𝕜 T, liminfWeakSchattenENorm_smul hp, eNorm_neg, eNorm_one, one_mul]
  · simp [not_lt.mp hp]

theorem limsupWeakSchattenENorm_comp_comp_le {p : ℝ} (hp : 0 < p) (A : G →L[𝕜] H)
    (T : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L T ∘L B).limsupWeakSchattenENorm p ≤ ‖A‖ₑ * T.limsupWeakSchattenENorm p * ‖B‖ₑ := by
  rw [limsupWeakSchattenENorm_of_pos hp, limsupWeakSchattenENorm_of_pos hp]
  have hle (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * ((A ∘L T ∘L B).singularValue n : ℝ≥0∞) ≤
      (‖A‖ₑ * ‖B‖ₑ) * (((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) := calc
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (‖A‖ₑ * (T.singularValue n : ℝ≥0∞) * ‖B‖ₑ) := by
          gcongr; simpa [eNorm_eq_nnNorm, ENNReal.coe_mul] using
            ENNReal.coe_le_coe.mpr (singularValue_comp_comp_le A T B n)
    _ = _ := by ring
  exact (limsup_le_limsup (Eventually.of_forall hle)).trans_eq
    ((map_limsup_const_mul (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) _).trans (by ring))

theorem MemWeakSchattenZero.smul {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchattenZero p) (c : 𝕜) :
    (c • T).MemWeakSchattenZero p :=
  ⟨hT.pos, by rw [limsupWeakSchattenENorm_smul hT.pos, hT.2, mul_zero]⟩

theorem MemWeakSchattenZero.comp_comp (A : G →L[𝕜] H) {p : ℝ} {T : F →L[𝕜] G}
    (hT : T.MemWeakSchattenZero p) (B : E →L[𝕜] F) : (A ∘L T ∘L B).MemWeakSchattenZero p :=
  ⟨hT.pos, le_antisymm ((limsupWeakSchattenENorm_comp_comp_le hT.pos A T B).trans_eq (by
    rw [hT.2, mul_zero, zero_mul])) zero_le⟩

theorem memWeakSchattenZero_iff_tendsto_zero {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.MemWeakSchattenZero p ↔
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue n : ℝ)) atTop (𝓝 0) := by
  rw [memWeakSchattenZero_iff, and_iff_right hp, limsupWeakSchattenENorm_of_pos hp]
  have hcoe (n : ℕ) : (((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue n : ℝ)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hp.le),
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  simp_rw [hcoe]
  constructor
  · intro h; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (h ▸ ENNReal.ofReal_pos.mpr hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (T.singularValue n).coe_nonneg)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hN n hn)
  · intro ht; simpa [Function.comp_def] using
      ((ENNReal.continuous_ofReal.tendsto 0).comp ht).limsup_eq

/-- Relation between `limsupWeakSchattenENorm p T ^ p` and `limsup (n + 1) * aₙ(T)^p`. -/
theorem limsupWeakSchattenENorm_rpow_eq {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.limsupWeakSchattenENorm p ^ p =
      Filter.limsup (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) ^ p) atTop := by
  rw [limsupWeakSchattenENorm_of_pos hp,
    (ENNReal.monotone_rpow_of_nonneg hp.le).map_limsup_of_continuousAt (F := atTop)
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞))
      ENNReal.continuous_rpow_const.continuousAt]
  congr 1; ext n
  rw [Function.comp_apply, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Relation between `liminfWeakSchattenENorm p T ^ p` and `liminf (n + 1) * aₙ(T)^p`. -/
theorem liminfWeakSchattenENorm_rpow_eq {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    T.liminfWeakSchattenENorm p ^ p =
      Filter.liminf (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) * (T.singularValue n : ℝ≥0∞) ^ p) atTop := by
  rw [liminfWeakSchattenENorm_of_pos hp,
    (ENNReal.monotone_rpow_of_nonneg hp.le).map_liminf_of_continuousAt (F := atTop)
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞))
      ENNReal.continuous_rpow_const.continuousAt]
  congr 1; ext n
  rw [Function.comp_apply, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private theorem eventually_top_of_not_tendsto_zero {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F}
    (h0 : ¬ Tendsto (fun n : ℕ ↦ (T.singularValue n : ℝ)) atTop (𝓝 0)) :
    T.liminfWeakSchattenENorm p = ⊤ ∧
      Filter.liminf (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p))
        (𝓝[>] 0) = ⊤ := by
  have hp1 : 0 < 1 / p := one_div_pos.mpr hp
  rw [Metric.tendsto_atTop] at h0; push Not at h0
  obtain ⟨ε, hεpos, hε⟩ := h0
  set ε₀ : ℝ≥0 := ⟨ε, hεpos.le⟩
  have hε₀_pos : (0 : ℝ≥0) < ε₀ := hεpos
  have hlow (n : ℕ) : ε₀ ≤ T.singularValue n := by
    obtain ⟨m, hnm, hm⟩ := hε n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (T.singularValue m).coe_nonneg] at hm
    exact (NNReal.coe_le_coe.mp (show (ε₀ : ℝ) ≤ _ from hm)).trans (T.antitone_singularValue hnm)
  refine ⟨?_, ?_⟩
  · rw [liminfWeakSchattenENorm_of_pos hp, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.rpow_ne_top_of_nonneg hp.le
      (ENNReal.div_ne_top hc.ne (ENNReal.coe_ne_zero.mpr hε₀_pos.ne')))
    refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hpow : c / (ε₀ : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) := by
      rw [one_div, ENNReal.le_rpow_inv_iff hp]
      exact hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    exact ((ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr hε₀_pos.ne') ENNReal.coe_ne_top).mp
      hpow).trans (mul_le_mul_right (ENNReal.coe_le_coe.mpr (hlow n)) _)
  · rw [eq_top_iff]
    refine le_liminf_of_le (by isBoundedDefault) (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [eventually_lt_nhds hε₀_pos] with t htε htpos
    have htop : T.singularValueCount (t : ℝ) = ⊤ := by
      rw [eq_top_iff, ← ENat.iSup_natCast]
      exact iSup_le fun n ↦ (lt_singularValueCount_iff.mpr
        (NNReal.coe_lt_coe.mpr (htε.trans_le (hlow n)))).le
    rw [htop, ENat.toENNReal_top, ENNReal.top_rpow_of_pos hp1,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp htpos)))]

/-- **Counting-function equivalence for `limsupWeakSchattenENorm`:**
`limsup_{n → ∞} (n + 1)^{1/p} aₙ(T) = limsup_{t → 0^+} t * N(t; T)^{1/p}` in `ℝ≥0∞`. -/
theorem limsupWeakSchattenENorm_eq_limsup_singularValueCount {p : ℝ} (hp : 0 < p)
    (T : E →L[𝕜] F) :
    T.limsupWeakSchattenENorm p =
      Filter.limsup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p))
        (𝓝[>] 0) := by
  have hp1 : 0 < 1 / p := one_div_pos.mpr hp
  by_cases h0 : Tendsto (fun n : ℕ ↦ (T.singularValue n : ℝ)) atTop (𝓝 0)
  · rw [limsupWeakSchattenENorm_of_pos hp]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦
        le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      rw [frequently_nhdsWithin_iff, Filter.Frequently]; intro hev
      obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      have hev_small : ∀ᶠ n : ℕ in atTop, (T.singularValue n : ℝ) < δ := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) δ hδpos
        exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
          simpa [Real.dist_eq, abs_of_nonneg (T.singularValue n).coe_nonneg] using hN n hn⟩
      obtain ⟨n, hnc, hnδ⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hc).and_eventually
        hev_small).exists
      set K : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p)
      have hK0 : K ≠ 0 := by simp [K, ENNReal.rpow_eq_zero_iff]
      have hKtop : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp1.le (ENNReal.natCast_ne_top (n + 1))
      obtain ⟨t, hlt₁, hlt₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
        ((ENNReal.div_lt_iff (Or.inl hK0) (Or.inl hKtop)).mpr (by rwa [mul_comm] at hnc))
      have hdist : dist t 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
        exact (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt₂)).trans hnδ
      have hcnt : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (T.singularValueCount (t : ℝ) : ℝ≥0∞) := by
        exact_mod_cast Order.add_one_le_of_lt (lt_singularValueCount_iff.mpr
          (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hlt₂)))
      exact hδ hdist ⟨(((ENNReal.div_lt_iff (Or.inl hK0) (Or.inl hKtop)).mp hlt₁).le).trans
        (mul_le_mul_right (ENNReal.rpow_le_rpow hcnt hp1.le) _),
        ENNReal.coe_pos.mp ((zero_le : 0 ≤ c / K).trans_lt hlt₁)⟩
    · refine le_of_forall_gt_imp_ge_of_dense fun L hL ↦ ?_
      rcases eq_or_ne L ⊤ with rfl | _; · exact le_top
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hL)
      set K : ℝ≥0∞ := ((N + 1 : ℕ) : ℝ≥0∞) ^ (1 / p)
      have hK0 : K ≠ 0 := by simp [K, ENNReal.rpow_eq_zero_iff]
      have hKtop : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp1.le (ENNReal.natCast_ne_top (N + 1))
      obtain ⟨δ, hδpos, hδlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
        (show (0 : ℝ≥0∞) < L / K from ENNReal.div_pos (lt_of_le_of_lt zero_le hL).ne' hKtop)
      refine limsup_le_of_le (by isBoundedDefault) (eventually_nhdsWithin_iff.mpr ?_)
      filter_upwards [eventually_lt_nhds (ENNReal.coe_pos.mp hδpos)] with t htδ htpos
      have ht_small : (t : ℝ≥0∞) * K ≤ L := ((ENNReal.lt_div_iff_mul_lt (Or.inl hK0)
        (Or.inl hKtop)).mp ((ENNReal.coe_lt_coe.mpr htδ).trans hδlt)).le
      rcases eq_or_ne (T.singularValueCount (t : ℝ)) ⊤ with htop | hfin
      · obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp h0) (t : ℝ)
          (NNReal.coe_pos.mpr (Set.mem_Ioi.mp htpos))
        have hlt := hM M le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (T.singularValue M).coe_nonneg] at hlt
        exact (hlt.not_ge (lt_singularValueCount_iff.mp (htop ▸ ENat.natCast_lt_top M)).le).elim
      · lift T.singularValueCount (t : ℝ) to ℕ using hfin with k hk
        cases k with
        | zero =>
          rw [Nat.cast_zero, ENat.toENNReal_zero, ENNReal.zero_rpow_of_pos hp1, mul_zero]
          exact zero_le
        | succ m =>
          rcases lt_or_ge m N with hmN | hNm
          · exact (mul_le_mul_right (ENNReal.rpow_le_rpow
              (by exact_mod_cast Nat.succ_le_succ hmN.le) hp1.le) _).trans ht_small
          · have htm : (t : ℝ≥0∞) ≤ (T.singularValue m : ℝ≥0∞) := ENNReal.coe_le_coe.mpr
              (NNReal.coe_le_coe.mp (lt_singularValueCount_iff.mp
                (by rw [← hk]; exact_mod_cast Nat.lt_succ_self m)).le)
            calc (t : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p)
                = ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (t : ℝ≥0∞) := mul_comm _ _
              _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue m : ℝ≥0∞) := by gcongr
              _ ≤ L := (hN m hNm).le
  · obtain ⟨hL, hR⟩ := eventually_top_of_not_tendsto_zero hp h0
    have h1 : T.limsupWeakSchattenENorm p = ⊤ :=
      top_unique (hL ▸ T.liminfWeakSchattenENorm_le_limsupWeakSchattenENorm p)
    have h2 : Filter.limsup (fun t : ℝ≥0 ↦
        (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p)) (𝓝[>] 0) = ⊤ :=
      top_unique (hR ▸ liminf_le_limsup)
    rw [h1, h2]

/-- **Counting-function equivalence for `liminfWeakSchattenENorm`:**
`liminf_{n → ∞} (n + 1)^{1/p} aₙ(T) = liminf_{t → 0^+} t * N(t; T)^{1/p}` in `ℝ≥0∞`. -/
theorem liminfWeakSchattenENorm_eq_liminf_singularValueCount {p : ℝ} (hp : 0 < p)
    (T : E →L[𝕜] F) :
    T.liminfWeakSchattenENorm p =
      Filter.liminf (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p))
        (𝓝[>] 0) := by
  have hp1 : 0 < 1 / p := one_div_pos.mpr hp
  by_cases h0 : Tendsto (fun n : ℕ ↦ (T.singularValue n : ℝ)) atTop (𝓝 0)
  · rw [liminfWeakSchattenENorm_of_pos hp]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      obtain ⟨b, hcb, hblim⟩ := exists_between hc
      have htop_b : b ≠ ⊤ := hblim.ne_top
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hblim)
      rcases eq_or_ne c 0 with rfl | _; · exact zero_le
      have hratio : (c / b) < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl (ne_of_gt (lt_of_le_of_lt zero_le hcb))) (Or.inl htop_b),
          one_mul]; exact hcb
      have hlim_ratio : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) ^ (1 / p))
          atTop (𝓝 1) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
          have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
          rw [sub_zero] at h1
          exact h1.congr fun k ↦ by
            have hk : (k : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp; ring
        have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (1 / p)) atTop (𝓝 1) := by
          simpa [Real.one_rpow] using hdiv.rpow_const (Or.inr hp1.le)
        have heq : (fun k : ℕ ↦ ((k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) ^ (1 / p)) =
            fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (1 / p)) :=
          funext fun k ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            hp1.le, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        rw [heq, ← ENNReal.ofReal_one]
        exact (ENNReal.continuous_ofReal.tendsto 1).comp hreal
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_ratio.eventually (eventually_gt_nhds hratio))
      set N : ℕ := max N₀ (max N₁ 1)
      have hN_nnpos : (0 : ℝ≥0) < T.singularValue N := ENNReal.coe_pos.mp <| by
        have hlt := hN₀ N (le_max_left _ _)
        by_contra hle; push Not at hle
        rw [le_antisymm hle zero_le, mul_zero] at hlt; exact not_lt_of_ge zero_le hlt
      refine le_liminf_of_le (by isBoundedDefault) (eventually_nhdsWithin_iff.mpr ?_)
      filter_upwards [eventually_lt_nhds hN_nnpos] with t htN htpos
      rcases eq_or_ne (T.singularValueCount (t : ℝ)) ⊤ with htop | hfin
      · rw [htop, ENat.toENNReal_top, ENNReal.top_rpow_of_pos hp1,
          ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp htpos)))]; exact le_top
      · lift T.singularValueCount (t : ℝ) to ℕ using hfin with k hk
        have hNk : N < k := Nat.cast_lt.mp <| by
          rw [hk]; exact lt_singularValueCount_iff.mpr (NNReal.coe_lt_coe.mpr htN)
        have htk : (T.singularValue k : ℝ≥0∞) ≤ (t : ℝ≥0∞) := ENNReal.coe_le_coe.mpr
          (NNReal.coe_le_coe.mp (singularValueCount_le_iff.mp hk.symm.le))
        have hkb := hN₀ k ((le_max_left _ _).trans hNk.le)
        have hkr := hN₁ k (((le_max_left _ _).trans (le_max_right _ _)).trans hNk.le)
        have hk1_ne0 : ((k + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff]
        have hk1_top : ((k + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hp1.le (ENNReal.natCast_ne_top _)
        calc c ≤ ((k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) ^ (1 / p) * b :=
              (ENNReal.div_le_iff (ne_of_gt (lt_of_le_of_lt zero_le hcb)) htop_b).mp hkr.le
          _ ≤ ((k : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) ^ (1 / p) *
                (((k + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue k : ℝ≥0∞)) := by gcongr
          _ = (T.singularValue k : ℝ≥0∞) * (k : ℝ≥0∞) ^ (1 / p) := by
              rw [ENNReal.div_rpow_of_nonneg _ _ hp1.le, ← mul_assoc,
                ENNReal.div_mul_cancel hk1_ne0 hk1_top, mul_comm]
          _ ≤ (t : ℝ≥0∞) * (k : ℝ≥0∞) ^ (1 / p) := by gcongr
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (eventually_lt_of_lt_liminf hc))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) δ hδpos
      set δ' : ℝ≥0 := ⟨δ, hδpos.le⟩
      refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hsn_lt_real : (T.singularValue n : ℝ) < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (T.singularValue n).coe_nonneg] using hN n hn
      have hsn_lt : T.singularValue n < δ' := NNReal.coe_lt_coe.mp hsn_lt_real
      refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
      set K : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p)
      have hK0 : K ≠ 0 := by simp [K, ENNReal.rpow_eq_zero_iff]
      have hKtop : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp1.le (ENNReal.natCast_ne_top _)
      obtain ⟨t, hst, htmin⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min
        ((ENNReal.lt_div_iff_mul_lt (Or.inl hK0) (Or.inl hKtop)).mpr (by rwa [mul_comm]))
        (ENNReal.coe_lt_coe.mpr hsn_lt))
      have h1 : T.singularValue n < t := ENNReal.coe_lt_coe.mp hst
      have hdist : dist t 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
        exact NNReal.coe_lt_coe.mpr
          (ENNReal.coe_lt_coe.mp (lt_of_lt_of_le htmin (min_le_right _ _)))
      have hct := hδ hdist (Set.mem_Ioi.mpr (lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ _) h1))
      have hcnt : T.singularValueCount (t : ℝ) ≤ n :=
        singularValueCount_le_iff.mpr (NNReal.coe_le_coe.mpr h1.le)
      calc c ≤ (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p) := hct.le
        _ ≤ (t : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) := by
            gcongr; exact (by exact_mod_cast hcnt : (T.singularValueCount (t : ℝ) : ℝ≥0∞) ≤ n).trans
              (by exact_mod_cast Nat.le_succ n)
        _ ≤ a := ((ENNReal.lt_div_iff_mul_lt (Or.inl hK0) (Or.inl hKtop)).mp
            (lt_of_lt_of_le htmin (min_le_left _ _))).le
  · obtain ⟨hL, hR⟩ := eventually_top_of_not_tendsto_zero hp h0; rw [hL, hR]

/-- Counting-function $p$-th power equivalence for `limsupWeakSchattenENorm`. -/
theorem limsupWeakSchattenENorm_rpow_eq_limsup_singularValueCount {p : ℝ} (hp : 0 < p)
    (T : E →L[𝕜] F) : T.limsupWeakSchattenENorm p ^ p =
      Filter.limsup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * (T.singularValueCount (t : ℝ) : ℝ≥0∞))
        (𝓝[>] 0) := by
  rw [T.limsupWeakSchattenENorm_eq_limsup_singularValueCount hp,
    (ENNReal.monotone_rpow_of_nonneg hp.le).map_limsup_of_continuousAt (F := 𝓝[>] 0)
      (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p))
      ENNReal.continuous_rpow_const.continuousAt]
  congr 1; ext t
  rw [Function.comp_apply, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Counting-function $p$-th power equivalence for `liminfWeakSchattenENorm`. -/
theorem liminfWeakSchattenENorm_rpow_eq_liminf_singularValueCount {p : ℝ} (hp : 0 < p)
    (T : E →L[𝕜] F) : T.liminfWeakSchattenENorm p ^ p =
      Filter.liminf (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p * (T.singularValueCount (t : ℝ) : ℝ≥0∞))
        (𝓝[>] 0) := by
  rw [T.liminfWeakSchattenENorm_eq_liminf_singularValueCount hp,
    (ENNReal.monotone_rpow_of_nonneg hp.le).map_liminf_of_continuousAt (F := 𝓝[>] 0)
      (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (T.singularValueCount (t : ℝ) : ℝ≥0∞) ^ (1 / p))
      ENNReal.continuous_rpow_const.continuousAt]
  congr 1; ext t
  rw [Function.comp_apply, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
end AsymptoticDef

/-! ### Hilbert symmetries: adjoint, modulus, and Gram relations -/
section HilbertSymmetries
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

@[simp] theorem weakSchattenENorm_adjoint (p : ℝ) (T : E →L[𝕜] F) :
    (T†).weakSchattenENorm p = T.weakSchattenENorm p := by
  simp only [weakSchattenENorm_def, singularValue_adjoint]

@[simp] theorem weakSchattenNorm_adjoint (p : ℝ) (T : E →L[𝕜] F) :
    (T†).weakSchattenNorm p = T.weakSchattenNorm p := by simp [weakSchattenNorm_def]

theorem memWeakSchatten_adjoint_iff (p : ℝ) (T : E →L[𝕜] F) :
    (T†).MemWeakSchatten p ↔ T.MemWeakSchatten p := by simp [memWeakSchatten_iff]

@[simp] theorem limsupWeakSchattenENorm_adjoint (p : ℝ) (T : E →L[𝕜] F) :
    (T†).limsupWeakSchattenENorm p = T.limsupWeakSchattenENorm p := by
  simp only [limsupWeakSchattenENorm_def, singularValue_adjoint]

@[simp] theorem liminfWeakSchattenENorm_adjoint (p : ℝ) (T : E →L[𝕜] F) :
    (T†).liminfWeakSchattenENorm p = T.liminfWeakSchattenENorm p := by
  simp only [liminfWeakSchattenENorm_def, singularValue_adjoint]

@[simp] theorem weakSchattenENorm_modulus (p : ℝ) (T : E →L[𝕜] F) :
    T.modulus.weakSchattenENorm p = T.weakSchattenENorm p := by
  simp only [weakSchattenENorm_def, singularValue_modulus]

@[simp] theorem limsupWeakSchattenENorm_modulus (p : ℝ) (T : E →L[𝕜] F) :
    T.modulus.limsupWeakSchattenENorm p = T.limsupWeakSchattenENorm p := by
  simp only [limsupWeakSchattenENorm_def, singularValue_modulus]

@[simp] theorem liminfWeakSchattenENorm_modulus (p : ℝ) (T : E →L[𝕜] F) :
    T.modulus.liminfWeakSchattenENorm p = T.liminfWeakSchattenENorm p := by
  simp only [liminfWeakSchattenENorm_def, singularValue_modulus]

/-- **Gram weak Schatten identity:** `‖T† ∘L T‖_{p/2,∞} = ‖T‖_{p,∞}²` for `p > 0`. -/
theorem weakSchattenENorm_adjoint_comp_self {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    (T† ∘L T).weakSchattenENorm (p / 2) = T.weakSchattenENorm p ^ 2 := by
  rw [weakSchattenENorm_of_pos (half_pos hp), weakSchattenENorm_of_pos hp, ← ENNReal.rpow_two,
    (ENNReal.monotone_rpow_of_nonneg (z := (2 : ℝ)) (by norm_num)).map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (by simp)]
  congr 1; ext n
  rw [singularValue_adjoint_comp_self, ENNReal.coe_pow, ← ENNReal.rpow_two,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
  congr 2; ring

theorem weakSchattenENorm_self_comp_adjoint {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    (T ∘L T†).weakSchattenENorm (p / 2) = T.weakSchattenENorm p ^ 2 := by
  have h := weakSchattenENorm_adjoint_comp_self hp (T†)
  rwa [adjoint_adjoint, weakSchattenENorm_adjoint] at h

/-- **Gram upper asymptotic identity:** `Λ_{p/2}(T† T) = Λ_p(T)²` for `p > 0`. -/
theorem limsupWeakSchattenENorm_adjoint_comp_self {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    (T† ∘L T).limsupWeakSchattenENorm (p / 2) = T.limsupWeakSchattenENorm p ^ 2 := by
  rw [limsupWeakSchattenENorm_of_pos (half_pos hp), limsupWeakSchattenENorm_of_pos hp,
    ← ENNReal.rpow_two,
    (ENNReal.monotone_rpow_of_nonneg (z := (2 : ℝ)) (by norm_num)).map_limsup_of_continuousAt
      (F := atTop) (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞))
      ENNReal.continuous_rpow_const.continuousAt]
  congr 1; ext n
  rw [Function.comp_apply, singularValue_adjoint_comp_self, ENNReal.coe_pow,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
  congr 2; ring

theorem limsupWeakSchattenENorm_self_comp_adjoint {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    (T ∘L T†).limsupWeakSchattenENorm (p / 2) = T.limsupWeakSchattenENorm p ^ 2 := by
  have h := limsupWeakSchattenENorm_adjoint_comp_self hp (T†)
  rwa [adjoint_adjoint, limsupWeakSchattenENorm_adjoint] at h

/-- **Gram lower asymptotic identity:** `λ_{p/2}(T† T) = λ_p(T)²` for `p > 0`. -/
theorem liminfWeakSchattenENorm_adjoint_comp_self {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    (T† ∘L T).liminfWeakSchattenENorm (p / 2) = T.liminfWeakSchattenENorm p ^ 2 := by
  rw [liminfWeakSchattenENorm_of_pos (half_pos hp), liminfWeakSchattenENorm_of_pos hp,
    ← ENNReal.rpow_two,
    (ENNReal.monotone_rpow_of_nonneg (z := (2 : ℝ)) (by norm_num)).map_liminf_of_continuousAt
      (F := atTop) (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞))
      ENNReal.continuous_rpow_const.continuousAt]
  congr 1; ext n
  rw [Function.comp_apply, singularValue_adjoint_comp_self, ENNReal.coe_pow,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
  congr 2; ring

theorem liminfWeakSchattenENorm_self_comp_adjoint {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    (T ∘L T†).liminfWeakSchattenENorm (p / 2) = T.liminfWeakSchattenENorm p ^ 2 := by
  have h := liminfWeakSchattenENorm_adjoint_comp_self hp (T†)
  rwa [adjoint_adjoint, liminfWeakSchattenENorm_adjoint] at h
end HilbertSymmetries

end ContinuousLinearMap
