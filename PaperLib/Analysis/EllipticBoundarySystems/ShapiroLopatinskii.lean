module

public import TauCeti.Analysis.ODE.Linear

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# First-Order Boundary ODE Symbols and the Shapiro–Lopatinskii Condition

Linear ODE operator theory on $[0, \infty)$ for elliptic boundary-value systems: spectral
hyperbolicity, generator invariance of `TauCeti`'s `stableSubspace` and `unstableSubspace`, root
balance, canonical Riesz projectors with exponential dichotomy estimates and `List.TFAE`
characterizations, the Shapiro–Lopatinskii covering condition with boundary solution equivalences,
second-order companion systems, and planar Dirac half-plane frequency-sign separation.

## Main declarations
- `ContinuousLinearMap.IsSpectrallyHyperbolic`, `ContinuousLinearMap.IsBalancedHyperbolic`,
  `ContinuousLinearMap.apply_mem_stableSubspace`, `ContinuousLinearMap.apply_mem_unstableSubspace`
- `ContinuousLinearMap.IsSpectrallyHyperbolic.stableProj`,
  `ContinuousLinearMap.IsSpectrallyHyperbolic.exists_exponential_bounds_stableProj`,
  `ContinuousLinearMap.IsSpectrallyHyperbolic.mem_stableSubspace_tfae`
- `ContinuousLinearMap.SatisfiesShapiroLopatinskii`,
  `ContinuousLinearMap.IsSpectrallyHyperbolic.satisfiesShapiroLopatinskii_tfae`,
  `ContinuousLinearMap.SatisfiesShapiroLopatinskii.boundarySolutionEquiv`
- `ContinuousLinearMap.companionOp`, `ContinuousLinearMap.companionRootEquiv`,
  `ContinuousLinearMap.diracHalfPlaneOp`, `ContinuousLinearMap.diagBoundaryTrace`
-/

@[expose] public section

open Filter NormedSpace Polynomial Set Topology
open scoped NNReal
namespace ContinuousLinearMap
/-! ### Part 1: Generator invariance and intertwining of linear flows -/
section CompleteSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma exp_smul_intertwine_apply (L : E →L[ℝ] F) (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (hL : L ∘L A = B ∘L L) (t : ℝ) (x : E) : L (exp (t • A) x) = exp (t • B) (L x) := by
  have hpow (T : E →L[ℝ] E) (S : F →L[ℝ] F) (hTS : L ∘L T = S ∘L L) (n : ℕ) :
      L ((T ^ n) x) = (S ^ n) (L x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := DFunLike.congr_fun hTS ((T ^ n) x)
      simp only [comp_apply] at h1
      rw [pow_succ', mul_apply_eq_comp, h1, ih, pow_succ', mul_apply_eq_comp]
  have hsmul : L ∘L (t • A) = (t • B) ∘L L := ext fun v ↦ by
    simpa [comp_apply, _root_.smul_apply, map_smul] using congrArg (t • ·) (DFunLike.congr_fun hL v)
  have hop := ((exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL (.apply ℝ E x)).mapL L
  have hop2 := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).mapL (.apply ℝ F (L x))
  have hfun : (fun n : ℕ ↦ L (apply ℝ E x ((n.factorial : ℝ)⁻¹ • (t • A) ^ n))) =
      fun n : ℕ ↦ apply ℝ F (L x) ((n.factorial : ℝ)⁻¹ • (t • B) ^ n) :=
    funext fun n ↦ by simp [hpow (t • A) (t • B) hsmul n]
  simpa using (hfun ▸ hop).unique hop2

/-- The stable subspace `A.stableSubspace` of a bounded operator `A` is invariant under `A`. -/
theorem apply_mem_stableSubspace {A : E →L[ℝ] E} {v : E} (hv : v ∈ A.stableSubspace) :
    A v ∈ A.stableSubspace := by
  rw [mem_stableSubspace] at hv ⊢
  simp_rw [fun t : ℝ ↦ (exp_smul_intertwine_apply A A A rfl t v).symm]
  simpa [Function.comp_def] using (A.continuous.tendsto 0).comp hv

/-- The unstable subspace `A.unstableSubspace` of a bounded operator `A` is invariant under `A`. -/
theorem apply_mem_unstableSubspace {A : E →L[ℝ] E} {v : E} (hv : v ∈ A.unstableSubspace) :
    A v ∈ A.unstableSubspace := by
  rw [← stableSubspace_neg] at hv ⊢
  simpa using neg_mem (apply_mem_stableSubspace hv)

private lemma mem_stableSubspace_prodMap_iff {A₁ : E →L[ℝ] E} {A₂ : F →L[ℝ] F} {p : E × F} :
    p ∈ (A₁.prodMap A₂).stableSubspace ↔ p.1 ∈ A₁.stableSubspace ∧ p.2 ∈ A₂.stableSubspace := by
  have hexp (t : ℝ) : exp (t • A₁.prodMap A₂) p = (exp (t • A₁) p.1, exp (t • A₂) p.2) :=
    Prod.ext (exp_smul_intertwine_apply (.fst ℝ E F) (A₁.prodMap A₂) A₁ (by ext x <;> simp) t p)
      (exp_smul_intertwine_apply (.snd ℝ E F) (A₁.prodMap A₂) A₂ (by ext x <;> simp) t p)
  rw [mem_stableSubspace, mem_stableSubspace, mem_stableSubspace]; simp_rw [hexp]
  exact Prod.tendsto_iff _ _

private lemma mem_stableSubspace_conj_iff (e : E ≃L[ℝ] F) (A : E →L[ℝ] E) (y : F) :
    y ∈ (e.toContinuousLinearMap ∘L A ∘L e.symm.toContinuousLinearMap).stableSubspace ↔
      e.symm y ∈ A.stableSubspace := by
  set B : F →L[ℝ] F := e.toContinuousLinearMap ∘L A ∘L e.symm.toContinuousLinearMap
  have hinter : e.toContinuousLinearMap ∘L A = B ∘L e.toContinuousLinearMap := by ext x; simp [B]
  have hflow (t : ℝ) : exp (t • B) y = e (exp (t • A) (e.symm y)) := by
    simpa using (exp_smul_intertwine_apply e.toContinuousLinearMap A B hinter t (e.symm y)).symm
  rw [mem_stableSubspace, mem_stableSubspace]; simp_rw [hflow]
  exact ⟨fun hy ↦ by simpa [Function.comp_def] using (e.symm.continuous.tendsto (0 : F)).comp hy,
    fun hx ↦ by simpa [Function.comp_def] using (e.continuous.tendsto (0 : E)).comp hx⟩
end CompleteSpace
/-! ### Part 2: Spectral hyperbolicity, root balance, and canonical Riesz projectors -/
section SpectralHyperbolicity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)

private lemma isBijective_subgraph {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (S : Submodule ℝ (V × V)) (hS : ∀ w : V × V, w ∈ S ↔ w.2 = L w.1) :
    Nonempty (V ≃ₗ[ℝ] S) :=
  ⟨LinearEquiv.ofBijective ((LinearMap.id.prod L).codRestrict S fun _ ↦ (hS _).mpr rfl)
    ⟨fun _ _ h ↦ congrArg (fun u ↦ u.val.1) h,
      fun ⟨w, hw⟩ ↦ ⟨w.1, Subtype.ext (Prod.ext rfl ((hS w).mp hw).symm)⟩⟩⟩

/-- A bounded linear operator `A` on a finite-dimensional real normed space is **spectrally
hyperbolic** if its characteristic polynomial has no complex roots on the imaginary axis. -/
def IsSpectrallyHyperbolic (A : E →L[ℝ] E) : Prop :=
  ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0

/-- Definitional expansion of `ContinuousLinearMap.IsSpectrallyHyperbolic`. -/
theorem isSpectrallyHyperbolic_def (A : E →L[ℝ] E) :
    A.IsSpectrallyHyperbolic = ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0 := rfl

/-- Equivalence characterization of `ContinuousLinearMap.IsSpectrallyHyperbolic`. -/
@[grind =]
theorem isSpectrallyHyperbolic_iff {A : E →L[ℝ] E} :
    A.IsSpectrallyHyperbolic ↔ ∀ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0 := Iff.rfl

private lemma aeval_neg_eq_zero_of_charpoly_neg {A : E →L[ℝ] E} {z : ℂ}
    (hz : aeval z ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0) :
    aeval (-z) (A : E →ₗ[ℝ] E).charpoly = 0 := by
  have hchar := LinearMap.charpoly_neg (A : E →ₗ[ℝ] E)
  change ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = _ at hchar
  rw [hchar, map_mul, map_pow, map_neg, map_one, aeval_comp, map_neg, aeval_X, mul_eq_zero] at hz
  exact hz.resolve_left (pow_ne_zero _ (by norm_num))

/-- Negating an operator preserves spectral hyperbolicity. -/
theorem IsSpectrallyHyperbolic.neg {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) :
    (-A).IsSpectrallyHyperbolic := fun z hz ↦ by
  simpa using hA (-z) (aeval_neg_eq_zero_of_charpoly_neg hz)

/-- `-A` is spectrally hyperbolic if and only if `A` is spectrally hyperbolic. -/
@[simp]
theorem isSpectrallyHyperbolic_neg_iff {A : E →L[ℝ] E} :
    (-A).IsSpectrallyHyperbolic ↔ A.IsSpectrallyHyperbolic :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsSpectrallyHyperbolic.neg⟩

/-- Every spectrally hyperbolic operator on a finite-dimensional real normed space is invertible. -/
theorem IsSpectrallyHyperbolic.isUnit {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) : IsUnit A := by
  have hker : LinearMap.ker (A : E →ₗ[ℝ] E) = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
    by_contra hv0
    have heig : Module.End.HasEigenvalue (A : E →ₗ[ℝ] E) 0 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hv), hv0⟩
    have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ 0).mp heig
    have haeval : aeval (0 : ℂ) (A : E →ₗ[ℝ] E).charpoly = 0 := by
      rw [show (0 : ℂ) = algebraMap ℝ ℂ 0 by simp, aeval_algebraMap_apply_eq_algebraMap_eval,
        Polynomial.IsRoot.def.mp hroot, map_zero]
    exact hA 0 haeval Complex.zero_re
  exact isUnit_iff_bijective.mpr ⟨LinearMap.ker_eq_bot.mp hker,
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)⟩

/-- Over `ℝ`, spectral hyperbolicity is equivalent to the absence of nonzero real rotating pairs
`A v = -ω • w`, `A w = ω • v`. -/
theorem isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero {A : E →L[ℝ] E} :
    A.IsSpectrallyHyperbolic ↔
      ∀ (ω : ℝ) (v w : E), A v = -ω • w → A w = ω • v → v = 0 ∧ w = 0 := by
  let e := (TauCeti.tensorEquivComplexification E).symm
  let Ac : Module.End ℂ (TauCeti.Complexification E) := A.complexify.toLinearMap
  have hconj : e.conj Ac = (A : E →ₗ[ℝ] E).baseChange ℂ := by
    ext z
    apply (TauCeti.tensorEquivComplexification E).injective
    simp [e, Ac, LinearEquiv.conj_apply]
  have hchar (z : ℂ) : aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ↔ Ac.HasEigenvalue z := by
    have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
      (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
      Module.Finite.of_restrictScalars_finite ℝ ℂ _
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← LinearEquiv.charpoly_conj e, hconj,
      LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  rw [isSpectrallyHyperbolic_iff]
  refine ⟨fun hA ω v w hv hw ↦ ?_, fun hrot z hz hre ↦ ?_⟩
  · by_contra hnot
    let u : TauCeti.Complexification E := ⟨v, w⟩
    have hu0 : u ≠ 0 := fun hu ↦ hnot ⟨by simpa [u] using congrArg TauCeti.Complexification.re hu,
      by simpa [u] using congrArg TauCeti.Complexification.im hu⟩
    have hAu : Ac u = (Complex.I * (ω : ℂ)) • u := by ext <;> simp [Ac, u, hv, hw, neg_smul]
    exact hA (Complex.I * (ω : ℂ)) ((hchar _).mpr
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAu, hu0⟩))
      (by simp)
  · obtain ⟨u, hu⟩ := ((hchar z).mp hz).exists_hasEigenvector
    have hAu : Ac u = z • u := Module.End.mem_eigenspace_iff.mp hu.1
    have h1 := congrArg TauCeti.Complexification.re hAu
    have h2 := congrArg TauCeti.Complexification.im hAu
    simp only [Ac, ContinuousLinearMap.coe_coe, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.smul_im, hre, zero_smul, zero_sub, add_zero] at h1 h2
    obtain ⟨hr, hi⟩ := hrot z.im u.re u.im (by simpa [neg_smul] using h1) h2
    exact hu.2 (TauCeti.Complexification.ext hr hi)

/-- A bounded linear operator `A` on a finite-dimensional real normed space is **balanced** if it
is spectrally hyperbolic and `A.stableSubspace` is linearly isomorphic to `A.unstableSubspace`. -/
def IsBalancedHyperbolic (A : E →L[ℝ] E) : Prop :=
  A.IsSpectrallyHyperbolic ∧ Nonempty (A.stableSubspace ≃ₗ[ℝ] A.unstableSubspace)

/-- Definitional expansion of `ContinuousLinearMap.IsBalancedHyperbolic`. -/
theorem isBalancedHyperbolic_def (A : E →L[ℝ] E) :
    A.IsBalancedHyperbolic =
      (A.IsSpectrallyHyperbolic ∧ Nonempty (A.stableSubspace ≃ₗ[ℝ] A.unstableSubspace)) := rfl

/-- Equivalence characterization of `ContinuousLinearMap.IsBalancedHyperbolic`. -/
@[grind =]
theorem isBalancedHyperbolic_iff {A : E →L[ℝ] E} :
    A.IsBalancedHyperbolic ↔
      A.IsSpectrallyHyperbolic ∧ Nonempty (A.stableSubspace ≃ₗ[ℝ] A.unstableSubspace) := Iff.rfl

/-- Every balanced hyperbolic operator is spectrally hyperbolic. -/
theorem IsBalancedHyperbolic.isSpectrallyHyperbolic {A : E →L[ℝ] E}
    (hA : A.IsBalancedHyperbolic) : A.IsSpectrallyHyperbolic := hA.1

/-- `A.IsBalancedHyperbolic` holds if and only if `A` is spectrally hyperbolic and its stable and
unstable subspaces have equal `ℝ`-dimension. -/
theorem isBalancedHyperbolic_iff_finrank_eq {A : E →L[ℝ] E} :
    A.IsBalancedHyperbolic ↔ A.IsSpectrallyHyperbolic ∧
      Module.finrank ℝ A.stableSubspace = Module.finrank ℝ A.unstableSubspace :=
  and_congr_right' FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq

/-- Negating an operator preserves balanced spectral hyperbolicity. -/
theorem IsBalancedHyperbolic.neg {A : E →L[ℝ] E} (hA : A.IsBalancedHyperbolic) :
    (-A).IsBalancedHyperbolic := by
  rcases hA with ⟨hspec, ⟨e⟩⟩
  exact ⟨hspec.neg, by rw [stableSubspace_neg, unstableSubspace_neg]; exact ⟨e.symm⟩⟩

/-- `-A` is balanced hyperbolic if and only if `A` is balanced hyperbolic. -/
@[simp]
theorem isBalancedHyperbolic_neg_iff {A : E →L[ℝ] E} :
    (-A).IsBalancedHyperbolic ↔ A.IsBalancedHyperbolic :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsBalancedHyperbolic.neg⟩

private lemma bounded_forward_orbit_of_mem_stableSubspace {B : E →L[ℝ] E} {v : E}
    (hv : v ∈ B.stableSubspace) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • B) v‖ ≤ M := by
  rw [mem_stableSubspace] at hv
  obtain ⟨T, hT⟩ := eventually_atTop.mp <| show ∀ᶠ t : ℝ in atTop, ‖exp (t • B) v‖ < 1 by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hv).eventually (gt_mem_nhds zero_lt_one)
  have hcont : Continuous fun t : ℝ ↦ ‖exp (t • B) v‖ :=
    ((differentiable_exp_smul_const ℝ B).continuous.clm_apply continuous_const).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (max M₀ 1) 0, le_max_right _ _, fun t ht ↦ ?_⟩
  rcases le_or_gt t (max T 0) with htT | htT
  · have h := hM₀ t ⟨ht, htT⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_left M₀ 1).trans (le_max_left _ 0))
  · exact ((hT t ((le_max_left T 0).trans htT.le)).le).trans
      ((le_max_right M₀ 1).trans (le_max_left _ 0))

private lemma dichotomy_idempotent_eq_self_of_bounded {B Q : E →L[ℝ] E} (hQ : IsIdempotentElem Q)
    (hBQ : Commute B Q) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - Q v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {v : E} (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • B) v‖ ≤ M) : Q v = v := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  obtain ⟨M, _, hM⟩ := hbdd
  set w : E := v - Q v
  have hQw : Q w = 0 := by
    have hQQ : Q (Q v) = Q v := DFunLike.congr_fun hQ.eq v; simp [w, hQQ]
  have hle (t : ℝ) (ht : 0 ≤ t) :
      ‖w‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * (M + (K : ℝ) * ‖v‖) := by
    set z : E := exp (t • B) w
    have hQz : Q z = 0 := by
      have h1 := DFunLike.congr_fun ((hBQ.smul_left t).exp_left).eq w
      simp only [mul_apply_eq_comp] at h1; rw [← h1, hQw, map_zero]
    have hzw : exp ((-t) • B) (z - Q z) = w := by
      rw [hQz, sub_zero]; simpa [z, neg_add_cancel] using (B.exp_add_smul_apply (-t) t w).symm
    have hbw := hu (-t) (neg_nonpos.mpr ht) z
    rw [hzw, show (α : ℝ) * (-t) = -(α : ℝ) * t by ring] at hbw
    have hexp1 : Real.exp (-(α : ℝ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ α by positivity])
    have h2' : ‖exp (t • B) (Q v)‖ ≤ (K : ℝ) * ‖v‖ := (hs t ht v).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ K by positivity]) (norm_nonneg v))
    have hzv : ‖z‖ ≤ M + (K : ℝ) * ‖v‖ :=
      ((show z = exp (t • B) v - exp (t • B) (Q v) by simp [z, w, map_sub]) ▸
        norm_sub_le _ _).trans (add_le_add (hM t ht) h2')
    exact hbw.trans (mul_le_mul_of_nonneg_left hzv (by positivity))
  have hrhs : Tendsto (fun t : ℝ ↦ (K : ℝ) * Real.exp (-(α : ℝ) * t) * (M + (K : ℝ) * ‖v‖))
      atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_mul_atTop (by exact_mod_cast hα)).const_mul (K : ℝ)).mul_const _
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hrhs ((eventually_ge_atTop (0 : ℝ)).mono hle)))).symm

private lemma exists_dichotomy_idempotent {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute A P ∧ P.range = A.stableSubspace ∧
      P.ker = A.unstableSubspace ∧
      (∀ v : E, (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) v‖ ≤ M) → P v = v) ∧
      ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  obtain ⟨P, hP, hAP, K, α, hK, hα, hs, hu⟩ := A.exists_projection_exponential_bounds_of_charpoly hA
  have hexp_zero := tendsto_exp_neg_mul_atTop (α := (α : ℝ)) (by exact_mod_cast hα)
  have hrange : P.range = A.stableSubspace := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨v, dichotomy_idempotent_eq_self_of_bounded hP hAP hα hs hu
      (bounded_forward_orbit_of_mem_stableSubspace hv)⟩⟩
    rintro ⟨u, rfl⟩
    have hPP : P (P u) = P u := DFunLike.congr_fun hP.eq u
    rw [coe_coe, mem_stableSubspace]
    refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      (by simpa using (hexp_zero.const_mul (K : ℝ)).mul_const ‖P u‖)
    simpa [hPP] using hs t ht (P u)
  have hsQ (t : ℝ) (ht : 0 ≤ t) (v : E) :
      ‖exp (t • -A) ((1 - P) v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ := by
    rw [smul_neg, ← neg_smul, show -(α : ℝ) * t = (α : ℝ) * (-t) by ring]
    simpa [sub_apply] using hu (-t) (neg_nonpos.mpr ht) v
  have huQ (t : ℝ) (ht : t ≤ 0) (v : E) :
      ‖exp (t • -A) (v - (1 - P) v)‖ ≤ K * Real.exp (α * t) * ‖v‖ := by
    rw [smul_neg, ← neg_smul, show (α : ℝ) * t = -(α : ℝ) * (-t) by ring]
    simpa [sub_apply] using hs (-t) (neg_nonneg.mpr ht) v
  have hker : P.ker = A.unstableSubspace := by
    rw [← stableSubspace_neg]; ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · rw [mem_stableSubspace]
      refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
        (by simpa using (hexp_zero.const_mul (K : ℝ)).mul_const ‖v‖)
      have hPv : P v = 0 := LinearMap.mem_ker.mp hv
      simpa [sub_apply, hPv] using hsQ t ht v
    · have hQv := dichotomy_idempotent_eq_self_of_bounded hP.one_sub
        (((Commute.one_right A).sub_right hAP).neg_left) hα hsQ huQ
        (bounded_forward_orbit_of_mem_stableSubspace hv)
      rw [sub_apply, one_apply_eq_self, sub_eq_self] at hQv
      exact LinearMap.mem_ker.mpr hQv
  exact ⟨P, hP, hAP, hrange, hker,
    fun v hbdd ↦ dichotomy_idempotent_eq_self_of_bounded hP hAP hα hs hu hbdd,
    (K : ℝ), (α : ℝ), by exact_mod_cast hK, by exact_mod_cast hα, hs, hu⟩

/-- If `A` is spectrally hyperbolic, its stable and unstable subspaces are topological complements
in `E`. -/
theorem IsSpectrallyHyperbolic.isTopCompl_stableSubspace_unstableSubspace {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) : Submodule.IsTopCompl A.stableSubspace A.unstableSubspace := by
  obtain ⟨P, hP, _, hrange, hker, _, _⟩ := exists_dichotomy_idempotent hA
  exact hrange ▸ hker ▸ IsIdempotentElem.isTopCompl hP

/-- If `A` is spectrally hyperbolic, `E` decomposes as `A.stableSubspace ⊕ A.unstableSubspace`. -/
theorem IsSpectrallyHyperbolic.isCompl_stableSubspace_unstableSubspace {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) : IsCompl A.stableSubspace A.unstableSubspace :=
  hA.isTopCompl_stableSubspace_unstableSubspace.isCompl

/-- For spectrally hyperbolic `A`, `finrank A.stableSubspace + finrank A.unstableSubspace` equals
`finrank E`. -/
theorem IsSpectrallyHyperbolic.finrank_stableSubspace_add_finrank_unstableSubspace {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) :
    Module.finrank ℝ A.stableSubspace + Module.finrank ℝ A.unstableSubspace =
      Module.finrank ℝ E :=
  Submodule.finrank_add_eq_of_isCompl hA.isCompl_stableSubspace_unstableSubspace

/-- If `A` is balanced spectrally hyperbolic, `finrank E = 2 * finrank A.stableSubspace`. -/
theorem IsBalancedHyperbolic.finrank_eq_two_mul_finrank_stableSubspace {A : E →L[ℝ] E}
    (hA : A.IsBalancedHyperbolic) : Module.finrank ℝ E = 2 * Module.finrank ℝ A.stableSubspace := by
  obtain ⟨hspec, hfin⟩ := isBalancedHyperbolic_iff_finrank_eq.mp hA
  have hsum := hspec.finrank_stableSubspace_add_finrank_unstableSubspace; omega

/-- The **canonical stable Riesz projector** `P_A^s : E →L[ℝ] E` of a spectrally hyperbolic
operator `A`, projecting onto `A.stableSubspace` along `A.unstableSubspace`. -/
noncomputable def IsSpectrallyHyperbolic.stableProj {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) : E →L[ℝ] E :=
  A.stableSubspace.projectionL A.unstableSubspace hA.isTopCompl_stableSubspace_unstableSubspace

/-- Definitional expansion of `IsSpectrallyHyperbolic.stableProj`. -/
theorem IsSpectrallyHyperbolic.stableProj_def {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) :
    hA.stableProj = A.stableSubspace.projectionL A.unstableSubspace
      hA.isTopCompl_stableSubspace_unstableSubspace := rfl

/-- The canonical stable Riesz projector `hA.stableProj` is idempotent. -/
@[simp]
theorem IsSpectrallyHyperbolic.isIdempotentElem_stableProj {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) : IsIdempotentElem hA.stableProj :=
  Submodule.isIdempotentElem_projectionL _

/-- The range of `hA.stableProj` is `A.stableSubspace`. -/
@[simp]
theorem IsSpectrallyHyperbolic.range_stableProj {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) :
    LinearMap.range hA.stableProj.toLinearMap = A.stableSubspace := Submodule.range_projectionL _

/-- The kernel of `hA.stableProj` is `A.unstableSubspace`. -/
@[simp]
theorem IsSpectrallyHyperbolic.ker_stableProj {A : E →L[ℝ] E} (hA : A.IsSpectrallyHyperbolic) :
    LinearMap.ker hA.stableProj.toLinearMap = A.unstableSubspace := Submodule.ker_projectionL _

/-- Every projected vector `hA.stableProj v` belongs to `A.stableSubspace`. -/
theorem IsSpectrallyHyperbolic.stableProj_apply_mem {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) (v : E) : hA.stableProj v ∈ A.stableSubspace :=
  Submodule.projectionL_apply_mem _ v

/-- A vector `v` is fixed by `hA.stableProj` if and only if `v ∈ A.stableSubspace`. -/
@[simp]
theorem IsSpectrallyHyperbolic.stableProj_apply_eq_self_iff {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {v : E} : hA.stableProj v = v ↔ v ∈ A.stableSubspace :=
  Submodule.projectionL_eq_self_iff _ v

/-- A vector `v` is annihilated by `hA.stableProj` if and only if `v ∈ A.unstableSubspace`. -/
@[simp]
theorem IsSpectrallyHyperbolic.stableProj_apply_eq_zero_iff {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {v : E} : hA.stableProj v = 0 ↔ v ∈ A.unstableSubspace :=
  Submodule.projectionL_apply_eq_zero_iff _

/-- Uniqueness of the stable Riesz projector: any continuous idempotent on `E` with range
`A.stableSubspace` and kernel `A.unstableSubspace` equals `hA.stableProj`. -/
theorem IsSpectrallyHyperbolic.eq_stableProj_of_isIdempotentElem {A Q : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) (hQ : IsIdempotentElem Q)
    (hrange : LinearMap.range Q.toLinearMap = A.stableSubspace)
    (hker : LinearMap.ker Q.toLinearMap = A.unstableSubspace) : Q = hA.stableProj :=
  IsIdempotentElem.ext hQ hA.isIdempotentElem_stableProj
    ⟨hrange.trans (IsSpectrallyHyperbolic.range_stableProj hA).symm,
      hker.trans (IsSpectrallyHyperbolic.ker_stableProj hA).symm⟩

/-- The canonical stable Riesz projector commutes with its generator `A`. -/
theorem IsSpectrallyHyperbolic.commute_stableProj {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) : Commute A hA.stableProj := by
  apply Commute.symm
  rw [IsIdempotentElem.commute_iff hA.isIdempotentElem_stableProj]
  change LinearMap.range hA.stableProj.toLinearMap ∈ Module.End.invtSubmodule A.toLinearMap ∧
    LinearMap.ker hA.stableProj.toLinearMap ∈ Module.End.invtSubmodule A.toLinearMap
  rw [IsSpectrallyHyperbolic.range_stableProj hA, IsSpectrallyHyperbolic.ker_stableProj hA]
  exact ⟨fun _ hv ↦ apply_mem_stableSubspace hv, fun _ hv ↦ apply_mem_unstableSubspace hv⟩

/-- Negating the generator replaces the canonical stable Riesz projector `P_A^s` by `1 - P_A^s`. -/
@[simp]
theorem IsSpectrallyHyperbolic.stableProj_neg {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) : hA.neg.stableProj = 1 - hA.stableProj := by
  symm
  have hPP (u : E) : hA.stableProj (hA.stableProj u) = hA.stableProj u :=
    DFunLike.congr_fun hA.isIdempotentElem_stableProj.eq u
  refine IsSpectrallyHyperbolic.eq_stableProj_of_isIdempotentElem hA.neg
    hA.isIdempotentElem_stableProj.one_sub ?_ ?_
  · rw [stableSubspace_neg, ← IsSpectrallyHyperbolic.ker_stableProj hA]; ext v
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ LinearMap.mem_ker.mpr (by simp [hPP u]),
      fun hv ↦ ⟨v, by simp [LinearMap.mem_ker.mp hv]⟩⟩
  · rw [unstableSubspace_neg, ← IsSpectrallyHyperbolic.range_stableProj hA]; ext v
    refine ⟨fun hv ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ LinearMap.mem_ker.mpr (by simp [hPP u])⟩
    have h0 : (1 - hA.stableProj) v = 0 := LinearMap.mem_ker.mp hv
    exact ⟨v, (sub_eq_zero.mp (by simpa [sub_apply] using h0)).symm⟩

/-- Forward and backward exponential dichotomy estimates for `hA.stableProj`. -/
theorem IsSpectrallyHyperbolic.exists_exponential_bounds_stableProj {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (hA.stableProj v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E,
        ‖exp (t • A) (v - hA.stableProj v)‖ ≤ K * Real.exp (α * t) * ‖v‖) := by
  obtain ⟨P, hP, _, hrange, hker, _, K, α, hK, hα, hs, hu⟩ := exists_dichotomy_idempotent hA
  obtain rfl : P = hA.stableProj :=
    IsSpectrallyHyperbolic.eq_stableProj_of_isIdempotentElem hA hP hrange hker
  exact ⟨K, α, hK, hα, hs, hu⟩

/-- Four-way `List.TFAE` characterization of `A.stableSubspace` for spectrally hyperbolic `A`:
asymptotic decay `v ∈ A.stableSubspace`, forward-orbit boundedness, projector fixed point
`hA.stableProj v = v`, and exponential decay on `[0, ∞)`. -/
theorem IsSpectrallyHyperbolic.mem_stableSubspace_tfae {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) (v : E) :
    List.TFAE [
      v ∈ A.stableSubspace,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) v‖ ≤ M,
      hA.stableProj v = v,
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) v‖ ≤ C * Real.exp (-α * t)
    ] := by
  tfae_have 1 → 2 := bounded_forward_orbit_of_mem_stableSubspace
  tfae_have 2 → 3 := fun hbdd ↦ by
    obtain ⟨P, hP, _, hrange, hker, himp, _⟩ := exists_dichotomy_idempotent hA
    rw [← IsSpectrallyHyperbolic.eq_stableProj_of_isIdempotentElem hA hP hrange hker]
    exact himp v hbdd
  tfae_have 3 → 4 := fun hPv ↦ by
    obtain ⟨K, α, hK, hα, hs, _⟩ := hA.exists_exponential_bounds_stableProj
    refine ⟨K * (‖v‖ + 1), α, mul_pos hK (by positivity), hα, fun t ht ↦ ?_⟩
    have h := hs t ht v; rw [hPv] at h
    have h1 : K * Real.exp (-α * t) * ‖v‖ ≤ K * Real.exp (-α * t) * (‖v‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h.trans (h1.trans_eq (by ring))
  tfae_have 4 → 1 := fun ⟨C, α, _, hα, hC⟩ ↦ mem_stableSubspace.mpr <|
    squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono hC)
      (by simpa using (tendsto_exp_neg_mul_atTop hα).const_mul C)
  tfae_finish

/-- For spectrally hyperbolic `A`, `v ∈ A.stableSubspace` iff its forward orbit is bounded. -/
theorem IsSpectrallyHyperbolic.mem_stableSubspace_iff_bounded {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {v : E} :
    v ∈ A.stableSubspace ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) v‖ ≤ M :=
  (hA.mem_stableSubspace_tfae v).out 1 2

/-- For spectrally hyperbolic `A`, `v ∈ A.stableSubspace` iff its forward orbit decays
exponentially on `[0, ∞)`. -/
theorem IsSpectrallyHyperbolic.mem_stableSubspace_iff_exp_decay {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {v : E} :
    v ∈ A.stableSubspace ↔
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • A) v‖ ≤ C * Real.exp (-α * t) :=
  (hA.mem_stableSubspace_tfae v).out 1 4
end SpectralHyperbolicity
/-! ### Part 3: Shapiro–Lopatinskii covering condition and characterizations -/
section ShapiroLopatinskiiDefs
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A pair `(A, B)` with `A : E →L[ℝ] E` and boundary operator `B : E →L[ℝ] G` satisfies the
**Shapiro–Lopatinskii covering condition** if `A` is spectrally hyperbolic and the restriction of
`B` to `A.stableSubspace` is bijective onto `G`. -/
def SatisfiesShapiroLopatinskii (A : E →L[ℝ] E) (B : E →L[ℝ] G) : Prop :=
  A.IsSpectrallyHyperbolic ∧ Function.Bijective (B.domRestrict A.stableSubspace)

/-- Definitional expansion of `ContinuousLinearMap.SatisfiesShapiroLopatinskii`. -/
theorem satisfiesShapiroLopatinskii_def (A : E →L[ℝ] E) (B : E →L[ℝ] G) :
    SatisfiesShapiroLopatinskii A B =
      (A.IsSpectrallyHyperbolic ∧ Function.Bijective (B.domRestrict A.stableSubspace)) := rfl

/-- Equivalence characterization of `ContinuousLinearMap.SatisfiesShapiroLopatinskii`. -/
@[grind =]
theorem satisfiesShapiroLopatinskii_iff {A : E →L[ℝ] E} {B : E →L[ℝ] G} :
    SatisfiesShapiroLopatinskii A B ↔
      A.IsSpectrallyHyperbolic ∧ Function.Bijective (B.domRestrict A.stableSubspace) := Iff.rfl

/-- The Shapiro–Lopatinskii covering condition implies spectral hyperbolicity of `A`. -/
theorem SatisfiesShapiroLopatinskii.isSpectrallyHyperbolic {A : E →L[ℝ] E} {B : E →L[ℝ] G}
    (h : SatisfiesShapiroLopatinskii A B) : A.IsSpectrallyHyperbolic := h.1

/-- Under the Shapiro–Lopatinskii condition, `B` restricts to a bijection `A.stableSubspace → G`. -/
theorem SatisfiesShapiroLopatinskii.bijective_domRestrict {A : E →L[ℝ] E} {B : E →L[ℝ] G}
    (h : SatisfiesShapiroLopatinskii A B) : Function.Bijective (B.domRestrict A.stableSubspace) :=
  h.2

/-- When `(A, B)` satisfies the Shapiro–Lopatinskii condition, the restricted boundary map inverts
to a continuous linear equivalence `G ≃L[ℝ] A.stableSubspace`. -/
noncomputable def SatisfiesShapiroLopatinskii.boundarySolutionEquiv {A : E →L[ℝ] E}
    {B : E →L[ℝ] G} (hSL : SatisfiesShapiroLopatinskii A B) : G ≃L[ℝ] A.stableSubspace :=
  ((LinearEquiv.ofBijective (B.domRestrict A.stableSubspace).toLinearMap
    hSL.bijective_domRestrict).toContinuousLinearEquiv).symm

/-- Applying the boundary operator `B` to `hSL.boundarySolutionEquiv g` recovers `g`. -/
@[simp]
theorem SatisfiesShapiroLopatinskii.boundary_apply_boundarySolutionEquiv {A : E →L[ℝ] E}
    {B : E →L[ℝ] G} (hSL : SatisfiesShapiroLopatinskii A B) (g : G) :
    B (hSL.boundarySolutionEquiv g : E) = g :=
  (LinearEquiv.ofBijective (B.domRestrict A.stableSubspace).toLinearMap
    hSL.bijective_domRestrict).apply_symm_apply g

/-- Applying `hSL.boundarySolutionEquiv` to the boundary value `B v` of `v ∈ A.stableSubspace`
recovers `v`. -/
@[simp]
theorem SatisfiesShapiroLopatinskii.boundarySolutionEquiv_apply_boundary {A : E →L[ℝ] E}
    {B : E →L[ℝ] G} (hSL : SatisfiesShapiroLopatinskii A B) (v : A.stableSubspace) :
    hSL.boundarySolutionEquiv (B v) = v :=
  (LinearEquiv.ofBijective (B.domRestrict A.stableSubspace).toLinearMap
    hSL.bijective_domRestrict).symm_apply_apply v

/-- Under the Shapiro–Lopatinskii condition, `A.stableSubspace` and `G` have equal `ℝ`-dimension. -/
theorem SatisfiesShapiroLopatinskii.finrank_stableSubspace_eq {A : E →L[ℝ] E} {B : E →L[ℝ] G}
    (hSL : SatisfiesShapiroLopatinskii A B) :
    Module.finrank ℝ A.stableSubspace = Module.finrank ℝ G :=
  hSL.boundarySolutionEquiv.toLinearEquiv.symm.finrank_eq
end ShapiroLopatinskiiDefs
section ShapiroLopatinskii
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Four-way `List.TFAE` characterization of the Shapiro–Lopatinskii condition for spectrally
hyperbolic `A : E →L[ℝ] E` and boundary map `B : E →L[ℝ] G`: covering bijection, unique stable
boundary solvability, dimension balance with trivial stable kernel intersection, and algebraic
complementation `IsCompl A.stableSubspace (LinearMap.ker B.toLinearMap)`. -/
theorem IsSpectrallyHyperbolic.satisfiesShapiroLopatinskii_tfae {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) (B : E →L[ℝ] G) :
    List.TFAE [
      SatisfiesShapiroLopatinskii A B,
      ∀ g : G, ∃! v : E, v ∈ A.stableSubspace ∧ B v = g,
      Function.Surjective B ∧ Module.finrank ℝ A.stableSubspace = Module.finrank ℝ G ∧
        A.stableSubspace ⊓ LinearMap.ker B.toLinearMap = ⊥,
      Function.Surjective B ∧ IsCompl A.stableSubspace (LinearMap.ker B.toLinearMap)
    ] := by
  tfae_have 1 → 2 := fun ⟨_, hbij⟩ g ↦
    let ⟨⟨v, hv⟩, hvg, huniq⟩ := hbij.existsUnique g
    ⟨v, ⟨hv, hvg⟩, fun w ⟨hw, hwg⟩ ↦ congrArg Subtype.val (huniq ⟨w, hw⟩ hwg)⟩
  tfae_have 2 → 1 := fun hex ↦ ⟨hA,
    (Function.bijective_iff_existsUnique (B.domRestrict A.stableSubspace)).mpr fun g ↦
      let ⟨v, ⟨hv, hvg⟩, huniq⟩ := hex g
      ⟨⟨v, hv⟩, hvg, fun ⟨w, hw⟩ hwg ↦ Subtype.ext (huniq w ⟨hw, hwg⟩)⟩⟩
  tfae_have 1 → 3 := fun ⟨_, hbij⟩ ↦
    ⟨fun g ↦ let ⟨u, hu⟩ := hbij.2 g; ⟨u.val, hu⟩,
      (LinearEquiv.ofBijective (B.domRestrict A.stableSubspace).toLinearMap hbij).finrank_eq,
      (Submodule.eq_bot_iff _).mpr fun v ⟨hv, hBv⟩ ↦ congrArg Subtype.val <| hbij.1
        (show (B.domRestrict A.stableSubspace) ⟨v, hv⟩ = (B.domRestrict A.stableSubspace) 0 by
          simpa using LinearMap.mem_ker.mp hBv)⟩
  tfae_have 3 → 4 := by
    rintro ⟨hsurj, hfin, hinf⟩
    have hinj : Function.Injective (B.domRestrict A.stableSubspace).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ hBv; ext
      have hmem : v ∈ A.stableSubspace ⊓ LinearMap.ker B.toLinearMap :=
        ⟨hv, LinearMap.mem_ker.mpr hBv⟩
      rwa [hinf, Submodule.mem_bot] at hmem
    have hsurj_res := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
    refine ⟨hsurj, disjoint_iff.mpr hinf, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    obtain ⟨u, hu⟩ := hsurj_res (B x)
    have hker : x - u.val ∈ LinearMap.ker B.toLinearMap := by
      change B (x - u.val) = 0; rw [map_sub, show B u.val = B x from hu, sub_self]
    exact add_sub_cancel u.val x ▸ Submodule.add_mem_sup u.property hker
  tfae_have 4 → 1 := by
    rintro ⟨hsurj, hcompl⟩
    refine ⟨hA, fun u₁ u₂ hB ↦ ?_, fun g ↦ ?_⟩
    · ext
      have hsub : (u₁ : E) - u₂ ∈ A.stableSubspace ⊓ LinearMap.ker B.toLinearMap :=
        ⟨sub_mem u₁.property u₂.property, LinearMap.mem_ker.mpr
          (show B (u₁.val - u₂.val) = 0 by rw [map_sub, show B u₁.val =
            B u₂.val from hB, sub_self])⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hsub; exact sub_eq_zero.mp hsub
    · obtain ⟨x, rfl⟩ := hsurj g
      obtain ⟨v, hv, k, hk, rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ A.stableSubspace ⊔ LinearMap.ker B.toLinearMap from
          hcompl.sup_eq_top ▸ Submodule.mem_top)
      have hk0 : B k = 0 := LinearMap.mem_ker.mp hk
      exact ⟨⟨v, hv⟩, show B v = B (v + k) by rw [map_add, hk0, add_zero]⟩
  tfae_finish

/-- For spectrally hyperbolic `A`, the Shapiro–Lopatinskii condition holds iff every boundary
datum `g : G` admits a unique stable solution `v ∈ A.stableSubspace` with `B v = g`. -/
theorem IsSpectrallyHyperbolic.satisfiesShapiroLopatinskii_iff_existsUnique {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {B : E →L[ℝ] G} :
    SatisfiesShapiroLopatinskii A B ↔ ∀ g : G, ∃! v : E, v ∈ A.stableSubspace ∧ B v = g :=
  (hA.satisfiesShapiroLopatinskii_tfae B).out 1 2

/-- For spectrally hyperbolic `A`, the Shapiro–Lopatinskii condition holds iff `B` is surjective,
`finrank A.stableSubspace = finrank G`, and `A.stableSubspace ⊓ ker B = ⊥`. -/
theorem IsSpectrallyHyperbolic.satisfiesShapiroLopatinskii_iff_finrank_eq {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {B : E →L[ℝ] G} :
    SatisfiesShapiroLopatinskii A B ↔
      Function.Surjective B ∧ Module.finrank ℝ A.stableSubspace = Module.finrank ℝ G ∧
        A.stableSubspace ⊓ LinearMap.ker B.toLinearMap = ⊥ :=
  (hA.satisfiesShapiroLopatinskii_tfae B).out 1 3

/-- For spectrally hyperbolic `A`, the Shapiro–Lopatinskii condition holds iff `B` is surjective
and `A.stableSubspace` and `ker B` are complementary subspaces of `E`. -/
theorem IsSpectrallyHyperbolic.satisfiesShapiroLopatinskii_iff_isCompl {A : E →L[ℝ] E}
    (hA : A.IsSpectrallyHyperbolic) {B : E →L[ℝ] G} :
    SatisfiesShapiroLopatinskii A B ↔
      Function.Surjective B ∧ IsCompl A.stableSubspace (LinearMap.ker B.toLinearMap) :=
  (hA.satisfiesShapiroLopatinskii_tfae B).out 1 4
end ShapiroLopatinskii
/-! ### Part 4: Second-order companion systems, Dirac half-plane separation, and witnesses -/
section CompanionSystemDefs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First-order companion operator `ℳ_R : (V × V) →L[ℝ] (V × V)` associated to `R : V →L[ℝ] V`
for the second-order boundary ODE `w''(t) = R² w(t)`, sending `(u₀, u₁) ↦ (u₁, R (R u₀))`. -/
def companionOp (R : V →L[ℝ] V) : (V × V) →L[ℝ] (V × V) :=
  (ContinuousLinearMap.snd ℝ V V).prod ((R ∘L R) ∘L ContinuousLinearMap.fst ℝ V V)

/-- Definitional expansion of `ContinuousLinearMap.companionOp`. -/
theorem companionOp_def (R : V →L[ℝ] V) :
    companionOp R =
      (ContinuousLinearMap.snd ℝ V V).prod ((R ∘L R) ∘L ContinuousLinearMap.fst ℝ V V) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.companionOp`. -/
@[simp, grind =]
theorem companionOp_apply (R : V →L[ℝ] V) (w : V × V) : companionOp R w = (w.2, R (R w.1)) := rfl

/-- First component of `companionOp R w`. -/
theorem companionOp_fst (R : V →L[ℝ] V) (w : V × V) : (companionOp R w).1 = w.2 := rfl

/-- Second component of `companionOp R w`. -/
theorem companionOp_snd (R : V →L[ℝ] V) (w : V × V) : (companionOp R w).2 = R (R w.1) := rfl
end CompanionSystemDefs
section CompanionSystem
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- When all complex roots of `R`'s characteristic polynomial have positive real part, `R` is
invertible as a continuous linear equivalence `V ≃L[ℝ] V`. -/
noncomputable def companionRootEquiv {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) : V ≃L[ℝ] V :=
  have hspec : R.IsSpectrallyHyperbolic := fun z hz ↦ (hR z hz).ne'
  ContinuousLinearEquiv.ofUnit hspec.isUnit.unit

/-- Pointwise evaluation of `ContinuousLinearMap.companionRootEquiv`. -/
@[simp]
theorem companionRootEquiv_apply {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) (v : V) :
    companionRootEquiv hR v = R v := by
  have hspec : R.IsSpectrallyHyperbolic := fun z hz ↦ (hR z hz).ne'
  change (hspec.isUnit.unit.val : V →L[ℝ] V) v = R v; rw [IsUnit.unit_spec]

/-- Right-inverse cancellation `R ((companionRootEquiv hR).symm v) = v`. -/
@[simp]
theorem apply_companionRootEquiv_symm {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) (v : V) :
    R ((companionRootEquiv hR).symm v) = v := by
  rw [← companionRootEquiv_apply hR]; exact (companionRootEquiv hR).apply_symm_apply v

/-- Left-inverse cancellation `(companionRootEquiv hR).symm (R v) = v`. -/
@[simp]
theorem companionRootEquiv_symm_apply_apply {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) (v : V) :
    (companionRootEquiv hR).symm (R v) = v := by
  rw [← companionRootEquiv_apply hR]; exact (companionRootEquiv hR).symm_apply_apply v

private noncomputable def companionBlockEquiv {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) : (V × V) ≃L[ℝ] (V × V) :=
  let Rinv := (companionRootEquiv hR).symm.toContinuousLinearMap
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V).prod
      (-(R ∘L ContinuousLinearMap.fst ℝ V V) + R ∘L ContinuousLinearMap.snd ℝ V V))
    (((2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ V V - Rinv ∘L ContinuousLinearMap.snd ℝ V V)).prod
      ((2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ V V + Rinv ∘L ContinuousLinearMap.snd ℝ V V)))
    (ContinuousLinearMap.ext fun u ↦ by ext <;> simp [Rinv, map_smul, map_sub, map_add] <;> module)
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [Rinv, map_add, map_neg] <;> module)

private lemma companionBlockEquiv_apply {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) (p : V × V) :
    companionBlockEquiv hR p = (p.1 + p.2, -R p.1 + R p.2) := rfl

private lemma companionOp_eq_conj {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) :
    companionOp R = (companionBlockEquiv hR).toContinuousLinearMap ∘L ((-R).prodMap R) ∘L
      (companionBlockEquiv hR).symm.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ by
    set p : V × V := (companionBlockEquiv hR).symm x
    have hx : companionBlockEquiv hR p = x := (companionBlockEquiv hR).apply_symm_apply x
    have hconj : companionOp R (companionBlockEquiv hR p) =
        companionBlockEquiv hR (((-R).prodMap R) p) := by
      ext <;> simp [companionOp, companionBlockEquiv_apply, ContinuousLinearMap.prodMap]
    simpa [p, hx] using hconj

private lemma stableSubspace_eq_top_of_re_lt_zero {B : V →L[ℝ] V}
    (hB : ∀ z : ℂ, aeval z (B : V →ₗ[ℝ] V).charpoly = 0 → z.re < 0) : B.stableSubspace = ⊤ := by
  have hchar : aeval B (B : V →ₗ[ℝ] V).charpoly = 0 :=
    ContinuousLinearMap.coe_injective
      (by rw [toLinearMap_aeval, toLinearMap_zero]; exact LinearMap.aeval_self_charpoly _)
  obtain ⟨K, α, _, hα, hdecay⟩ := B.exists_norm_exp_smul_le_of_aeval_eq_zero hchar hB
  refine eq_top_iff.mpr fun v _ ↦ mem_stableSubspace.mpr ?_
  have hrhs : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_mul_atTop hα).const_mul K).mul_const ‖v‖
  exact squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg v))) hrhs

private lemma neg_charpoly_re_lt_zero {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) :
    ∀ z : ℂ, aeval z ((-R : V →L[ℝ] V) : V →ₗ[ℝ] V).charpoly = 0 → z.re < 0 := fun z hz ↦ by
  simpa using hR (-z) (aeval_neg_eq_zero_of_charpoly_neg hz)

private lemma stableSubspace_eq_bot_of_re_gt_zero {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) : R.stableSubspace = ⊥ := by
  have hspec : R.IsSpectrallyHyperbolic := fun z hz ↦ (hR z hz).ne'
  have hu : R.unstableSubspace = ⊤ :=
    stableSubspace_neg R ▸ stableSubspace_eq_top_of_re_lt_zero (neg_charpoly_re_lt_zero hR)
  have hinf := hspec.isCompl_stableSubspace_unstableSubspace.inf_eq_bot
  rwa [hu, inf_top_eq] at hinf

/-- If all complex roots of `R.charpoly` have positive real part, `companionOp R` is spectrally
hyperbolic. -/
theorem isSpectrallyHyperbolic_companionOp {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) :
    (companionOp R).IsSpectrallyHyperbolic := fun z hz ↦ by
  have hconj : ((companionBlockEquiv hR).symm.toLinearEquiv).conj
      (companionOp R : (V × V) →ₗ[ℝ] (V × V)) =
      ((-R : V →L[ℝ] V) : V →ₗ[ℝ] V).prodMap (R : V →ₗ[ℝ] V) :=
    LinearMap.ext fun x ↦ by
      have h1 := DFunLike.congr_fun (companionOp_eq_conj hR) ((companionBlockEquiv hR) x)
      simpa [LinearEquiv.conj_apply, ContinuousLinearMap.prodMap] using
        congrArg (companionBlockEquiv hR).symm h1
  rw [← LinearEquiv.charpoly_conj (companionBlockEquiv hR).symm.toLinearEquiv, hconj,
    LinearMap.charpoly_prodMap, map_mul, mul_eq_zero] at hz
  exact hz.elim (fun h ↦ (neg_charpoly_re_lt_zero hR z h).ne) (fun h ↦ (hR z h).ne')

/-- When all complex roots of `R`'s characteristic polynomial lie in `{Re z > 0}`, the stable
subspace of `companionOp R` is the negative operator graph `{(v, -R v) : v ∈ V}`. -/
theorem mem_stableSubspace_companionOp_iff {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) {w : V × V} :
    w ∈ (companionOp R).stableSubspace ↔ w.2 = -R w.1 := by
  have h1 : w ∈ (companionOp R).stableSubspace ↔
      (companionBlockEquiv hR).symm w ∈ ((-R).prodMap R).stableSubspace := by
    conv_lhs => rw [companionOp_eq_conj hR]
    exact mem_stableSubspace_conj_iff (companionBlockEquiv hR) ((-R).prodMap R) w
  rw [h1, mem_stableSubspace_prodMap_iff,
    stableSubspace_eq_top_of_re_lt_zero (neg_charpoly_re_lt_zero hR),
    stableSubspace_eq_bot_of_re_gt_zero hR]
  simp only [Submodule.mem_top, Submodule.mem_bot, true_and]
  refine ⟨fun hq2 ↦ ?_, fun hw2 ↦ ?_⟩
  · have hw := ((companionBlockEquiv hR).apply_symm_apply w).symm
    rw [companionBlockEquiv_apply, hq2, add_zero, map_zero, add_zero] at hw; rw [hw]
  · have hp : companionBlockEquiv hR (w.1, 0) = w := Prod.ext (by simp [companionBlockEquiv_apply])
      (by simp [companionBlockEquiv_apply, hw2])
    rw [← hp, (companionBlockEquiv hR).symm_apply_apply]

/-- When all complex roots of `R`'s characteristic polynomial lie in `{Re z > 0}`, the unstable
subspace of `companionOp R` is the positive operator graph `{(v, R v) : v ∈ V}`. -/
theorem mem_unstableSubspace_companionOp_iff {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) {w : V × V} :
    w ∈ (companionOp R).unstableSubspace ↔ w.2 = R w.1 := by
  let s : (V × V) →L[ℝ] (V × V) :=
    (ContinuousLinearMap.id ℝ V).prodMap (-ContinuousLinearMap.id ℝ V)
  let σ : (V × V) ≃L[ℝ] (V × V) := ContinuousLinearEquiv.ofContinuousLinearMap s s
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [s])
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [s])
  have hneg : -(companionOp R) =
      σ.toContinuousLinearMap ∘L companionOp R ∘L σ.symm.toContinuousLinearMap := by
    ext <;> simp [σ, s]
  rw [← stableSubspace_neg, hneg, mem_stableSubspace_conj_iff σ (companionOp R) w,
    mem_stableSubspace_companionOp_iff hR]
  simp [σ, s]

/-- If all complex roots of `R`'s characteristic polynomial lie in `{Re z > 0}`, then
`companionOp R` is balanced spectrally hyperbolic. -/
theorem isBalancedHyperbolic_companionOp {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) :
    (companionOp R).IsBalancedHyperbolic := by
  obtain ⟨es⟩ := isBijective_subgraph (-R.toLinearMap) (companionOp R).stableSubspace
    fun _ ↦ mem_stableSubspace_companionOp_iff hR
  obtain ⟨eu⟩ := isBijective_subgraph R.toLinearMap (companionOp R).unstableSubspace
    fun _ ↦ mem_unstableSubspace_companionOp_iff hR
  exact ⟨isSpectrallyHyperbolic_companionOp hR, ⟨es.symm.trans eu⟩⟩

/-- Explicit operator formula for the canonical stable Riesz projector of `companionOp R`:
`P_{ℳ_R}^s (u₀, u₁) = (2⁻¹ • (u₀ - R⁻¹ u₁), -2⁻¹ • (R u₀ - u₁))`. -/
theorem stableProj_companionOp_apply {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) (w : V × V) :
    (isSpectrallyHyperbolic_companionOp hR).stableProj w =
      ((2⁻¹ : ℝ) • (w.1 - (companionRootEquiv hR).symm w.2), -(2⁻¹ : ℝ) • (R w.1 - w.2)) := by
  set Rinv := (companionRootEquiv hR).symm
  set ps : V × V := ((2⁻¹ : ℝ) • (w.1 - Rinv w.2), -(2⁻¹ : ℝ) • (R w.1 - w.2))
  set pu : V × V := ((2⁻¹ : ℝ) • (w.1 + Rinv w.2), (2⁻¹ : ℝ) • (R w.1 + w.2))
  have hps : ps ∈ (companionOp R).stableSubspace := by
    rw [mem_stableSubspace_companionOp_iff hR]; simp [ps, Rinv, map_smul, map_sub, neg_smul]
  have hpu : pu ∈ (companionOp R).unstableSubspace := by
    rw [mem_unstableSubspace_companionOp_iff hR]; simp [pu, Rinv, map_smul, map_add]
  have hsum : w = ps + pu := by ext <;> simp [ps, pu, neg_smul] <;> module
  conv_lhs => rw [hsum]
  rw [map_add,
    ((isSpectrallyHyperbolic_companionOp hR).stableProj_apply_eq_self_iff).mpr hps,
    ((isSpectrallyHyperbolic_companionOp hR).stableProj_apply_eq_zero_iff).mpr hpu, add_zero]

/-- Dirichlet trace `(u₀, u₁) ↦ u₀` satisfies the Shapiro–Lopatinskii covering condition for
`companionOp R` whenever all roots of `R.charpoly` have positive real part. -/
theorem satisfiesShapiroLopatinskii_companionOp_fst {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) :
    SatisfiesShapiroLopatinskii (companionOp R) (ContinuousLinearMap.fst ℝ V V) := by
  refine ⟨isSpectrallyHyperbolic_companionOp hR, ?_, fun g ↦
    ⟨⟨(g, -R g), (mem_stableSubspace_companionOp_iff hR).mpr rfl⟩, rfl⟩⟩
  rintro ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩ h
  change u₁ = v₁ at h; subst h
  exact Subtype.ext (Prod.ext rfl (((mem_stableSubspace_companionOp_iff hR).mp hu).trans
    ((mem_stableSubspace_companionOp_iff hR).mp hv).symm))

/-- Neumann trace `(u₀, u₁) ↦ u₁` satisfies the Shapiro–Lopatinskii covering condition for
`companionOp R` whenever all roots of `R.charpoly` have positive real part. -/
theorem satisfiesShapiroLopatinskii_companionOp_snd {R : V →L[ℝ] V}
    (hR : ∀ z : ℂ, aeval z (R : V →ₗ[ℝ] V).charpoly = 0 → 0 < z.re) :
    SatisfiesShapiroLopatinskii (companionOp R) (ContinuousLinearMap.snd ℝ V V) := by
  refine ⟨isSpectrallyHyperbolic_companionOp hR, ?_, fun g ↦ ?_⟩
  · rintro ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩ h
    change u₂ = v₂ at h
    have hRu : R u₁ = R v₁ := neg_inj.mp (((mem_stableSubspace_companionOp_iff hR).mp hu).symm.trans
      (h.trans ((mem_stableSubspace_companionOp_iff hR).mp hv)))
    exact Subtype.ext (Prod.ext ((companionRootEquiv hR).injective (by simpa using hRu)) h)
  · set v := (companionRootEquiv hR).symm (-g)
    exact ⟨⟨(v, -R v), (mem_stableSubspace_companionOp_iff hR).mpr rfl⟩,
      show -R v = g by simp [v]⟩
end CompanionSystem
section DiracHalfPlane
/-- Planar Dirac half-plane tangential symbol `A_D(ξ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)` sending
`(u, v) ↦ (-ξ * u, ξ * v)`. -/
def diracHalfPlaneOp (ξ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-ξ) • ContinuousLinearMap.id ℝ ℝ).prodMap (ξ • ContinuousLinearMap.id ℝ ℝ)

/-- Definitional expansion of `ContinuousLinearMap.diracHalfPlaneOp`. -/
theorem diracHalfPlaneOp_def (ξ : ℝ) :
    diracHalfPlaneOp ξ =
      ((-ξ) • ContinuousLinearMap.id ℝ ℝ).prodMap (ξ • ContinuousLinearMap.id ℝ ℝ) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.diracHalfPlaneOp`. -/
@[simp, grind =]
theorem diracHalfPlaneOp_apply (ξ : ℝ) (p : ℝ × ℝ) :
    diracHalfPlaneOp ξ p = (-ξ * p.1, ξ * p.2) := by
  simp [diracHalfPlaneOp, ContinuousLinearMap.prodMap]

/-- Diagonal boundary trace `B_+ : (ℝ × ℝ) →L[ℝ] ℝ` sending `(u, v) ↦ u + v`. -/
def diagBoundaryTrace : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Definitional expansion of `ContinuousLinearMap.diagBoundaryTrace`. -/
theorem diagBoundaryTrace_def :
    diagBoundaryTrace = ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.diagBoundaryTrace`. -/
@[simp, grind =]
theorem diagBoundaryTrace_apply (p : ℝ × ℝ) : diagBoundaryTrace p = p.1 + p.2 := rfl

private lemma mem_stableSubspace_scalar_pos {c : ℝ} (hc : 0 < c) {x : ℝ} :
    x ∈ ((-c) • ContinuousLinearMap.id ℝ ℝ).stableSubspace ∧
      (x ∈ (c • ContinuousLinearMap.id ℝ ℝ).stableSubspace ↔ x = 0) := by
  have hpos : ∀ z : ℂ,
      aeval z ((c • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly = 0 →
        0 < z.re := fun z hz ↦ by
    have heq : ((c • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
        (0 : ℝ →ₗ[ℝ] ℝ) - (-c) • (1 : ℝ →ₗ[ℝ] ℝ) := by ext; simp
    rw [heq, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Module.finrank_self, pow_one,
      X_comp, map_neg, ← sub_eq_add_neg, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap,
      sub_eq_zero] at hz
    simpa [hz] using hc
  have h1 : ((-c) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) = -(c • .id ℝ ℝ) := by ext; simp
  rw [h1, stableSubspace_eq_top_of_re_lt_zero (neg_charpoly_re_lt_zero hpos),
    stableSubspace_eq_bot_of_re_gt_zero hpos]
  exact ⟨Submodule.mem_top, Submodule.mem_bot ℝ⟩

private lemma mem_stableSubspace_diracHalfPlaneOp_of_pos {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ × ℝ} :
    p ∈ (diracHalfPlaneOp ξ).stableSubspace ↔ p.2 = 0 := by
  rw [diracHalfPlaneOp_def, mem_stableSubspace_prodMap_iff,
    iff_of_true (mem_stableSubspace_scalar_pos hξ).1 trivial,
    (mem_stableSubspace_scalar_pos hξ).2, true_and]

private lemma mem_stableSubspace_diracHalfPlaneOp_of_neg {ξ : ℝ} (hξ : ξ < 0) {p : ℝ × ℝ} :
    p ∈ (diracHalfPlaneOp ξ).stableSubspace ↔ p.1 = 0 := by
  have hpos : 0 < -ξ := neg_pos.mpr hξ
  rw [diracHalfPlaneOp_def, mem_stableSubspace_prodMap_iff]
  have h1 := (mem_stableSubspace_scalar_pos hpos (x := p.1)).2
  have h2 := (mem_stableSubspace_scalar_pos hpos (x := p.2)).1
  rw [neg_neg] at h2
  exact ⟨fun h ↦ h1.mp h.1, fun hp1 ↦ ⟨h1.mpr hp1, h2⟩⟩

/-- For every nonzero tangential frequency `ξ ≠ 0`, `diracHalfPlaneOp ξ` is spectrally
hyperbolic. -/
theorem isSpectrallyHyperbolic_diracHalfPlaneOp {ξ : ℝ} (hξ : ξ ≠ 0) :
    (diracHalfPlaneOp ξ).IsSpectrallyHyperbolic := by
  rw [isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero]
  intro ω p q hp hq
  have hp1 : -ξ * p.1 = -ω * q.1 := by simpa using congrArg Prod.fst hp
  have hp2 : ξ * p.2 = -ω * q.2 := by simpa using congrArg Prod.snd hp
  have hq1 : -ξ * q.1 = ω * p.1 := by simpa using congrArg Prod.fst hq
  have hq2 : ξ * q.2 = ω * p.2 := by simpa using congrArg Prod.snd hq
  have hsq : ξ ^ 2 + ω ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hξ) (sq_nonneg ω)).ne'
  exact ⟨Prod.ext ((mul_eq_zero.mp (show (ξ ^ 2 + ω ^ 2) * p.1 = 0 by
        linear_combination -ξ * hp1 - ω * hq1)).resolve_left hsq)
      ((mul_eq_zero.mp (show (ξ ^ 2 + ω ^ 2) * p.2 = 0 by
        linear_combination ξ * hp2 - ω * hq2)).resolve_left hsq),
    Prod.ext ((mul_eq_zero.mp (show (ξ ^ 2 + ω ^ 2) * q.1 = 0 by
        linear_combination ω * hp1 - ξ * hq1)).resolve_left hsq)
      ((mul_eq_zero.mp (show (ξ ^ 2 + ω ^ 2) * q.2 = 0 by
        linear_combination ω * hp2 + ξ * hq2)).resolve_left hsq)⟩

private lemma finrank_stableSubspace_diracHalfPlaneOp {ξ : ℝ} (hξ : ξ ≠ 0) :
    Module.finrank ℝ (diracHalfPlaneOp ξ).stableSubspace = 1 := by
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · have e : ℝ ≃ₗ[ℝ] (diracHalfPlaneOp ξ).stableSubspace :=
      LinearEquiv.ofBijective
        ((LinearMap.inr ℝ ℝ ℝ).codRestrict (diracHalfPlaneOp ξ).stableSubspace
          fun _ ↦ (mem_stableSubspace_diracHalfPlaneOp_of_neg hlt).mpr rfl)
        ⟨fun _ _ h ↦ congrArg (fun u ↦ u.val.2) h,
          fun ⟨p, hp⟩ ↦ ⟨p.2, Subtype.ext (Prod.ext
            ((mem_stableSubspace_diracHalfPlaneOp_of_neg hlt).mp hp).symm rfl)⟩⟩
    exact e.symm.finrank_eq.trans (Module.finrank_self ℝ)
  · obtain ⟨e⟩ := isBijective_subgraph (0 : ℝ →ₗ[ℝ] ℝ) (diracHalfPlaneOp ξ).stableSubspace
      fun _ ↦ mem_stableSubspace_diracHalfPlaneOp_of_pos hgt
    exact e.symm.finrank_eq.trans (Module.finrank_self ℝ)

/-- For every nonzero tangential frequency `ξ ≠ 0`, `diracHalfPlaneOp ξ` is balanced spectrally
hyperbolic. -/
theorem isBalancedHyperbolic_diracHalfPlaneOp {ξ : ℝ} (hξ : ξ ≠ 0) :
    (diracHalfPlaneOp ξ).IsBalancedHyperbolic := by
  rw [isBalancedHyperbolic_iff_finrank_eq]
  refine ⟨isSpectrallyHyperbolic_diracHalfPlaneOp hξ, ?_⟩
  have hneg_op : -(diracHalfPlaneOp ξ) = diracHalfPlaneOp (-ξ) := by ext <;> simp [diracHalfPlaneOp]
  rw [← stableSubspace_neg, hneg_op, finrank_stableSubspace_diracHalfPlaneOp hξ,
    finrank_stableSubspace_diracHalfPlaneOp (neg_ne_zero.mpr hξ)]

/-- The diagonal boundary condition `diagBoundaryTrace (u, v) = u + v` satisfies the
Shapiro–Lopatinskii covering condition for `diracHalfPlaneOp ξ` at every `ξ ≠ 0`. -/
theorem satisfiesShapiroLopatinskii_diracHalfPlaneOp_diagBoundaryTrace {ξ : ℝ} (hξ : ξ ≠ 0) :
    SatisfiesShapiroLopatinskii (diracHalfPlaneOp ξ) diagBoundaryTrace := by
  refine ⟨isSpectrallyHyperbolic_diracHalfPlaneOp hξ, ?_⟩
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · refine ⟨?_, fun g ↦ ⟨⟨(0, g), (mem_stableSubspace_diracHalfPlaneOp_of_neg hlt).mpr rfl⟩,
      zero_add g⟩⟩
    rintro ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩ h
    obtain rfl := (mem_stableSubspace_diracHalfPlaneOp_of_neg hlt).mp hu
    obtain rfl := (mem_stableSubspace_diracHalfPlaneOp_of_neg hlt).mp hv
    change 0 + u₂ = 0 + v₂ at h; exact Subtype.ext (Prod.ext rfl (by linarith))
  · refine ⟨?_, fun g ↦ ⟨⟨(g, 0), (mem_stableSubspace_diracHalfPlaneOp_of_pos hgt).mpr rfl⟩,
      add_zero g⟩⟩
    rintro ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩ h
    obtain rfl := (mem_stableSubspace_diracHalfPlaneOp_of_pos hgt).mp hu
    obtain rfl := (mem_stableSubspace_diracHalfPlaneOp_of_pos hgt).mp hv
    change u₁ + 0 = v₁ + 0 at h; exact Subtype.ext (Prod.ext (by linarith) rfl)

/-- For positive tangential frequency `0 < ξ`, the first-coordinate boundary trace `(u, v) ↦ u`
satisfies the Shapiro–Lopatinskii covering condition for `diracHalfPlaneOp ξ`. -/
theorem satisfiesShapiroLopatinskii_diracHalfPlaneOp_fst_of_pos {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesShapiroLopatinskii (diracHalfPlaneOp ξ) (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  refine ⟨isSpectrallyHyperbolic_diracHalfPlaneOp hξ.ne', ?_, fun g ↦
    ⟨⟨(g, 0), (mem_stableSubspace_diracHalfPlaneOp_of_pos hξ).mpr rfl⟩, rfl⟩⟩
  rintro ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩ h
  exact Subtype.ext (Prod.ext h (((mem_stableSubspace_diracHalfPlaneOp_of_pos hξ).mp hu).trans
    ((mem_stableSubspace_diracHalfPlaneOp_of_pos hξ).mp hv).symm))

/-- For negative tangential frequency `ξ < 0`, the first-coordinate boundary trace `(u, v) ↦ u`
fails the Shapiro–Lopatinskii covering condition for `diracHalfPlaneOp ξ`. -/
theorem not_satisfiesShapiroLopatinskii_diracHalfPlaneOp_fst_of_neg {ξ : ℝ} (hξ : ξ < 0) :
    ¬ SatisfiesShapiroLopatinskii (diracHalfPlaneOp ξ) (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  rintro ⟨-, -, hsurj⟩
  obtain ⟨⟨p, hp⟩, hp1⟩ := hsurj 1
  have hp0 := (mem_stableSubspace_diracHalfPlaneOp_of_neg hξ).mp hp
  change p.1 = 1 at hp1; linarith

/-- Non-vacuity witness on nontrivial `ℝ × ℝ`: there exist balanced spectrally hyperbolic operators
as well as spectrally hyperbolic operators that are not balanced, and non-hyperbolic operators. -/
theorem exists_nontrivial_hyperbolic_and_balanced_witnesses :
    Nontrivial (ℝ × ℝ) ∧
      (∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), A.IsBalancedHyperbolic) ∧
      (∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), A.IsSpectrallyHyperbolic ∧ ¬ A.IsBalancedHyperbolic) ∧
      (∃ A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), ¬ A.IsSpectrallyHyperbolic) := by
  have h1pos : ∀ z : ℂ,
      aeval z ((1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 → 0 < z.re := by
    intro z hz
    rw [show ((1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 from rfl,
      LinearMap.charpoly_one, map_pow, map_sub, aeval_X, map_one, pow_eq_zero_iff',
      sub_eq_zero] at hz
    simp [hz.1]
  refine ⟨inferInstance, ⟨diracHalfPlaneOp 1, isBalancedHyperbolic_diracHalfPlaneOp one_ne_zero⟩,
    ⟨-(1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (IsSpectrallyHyperbolic.neg (fun z hz ↦ (h1pos z hz).ne')), fun hbal ↦ ?_⟩,
    ⟨0, fun h0 ↦ one_ne_zero <| congrArg Prod.fst <|
      (isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero.mp h0 0 (1, 0) 0
        (by simp) (by simp)).1⟩⟩
  obtain ⟨-, hfin⟩ := isBalancedHyperbolic_iff_finrank_eq.mp hbal
  rw [stableSubspace_eq_top_of_re_lt_zero (neg_charpoly_re_lt_zero h1pos), unstableSubspace_neg,
    stableSubspace_eq_bot_of_re_gt_zero h1pos, finrank_top, finrank_bot, Module.finrank_prod,
    Module.finrank_self] at hfin
  omega

/-- Non-vacuity witness on nontrivial `ℝ × ℝ`: there exist boundary pairs satisfying and failing
the Shapiro–Lopatinskii covering condition even for the same balanced hyperbolic operator. -/
theorem exists_nontrivial_shapiroLopatinskii_witnesses :
    Nontrivial (ℝ × ℝ) ∧
      (∃ (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (B : (ℝ × ℝ) →L[ℝ] ℝ),
        SatisfiesShapiroLopatinskii A B) ∧
      (∃ (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (B : (ℝ × ℝ) →L[ℝ] ℝ),
        A.IsBalancedHyperbolic ∧ ¬ SatisfiesShapiroLopatinskii A B) :=
  ⟨inferInstance,
    ⟨diracHalfPlaneOp (-1), diagBoundaryTrace,
      satisfiesShapiroLopatinskii_diracHalfPlaneOp_diagBoundaryTrace (by norm_num)⟩,
    ⟨diracHalfPlaneOp (-1), ContinuousLinearMap.fst ℝ ℝ ℝ,
      isBalancedHyperbolic_diracHalfPlaneOp (by norm_num),
      not_satisfiesShapiroLopatinskii_diracHalfPlaneOp_fst_of_neg (by norm_num)⟩⟩
end DiracHalfPlane
end ContinuousLinearMap
