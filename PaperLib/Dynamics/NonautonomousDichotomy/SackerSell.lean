module

public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sacker–Sell Uniform Dichotomy Spectrum Decomposition and Spectral Projections

This module develops invertible whole-line linear evolution families on normed spaces, proves
the Sacker–Sell spectral decomposition theorem for the uniform exponential dichotomy spectrum on
finite-dimensional real normed spaces, and constructs the canonical invariant spectral subbundle
projections with sharp exponential block growth bounds.

## Main declarations

- `Dynamics.IsInvertibleWholeLineEvol`: invertible continuous-time whole-line evolution families
  satisfying $T(t, t) = \mathrm{Id}$, $T(t, s) \circ T(s, r) = T(t, r)$ for all $t, s, r \in
  \mathbb{R}$, and strong continuity $t \mapsto T(t, s) v$, with
  `Dynamics.IsInvertibleWholeLineEvol.isWholeLineEvolutionFamily`,
  `Dynamics.IsInvertibleWholeLineEvol.comp_symm`, `Dynamics.IsInvertibleWholeLineEvol.bijective`,
  `Dynamics.IsInvertibleWholeLineEvol.contEvolBack_eq`,
  `Dynamics.IsInvertibleWholeLineEvol.shifted`, and
  `Dynamics.IsInvertibleWholeLineEvol.rescaled`.
- `Dynamics.uniformDichotomySpectrum_subset_Icc`, `Dynamics.isClosed_uniformDichotomySpectrum`,
  `Dynamics.isCompact_uniformDichotomySpectrum`: boundedness, closedness, and compactness of the
  uniform exponential dichotomy spectrum under exponential growth bounds.
- `Dynamics.stableSubspace`, `Dynamics.unstableSubspace`, `Dynamics.stableSubspace_eq_range_proj`,
  `Dynamics.unstableSubspace_eq_ker_proj`, `Dynamics.dichotomyProj_eq_of_dichotomy`,
  `Dynamics.finrank_range_dichotomyProj_eq`, `Dynamics.resolventProj`: dynamical characterization
  of stable/unstable subspaces, uniqueness and local constancy of dichotomy projections, and
  time-invariance of the stable dimension.
- `Dynamics.stableFinrank`, `Dynamics.monotone_stableFinrank`,
  `Dynamics.Icc_subset_compl_of_finrank_eq`: monotonicity of the stable dimension and gap filling
  on the resolvent set.
- `Dynamics.exists_sackerSell_decomposition`: Sacker–Sell spectral decomposition of the uniform
  exponential dichotomy spectrum into $1 \le n \le \dim E$ disjoint compact intervals
  $[a_1, b_1] \cup \cdots \cup [a_n, b_n] \subseteq [-a, a]$.
- `Dynamics.exists_sackerSell_spectralProjections`: canonical invariant bounded spectral subbundle
  projections $Q_i(t)$ summing to $\mathrm{Id}$ with pairwise orthogonality and sharp exponential
  growth bounds on each spectral block.
- `Dynamics.uniformDichotomySpectrum_expContractionEvol`, `Dynamics.diagEvol`,
  `Dynamics.uniformDichotomySpectrum_diagEvol_neg_one_two`: concrete `[Nontrivial]` witnesses
  showing spectra $\{-1\}$ on $\mathbb{R}$ and $\{-1, 2\}$ on $\mathbb{R} \times \mathbb{R}$.

## References

* Davor Dragicevic, Cesar M. Silva, *Nonuniform dichotomies via time rescaling*,
  arXiv:2610.18329 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Dynamics

/-! ### 1. Invertible whole-line evolution families -/

section InvertibleEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible continuous-time linear evolution family on $\mathbb{R}$: $T(t, t) = \mathrm{Id}$,
$T(t, s) \circ T(s, r) = T(t, r)$ for all $t, s, r \in \mathbb{R}$, and $t \mapsto T(t, s) v$ is
continuous on $\mathbb{R}$ for every $s \in \mathbb{R}$ and $v \in E$. -/
def IsInvertibleWholeLineEvol (T : ℝ → ℝ → E →L[ℝ] E) : Prop :=
  (∀ t : ℝ, T t t = ContinuousLinearMap.id ℝ E) ∧
  (∀ t s r : ℝ, (T t s).comp (T s r) = T t r) ∧
  (∀ s : ℝ, ∀ v : E, Continuous (fun t ↦ T t s v))

lemma isInvertibleWholeLineEvol_def (T : ℝ → ℝ → E →L[ℝ] E) :
    IsInvertibleWholeLineEvol T =
      ((∀ t : ℝ, T t t = ContinuousLinearMap.id ℝ E) ∧
       (∀ t s r : ℝ, (T t s).comp (T s r) = T t r) ∧
       (∀ s : ℝ, ∀ v : E, Continuous (fun t ↦ T t s v))) := rfl

@[simp, grind =]
lemma isInvertibleWholeLineEvol_iff {T : ℝ → ℝ → E →L[ℝ] E} :
    IsInvertibleWholeLineEvol T ↔
      (∀ t : ℝ, T t t = ContinuousLinearMap.id ℝ E) ∧
      (∀ t s r : ℝ, (T t s).comp (T s r) = T t r) ∧
      (∀ s : ℝ, ∀ v : E, Continuous (fun t ↦ T t s v)) := Iff.rfl

lemma IsInvertibleWholeLineEvol.diag {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (t : ℝ) : T t t = ContinuousLinearMap.id ℝ E := hT.1 t

lemma IsInvertibleWholeLineEvol.comp {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (t s r : ℝ) : (T t s).comp (T s r) = T t r := hT.2.1 t s r

lemma IsInvertibleWholeLineEvol.comp_apply {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (t s r : ℝ) (v : E) : T t s (T s r v) = T t r v :=
  DFunLike.congr_fun (hT.comp t s r) v

lemma IsInvertibleWholeLineEvol.continuous {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (s : ℝ) (v : E) : Continuous (fun t ↦ T t s v) := hT.2.2 s v

/-- Every invertible whole-line evolution family is a whole-line evolution family. -/
theorem IsInvertibleWholeLineEvol.isWholeLineEvolutionFamily {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) : IsWholeLineEvolutionFamily T :=
  ⟨fun t _ ↦ hT.diag t, fun t _ s _ r _ _ _ ↦ hT.comp t s r,
    fun s _ v ↦ (hT.continuous s v).continuousOn⟩

/-- Inverse cocycle identity $T(t, s) \circ T(s, t) = \mathrm{Id}$. -/
theorem IsInvertibleWholeLineEvol.comp_symm {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (t s : ℝ) :
    (T t s).comp (T s t) = ContinuousLinearMap.id ℝ E := by
  rw [hT.comp t s t, hT.diag t]

lemma IsInvertibleWholeLineEvol.comp_symm_apply {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (t s : ℝ) (v : E) : T t s (T s t v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (hT.comp_symm t s) v

/-- Every propagator $T(t, s)$ of an invertible whole-line evolution family is bijective. -/
theorem IsInvertibleWholeLineEvol.bijective {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (t s : ℝ) : Bijective (T t s) :=
  ⟨fun x y hxy ↦ by
    have := congrArg (T s t) hxy
    rwa [hT.comp_symm_apply s t x, hT.comp_symm_apply s t y] at this,
   fun y ↦ ⟨T s t y, hT.comp_symm_apply t s y⟩⟩

/-- Symmetry of projection commutation for an invertible whole-line evolution family. -/
theorem IsInvertibleWholeLineEvol.comm_symm {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {t s : ℝ}
    (hcomm : (T s t).comp (P t) = (P s).comp (T s t)) :
    (T t s).comp (P s) = (P t).comp (T t s) := by
  calc
    (T t s).comp (P s) = ((T t s).comp (P s)).comp ((T s t).comp (T t s)) := by
        rw [hT.comp_symm s t, ContinuousLinearMap.comp_id]
    _ = (T t s).comp (((P s).comp (T s t)).comp (T t s)) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = ((T t s).comp (T s t)).comp ((P t).comp (T t s)) := by
        rw [← hcomm]; simp only [ContinuousLinearMap.comp_assoc]
    _ = (P t).comp (T t s) := by rw [hT.comp_symm t s, ContinuousLinearMap.id_comp]

private lemma idempotent_apply_self {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (x : E) :
    P (P x) = P x := DFunLike.congr_fun hP.eq x

/-- Any propagator of an invertible whole-line evolution family commuting with $P$ restricts to a
continuous linear equivalence between kernels. -/
theorem IsInvertibleWholeLineEvol.restrictsToKerEquiv {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {t s : ℝ}
    (hcomm : (T t s).comp (P s) = (P t).comp (T t s)) :
    RestrictsToKerEquiv (T t s) (P s) (P t) := by
  have hcomm' := hT.comm_symm hcomm
  have hmap : ∀ {u v : ℝ} (hc : (T u v).comp (P v) = (P u).comp (T u v))
      (x : LinearMap.ker (P v : E →ₗ[ℝ] E)), T u v x.val ∈ LinearMap.ker (P u : E →ₗ[ℝ] E) := by
    intro u v hc x; change P u (T u v x.val) = 0
    have h1 := DFunLike.congr_fun hc.symm x.val
    simp only [ContinuousLinearMap.comp_apply] at h1
    have hx : P v x.val = 0 := x.property
    rw [h1, hx, map_zero]
  exact ⟨{
    toFun := fun v ↦ ⟨T t s v.val, hmap hcomm v⟩
    map_add' := fun u v ↦ Subtype.ext (map_add (T t s) u.val v.val)
    map_smul' := fun c v ↦ Subtype.ext (map_smul (T t s) c v.val)
    invFun := fun w ↦ ⟨T s t w.val, hmap hcomm' w⟩
    left_inv := fun v ↦ Subtype.ext (hT.comp_symm_apply s t v.val)
    right_inv := fun w ↦ Subtype.ext (hT.comp_symm_apply t s w.val)
    continuous_toFun := ((T t s).continuous.comp continuous_subtypeVal).subtype_mk (hmap hcomm)
    continuous_invFun :=
      ((T s t).continuous.comp continuous_subtypeVal).subtype_mk (hmap hcomm') },
    fun _ ↦ rfl⟩

/-- Explicit formula for `contEvolBack` of an invertible whole-line evolution family:
$T_{\mathrm{back}}(t, s) = T(t, s) \circ (\mathrm{Id} - P(s))$. -/
theorem IsInvertibleWholeLineEvol.contEvolBack_eq {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {t s : ℝ}
    (hPs : IsIdempotentElem (P s)) (hcomm : (T s t).comp (P t) = (P s).comp (T s t)) :
    contEvolBack T P t s = (T t s).comp (ContinuousLinearMap.id ℝ E - P s) := by
  have hker := hT.restrictsToKerEquiv hcomm
  have hcomm' := hT.comm_symm hcomm
  ext x; symm
  refine eq_contEvolBack_of_mem_ker hPs hker ?_ ?_
  · change P t (T t s ((ContinuousLinearMap.id ℝ E - P s) x)) = 0
    have h1 := DFunLike.congr_fun hcomm'.symm ((ContinuousLinearMap.id ℝ E - P s) x)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1]; simp [idempotent_apply_self hPs x]
  · simp only [ContinuousLinearMap.comp_apply]; exact hT.comp_symm_apply s t _

private lemma exp_div_exp_rpow (a b c : ℝ) :
    (Real.exp a / Real.exp b) ^ c = Real.exp (c * (a - b)) := by
  rw [← Real.exp_sub, ← Real.exp_mul, mul_comm]

/-- Exponential formula for `shiftedEvol` with exponential growth rate `Real.exp`. -/
lemma shiftedEvol_exp (T : ℝ → ℝ → E →L[ℝ] E) (lam t s : ℝ) :
    shiftedEvol T Real.exp lam t s = Real.exp (-lam * (t - s)) • T t s := by
  rw [shiftedEvol_def, exp_div_exp_rpow]

/-- Scalar-shift relation between two exponential spectral shifts of `T`. -/
lemma shiftedEvol_exp_eq_smul (T : ℝ → ℝ → E →L[ℝ] E) (lam lam₀ t s : ℝ) :
    shiftedEvol T Real.exp lam t s =
      Real.exp (-(lam - lam₀) * (t - s)) • shiftedEvol T Real.exp lam₀ t s := by
  rw [shiftedEvol_exp, shiftedEvol_exp, smul_smul, ← Real.exp_add]; congr 2; ring

/-- Every exponential spectral shift of an invertible whole-line evolution family is invertible. -/
theorem IsInvertibleWholeLineEvol.shifted {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (lam : ℝ) :
    IsInvertibleWholeLineEvol (shiftedEvol T Real.exp lam) := by
  refine ⟨fun t ↦ by simp [shiftedEvol_exp, hT.diag t], fun t s r ↦ ?_, fun s v ↦ ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, shiftedEvol_exp, smul_apply, map_smul,
      hT.comp_apply t s r v, smul_smul, ← Real.exp_add]
    congr 2; ring
  · simp_rw [shiftedEvol_exp, smul_apply]
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).smul (hT.continuous s v)

/-- Time-rescaling an invertible whole-line evolution family along whole-line growth rates yields
an invertible whole-line evolution family. -/
theorem IsInvertibleWholeLineEvol.rescaled {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    IsInvertibleWholeLineEvol (rescaledWholeLineEvol T μ η) := by
  set φ := fun u ↦ wholeLineGrowthInv μ (η u)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun u ↦
    (continuousAt_wholeLineGrowthInv hμ (hη.pos u)).comp hη.continuous.continuousAt
  exact ⟨fun t ↦ hT.diag (φ t), fun t s r ↦ hT.comp (φ t) (φ s) (φ r),
    fun s v ↦ (hT.continuous (φ s) v).comp hφ_cont⟩

end InvertibleEvolution

/-! ### 2. Boundedness, openness of the resolvent, and compactness of the spectrum -/

section SpectrumTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma not_mem_uniformDichotomySpectrum_iff {T : ℝ → ℝ → E →L[ℝ] E} {lam : ℝ} :
    lam ∉ uniformDichotomySpectrum univ T Real.exp ↔
      ∃ (ν N : ℝ) (P : ℝ → E →L[ℝ] E),
        HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N := by
  simp only [mem_uniformDichotomySpectrum_iff, not_not, hasUniformContMuDichotomyOn_iff,
    hasContMuDichotomyOn_iff]

private lemma mk_exp_dichotomy {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {P : ℝ → E →L[ℝ] E} {lam ν N : ℝ} (hν : 0 < ν) (hN : 1 ≤ N)
    (hidem : ∀ t, IsIdempotentElem (P t))
    (hcomm : ∀ t s, s ≤ t → (shiftedEvol T Real.exp lam t s).comp (P s) =
      (P t).comp (shiftedEvol T Real.exp lam t s))
    (hfwd : ∀ t s, s ≤ t → ‖(shiftedEvol T Real.exp lam t s).comp (P s)‖ ≤
      N * Real.exp (-ν * (t - s)))
    (hbwd : ∀ t s, t ≤ s → ‖(shiftedEvol T Real.exp lam t s).comp
      (ContinuousLinearMap.id ℝ E - P s)‖ ≤ N * Real.exp (-ν * (s - t))) :
    HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N := by
  refine ⟨hν, le_rfl, hN, fun t _ ↦ hidem t, fun t _ s _ hst ↦ hcomm t s hst,
    fun t _ s _ hst ↦ (hT.shifted lam).restrictsToKerEquiv (P := P) (hcomm t s hst),
    fun t _ s _ hst ↦ ?_, fun t _ s _ hts ↦ ?_⟩
  · rw [exp_div_exp_rpow, Real.rpow_zero, mul_one]; exact hfwd t s hst
  · rw [contEvolBack_comp_id_sub_proj,
      (hT.shifted lam).contEvolBack_eq (P := P) (hidem s) (hcomm s t hts),
      exp_div_exp_rpow, Real.rpow_zero, mul_one]
    exact hbwd t s hts

private lemma restrictsToKerEquiv_smul {L P₁ P₂ : E →L[ℝ] E} {c : ℝ} (hc : c ≠ 0)
    (h : RestrictsToKerEquiv L P₁ P₂) : RestrictsToKerEquiv (c • L) P₁ P₂ := by
  obtain ⟨e, he⟩ := h
  refine ⟨{
    toFun := fun v ↦ c • e v
    map_add' := fun u v ↦ by rw [map_add, smul_add]
    map_smul' := fun r v ↦ by rw [map_smul, smul_comm]; rfl
    invFun := fun w ↦ c⁻¹ • e.symm w
    left_inv := fun v ↦ by simp [map_smul, inv_smul_smul₀ hc]
    right_inv := fun w ↦ by simp [map_smul, smul_inv_smul₀ hc]
    continuous_toFun := e.continuous.const_smul c
    continuous_invFun := e.symm.continuous.const_smul c⁻¹ },
    fun v ↦ by change c • (e v : E) = c • L v; rw [he v]⟩

private lemma contEvolBack_shifted_exp_eq_smul (T : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E)
    (lam lam₀ t s : ℝ) (hPs : IsIdempotentElem (P s))
    (hker : RestrictsToKerEquiv (shiftedEvol T Real.exp lam₀ s t) (P t) (P s)) :
    contEvolBack (shiftedEvol T Real.exp lam) P t s =
      Real.exp (-(lam - lam₀) * (t - s)) • contEvolBack (shiftedEvol T Real.exp lam₀) P t s := by
  have hsc := shiftedEvol_exp_eq_smul T lam lam₀ s t
  have hker' : RestrictsToKerEquiv (shiftedEvol T Real.exp lam s t) (P t) (P s) := by
    rw [hsc]; exact restrictsToKerEquiv_smul (Real.exp_ne_zero _) hker
  ext x; symm
  refine eq_contEvolBack_of_mem_ker hPs hker'
    (Submodule.smul_mem _ _ (contEvolBack_apply_mem_ker _ P t s x)) ?_
  rw [hsc, smul_apply, smul_apply, map_smul, smul_smul, ← Real.exp_add,
    show -(lam - lam₀) * (s - t) + -(lam - lam₀) * (t - s) = 0 by ring, Real.exp_zero, one_smul]
  exact apply_contEvolBack hPs hker x

/-- Exponential dichotomy with `Real.exp` and `ε = 0` persists on $(\lambda_0 - \nu, \lambda_0 +
\nu)$ with the same projection family $P$ and constant $N$. -/
theorem HasContMuDichotomyOnWith.shifted_exp_of_abs_sub_lt {T : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {lam₀ lam ν N : ℝ}
    (h : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam₀) P Real.exp ν 0 N)
    (hdist : |lam - lam₀| < ν) :
    HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp
      (ν - |lam - lam₀|) 0 N := by
  rcases h with ⟨hν, -, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  refine ⟨sub_pos.mpr hdist, le_rfl, hN, hidem,
    fun t _ s _ hst ↦ by
      rw [shiftedEvol_exp_eq_smul T lam lam₀ t s, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, hcomm t (mem_univ _) s (mem_univ _) hst],
    fun t _ s _ hst ↦ by
      rw [shiftedEvol_exp_eq_smul T lam lam₀ t s]
      exact restrictsToKerEquiv_smul (Real.exp_ne_zero _) (hker t (mem_univ _) s (mem_univ _) hst),
    fun t _ s _ hst ↦ ?_, fun t _ s _ hts ↦ ?_⟩
  · have h0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hf := hfwd t (mem_univ _) s (mem_univ _) hst
    rw [exp_div_exp_rpow, Real.rpow_zero, mul_one] at hf ⊢
    rw [shiftedEvol_exp_eq_smul T lam lam₀ t s, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hf (Real.exp_nonneg _)).trans ?_
    rw [← mul_assoc, mul_comm (Real.exp _) N, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    have := neg_le_abs (lam - lam₀); nlinarith
  · have h0 : 0 ≤ s - t := sub_nonneg.mpr hts
    have hb := hbwd t (mem_univ _) s (mem_univ _) hts
    rw [exp_div_exp_rpow, Real.rpow_zero, mul_one] at hb ⊢
    rw [contEvolBack_shifted_exp_eq_smul T P lam lam₀ t s (hidem s (mem_univ _))
      (hker s (mem_univ _) t (mem_univ _) hts), ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans ?_
    rw [← mul_assoc, mul_comm (Real.exp _) N, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    have := le_abs_self (lam - lam₀); nlinarith

/-- The resolvent set $\mathbb{R} \setminus \Sigma$ is open. -/
theorem isOpen_compl_uniformDichotomySpectrum (T : ℝ → ℝ → E →L[ℝ] E) :
    IsOpen (uniformDichotomySpectrum univ T Real.exp)ᶜ := by
  rw [Metric.isOpen_iff]
  intro lam₀ hlam₀
  obtain ⟨ν, N, P, h⟩ := not_mem_uniformDichotomySpectrum_iff.mp hlam₀
  refine ⟨ν, h.1, fun lam hlam ↦ not_mem_uniformDichotomySpectrum_iff.mpr ?_⟩
  exact ⟨ν - |lam - lam₀|, N, P, h.shifted_exp_of_abs_sub_lt (by simpa [Real.dist_eq] using hlam)⟩

/-- The uniform exponential dichotomy spectrum is closed in $\mathbb{R}$. -/
theorem isClosed_uniformDichotomySpectrum (T : ℝ → ℝ → E →L[ℝ] E) :
    IsClosed (uniformDichotomySpectrum univ T Real.exp) :=
  isOpen_compl_iff.mp (isOpen_compl_uniformDichotomySpectrum T)

/-- Dichotomy witness with $P \equiv \mathrm{Id}$ for $\lambda > a$ under the growth bound
$\|T(t, s)\| \le K e^{a |t - s|}$. -/
theorem hasContMuDichotomyOnWith_id_of_gt {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a lam : ℝ}
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|)) (hgt : a < lam) :
    HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) Real.exp (lam - a) 0 (max 1 K) := by
  refine mk_exp_dichotomy hT (sub_pos.mpr hgt) (le_max_left 1 K)
    (fun _ ↦ ContinuousLinearMap.id_comp _)
    (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp])
    (fun t s hst ↦ ?_)
    (fun _ _ _ ↦ by rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity)
  rw [ContinuousLinearMap.comp_id, shiftedEvol_exp, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left (hbound t s) (Real.exp_nonneg (-lam * (t - s)))
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h1
  refine h1.trans ?_
  rw [← mul_assoc, mul_comm (Real.exp _) K, mul_assoc, ← Real.exp_add,
    show -lam * (t - s) + a * (t - s) = -(lam - a) * (t - s) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.exp_nonneg _)

/-- Dichotomy witness with $P \equiv 0$ for $\lambda < -a$ under the growth bound
$\|T(t, s)\| \le K e^{a |t - s|}$. -/
theorem hasContMuDichotomyOnWith_zero_of_lt {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a lam : ℝ}
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|)) (hlt : lam < -a) :
    HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam)
      (fun _ ↦ (0 : E →L[ℝ] E)) Real.exp (-a - lam) 0 (max 1 K) := by
  refine mk_exp_dichotomy hT (sub_pos.mpr hlt) (le_max_left 1 K)
    (fun _ ↦ ContinuousLinearMap.zero_comp _)
    (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp])
    (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity)
    (fun t s hts ↦ ?_)
  rw [sub_zero, ContinuousLinearMap.comp_id, shiftedEvol_exp, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left (hbound t s) (Real.exp_nonneg (-lam * (t - s)))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] at h1
  refine h1.trans ?_
  rw [← mul_assoc, mul_comm (Real.exp _) K, mul_assoc, ← Real.exp_add,
    show -lam * (t - s) + a * (s - t) = -(-a - lam) * (s - t) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.exp_nonneg _)

/-- Under $\|T(t, s)\| \le K e^{a |t - s|}$, the uniform dichotomy spectrum lies in $[-a, a]$. -/
theorem uniformDichotomySpectrum_subset_Icc {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ}
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|)) :
    uniformDichotomySpectrum univ T Real.exp ⊆ Icc (-a) a := by
  intro lam hlam; by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact not_mem_uniformDichotomySpectrum_iff.mpr
      ⟨-a - lam, max 1 K, fun _ ↦ 0, hasContMuDichotomyOnWith_zero_of_lt hT hbound hlt⟩ hlam
  · exact not_mem_uniformDichotomySpectrum_iff.mpr
      ⟨lam - a, max 1 K, fun _ ↦ ContinuousLinearMap.id ℝ E,
        hasContMuDichotomyOnWith_id_of_gt hT hbound hgt⟩ hlam

/-- Under $\|T(t, s)\| \le K e^{a |t - s|}$, the uniform dichotomy spectrum is compact. -/
theorem isCompact_uniformDichotomySpectrum {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ}
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|)) :
    IsCompact (uniformDichotomySpectrum univ T Real.exp) :=
  isCompact_Icc.of_isClosed_subset (isClosed_uniformDichotomySpectrum T)
    (uniformDichotomySpectrum_subset_Icc hT hbound)

end SpectrumTopology

/-! ### 3. Stable/unstable subspaces, uniqueness, and local constancy of dichotomy projections -/

section SubspacesAndProjections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward-bounded (stable) subspace $S_\lambda(t)$ at time $t \in \mathbb{R}$. -/
def stableSubspace (T : ℝ → ℝ → E →L[ℝ] E) (lam t : ℝ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ τ : ℝ, t ≤ τ → ‖shiftedEvol T Real.exp lam τ t v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun τ hτ ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ τ hτ) (h₂ τ hτ))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun τ hτ ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC τ hτ) (abs_nonneg c)⟩

lemma stableSubspace_def (T : ℝ → ℝ → E →L[ℝ] E) (lam t : ℝ) :
    (stableSubspace T lam t : Set E) =
      {v : E | ∃ C : ℝ, ∀ τ : ℝ, t ≤ τ → ‖shiftedEvol T Real.exp lam τ t v‖ ≤ C} := rfl

@[simp, grind =]
lemma mem_stableSubspace_iff {T : ℝ → ℝ → E →L[ℝ] E} {lam t : ℝ} {v : E} :
    v ∈ stableSubspace T lam t ↔
      ∃ C : ℝ, ∀ τ : ℝ, t ≤ τ → ‖shiftedEvol T Real.exp lam τ t v‖ ≤ C := Iff.rfl

/-- Backward-bounded (unstable) subspace $U_\lambda(t)$ at time $t \in \mathbb{R}$. -/
def unstableSubspace (T : ℝ → ℝ → E →L[ℝ] E) (lam t : ℝ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ τ : ℝ, τ ≤ t → ‖shiftedEvol T Real.exp lam τ t v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun τ hτ ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ τ hτ) (h₂ τ hτ))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun τ hτ ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC τ hτ) (abs_nonneg c)⟩

lemma unstableSubspace_def (T : ℝ → ℝ → E →L[ℝ] E) (lam t : ℝ) :
    (unstableSubspace T lam t : Set E) =
      {v : E | ∃ C : ℝ, ∀ τ : ℝ, τ ≤ t → ‖shiftedEvol T Real.exp lam τ t v‖ ≤ C} := rfl

@[simp, grind =]
lemma mem_unstableSubspace_iff {T : ℝ → ℝ → E →L[ℝ] E} {lam t : ℝ} {v : E} :
    v ∈ unstableSubspace T lam t ↔
      ∃ C : ℝ, ∀ τ : ℝ, τ ≤ t → ‖shiftedEvol T Real.exp lam τ t v‖ ≤ C := Iff.rfl

/-- Monotonicity of $S_\lambda(t)$ in the spectral parameter $\lambda$. -/
theorem stableSubspace_mono (T : ℝ → ℝ → E →L[ℝ] E) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) (t : ℝ) :
    stableSubspace T lam₁ t ≤ stableSubspace T lam₂ t := by
  rintro v ⟨C, hC⟩
  refine ⟨C, fun τ hτ ↦ ?_⟩
  rw [shiftedEvol_exp_eq_smul T lam₂ lam₁ τ t, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith))).trans (hC τ hτ)

/-- Antitonicity of $U_\lambda(t)$ in the spectral parameter $\lambda$. -/
theorem unstableSubspace_anti (T : ℝ → ℝ → E →L[ℝ] E) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) (t : ℝ) :
    unstableSubspace T lam₂ t ≤ unstableSubspace T lam₁ t := by
  rintro v ⟨C, hC⟩
  refine ⟨C, fun τ hτ ↦ ?_⟩
  rw [shiftedEvol_exp_eq_smul T lam₁ lam₂ τ t, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith))).trans (hC τ hτ)

/-- Dichotomy projections commute with $T(t, s)$ for all $t, s \in \mathbb{R}$. -/
theorem HasContMuDichotomyOnWith.comm_all {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {lam ν N : ℝ}
    (h : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N) (t s : ℝ) :
    (T t s).comp (P s) = (P t).comp (T t s) := by
  have hle : ∀ {u v : ℝ}, v ≤ u → (T u v).comp (P v) = (P u).comp (T u v) := fun {u v} hvu ↦ by
    have hc := h.2.2.2.2.1 u (mem_univ _) v (mem_univ _) hvu
    rw [shiftedEvol_exp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at hc
    exact smul_right_injective _ (Real.exp_ne_zero _) hc
  exact (le_total s t).elim hle fun hts ↦ hT.comm_symm (hle hts)

/-- Uniform operator-norm bound $\|P(t)\| \le N$ for a uniform exponential dichotomy projection. -/
theorem HasContMuDichotomyOnWith.norm_proj_le {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {lam ν N : ℝ}
    (h : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N) (t : ℝ) :
    ‖P t‖ ≤ N := by
  have hf := h.2.2.2.2.2.2.1 t (mem_univ _) t (mem_univ _) le_rfl
  rwa [(hT.shifted lam).diag t, ContinuousLinearMap.id_comp, exp_div_exp_rpow, sub_self,
    mul_zero, Real.exp_zero, Real.rpow_zero, mul_one, mul_one] at hf

/-- Characterization of the dichotomy projection range: $\mathrm{range}\, P(t) = S_\lambda(t)$. -/
theorem stableSubspace_eq_range_proj {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {lam ν N : ℝ}
    (h : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N) (t : ℝ) :
    stableSubspace T lam t = LinearMap.range (P t : E →ₗ[ℝ] E) := by
  have hS := hT.shifted lam
  rcases h with ⟨hν, -, hN, hidem, hcomm, -, hfwd, hbwd⟩
  ext v
  simp only [mem_stableSubspace_iff, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨C, hC⟩; refine ⟨v, (sub_eq_zero.mp ?_).symm⟩
    set w := (ContinuousLinearMap.id ℝ E - P t) v
    have hbw : ∀ τ ≥ t, ‖w‖ ≤ N * Real.exp (-ν * (τ - t)) * max 0 C := fun τ hτ ↦ by
      have hcomm_τt := hcomm τ (mem_univ _) t (mem_univ _) hτ
      have hsub : (ContinuousLinearMap.id ℝ E - P τ) (shiftedEvol T Real.exp lam τ t v) =
          shiftedEvol T Real.exp lam τ t w := by
        have hc := DFunLike.congr_fun hcomm_τt v
        simp only [ContinuousLinearMap.comp_apply] at hc
        change shiftedEvol T Real.exp lam τ t v - P τ (shiftedEvol T Real.exp lam τ t v) =
          shiftedEvol T Real.exp lam τ t (v - P t v)
        rw [← hc, map_sub]
      have hcomp_id : ((contEvolBack (shiftedEvol T Real.exp lam) P t τ).comp
          (ContinuousLinearMap.id ℝ E - P τ)) (shiftedEvol T Real.exp lam τ t v) = w := by
        rw [contEvolBack_comp_id_sub_proj, hS.contEvolBack_eq (hidem τ (mem_univ _)) hcomm_τt,
          ContinuousLinearMap.comp_apply, hsub, hS.comp_symm_apply t τ w]
      have hb := hbwd t (mem_univ _) τ (mem_univ _) hτ
      rw [exp_div_exp_rpow, Real.rpow_zero, mul_one] at hb
      rw [← hcomp_id]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hb ((hC τ hτ).trans (le_max_right 0 C)) (norm_nonneg _)
          (mul_nonneg (by linarith) (Real.exp_nonneg _))
    have hlim : Tendsto (fun τ : ℝ ↦ N * Real.exp (-ν * (τ - t)) * max 0 C) atTop (𝓝 0) := by
      have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν)
        (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
      simpa [sub_eq_add_neg] using
        ((Real.tendsto_exp_atBot.comp hmul).const_mul N).mul_const (max 0 C)
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim ((eventually_ge_atTop t).mono hbw))
  · rintro ⟨x, rfl⟩; refine ⟨N * ‖P t x‖, fun τ hτ ↦ ?_⟩
    have hf := hfwd τ (mem_univ _) t (mem_univ _) hτ
    rw [exp_div_exp_rpow, Real.rpow_zero, mul_one] at hf
    have hpid : P t (P t x) = P t x := idempotent_apply_self (hidem t (mem_univ _)) x
    have h1 : ‖shiftedEvol T Real.exp lam τ t (P t x)‖ ≤ N * Real.exp (-ν * (τ - t)) * ‖P t x‖ := by
      calc
        ‖shiftedEvol T Real.exp lam τ t (P t x)‖
          = ‖((shiftedEvol T Real.exp lam τ t).comp (P t)) (P t x)‖ := by
              simp only [ContinuousLinearMap.comp_apply, hpid]
        _ ≤ ‖(shiftedEvol T Real.exp lam τ t).comp (P t)‖ * ‖P t x‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ N * Real.exp (-ν * (τ - t)) * ‖P t x‖ :=
              mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    have hexp : Real.exp (-ν * (τ - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by linarith) hexp) (norm_nonneg _))

/-- Characterization of the dichotomy projection kernel: $\ker P(t) = U_\lambda(t)$. -/
theorem unstableSubspace_eq_ker_proj {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {lam ν N : ℝ}
    (h : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N) (t : ℝ) :
    unstableSubspace T lam t = LinearMap.ker (P t : E →ₗ[ℝ] E) := by
  have hS := hT.shifted lam
  rcases h with ⟨hν, -, hN, hidem, hcomm, -, hfwd, hbwd⟩
  ext v
  simp only [mem_unstableSubspace_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨C, hC⟩
    have hbp : ∀ τ ≤ t, ‖P t v‖ ≤ N * Real.exp (-ν * (t - τ)) * max 0 C := fun τ hτ ↦ by
      have hc := DFunLike.congr_fun (hcomm t (mem_univ _) τ (mem_univ _) hτ)
        (shiftedEvol T Real.exp lam τ t v)
      simp only [ContinuousLinearMap.comp_apply] at hc
      have hPt_eq : ((shiftedEvol T Real.exp lam t τ).comp (P τ))
          (shiftedEvol T Real.exp lam τ t v) = P t v := by
        simp only [ContinuousLinearMap.comp_apply]; rw [hc, hS.comp_symm_apply t τ v]
      have hf := hfwd t (mem_univ _) τ (mem_univ _) hτ
      rw [exp_div_exp_rpow, Real.rpow_zero, mul_one] at hf
      rw [← hPt_eq]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hf ((hC τ hτ).trans (le_max_right 0 C)) (norm_nonneg _)
          (mul_nonneg (by linarith) (Real.exp_nonneg _))
    have hlim : Tendsto (fun τ : ℝ ↦ N * Real.exp (-ν * (t - τ)) * max 0 C) atBot (𝓝 0) := by
      have hsub : Tendsto (fun τ : ℝ ↦ t - τ) atBot atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop
      have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν) hsub
      simpa using ((Real.tendsto_exp_atBot.comp hmul).const_mul N).mul_const (max 0 C)
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim ((eventually_le_atBot t).mono hbp))
  · intro hPv; refine ⟨N * ‖v‖, fun τ hτ ↦ ?_⟩
    have hb := hbwd τ (mem_univ _) t (mem_univ _) hτ
    rw [exp_div_exp_rpow, Real.rpow_zero, mul_one] at hb
    have heval : ((contEvolBack (shiftedEvol T Real.exp lam) P τ t).comp
        (ContinuousLinearMap.id ℝ E - P t)) v = shiftedEvol T Real.exp lam τ t v := by
      rw [contEvolBack_comp_id_sub_proj,
        hS.contEvolBack_eq (hidem t (mem_univ _)) (hcomm t (mem_univ _) τ (mem_univ _) hτ),
        ContinuousLinearMap.comp_apply]
      simp [hPv]
    have hexp : Real.exp (-ν * (t - τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : ‖shiftedEvol T Real.exp lam τ t v‖ ≤ N * Real.exp (-ν * (t - τ)) * ‖v‖ := by
      rw [← heval]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by linarith) hexp) (norm_nonneg _))

/-- At any resolvent parameter $\lambda \notin \Sigma$, $S_\lambda(t) \cap U_\lambda(t) = \{0\}$. -/
theorem eq_zero_of_mem_stableSubspace_of_mem_unstableSubspace {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {lam t : ℝ}
    (hlam : lam ∉ uniformDichotomySpectrum univ T Real.exp) {v : E}
    (hs : v ∈ stableSubspace T lam t) (hu : v ∈ unstableSubspace T lam t) : v = 0 := by
  obtain ⟨ν, N, P, h⟩ := not_mem_uniformDichotomySpectrum_iff.mp hlam
  rw [stableSubspace_eq_range_proj hT h t] at hs
  rw [unstableSubspace_eq_ker_proj hT h t] at hu
  obtain ⟨x, rfl⟩ := hs
  have hker : P t (P t x) = 0 := hu
  rwa [idempotent_apply_self (h.2.2.2.1 t (mem_univ _)) x] at hker

private lemma eq_of_isIdempotentElem_range_ker {P₁ P₂ : E →L[ℝ] E}
    (h₁ : IsIdempotentElem P₁) (h₂ : IsIdempotentElem P₂)
    (hrange : LinearMap.range (P₁ : E →ₗ[ℝ] E) = LinearMap.range (P₂ : E →ₗ[ℝ] E))
    (hker : LinearMap.ker (P₁ : E →ₗ[ℝ] E) = LinearMap.ker (P₂ : E →ₗ[ℝ] E)) : P₁ = P₂ := by
  ext x
  obtain ⟨y, hy⟩ : P₁ x ∈ LinearMap.range (P₂ : E →ₗ[ℝ] E) := hrange ▸ ⟨x, rfl⟩
  have hP2_P1 : P₂ (P₁ x) = P₁ x := hy ▸ idempotent_apply_self h₂ y
  have h0 : P₂ (x - P₁ x) = 0 := by
    change x - P₁ x ∈ LinearMap.ker (P₂ : E →ₗ[ℝ] E)
    rw [← hker]; change P₁ (x - P₁ x) = 0; simp [idempotent_apply_self h₁ x]
  rw [map_sub, hP2_P1, sub_eq_zero] at h0
  exact h0.symm

/-- Uniqueness of the uniform exponential dichotomy projection family for $T_\lambda$. -/
theorem dichotomyProj_eq_of_dichotomy {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P₁ P₂ : ℝ → E →L[ℝ] E} {lam ν₁ N₁ ν₂ N₂ : ℝ}
    (h₁ : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P₁ Real.exp ν₁ 0 N₁)
    (h₂ : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P₂ Real.exp ν₂ 0 N₂) :
    P₁ = P₂ := by
  funext t
  exact eq_of_isIdempotentElem_range_ker (h₁.2.2.2.1 t (mem_univ _)) (h₂.2.2.2.1 t (mem_univ _))
    (by rw [← stableSubspace_eq_range_proj hT h₁ t, stableSubspace_eq_range_proj hT h₂ t])
    (by rw [← unstableSubspace_eq_ker_proj hT h₁ t, unstableSubspace_eq_ker_proj hT h₂ t])

/-- Time-invariance of $\dim \mathrm{range}\, P(t)$ for a uniform exponential dichotomy. -/
theorem finrank_range_dichotomyProj_eq {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {lam ν N : ℝ}
    (h : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N) (t s : ℝ) :
    Module.finrank ℝ (LinearMap.range (P t : E →ₗ[ℝ] E)) =
      Module.finrank ℝ (LinearMap.range (P s : E →ₗ[ℝ] E)) := by
  have hmap : ∀ {u v : ℝ} (w : LinearMap.range (P v : E →ₗ[ℝ] E)),
      T u v w.val ∈ LinearMap.range (P u : E →ₗ[ℝ] E) := fun {u v} w ↦ by
    obtain ⟨x, hx⟩ := w.property; refine ⟨T u v x, ?_⟩
    change P u (T u v x) = T u v w.val
    have hc := DFunLike.congr_fun (h.comm_all hT u v) x
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [← hc]; exact congrArg (T u v) hx
  exact (LinearEquiv.ofLinearMap
    { toFun := fun v ↦ ⟨T s t v.val, hmap v⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (T s t) u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (T s t) c v.val) }
    { toFun := fun w ↦ ⟨T t s w.val, hmap w⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (T t s) u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (T t s) c v.val) }
    (LinearMap.ext fun w ↦ Subtype.ext (hT.comp_symm_apply s t w.val))
    (LinearMap.ext fun v ↦ Subtype.ext (hT.comp_symm_apply t s v.val))).finrank_eq

/-- Canonical dichotomy projection family at a resolvent parameter $\lambda \notin \Sigma$; returns
the unique dichotomy projection of $T_\lambda$ when $\lambda \notin \Sigma$, and $0$ otherwise. -/
noncomputable def resolventProj (T : ℝ → ℝ → E →L[ℝ] E) (lam t : ℝ) : E →L[ℝ] E := by
  classical
  exact if h : ∃ (ν N : ℝ) (P : ℝ → E →L[ℝ] E),
      HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N then
    h.choose_spec.choose_spec.choose t
  else 0

lemma resolventProj_def (T : ℝ → ℝ → E →L[ℝ] E) (lam t : ℝ) :
    resolventProj T lam t = by
      classical
      exact if h : ∃ (ν N : ℝ) (P : ℝ → E →L[ℝ] E),
          HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N then
        h.choose_spec.choose_spec.choose t
      else 0 := rfl

/-- `resolventProj T lam` satisfies `HasContMuDichotomyOnWith` at every resolvent point. -/
theorem resolventProj_spec {T : ℝ → ℝ → E →L[ℝ] E} {lam : ℝ}
    (hlam : lam ∉ uniformDichotomySpectrum univ T Real.exp) :
    ∃ ν N : ℝ, HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) (resolventProj T lam)
      Real.exp ν 0 N := by
  have h := not_mem_uniformDichotomySpectrum_iff.mp hlam
  refine ⟨h.choose, h.choose_spec.choose, ?_⟩
  have heq : resolventProj T lam = h.choose_spec.choose_spec.choose := by
    funext t; rw [resolventProj_def]; split_ifs; rfl
  rw [heq]; exact h.choose_spec.choose_spec.choose_spec

/-- Any dichotomy projection for $T_\lambda$ equals `resolventProj T lam`. -/
theorem resolventProj_eq_of_dichotomy {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {P : ℝ → E →L[ℝ] E} {lam ν N : ℝ}
    (h : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lam) P Real.exp ν 0 N) :
    resolventProj T lam = P := by
  obtain ⟨_, _, h'⟩ := resolventProj_spec (not_mem_uniformDichotomySpectrum_iff.mpr ⟨ν, N, P, h⟩)
  exact dichotomyProj_eq_of_dichotomy hT h' h

/-- Local constancy of `resolventProj` on any compact interval $[\lambda_1, \lambda_2]$ in the
resolvent set. -/
theorem resolventProj_eq_of_Icc_subset_compl {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂)
    (hsub : Icc lam₁ lam₂ ⊆ (uniformDichotomySpectrum univ T Real.exp)ᶜ) :
    resolventProj T lam₁ = resolventProj T lam₂ := by
  set ρ := (uniformDichotomySpectrum univ T Real.exp)ᶜ
  set A : Set ℝ := {lam ∈ ρ | resolventProj T lam = resolventProj T lam₁}
  set B : Set ℝ := {lam ∈ ρ | resolventProj T lam ≠ resolventProj T lam₁}
  have hloc : ∀ lam₀ ∈ ρ, ∃ ν > 0, ∀ lam, |lam - lam₀| < ν →
      lam ∈ ρ ∧ resolventProj T lam = resolventProj T lam₀ := fun lam₀ hlam₀ ↦ by
    obtain ⟨ν, N, h₀⟩ := resolventProj_spec hlam₀
    refine ⟨ν, h₀.1, fun lam hdist ↦ ?_⟩
    have hlam := h₀.shifted_exp_of_abs_sub_lt hdist
    exact ⟨not_mem_uniformDichotomySpectrum_iff.mpr
      ⟨ν - |lam - lam₀|, N, resolventProj T lam₀, hlam⟩, resolventProj_eq_of_dichotomy hT hlam⟩
  have hA : IsOpen A := Metric.isOpen_iff.mpr fun lam₀ ⟨hρ₀, heq₀⟩ ↦ by
    obtain ⟨ν, hν, hball⟩ := hloc lam₀ hρ₀
    exact ⟨ν, hν, fun lam hlam ↦ by
      obtain ⟨hρ, heq⟩ := hball lam (by simpa [Real.dist_eq] using hlam)
      exact ⟨hρ, heq.trans heq₀⟩⟩
  have hB : IsOpen B := Metric.isOpen_iff.mpr fun lam₀ ⟨hρ₀, hne₀⟩ ↦ by
    obtain ⟨ν, hν, hball⟩ := hloc lam₀ hρ₀
    exact ⟨ν, hν, fun lam hlam ↦ by
      obtain ⟨hρ, heq⟩ := hball lam (by simpa [Real.dist_eq] using hlam)
      exact ⟨hρ, heq.symm ▸ hne₀⟩⟩
  by_contra hne
  obtain ⟨_, -, hA', hB'⟩ := isPreconnected_Icc A B hA hB
    (fun lam hlam ↦ (em (resolventProj T lam = resolventProj T lam₁)).imp
      (fun h ↦ ⟨hsub hlam, h⟩) (fun h ↦ ⟨hsub hlam, h⟩))
    ⟨lam₁, left_mem_Icc.mpr hle, hsub (left_mem_Icc.mpr hle), rfl⟩
    ⟨lam₂, right_mem_Icc.mpr hle, hsub (right_mem_Icc.mpr hle), Ne.symm hne⟩
  exact hB'.2 hA'.2

/-- Ordering relations for resolvent projections when $\lambda_1 \le \lambda_2$ lie in the
resolvent set. -/
theorem resolventProj_comp_of_le {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂)
    (h₁ : lam₁ ∉ uniformDichotomySpectrum univ T Real.exp)
    (h₂ : lam₂ ∉ uniformDichotomySpectrum univ T Real.exp) (t : ℝ) :
    (resolventProj T lam₂ t).comp (resolventProj T lam₁ t) = resolventProj T lam₁ t ∧
    (resolventProj T lam₁ t).comp (resolventProj T lam₂ t) = resolventProj T lam₁ t := by
  obtain ⟨_, _, hd₁⟩ := resolventProj_spec h₁
  obtain ⟨_, _, hd₂⟩ := resolventProj_spec h₂
  have hid₂ := hd₂.2.2.2.1 t (mem_univ _)
  constructor
  · ext x
    obtain ⟨y, hy⟩ : resolventProj T lam₁ t x ∈
        LinearMap.range (resolventProj T lam₂ t : E →ₗ[ℝ] E) := by
      rw [← stableSubspace_eq_range_proj hT hd₂ t]
      exact stableSubspace_mono T hle t ((stableSubspace_eq_range_proj hT hd₁ t).symm ▸ ⟨x, rfl⟩)
    simp only [ContinuousLinearMap.comp_apply]
    exact hy ▸ idempotent_apply_self hid₂ y
  · ext x
    have h0 : resolventProj T lam₁ t (x - resolventProj T lam₂ t x) = 0 := by
      change x - resolventProj T lam₂ t x ∈ LinearMap.ker (resolventProj T lam₁ t : E →ₗ[ℝ] E)
      rw [← unstableSubspace_eq_ker_proj hT hd₁ t]
      apply unstableSubspace_anti T hle t
      rw [unstableSubspace_eq_ker_proj hT hd₂ t]
      change resolventProj T lam₂ t (x - resolventProj T lam₂ t x) = 0
      simp [idempotent_apply_self hid₂ x]
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm

end SubspacesAndProjections

/-! ### 4. Stable dimension monotonicity and gap filling -/

section StableFinrank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dimension of the forward-bounded subspace $S_\lambda(0)$ at time $0$. -/
noncomputable def stableFinrank (T : ℝ → ℝ → E →L[ℝ] E) (lam : ℝ) : ℕ :=
  Module.finrank ℝ (stableSubspace T lam 0)

lemma stableFinrank_def (T : ℝ → ℝ → E →L[ℝ] E) (lam : ℝ) :
    stableFinrank T lam = Module.finrank ℝ (stableSubspace T lam 0) := rfl

variable [FiniteDimensional ℝ E]

/-- The stable dimension $\lambda \mapsto \dim S_\lambda(0)$ is monotone nondecreasing. -/
theorem monotone_stableFinrank (T : ℝ → ℝ → E →L[ℝ] E) : Monotone (stableFinrank T) :=
  fun _ _ hle ↦ Submodule.finrank_mono (stableSubspace_mono T hle 0)

lemma stableFinrank_le (T : ℝ → ℝ → E →L[ℝ] E) (lam : ℝ) :
    stableFinrank T lam ≤ Module.finrank ℝ E := Submodule.finrank_le _

/-- Gap-filling theorem: if $\lambda_1 \le \lambda_2$ lie in the resolvent set with equal stable
dimension, then $[\lambda_1, \lambda_2]$ lies in the resolvent set. -/
theorem Icc_subset_compl_of_finrank_eq {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂)
    (h₁ : lam₁ ∉ uniformDichotomySpectrum univ T Real.exp)
    (h₂ : lam₂ ∉ uniformDichotomySpectrum univ T Real.exp)
    (hdim : stableFinrank T lam₁ = stableFinrank T lam₂) :
    Icc lam₁ lam₂ ⊆ (uniformDichotomySpectrum univ T Real.exp)ᶜ := by
  obtain ⟨ν₁, N₁, hd₁⟩ := resolventProj_spec h₁
  obtain ⟨ν₂, N₂, hd₂⟩ := resolventProj_spec h₂
  set P₁ := resolventProj T lam₁
  set P₂ := resolventProj T lam₂
  have hP_eq : P₁ = P₂ := by
    funext t
    have hrange_le : LinearMap.range (P₁ t : E →ₗ[ℝ] E) ≤ LinearMap.range (P₂ t : E →ₗ[ℝ] E) := by
      rw [← stableSubspace_eq_range_proj hT hd₁ t, ← stableSubspace_eq_range_proj hT hd₂ t]
      exact stableSubspace_mono T hle t
    have hrange_dim : Module.finrank ℝ (LinearMap.range (P₁ t : E →ₗ[ℝ] E)) =
        Module.finrank ℝ (LinearMap.range (P₂ t : E →ₗ[ℝ] E)) := by
      rw [finrank_range_dichotomyProj_eq hT hd₁ t 0, finrank_range_dichotomyProj_eq hT hd₂ t 0,
        ← stableSubspace_eq_range_proj hT hd₁ 0, ← stableSubspace_eq_range_proj hT hd₂ 0]
      exact hdim
    have hker_le : LinearMap.ker (P₂ t : E →ₗ[ℝ] E) ≤ LinearMap.ker (P₁ t : E →ₗ[ℝ] E) := by
      rw [← unstableSubspace_eq_ker_proj hT hd₂ t, ← unstableSubspace_eq_ker_proj hT hd₁ t]
      exact unstableSubspace_anti T hle t
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker (P₁ t : E →ₗ[ℝ] E)
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker (P₂ t : E →ₗ[ℝ] E)
    exact eq_of_isIdempotentElem_range_ker (hd₁.2.2.2.1 t (mem_univ _))
      (hd₂.2.2.2.1 t (mem_univ _)) (Submodule.eq_of_le_of_finrank_eq hrange_le hrange_dim)
      (Submodule.eq_of_le_of_finrank_eq hker_le (by omega)).symm
  rw [← hP_eq] at hd₂
  intro lam ⟨hlam₁, hlam₂⟩
  rw [mem_compl_iff, not_mem_uniformDichotomySpectrum_iff]
  refine ⟨min ν₁ ν₂, max N₁ N₂, P₁, mk_exp_dichotomy hT (lt_min hd₁.1 hd₂.1)
    (hd₁.2.2.1.trans (le_max_left N₁ N₂)) (fun t ↦ hd₁.2.2.2.1 t (mem_univ _))
    (fun t s hst ↦ by
      rw [shiftedEvol_exp_eq_smul T lam lam₁ t s, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, hd₁.2.2.2.2.1 t (mem_univ _) s (mem_univ _) hst])
    (fun t s hst ↦ ?_) (fun t s hts ↦ ?_)⟩
  · have hf := hd₁.2.2.2.2.2.2.1 t (mem_univ _) s (mem_univ _) hst
    rw [exp_div_exp_rpow, Real.rpow_zero, mul_one] at hf
    rw [shiftedEvol_exp_eq_smul T lam lam₁ t s, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp₁ : Real.exp (-(lam - lam₁) * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp₂ : Real.exp (-ν₁ * (t - s)) ≤ Real.exp (-min ν₁ ν₂ * (t - s)) :=
      Real.exp_le_exp.mpr (by have := min_le_left ν₁ ν₂; nlinarith)
    exact ((mul_le_of_le_one_left (norm_nonneg _) hexp₁).trans hf).trans
      (mul_le_mul (le_max_left N₁ N₂) hexp₂ (Real.exp_nonneg _)
        (by linarith [hd₁.2.2.1, le_max_left N₁ N₂]))
  · have hb := hd₂.2.2.2.2.2.2.2 t (mem_univ _) s (mem_univ _) hts
    rw [contEvolBack_comp_id_sub_proj, (hT.shifted lam₂).contEvolBack_eq
      (hd₂.2.2.2.1 s (mem_univ _)) (hd₂.2.2.2.2.1 s (mem_univ _) t (mem_univ _) hts),
      exp_div_exp_rpow, Real.rpow_zero, mul_one] at hb
    rw [shiftedEvol_exp_eq_smul T lam lam₂ t s, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp₁ : Real.exp (-(lam - lam₂) * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp₂ : Real.exp (-ν₂ * (s - t)) ≤ Real.exp (-min ν₁ ν₂ * (s - t)) :=
      Real.exp_le_exp.mpr (by have := min_le_right ν₁ ν₂; nlinarith)
    exact ((mul_le_of_le_one_left (norm_nonneg _) hexp₁).trans hb).trans
      (mul_le_mul (le_max_right N₁ N₂) hexp₂ (Real.exp_nonneg _)
        (by linarith [hd₂.2.2.1, le_max_right N₁ N₂]))

end StableFinrank

/-! ### 5. Sacker–Sell Uniform Dichotomy Spectrum Decomposition -/

section SackerSellDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isOpen_stableFinrank_level {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (k : ℕ) :
    IsOpen {lam ∈ (uniformDichotomySpectrum univ T Real.exp)ᶜ | stableFinrank T lam = k} :=
  Metric.isOpen_iff.mpr fun lam₀ ⟨hρ₀, hdim₀⟩ ↦ by
    obtain ⟨ν, N, hd₀⟩ := resolventProj_spec hρ₀
    refine ⟨ν, hd₀.1, fun lam hlam ↦ ?_⟩
    have hd := hd₀.shifted_exp_of_abs_sub_lt (by simpa [Real.dist_eq] using hlam)
    refine ⟨not_mem_uniformDichotomySpectrum_iff.mpr
      ⟨ν - |lam - lam₀|, N, resolventProj T lam₀, hd⟩, ?_⟩
    rw [stableFinrank_def, stableSubspace_eq_range_proj hT hd 0,
      ← stableSubspace_eq_range_proj hT hd₀ 0]
    exact hdim₀

variable [FiniteDimensional ℝ E]

private lemma ordConnected_stableFinrank_level {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) (k : ℕ) :
    OrdConnected {lam ∈ (uniformDichotomySpectrum univ T Real.exp)ᶜ | stableFinrank T lam = k} :=
  ⟨fun _ hx _ hy _ hz ↦
    ⟨Icc_subset_compl_of_finrank_eq hT (hz.1.trans hz.2) hx.1 hy.1 (hx.2.trans hy.2.symm) hz,
      le_antisymm ((monotone_stableFinrank T hz.2).trans_eq hy.2)
        (hx.2.symm.trans_le (monotone_stableFinrank T hz.1))⟩⟩

private lemma exists_shift_mem_of_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ δ > 0, x - δ ∈ U ∧ x + δ ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨ε / 2, half_pos hε, hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]; linarith
  · rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
      abs_of_pos (half_pos hε)]; linarith

private lemma compl_iUnion_open_ordConnected {d : ℕ} (hd : 0 < d) {a : ℝ}
    {f : ℝ → ℕ} (hf_mono : Monotone f) (hf_le : ∀ x, f x ≤ d) {ρ : Set ℝ}
    (hopen : ∀ k, IsOpen {x ∈ ρ | f x = k}) (hconv : ∀ k, OrdConnected {x ∈ ρ | f x = k})
    (hIio : Iio (-a) ⊆ {x ∈ ρ | f x = 0}) (hIoi : Ioi a ⊆ {x ∈ ρ | f x = d}) :
    ∃ (n : ℕ) (a_end b_end : Fin n → ℝ),
      1 ≤ n ∧ n ≤ d ∧ (∀ i, a_end i ≤ b_end i) ∧ (∀ i j, i < j → b_end i < a_end j) ∧
      ρᶜ = ⋃ i : Fin n, Icc (a_end i) (b_end i) := by
  classical
  set U : ℕ → Set ℝ := fun k ↦ {x ∈ ρ | f x = k}
  have hU_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → ∀ x ∈ U k₁, ∀ y ∈ U k₂, x < y := fun hk x hx y hy ↦ by
    by_contra hnot; have := hf_mono (not_lt.mp hnot); rw [hx.2, hy.2] at this; omega
  set S : Finset ℕ := (Finset.range (d + 1)).filter (fun k ↦ (U k).Nonempty)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos d), ⟨-a - 1, hIio (show -a - 1 < -a by linarith)⟩⟩
  have hdS : d ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self d), ⟨a + 1, hIoi (show a < a + 1 by linarith)⟩⟩
  have hS_ge : 2 ≤ S.card := by
    have hsub : ({0, d} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair (Nat.ne_of_lt hd)) ▸ Finset.card_le_card hsub
  have hS_le : S.card ≤ d + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (d + 1))
  set n := S.card - 1
  have hn1 : 1 ≤ n := by omega
  have hScard : S.card = n + 1 := by omega
  let ks : Fin (n + 1) ↪o ℕ := S.orderEmbOfFin hScard
  have hks_mem : ∀ j, ks j ∈ S := Finset.orderEmbOfFin_mem S hScard
  have hks_ne : ∀ j, (U (ks j)).Nonempty := fun j ↦ (Finset.mem_filter.mp (hks_mem j)).2
  have hks_surj : ∀ k ∈ S, ∃ j : Fin (n + 1), ks j = k := fun k hk ↦ by
    have : k ∈ Set.range ks := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hk
    exact this
  have hks_zero : ks 0 = 0 := by
    obtain ⟨j, hj⟩ := hks_surj 0 h0S; have := ks.monotone (Fin.zero_le j); omega
  have hks_last : ks (Fin.last n) = d := by
    obtain ⟨j, hj⟩ := hks_surj d hdS; have := ks.monotone (Fin.le_last j)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hks_mem (Fin.last n))).1)
    omega
  have hbddA : ∀ i : Fin n, BddAbove (U (ks i.castSucc)) := fun i ↦
    let ⟨y, hy⟩ := hks_ne i.succ
    ⟨y, fun x hx ↦ (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le⟩
  have hbddB : ∀ i : Fin n, BddBelow (U (ks i.succ)) := fun i ↦
    let ⟨x, hx⟩ := hks_ne i.castSucc
    ⟨x, fun y hy ↦ (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le⟩
  set a_end : Fin n → ℝ := fun i ↦ sSup (U (ks i.castSucc))
  set b_end : Fin n → ℝ := fun i ↦ sInf (U (ks i.succ))
  refine ⟨n, a_end, b_end, hn1, by omega,
    fun i ↦ le_csInf (hks_ne i.succ) fun y hy ↦ csSup_le (hks_ne i.castSucc) fun x hx ↦
      (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le,
    fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hks_ne i.succ
    obtain ⟨δ, hδ, hminus, hplus⟩ := exists_shift_mem_of_isOpen (hopen (ks i.succ)) hx₀
    have h2 : x₀ + δ ≤ a_end j := (show i.succ ≤ j.castSucc from hij).eq_or_lt.elim
      (fun h ↦ le_csSup (hbddA j) (h ▸ hplus)) fun hlt ↦
        let ⟨y, hy⟩ := hks_ne j.castSucc
        (hU_lt (ks.strictMono hlt) _ hplus y hy).le.trans (le_csSup (hbddA j) hy)
    linarith [csInf_le (hbddB i) hminus]
  · ext lam; constructor
    · intro hlam; by_contra hnot
      simp only [mem_iUnion, mem_Icc, not_exists, not_and_or, not_le] at hnot
      refine hlam ?_
      by_cases hlt0 : lam < a_end ⟨0, hn1⟩
      · obtain ⟨y, hy, hlamy⟩ := (lt_csSup_iff (hbddA ⟨0, hn1⟩) (hks_ne 0)).mp hlt0
        have hx : min (-a - 1) (lam - 1) ∈ U (ks 0) := by
          rw [hks_zero]; exact hIio (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        exact ((hconv (ks 0)).out hx hy ⟨(min_le_right _ _).trans (by linarith), hlamy.le⟩).1
      · push Not at hlt0
        set F : Finset (Fin n) := Finset.univ.filter (fun i ↦ b_end i < lam)
        have hFne : F.Nonempty := ⟨⟨0, hn1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hnot ⟨0, hn1⟩).resolve_left (not_lt.mpr hlt0)⟩⟩
        set i₀ := F.max' hFne
        have hi₀_gt : b_end i₀ < lam := (Finset.mem_filter.mp (Finset.max'_mem F hFne)).2
        by_cases hlast : i₀.val + 1 < n
        · set i₁ : Fin n := ⟨i₀.val + 1, hlast⟩
          have hi₁_not : ¬ b_end i₁ < lam := fun hlt ↦ by
            have : i₀.val + 1 ≤ i₀.val :=
              Finset.le_max' F i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            omega
          obtain ⟨x, hx, hxlam⟩ := (csInf_lt_iff (hbddB i₀) (hks_ne i₀.succ)).mp hi₀_gt
          obtain ⟨y, hy, hlamy⟩ := (lt_csSup_iff (hbddA i₁) (hks_ne i₁.castSucc)).mp
            ((hnot i₁).resolve_right hi₁_not)
          rw [← (Fin.ext rfl : i₀.succ = i₁.castSucc)] at hy
          exact ((hconv (ks i₀.succ)).out hx hy ⟨hxlam.le, hlamy.le⟩).1
        · obtain ⟨x, hx, hxlam⟩ := (csInf_lt_iff (hbddB i₀) (hks_ne i₀.succ)).mp hi₀_gt
          rw [show i₀.succ = Fin.last n from Fin.ext (by change i₀.val + 1 = n; omega)] at hx
          have hy : max (a + 1) (lam + 1) ∈ U (ks (Fin.last n)) := by
            rw [hks_last]; exact hIoi (lt_of_lt_of_le (by linarith) (le_max_left _ _))
          exact ((hconv (ks (Fin.last n))).out hx hy
            ⟨hxlam.le, (by linarith : lam ≤ lam + 1).trans (le_max_right _ _)⟩).1
    · intro hmem; simp only [mem_iUnion, mem_Icc] at hmem
      obtain ⟨i, ha_le, hb_le⟩ := hmem; intro hρ
      obtain ⟨j, hj⟩ := hks_surj (f lam) <| Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_le lam)), ⟨lam, hρ, rfl⟩⟩
      obtain ⟨δ, hδ, hminus, hplus⟩ := exists_shift_mem_of_isOpen (hopen (ks j)) ⟨hρ, hj.symm⟩
      by_cases hji : j ≤ i.castSucc
      · have hle_a : lam + δ ≤ a_end i := hji.eq_or_lt.elim
          (fun h ↦ le_csSup (hbddA i) (h ▸ hplus)) fun hlt ↦
            let ⟨y, hy⟩ := hks_ne i.castSucc
            (hU_lt (ks.strictMono hlt) _ hplus y hy).le.trans (le_csSup (hbddA i) hy)
        linarith
      · have hij : i.succ ≤ j := by
          have : i.val < j.val := not_le.mp hji; change i.val + 1 ≤ j.val; omega
        have hge_b : b_end i ≤ lam - δ := hij.eq_or_lt.elim
          (fun h ↦ csInf_le (hbddB i) (h ▸ hminus)) fun hlt ↦
            let ⟨x, hx⟩ := hks_ne i.succ
            (csInf_le (hbddB i) hx).trans (hU_lt (ks.strictMono hlt) x hx _ hminus).le
        linarith

/-- **Sacker–Sell Uniform Dichotomy Spectrum Decomposition**: for an invertible whole-line
evolution family $T$ on a nontrivial finite-dimensional real normed space $E$ satisfying
$\|T(t, s)\| \le K e^{a |t - s|}$, the uniform exponential dichotomy spectrum decomposes as a
disjoint union of $1 \le n \le \dim E$ compact intervals
$[a_1, b_1] \cup \cdots \cup [a_n, b_n] \subseteq [-a, a]$. -/
theorem exists_sackerSell_decomposition [Nontrivial E] {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ}
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|)) :
    ∃ (n : ℕ) (a_end b_end : Fin n → ℝ),
      1 ≤ n ∧ n ≤ Module.finrank ℝ E ∧
      (∀ i : Fin n, a_end i ≤ b_end i) ∧
      (∀ i : Fin n, -a ≤ a_end i ∧ b_end i ≤ a) ∧
      (∀ i j : Fin n, i < j → b_end i < a_end j) ∧
      uniformDichotomySpectrum univ T Real.exp = ⋃ i : Fin n, Icc (a_end i) (b_end i) := by
  have hIio : Iio (-a) ⊆ {lam ∈ (uniformDichotomySpectrum univ T Real.exp)ᶜ |
      stableFinrank T lam = 0} := fun lam hlam ↦ by
    have hd := hasContMuDichotomyOnWith_zero_of_lt hT hbound hlam
    refine ⟨not_mem_uniformDichotomySpectrum_iff.mpr ⟨-a - lam, max 1 K, fun _ ↦ 0, hd⟩, ?_⟩
    rw [stableFinrank_def, stableSubspace_eq_range_proj hT hd 0]
    change Module.finrank ℝ (LinearMap.range (0 : E →ₗ[ℝ] E)) = 0; simp
  have hIoi : Ioi a ⊆ {lam ∈ (uniformDichotomySpectrum univ T Real.exp)ᶜ |
      stableFinrank T lam = Module.finrank ℝ E} := fun lam hlam ↦ by
    have hd := hasContMuDichotomyOnWith_id_of_gt hT hbound hlam
    refine ⟨not_mem_uniformDichotomySpectrum_iff.mpr
      ⟨lam - a, max 1 K, fun _ ↦ ContinuousLinearMap.id ℝ E, hd⟩, ?_⟩
    rw [stableFinrank_def, stableSubspace_eq_range_proj hT hd 0]
    change Module.finrank ℝ (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) = Module.finrank ℝ E
    rw [LinearMap.range_id, finrank_top]
  obtain ⟨n, a_end, b_end, hn1, hnd, hab, hsep, hspec⟩ := compl_iUnion_open_ordConnected
    Module.finrank_pos (monotone_stableFinrank T) (stableFinrank_le T)
    (isOpen_stableFinrank_level hT) (ordConnected_stableFinrank_level hT) hIio hIoi
  rw [compl_compl] at hspec
  have hsub := uniformDichotomySpectrum_subset_Icc hT hbound
  exact ⟨n, a_end, b_end, hn1, hnd, hab, fun i ↦
    ⟨(hsub (hspec ▸ mem_iUnion.mpr ⟨i, le_rfl, hab i⟩)).1,
      (hsub (hspec ▸ mem_iUnion.mpr ⟨i, hab i, le_rfl⟩)).2⟩, hsep, hspec⟩

end SackerSellDecomposition

/-! ### 6. Canonical invariant spectral subbundle projections and block growth bounds -/

section SpectralProjections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma fin_sum_sub_telescoping {M : Type*} [AddCommGroup M] :
    ∀ {n : ℕ} (f : Fin (n + 1) → M),
      ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescoping (fun k : Fin (n + 1) ↦ f k.castSucc)
    change (∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc)) +
        (f (Fin.last (n + 1)) - f (Fin.last n).castSucc) = f (Fin.last (n + 1)) - f 0
    rw [ih, Fin.castSucc_zero]; abel

private lemma forward_block_bound {T : ℝ → ℝ → E →L[ℝ] E} {P Q : ℝ → E →L[ℝ] E}
    {lamR νR NR M b_i η : ℝ} (hη : lamR ≤ b_i + η)
    (hdR : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lamR) P Real.exp νR 0 NR)
    (hPQ : ∀ s, (P s).comp (Q s) = Q s) (hQnorm : ∀ s, ‖Q s‖ ≤ M) {t s : ℝ} (hst : s ≤ t) :
    ‖(T t s).comp (Q s)‖ ≤ (NR * M) * Real.exp ((b_i + η) * (t - s)) := by
  have hf := hdR.2.2.2.2.2.2.1 t (mem_univ _) s (mem_univ _) hst
  rw [exp_div_exp_rpow, Real.rpow_zero, mul_one, shiftedEvol_exp,
    ContinuousLinearMap.smul_comp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hf
  have hTP : ‖(T t s).comp (P s)‖ ≤ NR * Real.exp ((lamR - νR) * (t - s)) := by
    rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-lamR * (t - s)))]
    refine hf.trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp _) NR, mul_assoc, ← Real.exp_add]; congr 2; ring
  have h0 : 0 ≤ t - s := sub_nonneg.mpr hst
  have hexp : Real.exp ((lamR - νR) * (t - s)) ≤ Real.exp ((b_i + η) * (t - s)) :=
    Real.exp_le_exp.mpr (by nlinarith [hdR.1])
  have hNR : 0 ≤ NR := by linarith [hdR.2.2.1]
  calc
    ‖(T t s).comp (Q s)‖ = ‖((T t s).comp (P s)).comp (Q s)‖ := by
        rw [ContinuousLinearMap.comp_assoc, hPQ s]
    _ ≤ ‖(T t s).comp (P s)‖ * ‖Q s‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (NR * Real.exp ((b_i + η) * (t - s))) * M :=
        mul_le_mul (hTP.trans (mul_le_mul_of_nonneg_left hexp hNR)) (hQnorm s) (norm_nonneg _)
          (mul_nonneg hNR (Real.exp_nonneg _))
    _ = (NR * M) * Real.exp ((b_i + η) * (t - s)) := by ring

private lemma backward_block_bound {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsInvertibleWholeLineEvol T)
    {P Q : ℝ → E →L[ℝ] E} {lamL νL NL M a_i η : ℝ} (hη : a_i - η ≤ lamL)
    (hdL : HasContMuDichotomyOnWith univ (shiftedEvol T Real.exp lamL) P Real.exp νL 0 NL)
    (hIdPQ : ∀ s, (ContinuousLinearMap.id ℝ E - P s).comp (Q s) = Q s) (hQnorm : ∀ s, ‖Q s‖ ≤ M)
    {t s : ℝ} (hts : t ≤ s) :
    ‖(T t s).comp (Q s)‖ ≤ (NL * M) * Real.exp ((a_i - η) * (t - s)) := by
  have hb := hdL.2.2.2.2.2.2.2 t (mem_univ _) s (mem_univ _) hts
  rw [contEvolBack_comp_id_sub_proj,
    (hT.shifted lamL).contEvolBack_eq (hdL.2.2.2.1 s (mem_univ _))
      (hdL.2.2.2.2.1 s (mem_univ _) t (mem_univ _) hts),
    exp_div_exp_rpow, Real.rpow_zero, mul_one, shiftedEvol_exp,
    ContinuousLinearMap.smul_comp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hb
  have hTP : ‖(T t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
      NL * Real.exp ((lamL + νL) * (t - s)) := by
    rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-lamL * (t - s)))]
    refine hb.trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp _) NL, mul_assoc, ← Real.exp_add]; congr 2; ring
  have h0 : t - s ≤ 0 := sub_nonpos.mpr hts
  have hexp : Real.exp ((lamL + νL) * (t - s)) ≤ Real.exp ((a_i - η) * (t - s)) :=
    Real.exp_le_exp.mpr (by nlinarith [hdL.1])
  have hNL : 0 ≤ NL := by linarith [hdL.2.2.1]
  calc
    ‖(T t s).comp (Q s)‖ = ‖((T t s).comp (ContinuousLinearMap.id ℝ E - P s)).comp (Q s)‖ := by
        rw [ContinuousLinearMap.comp_assoc, hIdPQ s]
    _ ≤ ‖(T t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ * ‖Q s‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (NL * Real.exp ((a_i - η) * (t - s))) * M :=
        mul_le_mul (hTP.trans (mul_le_mul_of_nonneg_left hexp hNL)) (hQnorm s) (norm_nonneg _)
          (mul_nonneg hNL (Real.exp_nonneg _))
    _ = (NL * M) * Real.exp ((a_i - η) * (t - s)) := by ring

private lemma exists_gap_points {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {a_end b_end : Fin n → ℝ}
    (hab : ∀ i : Fin n, a_end i ≤ b_end i)
    (hsep : ∀ i j : Fin n, i < j → b_end i < a_end j) :
    ∃ γ : Fin (n + 1) → ℝ,
      γ 0 < -a ∧ a < γ (Fin.last n) ∧ StrictMono γ ∧
      (∀ i : Fin n, γ i.castSucc < a_end i) ∧ (∀ i : Fin n, b_end i < γ i.succ) := by
  let γ : Fin (n + 1) → ℝ := fun k ↦
    if h0 : k.val = 0 then min (-a) (a_end ⟨0, hn⟩) - 1
    else if hlt : k.val < n then (b_end ⟨k.val - 1, by omega⟩ + a_end ⟨k.val, hlt⟩) / 2
    else max a (b_end ⟨n - 1, by omega⟩) + 1
  have hγ0 : γ 0 = min (-a) (a_end ⟨0, hn⟩) - 1 := by simp [γ]
  have hγn : γ (Fin.last n) = max a (b_end ⟨n - 1, by omega⟩) + 1 := by
    have : n ≠ 0 := by omega
    simp [γ, this]
  have hlt_a : ∀ i : Fin n, γ i.castSucc < a_end i := fun i ↦ by
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, hn⟩ := Fin.ext h0; subst hi
      change γ 0 < a_end ⟨0, hn⟩; rw [hγ0]; linarith [min_le_right (-a) (a_end ⟨0, hn⟩)]
    · have hval : γ i.castSucc = (b_end ⟨i.val - 1, by omega⟩ + a_end i) / 2 := by
        dsimp only [γ]; split_ifs with h1 h2
        · exfalso; exact h0 (by simpa using h1)
        · rfl
        · exfalso; exact h2 (by simp [i.isLt])
      rw [hval]
      linarith [hsep ⟨i.val - 1, by omega⟩ i (by change i.val - 1 < i.val; omega)]
  have hgt_b : ∀ i : Fin n, b_end i < γ i.succ := fun i ↦ by
    by_cases hlt : i.val + 1 < n
    · have hval : γ i.succ = (b_end i + a_end ⟨i.val + 1, hlt⟩) / 2 := by
        dsimp only [γ]; split_ifs with h1 h2
        · simp at h1
        · rfl
        · exfalso; exact h2 (by simpa using hlt)
      rw [hval]
      linarith [hsep i ⟨i.val + 1, hlt⟩ (Nat.lt_succ_self i.val)]
    · have heq : i.succ = Fin.last n := Fin.ext (by change i.val + 1 = n; omega)
      have hi : i = ⟨n - 1, by omega⟩ := Fin.ext (by change i.val = n - 1; omega)
      rw [heq, hγn, hi]; linarith [le_max_right a (b_end ⟨n - 1, by omega⟩)]
  have hstrict : StrictMono γ := by
    have hstep : ∀ i : Fin n, γ i.castSucc < γ i.succ := fun i ↦
      (hlt_a i).trans ((hab i).trans_lt (hgt_b i))
    intro j₁ j₂ hlt
    have hrec : ∀ m : ℕ, ∀ hjm : j₁.val + m + 1 < n + 1, γ j₁ < γ ⟨j₁.val + m + 1, hjm⟩ := by
      intro m; induction m with
      | zero => intro hjm; exact hstep ⟨j₁.val, by omega⟩
      | succ m ih => intro hjm; exact (ih (by omega)).trans (hstep ⟨j₁.val + m + 1, by omega⟩)
    have hm : j₁.val + (j₂.val - j₁.val - 1) + 1 = j₂.val := by omega
    simpa [hm] using hrec (j₂.val - j₁.val - 1) (by omega)
  exact ⟨γ, by rw [hγ0]; linarith [min_le_left (-a) (a_end ⟨0, hn⟩)],
    by rw [hγn]; linarith [le_max_left a (b_end ⟨n - 1, by omega⟩)], hstrict, hlt_a, hgt_b⟩

/-- **Spectral Subbundle Projections Corollary**: given a Sacker–Sell interval decomposition
$\Sigma = \bigcup_{i=1}^n [a_i, b_i]$ of an invertible whole-line evolution family $T$ satisfying
$\|T(t, s)\| \le K e^{a |t - s|}$, there exist canonical invariant bounded projections
$Q_i(t)$ ($i \in \mathrm{Fin}\, n$) forming a resolution of the identity and satisfying sharp
exponential block growth bounds on each spectral interval $[a_i, b_i]$. -/
theorem exists_sackerSell_spectralProjections {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a : ℝ}
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {n : ℕ} (hn : 1 ≤ n) {a_end b_end : Fin n → ℝ}
    (hab : ∀ i : Fin n, a_end i ≤ b_end i)
    (hsep : ∀ i j : Fin n, i < j → b_end i < a_end j)
    (hspec : uniformDichotomySpectrum univ T Real.exp = ⋃ i : Fin n, Icc (a_end i) (b_end i)) :
    ∃ Q : Fin n → ℝ → E →L[ℝ] E,
      (∀ i t, IsIdempotentElem (Q i t)) ∧
      (∀ i j t, i ≠ j → (Q i t).comp (Q j t) = 0) ∧
      (∀ t, ∑ i : Fin n, Q i t = ContinuousLinearMap.id ℝ E) ∧
      (∀ i t s, (T t s).comp (Q i s) = (Q i t).comp (T t s)) ∧
      (∀ η : ℝ, 0 < η → ∃ C > 0, ∀ i t s,
        (s ≤ t → ‖(T t s).comp (Q i s)‖ ≤ C * Real.exp ((b_end i + η) * (t - s))) ∧
        (t ≤ s → ‖(T t s).comp (Q i s)‖ ≤ C * Real.exp ((a_end i - η) * (t - s)))) := by
  have ha_mono : Monotone a_end := fun i j hij ↦
    hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hab i).trans (hsep i j hlt).le
  have hb_mono : Monotone b_end := fun i j hij ↦
    hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hsep i j hlt).le.trans (hab j)
  obtain ⟨γ, hγ0, hγn, hγ_strict, hγ_lt_a, hb_lt_γ⟩ := exists_gap_points hn a hab hsep
  have hγ_compl : ∀ k : Fin (n + 1), γ k ∉ uniformDichotomySpectrum univ T Real.exp := fun k ↦ by
    rw [hspec, mem_iUnion]; rintro ⟨i, ha_le, hb_le⟩
    by_cases hki : k.val ≤ i.val
    · linarith [(hγ_strict.monotone (show k ≤ i.castSucc from hki)).trans_lt (hγ_lt_a i)]
    · have hge : i.succ ≤ k := by change i.val + 1 ≤ k.val; omega
      linarith [(hb_lt_γ i).trans_le (hγ_strict.monotone hge)]
  set P : Fin (n + 1) → ℝ → E →L[ℝ] E := fun k ↦ resolventProj T (γ k)
  have hP0 : P 0 = fun _ ↦ (0 : E →L[ℝ] E) :=
    resolventProj_eq_of_dichotomy hT (hasContMuDichotomyOnWith_zero_of_lt hT hbound hγ0)
  have hPn : P (Fin.last n) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    resolventProj_eq_of_dichotomy hT (hasContMuDichotomyOnWith_id_of_gt hT hbound hγn)
  have hP_comp : ∀ k₁ k₂ : Fin (n + 1), k₁ ≤ k₂ → ∀ t : ℝ,
      (P k₂ t).comp (P k₁ t) = P k₁ t ∧ (P k₁ t).comp (P k₂ t) = P k₁ t := fun k₁ k₂ hle t ↦
    resolventProj_comp_of_le hT (hγ_strict.monotone hle) (hγ_compl k₁) (hγ_compl k₂) t
  have hP_comm : ∀ k t s, (T t s).comp (P k s) = (P k t).comp (T t s) := fun k t s ↦ by
    obtain ⟨_, _, hd⟩ := resolventProj_spec (hγ_compl k); exact hd.comm_all hT t s
  have hP_bound : ∀ k, ∃ M > 0, ∀ t, ‖P k t‖ ≤ M := fun k ↦ by
    obtain ⟨_, N, hd⟩ := resolventProj_spec (hγ_compl k)
    exact ⟨N, by linarith [hd.2.2.1], hd.norm_proj_le hT⟩
  set Q : Fin n → ℝ → E →L[ℝ] E := fun i t ↦ P i.succ t - P i.castSucc t
  have hQ_idem : ∀ i t, IsIdempotentElem (Q i t) := fun i t ↦ by
    have h1 := hP_comp i.castSucc i.succ i.castSucc_lt_succ.le t
    change (Q i t).comp (Q i t) = Q i t
    simp only [Q, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h1.1, h1.2,
      (hP_comp i.succ i.succ le_rfl t).1, (hP_comp i.castSucc i.castSucc le_rfl t).1]; abel
  have hQ_orth : ∀ i j t, i ≠ j → (Q i t).comp (Q j t) = 0 := fun i j t hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : i.succ ≤ j.castSucc := hlt
      simp only [Q, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        (hP_comp _ _ (h1.trans j.castSucc_lt_succ.le) t).2, (hP_comp _ _ h1 t).2,
        (hP_comp _ _ (i.castSucc_lt_succ.le.trans (h1.trans j.castSucc_lt_succ.le)) t).2,
        (hP_comp _ _ (i.castSucc_lt_succ.le.trans h1) t).2]; abel
    · have h1 : j.succ ≤ i.castSucc := hgt
      simp only [Q, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        (hP_comp _ _ (h1.trans i.castSucc_lt_succ.le) t).1,
        (hP_comp _ _ (j.castSucc_lt_succ.le.trans (h1.trans i.castSucc_lt_succ.le)) t).1,
        (hP_comp _ _ h1 t).1, (hP_comp _ _ (j.castSucc_lt_succ.le.trans h1) t).1]; abel
  have hQ_sum : ∀ t, ∑ i : Fin n, Q i t = ContinuousLinearMap.id ℝ E := fun t ↦ by
    change ∑ i : Fin n, (P i.succ t - P i.castSucc t) = ContinuousLinearMap.id ℝ E
    rw [fin_sum_sub_telescoping (fun k ↦ P k t), hPn, hP0, sub_zero]
  have hQ_comm : ∀ i t s, (T t s).comp (Q i s) = (Q i t).comp (T t s) := fun i t s ↦ by
    simp only [Q, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      hP_comm i.succ t s, hP_comm i.castSucc t s]
  refine ⟨Q, hQ_idem, hQ_orth, hQ_sum, hQ_comm, fun η hη ↦ ?_⟩
  have hblock : ∀ i : Fin n, ∃ Cᵢ > 0, ∀ t s : ℝ,
      (s ≤ t → ‖(T t s).comp (Q i s)‖ ≤ Cᵢ * Real.exp ((b_end i + η) * (t - s))) ∧
      (t ≤ s → ‖(T t s).comp (Q i s)‖ ≤ Cᵢ * Real.exp ((a_end i - η) * (t - s))) := fun i ↦ by
    obtain ⟨M₁, hM₁, hb₁⟩ := hP_bound i.succ
    obtain ⟨M₂, hM₂, hb₂⟩ := hP_bound i.castSucc
    have hMᵢ : 0 < M₁ + M₂ := by linarith
    have hQi_norm : ∀ s, ‖Q i s‖ ≤ M₁ + M₂ := fun s ↦
      (norm_sub_le _ _).trans (add_le_add (hb₁ s) (hb₂ s))
    set lamR := min (b_end i + η) (γ i.succ)
    have hIccR : Icc lamR (γ i.succ) ⊆ (uniformDichotomySpectrum univ T Real.exp)ᶜ := by
      intro x ⟨hx₁, hx₂⟩; rw [mem_compl_iff, hspec, mem_iUnion]; rintro ⟨j, hj₁, hj₂⟩
      rcases le_or_gt j i with hji | hij
      · linarith [hb_mono hji, lt_min (by linarith : b_end i < b_end i + η) (hb_lt_γ i)]
      · linarith [(hγ_strict.monotone (show i.succ ≤ j.castSucc from hij)).trans_lt (hγ_lt_a j)]
    obtain ⟨νR, NR, hdR⟩ := resolventProj_spec (hIccR (left_mem_Icc.mpr (min_le_right _ _)))
    rw [resolventProj_eq_of_Icc_subset_compl hT (min_le_right _ _) hIccR] at hdR
    set lamL := max (a_end i - η) (γ i.castSucc)
    have hIccL : Icc (γ i.castSucc) lamL ⊆ (uniformDichotomySpectrum univ T Real.exp)ᶜ := by
      intro x ⟨hx₁, hx₂⟩; rw [mem_compl_iff, hspec, mem_iUnion]; rintro ⟨j, hj₁, hj₂⟩
      rcases le_or_gt i j with hij | hji
      · linarith [ha_mono hij, max_lt (by linarith : a_end i - η < a_end i) (hγ_lt_a i)]
      · linarith [(hb_lt_γ j).trans_le (hγ_strict.monotone (show j.succ ≤ i.castSucc from hji))]
    obtain ⟨νL, NL, hdL⟩ := resolventProj_spec (hIccL (right_mem_Icc.mpr (le_max_right _ _)))
    rw [(resolventProj_eq_of_Icc_subset_compl hT (le_max_right _ _) hIccL).symm] at hdL
    have hPQ : ∀ s, (P i.succ s).comp (Q i s) = Q i s := fun s ↦ by
      simp only [Q, ContinuousLinearMap.comp_sub, (hP_comp i.succ i.succ le_rfl s).1,
        (hP_comp i.castSucc i.succ i.castSucc_lt_succ.le s).1]
    have hIdPQ : ∀ s, (ContinuousLinearMap.id ℝ E - P i.castSucc s).comp (Q i s) = Q i s :=
      fun s ↦ by
        simp only [Q, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_sub, (hP_comp i.castSucc i.succ i.castSucc_lt_succ.le s).2,
          (hP_comp i.castSucc i.castSucc le_rfl s).1]; abel
    refine ⟨max NR NL * (M₁ + M₂), mul_pos (by linarith [hdR.2.2.1, le_max_left NR NL]) hMᵢ,
      fun t s ↦ ⟨fun hst ↦ (forward_block_bound (min_le_left _ _) hdR hPQ hQi_norm hst).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left NR NL) hMᵢ.le)
            (Real.exp_nonneg _)),
        fun hts ↦ (backward_block_bound hT (le_max_left _ _) hdL hIdPQ hQi_norm hts).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right NR NL) hMᵢ.le)
            (Real.exp_nonneg _))⟩⟩
  choose Cfun hCpos hCbound using hblock
  refine ⟨1 + ∑ i : Fin n, Cfun i, by
    have : 0 ≤ ∑ i : Fin n, Cfun i := Finset.sum_nonneg fun i _ ↦ (hCpos i).le; linarith,
    fun i t s ↦ ?_⟩
  have hle_sum : Cfun i ≤ 1 + ∑ j : Fin n, Cfun j := by
    have := Finset.single_le_sum (fun j _ ↦ (hCpos j).le) (Finset.mem_univ i); linarith
  exact ⟨fun hst ↦ ((hCbound i t s).1 hst).trans
      (mul_le_mul_of_nonneg_right hle_sum (Real.exp_nonneg _)),
    fun hts ↦ ((hCbound i t s).2 hts).trans
      (mul_le_mul_of_nonneg_right hle_sum (Real.exp_nonneg _))⟩

end SpectralProjections

/-! ### 7. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `expContractionEvol` is an invertible whole-line evolution family. -/
theorem isInvertibleWholeLineEvol_expContractionEvol :
    IsInvertibleWholeLineEvol (expContractionEvol (X := E)) := by
  refine ⟨fun t ↦ by simp [expContractionEvol_def], fun t s r ↦ ?_, fun s v ↦ ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, expContractionEvol_apply, smul_smul, ← Real.exp_add]
    congr 2; ring
  · exact (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul continuous_const

/-- Negative `[Nontrivial]` witness: the zero family fails `IsInvertibleWholeLineEvol`. -/
theorem not_isInvertibleWholeLineEvol_zero [Nontrivial E] :
    ¬ IsInvertibleWholeLineEvol (fun _ _ : ℝ ↦ (0 : E →L[ℝ] E)) := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have := DFunLike.congr_fun (h.diag 0) v
  simp only [zero_apply, ContinuousLinearMap.id_apply] at this
  exact hv this.symm

/-- On any nontrivial real normed space (in particular `ℝ`), the uniform exponential dichotomy
spectrum of `expContractionEvol` is `{-1}`. -/
theorem uniformDichotomySpectrum_expContractionEvol [Nontrivial E] :
    uniformDichotomySpectrum univ (expContractionEvol (X := E)) Real.exp = {-1} := by
  have hT := isInvertibleWholeLineEvol_expContractionEvol (E := E)
  ext lam; simp only [mem_singleton_iff]; constructor
  · intro hlam; by_contra hne
    have hsh : ∀ t s : ℝ, shiftedEvol (expContractionEvol (X := E)) Real.exp lam t s =
        Real.exp (-(lam + 1) * (t - s)) • ContinuousLinearMap.id ℝ E := fun t s ↦ by
      rw [shiftedEvol_exp, expContractionEvol_def, smul_smul, ← Real.exp_add]; congr 2; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine not_mem_uniformDichotomySpectrum_iff.mpr ⟨-(lam + 1), 1, fun _ ↦ 0,
        mk_exp_dichotomy hT (by linarith) le_rfl (fun _ ↦ ContinuousLinearMap.zero_comp _)
          (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp])
          (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity)
          fun t s _ ↦ ?_⟩ hlam
      rw [sub_zero, ContinuousLinearMap.comp_id, hsh t s, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _), one_mul,
        show -(lam + 1) * (t - s) = -(-(lam + 1)) * (s - t) by ring]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
    · refine not_mem_uniformDichotomySpectrum_iff.mpr ⟨lam + 1, 1,
        fun _ ↦ ContinuousLinearMap.id ℝ E, mk_exp_dichotomy hT (by linarith) le_rfl
          (fun _ ↦ ContinuousLinearMap.id_comp _)
          (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp])
          (fun t s _ ↦ ?_)
          fun _ _ _ ↦ by rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity⟩ hlam
      rw [ContinuousLinearMap.comp_id, hsh t s, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
  · rintro rfl; by_contra hnot
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hconst : ∀ τ : ℝ, shiftedEvol (expContractionEvol (X := E)) Real.exp (-1) τ 0 v = v :=
      fun τ ↦ by
        rw [shiftedEvol_exp, smul_apply, expContractionEvol_apply, smul_smul, ← Real.exp_add,
          show -(-1 : ℝ) * (τ - 0) + -(τ - 0) = 0 by ring, Real.exp_zero, one_smul]
    exact hv (eq_zero_of_mem_stableSubspace_of_mem_unstableSubspace hT hnot
      ⟨‖v‖, fun τ _ ↦ by rw [hconst τ]⟩ ⟨‖v‖, fun τ _ ↦ by rw [hconst τ]⟩)

/-- Diagonal two-dimensional evolution family $\mathrm{diag}(e^{r_1(t - s)}, e^{r_2(t - s)})$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def diagEvol (r₁ r₂ t s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prodMap
    (Real.exp (r₁ * (t - s)) • ContinuousLinearMap.id ℝ ℝ)
    (Real.exp (r₂ * (t - s)) • ContinuousLinearMap.id ℝ ℝ)

lemma diagEvol_def (r₁ r₂ t s : ℝ) :
    diagEvol r₁ r₂ t s = ContinuousLinearMap.prodMap
      (Real.exp (r₁ * (t - s)) • ContinuousLinearMap.id ℝ ℝ)
      (Real.exp (r₂ * (t - s)) • ContinuousLinearMap.id ℝ ℝ) := rfl

@[simp, grind =]
lemma diagEvol_apply (r₁ r₂ t s : ℝ) (v : ℝ × ℝ) :
    diagEvol r₁ r₂ t s v = (Real.exp (r₁ * (t - s)) * v.1, Real.exp (r₂ * (t - s)) * v.2) := rfl

/-- `diagEvol r₁ r₂` is an invertible whole-line evolution family on $\mathbb{R}^2$. -/
theorem isInvertibleWholeLineEvol_diagEvol (r₁ r₂ : ℝ) :
    IsInvertibleWholeLineEvol (diagEvol r₁ r₂) := by
  refine ⟨fun t ↦ ?_, fun t s r ↦ ?_, fun s v ↦ ?_⟩
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; ext <;> simp
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; ext <;>
      (simp only [ContinuousLinearMap.comp_apply, diagEvol_apply, ← mul_assoc, ← Real.exp_add];
       congr 2; ring)
  · simp_rw [diagEvol_apply]
    exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const).prodMk
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const)

private lemma norm_exp_prod_le {a₁ a₂ c : ℝ} (h₁ : a₁ ≤ c) (h₂ : a₂ ≤ c) (x y : ℝ) :
    ‖(Real.exp a₁ * x, Real.exp a₂ * y)‖ ≤ Real.exp c * ‖(x, y)‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le
    (by rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul (Real.exp_le_exp.mpr h₁) (le_max_left _ _)
          (norm_nonneg _) (Real.exp_nonneg _))
    (by rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul (Real.exp_le_exp.mpr h₂) (le_max_right _ _)
          (norm_nonneg _) (Real.exp_nonneg _))

/-- Concrete two-interval `[Nontrivial]` witness: `diagEvol (-1) 2` on
$\mathbb{R} \times \mathbb{R}$ has uniform exponential dichotomy spectrum $\{-1, 2\}$. -/
theorem uniformDichotomySpectrum_diagEvol_neg_one_two :
    uniformDichotomySpectrum univ (diagEvol (-1) 2) Real.exp = {-1, 2} := by
  have hT := isInvertibleWholeLineEvol_diagEvol (-1) 2
  have hbound : ∀ t s : ℝ, ‖diagEvol (-1) 2 t s‖ ≤ 1 * Real.exp (2 * |t - s|) := fun t s ↦ by
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ⟨x, y⟩ ↦ ?_
    exact norm_exp_prod_le (by have := neg_le_abs (t - s); linarith [abs_nonneg (t - s)])
      (by linarith [le_abs_self (t - s)]) x y
  ext lam; simp only [mem_insert_iff, mem_singleton_iff]; constructor
  · intro hlam; by_contra hne; push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
    · refine not_mem_uniformDichotomySpectrum_iff.mpr ⟨-1 - lam, 1, fun _ ↦ 0,
        mk_exp_dichotomy hT (by linarith) le_rfl (fun _ ↦ ContinuousLinearMap.zero_comp _)
          (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp])
          (fun _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity)
          fun t s hts ↦ ?_⟩ hlam
      rw [sub_zero, ContinuousLinearMap.comp_id, one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ⟨x, y⟩ ↦ ?_
      rw [shiftedEvol_exp, smul_apply, diagEvol_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
      exact norm_exp_prod_le (by nlinarith) (by nlinarith) x y
    · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
      · set P0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ) (0 : ℝ →L[ℝ] ℝ)
        refine not_mem_uniformDichotomySpectrum_iff.mpr ⟨min (lam + 1) (2 - lam), 1, fun _ ↦ P0,
          mk_exp_dichotomy hT (lt_min (by linarith) (by linarith)) le_rfl
            (fun _ ↦ by apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; ext <;> simp [P0])
            (fun t s _ ↦ by
              apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; ext <;> simp [P0, shiftedEvol_exp])
            (fun t s hst ↦ ?_) (fun t s hts ↦ ?_)⟩ hlam
        · rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ⟨x, y⟩ ↦ ?_
          rw [ContinuousLinearMap.comp_apply, shiftedEvol_exp, smul_apply]
          change ‖Real.exp (-lam * (t - s)) • diagEvol (-1) 2 t s (x, 0)‖ ≤ _
          rw [diagEvol_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
            mul_zero, mul_zero, Prod.norm_def, Prod.norm_def, norm_zero]
          refine max_le ?_ (mul_nonneg (Real.exp_nonneg _) (le_max_of_le_left (norm_nonneg _)))
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hm := min_le_left (lam + 1) (2 - lam)
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
            (le_max_left _ _) (norm_nonneg _) (Real.exp_nonneg _)
        · rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ⟨x, y⟩ ↦ ?_
          rw [ContinuousLinearMap.comp_apply, shiftedEvol_exp, smul_apply]
          change ‖Real.exp (-lam * (t - s)) • diagEvol (-1) 2 t s (x - x, y - 0)‖ ≤ _
          rw [sub_self, sub_zero, diagEvol_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul,
            mul_zero, mul_zero, ← mul_assoc, ← Real.exp_add, Prod.norm_def, Prod.norm_def,
            norm_zero]
          refine max_le (mul_nonneg (Real.exp_nonneg _) (le_max_of_le_left (norm_nonneg _))) ?_
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hm := min_le_right (lam + 1) (2 - lam)
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
            (le_max_right _ _) (norm_nonneg _) (Real.exp_nonneg _)
      · linarith [(uniformDichotomySpectrum_subset_Icc hT hbound hlam).2]
  · rintro (rfl | rfl) <;> by_contra hnot
    · have hc : ∀ τ : ℝ,
          shiftedEvol (diagEvol (-1) 2) Real.exp (-1) τ 0 (1, 0) = (1, 0) := fun τ ↦ by
        rw [shiftedEvol_exp, smul_apply, diagEvol_apply]; ext
        · simp only [Prod.smul_mk, smul_eq_mul, mul_one, ← Real.exp_add,
            show -(-1 : ℝ) * (τ - 0) + -1 * (τ - 0) = 0 by ring, Real.exp_zero]
        · simp
      have h0 : ((1 : ℝ), (0 : ℝ)) = 0 := eq_zero_of_mem_stableSubspace_of_mem_unstableSubspace hT
        hnot ⟨‖((1 : ℝ), (0 : ℝ))‖, fun τ _ ↦ by rw [hc τ]⟩
        ⟨‖((1 : ℝ), (0 : ℝ))‖, fun τ _ ↦ by rw [hc τ]⟩
      have : (1 : ℝ) = 0 := congrArg Prod.fst h0; norm_num at this
    · have hc : ∀ τ : ℝ, shiftedEvol (diagEvol (-1) 2) Real.exp 2 τ 0 (0, 1) = (0, 1) := fun τ ↦ by
        rw [shiftedEvol_exp, smul_apply, diagEvol_apply]; ext
        · simp
        · simp only [Prod.smul_mk, smul_eq_mul, mul_one, ← Real.exp_add,
            show -(2 : ℝ) * (τ - 0) + 2 * (τ - 0) = 0 by ring, Real.exp_zero]
      have h0 : ((0 : ℝ), (1 : ℝ)) = 0 := eq_zero_of_mem_stableSubspace_of_mem_unstableSubspace hT
        hnot ⟨‖((0 : ℝ), (1 : ℝ))‖, fun τ _ ↦ by rw [hc τ]⟩
        ⟨‖((0 : ℝ), (1 : ℝ))‖, fun τ _ ↦ by rw [hc τ]⟩
      have : (1 : ℝ) = 0 := congrArg Prod.snd h0; norm_num at this

end Witnesses

end Dynamics
