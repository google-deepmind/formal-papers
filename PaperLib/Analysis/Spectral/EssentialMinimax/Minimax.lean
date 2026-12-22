module

public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
public import Mathlib.Topology.Instances.ENat

/-!
# Courant--Fischer--Weyl Minimax Principle Below the Essential Spectrum

Variational minimax theory for bounded self-adjoint operators `T : H →L[ℂ] H` below `essentialInf T`
(Reed--Simon Theorem XIII.1), Glazman off-diagonal decay Efimov criteria, and sharpness witnesses
on `ℓ²(ℕ, ℂ)`.

## Main declarations

* `ContinuousLinearMap.courantMinimax`, `ContinuousLinearMap.discreteEigenvaluesBelow`,
  `ContinuousLinearMap.eigenvalueCountBelow`
* `ContinuousLinearMap.courantMinimax_zero`, `ContinuousLinearMap.courantMinimax_mono_index`,
  `ContinuousLinearMap.courantMinimax_eq_sSup_fin_span_orthogonal`,
  `ContinuousLinearMap.courantMinimax_eq_sSup_orthonormal_span_orthogonal`,
  `ContinuousLinearMap.courantMinimax_le_of_finrank_le`,
  `ContinuousLinearMap.courantMinimax_lt_of_finrank_le`,
  `ContinuousLinearMap.le_courantMinimax_of_subspace`,
  `ContinuousLinearMap.courantMinimax_mono`, `ContinuousLinearMap.courantMinimax_conj`,
  `ContinuousLinearMap.courantMinimax_add_smul`,
  `ContinuousLinearMap.courantMinimax_smul_of_nonneg`
* `ContinuousLinearMap.eigenvalueCountBelow_eq_tsum_finrank_ker`,
  `ContinuousLinearMap.eigenvalueCountBelow_eq_top_iff_infinite`,
  `ContinuousLinearMap.finiteDimensional_spectralSubspaceBelow_essentialInf_iff`
* `ContinuousLinearMap.courantMinimax_le_essentialInf`,
  `ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow`,
  `ContinuousLinearMap.le_courantMinimax_iff_finrank_spectralSubspaceBelow_le`,
  `ContinuousLinearMap.courantMinimax_le_iff_lt_finrank_spectralSubspaceLE`,
  `ContinuousLinearMap.finrank_spectralSubspaceLE_eq_add_finrank_ker`
* `ContinuousLinearMap.courantMinimax_lt_essentialInf_or_eq`,
  `ContinuousLinearMap.courantMinimax_mem_discreteEigenvaluesBelow`,
  `ContinuousLinearMap.finrank_spectralSubspaceBelow_courantMinimax_le`,
  `ContinuousLinearMap.le_finrank_spectralSubspaceLE_courantMinimax`,
  `ContinuousLinearMap.exists_orthonormal_eigenvectors_courantMinimax`,
  `ContinuousLinearMap.courantMinimax_add_eq_essentialInf`,
  `ContinuousLinearMap.eigenvalueCountBelow_le_of_courantMinimax_eq`,
  `ContinuousLinearMap.finite_discreteEigenvaluesBelow_of_courantMinimax_eq`
* `ContinuousLinearMap.tendsto_courantMinimax_essentialInf`,
  `ContinuousLinearMap.essentialInf_mono`,
  `ContinuousLinearMap.tfae_infinite_discreteEigenvaluesBelow`,
  `ContinuousLinearMap.exists_norm_eq_one_inner_eq_rayleighInf_iff`,
  `ContinuousLinearMap.exists_norm_eq_one_inner_eq_rayleighInf_of_lt_essentialInf`,
  `ContinuousLinearMap.exists_norm_eq_one_inner_eq_rayleighInf_of_finiteDimensional`
* `ContinuousLinearMap.exists_subspace_re_inner_lt_of_orthonormal_offDiag_tendsto`,
  `ContinuousLinearMap.infinite_discreteEigenvaluesBelow_of_orthonormal_offDiag_tendsto`,
  `ContinuousLinearMap.infinite_discreteEigenvaluesBelow_of_orthonormal_orth`,
  `ContinuousLinearMap.infinite_discreteEigenvaluesBelow_of_orthonormal_le_sub_pos`
* `ContinuousLinearMap.courantMinimax_neg_harmonicDiagOp`,
  `ContinuousLinearMap.geomHalfSeq`, `ContinuousLinearMap.negGeomRankOneOp`,
  `ContinuousLinearMap.eigenvalueCountBelow_negGeomRankOneOp`,
  `ContinuousLinearMap.not_forall_infinite_discreteEigenvaluesBelow_of_orthonormal_lt`
-/

public section

noncomputable section

open Filter Set Submodule Function
open scoped Topology ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Core definitions and basic variational properties -/

section CourantMinimaxBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The 0-indexed **Courant--Fischer--Weyl minimax value**
`μ_n(T) := sup {subspaceRayleighInf T Lᗮ | dim L ≤ n}` for `T : H →L[ℂ] H`. -/
def courantMinimax (T : H →L[ℂ] H) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧
    Module.finrank ℂ L ≤ n ∧ r = subspaceRayleighInf T Lᗮ}

/-- Definitional unfolding of `ContinuousLinearMap.courantMinimax`. -/
theorem courantMinimax_def (T : H →L[ℂ] H) (n : ℕ) :
    courantMinimax T n = sSup {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧
      Module.finrank ℂ L ≤ n ∧ r = subspaceRayleighInf T Lᗮ} := (rfl)

private lemma exists_unit_of_ne_bot {L : Submodule ℂ H} (hL : L ≠ ⊥) :
    ∃ x : H, x ∈ L ∧ ‖x‖ = 1 := by
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  refine ⟨(‖v‖⁻¹ : ℝ) • v, L.smul_mem _ hvL, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

private lemma subspaceRayleighInf_bot (T : H →L[ℂ] H) :
    subspaceRayleighInf T (⊥ : Submodule ℂ H) = 0 := by
  rw [subspaceRayleighInf_def, show {r : ℝ | ∃ x : H, x ∈ (⊥ : Submodule ℂ H) ∧ ‖x‖ = 1 ∧
      r = (⟪T x, x⟫_ℂ).re} = ∅ by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx hx1; rw [(Submodule.mem_bot ℂ).mp hx, norm_zero] at hx1; norm_num at hx1,
    Real.sInf_empty]

private lemma subspaceRayleighInf_le_opNorm (T : H →L[ℂ] H) (L : Submodule ℂ H) :
    subspaceRayleighInf T L ≤ ‖T‖ := by
  by_cases hL : L = ⊥
  · rw [hL, subspaceRayleighInf_bot]; exact norm_nonneg T
  · obtain ⟨x, hxL, hx1⟩ := exists_unit_of_ne_bot hL
    calc subspaceRayleighInf T L ≤ (⟪T x, x⟫_ℂ).re := subspaceRayleighInf_le hxL hx1
      _ ≤ ‖⟪T x, x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm (T x) x
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := by gcongr; exact T.le_opNorm x
      _ = ‖T‖ := by rw [hx1]; ring

private lemma orthogonal_ne_bot_of_finiteDimensional (hH : ¬ FiniteDimensional ℂ H)
    {L : Submodule ℂ H} [FiniteDimensional ℂ L] : Lᗮ ≠ ⊥ := by
  have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
  intro hbot; have hc := Submodule.isCompl_orthogonal (K := L)
  have htop : L = ⊤ := by rw [hbot] at hc; simpa using hc.codisjoint.eq_top
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ inferInstance
  exact hH (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H)))

private lemma finrank_span_range_le {n : ℕ} (v : Fin n → H) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ n := by
  let φ : (Fin n → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ v
  have hrg : LinearMap.range φ = Submodule.span ℂ (Set.range v) :=
    Fintype.range_linearCombination ℂ v
  rw [← hrg]
  exact (LinearMap.finrank_range_le φ).trans_eq (by simp)

private lemma orthonormal_snoc {n : ℕ} {w : Fin n → H} (hw : Orthonormal ℂ w) {u : H}
    (hu1 : ‖u‖ = 1) (hu_orth : ∀ i : Fin n, ⟪w i, u⟫_ℂ = 0) :
    Orthonormal ℂ (Fin.snoc w u) := by
  refine ⟨fun i ↦ Fin.lastCases (by simpa using hu1) (fun i₀ ↦ by simpa using hw.1 i₀) i,
    fun {i j} ↦ ?_⟩
  refine Fin.lastCases (Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₀ _ ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact inner_eq_zero_symm.mp (hu_orth j₀)) j)
    (fun i₀ ↦ Fin.lastCases (fun _ ↦ by simpa using hu_orth i₀) (fun j₀ hij ↦ by
      simp only [Fin.snoc_castSucc]; exact hw.2 fun h ↦ hij (congrArg Fin.castSucc h)) j) i

private lemma bddAbove_courantMinimaxSet (T : H →L[ℂ] H) (n : ℕ) :
    BddAbove {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧
      Module.finrank ℂ L ≤ n ∧ r = subspaceRayleighInf T Lᗮ} :=
  ⟨‖T‖, fun _ ⟨L, _, _, hr⟩ ↦ hr ▸ subspaceRayleighInf_le_opNorm T Lᗮ⟩

private lemma nonempty_courantMinimaxSet (T : H →L[ℂ] H) (n : ℕ) :
    {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧
      Module.finrank ℂ L ≤ n ∧ r = subspaceRayleighInf T Lᗮ}.Nonempty :=
  ⟨subspaceRayleighInf T (⊥ : Submodule ℂ H)ᗮ, ⊥, inferInstance, by simp, rfl⟩

/-- At index `0`, `courantMinimax T 0` equals `rayleighInf T`. -/
@[simp] theorem courantMinimax_zero (T : H →L[ℂ] H) : courantMinimax T 0 = rayleighInf T := by
  rw [courantMinimax_def, show {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧
      Module.finrank ℂ L ≤ 0 ∧ r = subspaceRayleighInf T Lᗮ} = {rayleighInf T} by
    ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨L, hL, hdim, hr⟩ ↦ ?_, fun hr ↦ ⟨⊥, inferInstance, by simp, by simp [hr]⟩⟩
    have := hL; have hbot : L = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    simpa [hbot] using hr, csSup_singleton]

/-- Lower bound from a finite-dimensional constraint subspace of dimension `≤ n`. -/
theorem le_courantMinimax_of_subspace (T : H →L[ℂ] H) {L : Submodule ℂ H}
    (hL : FiniteDimensional ℂ L) {n : ℕ} (hdim : Module.finrank ℂ L ≤ n) :
    subspaceRayleighInf T Lᗮ ≤ courantMinimax T n :=
  le_csSup (bddAbove_courantMinimaxSet T n) ⟨L, hL, hdim, rfl⟩

/-- `courantMinimax T` is monotone in the index `n`. -/
theorem courantMinimax_mono_index (T : H →L[ℂ] H) : Monotone (courantMinimax T) :=
  fun m n hmn ↦ csSup_le_csSup (bddAbove_courantMinimaxSet T n) (nonempty_courantMinimaxSet T m)
    fun _ ⟨L, hL, hdim, hr⟩ ↦ ⟨L, hL, hdim.trans hmn, hr⟩

/-- `rayleighInf T ≤ courantMinimax T n` for every `n`. -/
theorem rayleighInf_le_courantMinimax (T : H →L[ℂ] H) (n : ℕ) :
    rayleighInf T ≤ courantMinimax T n := by simpa using courantMinimax_mono_index T (Nat.zero_le n)

/-- `courantMinimax T n ≤ ‖T‖` for every `n`. -/
theorem courantMinimax_le_norm (T : H →L[ℂ] H) (n : ℕ) : courantMinimax T n ≤ ‖T‖ :=
  csSup_le (nonempty_courantMinimaxSet T n) fun _ ⟨L, _, _, hr⟩ ↦
    hr ▸ subspaceRayleighInf_le_opNorm T Lᗮ

/-- `courantMinimax T n` agrees with the supremum over `n`-tuples `v : Fin n → H`. -/
theorem courantMinimax_eq_sSup_fin_span_orthogonal (T : H →L[ℂ] H) (n : ℕ) :
    courantMinimax T n = sSup {r : ℝ | ∃ v : Fin n → H,
      r = subspaceRayleighInf T (Submodule.span ℂ (Set.range v))ᗮ} := by
  rw [courantMinimax_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨L, hL, hdim, hr⟩ ↦ ?_, fun ⟨v, hr⟩ ↦
    ⟨_, FiniteDimensional.span_of_finite ℂ (Set.finite_range v), finrank_span_range_le v, hr⟩⟩
  have := hL; let b := Module.finBasis ℂ L
  let v : Fin n → H := fun i ↦ if hi : (i : ℕ) < Module.finrank ℂ L then (b ⟨i, hi⟩ : H) else 0
  refine ⟨v, hr ▸ congrArg (fun M : Submodule ℂ H ↦ subspaceRayleighInf T Mᗮ)
    (le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      subst hi; by_cases h : (i : ℕ) < Module.finrank ℂ L <;> simp [v, h]))⟩
  have hmap := Submodule.apply_mem_span_image_of_mem_span L.subtype
    (show (⟨x, hx⟩ : L) ∈ Submodule.span ℂ (Set.range b) by rw [b.span_eq]; trivial)
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hdim⟩, by simp [v, j.isLt]⟩

private lemma exists_orthonormal_fin_span_ge (hH : ¬ FiniteDimensional ℂ H) (n : ℕ)
    (L : Submodule ℂ H) [FiniteDimensional ℂ L] (hdim : Module.finrank ℂ L ≤ n) :
    ∃ v : Fin n → H, Orthonormal ℂ v ∧ L ≤ Submodule.span ℂ (Set.range v) := by
  have hstep : ∀ k : ℕ, ∃ w : Fin (Module.finrank ℂ L + k) → H,
      Orthonormal ℂ w ∧ L ≤ Submodule.span ℂ (Set.range w) := by
    intro k; induction k with
    | zero =>
      let b := stdOrthonormalBasis ℂ L
      refine ⟨fun i ↦ (b i : H), ⟨fun i ↦ b.orthonormal.1 i,
        fun {i j} hij ↦ b.orthonormal.2 hij⟩, fun x hx ↦ ?_⟩
      have hx' : (⟨x, hx⟩ : L) ∈ Submodule.span ℂ (Set.range b.toBasis) := by
        rw [b.toBasis.span_eq]; trivial
      exact Submodule.span_mono (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩)
        (Submodule.apply_mem_span_image_of_mem_span L.subtype hx')
    | succ k ih =>
      obtain ⟨w, hw, hLw⟩ := ih
      set M := Submodule.span ℂ (Set.range w)
      have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
      obtain ⟨u, huM, hu1⟩ :=
        exists_unit_of_ne_bot (orthogonal_ne_bot_of_finiteDimensional hH (L := M))
      refine ⟨Fin.snoc w u, orthonormal_snoc hw hu1 fun i ↦
        (Submodule.mem_orthogonal M u).mp huM (w i) (Submodule.subset_span ⟨i, rfl⟩),
        hLw.trans (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨i.castSucc, by simp⟩)⟩
  obtain ⟨w, hw, hLw⟩ := hstep (n - Module.finrank ℂ L)
  let e : Fin n ≃ Fin (Module.finrank ℂ L + (n - Module.finrank ℂ L)) :=
    finCongr (Nat.add_sub_of_le hdim).symm
  exact ⟨w ∘ e, hw.comp e e.injective,
    hLw.trans_eq (by rw [Set.range_comp, e.range_eq_univ, Set.image_univ])⟩

/-- On an infinite-dimensional inner product space, `courantMinimax T n` equals the supremum over
orthonormal `n`-tuples `v : Fin n → H`. -/
theorem courantMinimax_eq_sSup_orthonormal_span_orthogonal (hH : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) (n : ℕ) :
    courantMinimax T n = sSup {r : ℝ | ∃ v : Fin n → H, Orthonormal ℂ v ∧
      r = subspaceRayleighInf T (Submodule.span ℂ (Set.range v))ᗮ} := by
  set S := {r : ℝ | ∃ v : Fin n → H, Orthonormal ℂ v ∧
    r = subspaceRayleighInf T (Submodule.span ℂ (Set.range v))ᗮ}
  have hS_bdd : BddAbove S := ⟨‖T‖, fun _ ⟨v, _, hr⟩ ↦ hr ▸ subspaceRayleighInf_le_opNorm T _⟩
  obtain ⟨v₀, hv₀, -⟩ := exists_orthonormal_fin_span_ge hH n ⊥ (by simp)
  refine le_antisymm (csSup_le (nonempty_courantMinimaxSet T n) fun _ ⟨L, hL, hdim, hr⟩ ↦ ?_)
    (csSup_le ⟨_, v₀, hv₀, rfl⟩ fun _ ⟨v, _, hr⟩ ↦ hr ▸ le_courantMinimax_of_subspace T
      (FiniteDimensional.span_of_finite ℂ (Set.finite_range v)) (finrank_span_range_le v))
  have := hL; obtain ⟨v, hv, hLv⟩ := exists_orthonormal_fin_span_ge hH n L hdim
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  exact hr ▸ (subspaceRayleighInf_antitone (Submodule.orthogonal_le hLv)
    (orthogonal_ne_bot_of_finiteDimensional hH)).trans (le_csSup hS_bdd ⟨v, hv, rfl⟩)

private lemma exists_mem_inf_orthogonal_ne_zero {V L : Submodule ℂ H}
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ L]
    (hdim : Module.finrank ℂ L < Module.finrank ℂ V) :
    ∃ x : H, x ∈ V ∧ x ∈ Lᗮ ∧ x ≠ 0 := by
  let b := Module.finBasis ℂ L
  let φ : V →ₗ[ℂ] (Fin (Module.finrank ℂ L) → ℂ) :=
    { toFun := fun x i ↦ ⟪(b i : H), (x : H)⟫_ℂ
      map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ inner_smul_right _ _ _ }
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ L :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨⟨x, hxV⟩, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨x, hxV, (Submodule.mem_orthogonal L x).mpr fun y hyL ↦ ?_, fun h ↦ hx0 (Subtype.ext h)⟩
  have hy_eq : y = ∑ i, b.repr ⟨y, hyL⟩ i • (b i : H) := by
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      congrArg L.subtype (b.sum_repr ⟨y, hyL⟩).symm
  rw [hy_eq, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : ⟪(b i : H), x⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hxker) i
  rw [inner_smul_left, hi, mul_zero]

/-- **Glazman trial-subspace upper bound**: if `V` is finite-dimensional with `n + 1 ≤ finrank V`
and `(⟪T x, x⟫_ℂ).re ≤ c * ‖x‖ ^ 2` on `V`, then `courantMinimax T n ≤ c`. -/
theorem courantMinimax_le_of_finrank_le (T : H →L[ℂ] H) {V : Submodule ℂ H}
    (hV : FiniteDimensional ℂ V) {n : ℕ} (hdim : n + 1 ≤ Module.finrank ℂ V) {c : ℝ}
    (hc : ∀ x ∈ V, (⟪T x, x⟫_ℂ).re ≤ c * ‖x‖ ^ 2) : courantMinimax T n ≤ c := by
  have := hV; refine csSup_le (nonempty_courantMinimaxSet T n) fun _ ⟨L, hL, hLdim, hr⟩ ↦ ?_
  have := hL
  obtain ⟨x, hxV, hxL, hx0⟩ := exists_mem_inf_orthogonal_ne_zero (V := V) (L := L) (by omega)
  let u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  rw [hr]
  calc subspaceRayleighInf T Lᗮ ≤ (⟪T u, u⟫_ℂ).re := subspaceRayleighInf_le (Lᗮ.smul_mem _ hxL) hu1
    _ ≤ c * ‖u‖ ^ 2 := hc u (V.smul_mem _ hxV)
    _ = c := by rw [hu1]; ring

/-- **Strict Glazman trial-subspace upper bound**: if `V` is finite-dimensional with
`n + 1 ≤ finrank V` and `(⟪T x, x⟫_ℂ).re < c * ‖x‖ ^ 2` for nonzero `x ∈ V`, then
`courantMinimax T n < c`. -/
theorem courantMinimax_lt_of_finrank_le (T : H →L[ℂ] H) {V : Submodule ℂ H}
    (hV : FiniteDimensional ℂ V) {n : ℕ} (hdim : n + 1 ≤ Module.finrank ℂ V) {c : ℝ}
    (hc : ∀ x ∈ V, x ≠ 0 → (⟪T x, x⟫_ℂ).re < c * ‖x‖ ^ 2) : courantMinimax T n < c := by
  have := hV; obtain ⟨x₁, hx₁V, hx₁1⟩ := exists_unit_of_ne_bot (L := V)
    (fun h ↦ by rw [h, finrank_bot] at hdim; omega)
  let f : V → ℝ := fun v ↦ (⟪T (v : H), (v : H)⟫_ℂ).re
  have hf_cont : Continuous f := Complex.continuous_re.comp
    ((T.continuous.comp continuous_subtypeVal).inner continuous_subtypeVal)
  obtain ⟨v₀, hv₀S, hv₀max⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    ⟨⟨x₁, hx₁V⟩, by simpa using hx₁1⟩ hf_cont.continuousOn
  have hv₀_norm : ‖(v₀ : H)‖ = 1 := by simpa using hv₀S
  have hv₀_ne : (v₀ : H) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  refine lt_of_le_of_lt (courantMinimax_le_of_finrank_le T hV hdim (c := f v₀) fun x hxV ↦ ?_)
    (by simpa [f, hv₀_norm] using hc v₀ v₀.property hv₀_ne)
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : V := ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, V.smul_mem _ hxV⟩
    have huS : u ∈ Metric.sphere (0 : V) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      change ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1; simp [norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle : f u ≤ f v₀ := hv₀max huS
    have hscale : f u = ‖x‖⁻¹ ^ 2 * (⟪T x, x⟫_ℂ).re := by
      simp only [f, u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
    rw [hscale] at hle
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)).trans_eq' (by field_simp [hpos.ne'])

/-- **Loewner monotonicity of `courantMinimax`** on infinite-dimensional inner product spaces. -/
theorem courantMinimax_mono (hH : ¬ FiniteDimensional ℂ H) {A B : H →L[ℂ] H}
    (hAB : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re) (n : ℕ) :
    courantMinimax A n ≤ courantMinimax B n := by
  refine csSup_le (nonempty_courantMinimaxSet A n) fun _ ⟨L, hL, hdim, hr⟩ ↦ ?_
  have := hL; rw [hr]
  exact (subspaceRayleighInf_mono (orthogonal_ne_bot_of_finiteDimensional hH)
    fun x _ ↦ hAB x).trans (le_courantMinimax_of_subspace B hL hdim)

/-- Shifting `T` by `(c : ℂ) • 1` shifts `courantMinimax T n` by `+ c`. -/
theorem courantMinimax_add_smul (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) (c : ℝ) (n : ℕ) :
    courantMinimax (T + (c : ℂ) • (1 : H →L[ℂ] H)) n = courantMinimax T n + c := by
  refine le_antisymm ?_ (by
    rw [← le_sub_iff_add_le]
    refine csSup_le (nonempty_courantMinimaxSet T n) fun _ ⟨L, hL, hdim, hr⟩ ↦ ?_
    have := hL; have hle := le_courantMinimax_of_subspace (T + (c : ℂ) • (1 : H →L[ℂ] H)) hL hdim
    rw [subspaceRayleighInf_add_smul (orthogonal_ne_bot_of_finiteDimensional hH)] at hle; linarith)
  refine csSup_le (nonempty_courantMinimaxSet _ n) fun _ ⟨L, hL, hdim, hr⟩ ↦ ?_
  have := hL; rw [hr, subspaceRayleighInf_add_smul (orthogonal_ne_bot_of_finiteDimensional hH)]
  linarith [le_courantMinimax_of_subspace T hL hdim]

private lemma subspaceRayleighInf_smul_of_nonneg (T : H →L[ℂ] H) (L : Submodule ℂ H)
    {c : ℝ} (hc : 0 ≤ c) : subspaceRayleighInf ((c : ℂ) • T) L = c * subspaceRayleighInf T L := by
  by_cases hL : L = ⊥
  · simp [hL, subspaceRayleighInf_bot]
  · rcases hc.eq_or_lt with rfl | hpos
    · obtain ⟨x₀, hx₀L, hx₀⟩ := exists_unit_of_ne_bot hL
      simp only [Complex.ofReal_zero, zero_smul, zero_mul, subspaceRayleighInf_def]
      rw [show {r : ℝ | ∃ x : H, x ∈ L ∧ ‖x‖ = 1 ∧ r = (⟪(0 : H →L[ℂ] H) x, x⟫_ℂ).re} = {0} by
        ext r; simp only [zero_apply, inner_zero_left, Complex.zero_re, mem_ofPred_eq,
          mem_singleton_iff]
        exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ ⟨x₀, hx₀L, hx₀, hr⟩⟩, csInf_singleton]
    · have hre (x : H) : (⟪((c : ℂ) • T) x, x⟫_ℂ).re = c * (⟪T x, x⟫_ℂ).re := by
        rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
      refine le_antisymm ?_ (le_subspaceRayleighInf hL fun x hxL hx ↦
        (hre x).symm ▸ mul_le_mul_of_nonneg_left (subspaceRayleighInf_le hxL hx) hpos.le)
      rw [← div_le_iff₀' hpos]
      exact le_subspaceRayleighInf hL fun x hxL hx ↦ (div_le_iff₀' hpos).mpr <| by
        linarith [subspaceRayleighInf_le (T := (c : ℂ) • T) hxL hx, hre x]

/-- Nonnegative real scaling of `courantMinimax`. -/
theorem courantMinimax_smul_of_nonneg (T : H →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    courantMinimax ((c : ℂ) • T) n = c * courantMinimax T n := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [Complex.ofReal_zero, zero_smul, zero_mul, courantMinimax_def]
    have h0 (M : Submodule ℂ H) : subspaceRayleighInf (0 : H →L[ℂ] H) M = 0 := by
      simpa using subspaceRayleighInf_smul_of_nonneg T M le_rfl
    rw [show {r : ℝ | ∃ L : Submodule ℂ H, FiniteDimensional ℂ L ∧ Module.finrank ℂ L ≤ n ∧
        r = subspaceRayleighInf (0 : H →L[ℂ] H) Lᗮ} = {0} by
      ext r; simp only [mem_ofPred_eq, mem_singleton_iff, h0]
      exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr, fun hr ↦ ⟨⊥, inferInstance, by simp, hr⟩⟩, csSup_singleton]
  · refine le_antisymm
      (csSup_le (nonempty_courantMinimaxSet _ n) fun _ ⟨L, hL, hdim, hr⟩ ↦
        hr ▸ (subspaceRayleighInf_smul_of_nonneg T Lᗮ hpos.le).trans_le
          (mul_le_mul_of_nonneg_left (le_courantMinimax_of_subspace T hL hdim) hpos.le))
      (by rw [← le_div_iff₀' hpos]
          refine csSup_le (nonempty_courantMinimaxSet T n) fun _ ⟨L, hL, hdim, hr⟩ ↦ ?_
          rw [hr, le_div_iff₀' hpos, ← subspaceRayleighInf_smul_of_nonneg T Lᗮ hpos.le]
          exact le_courantMinimax_of_subspace ((c : ℂ) • T) hL hdim)

/-- On a nontrivial finite-dimensional inner product space, `rayleighInf T` is attained on the
unit sphere. -/
theorem exists_norm_eq_one_inner_eq_rayleighInf_of_finiteDimensional
    [FiniteDimensional ℂ H] [Nontrivial H] (T : H →L[ℂ] H) :
    ∃ x : H, ‖x‖ = 1 ∧ (⟪T x, x⟫_ℂ).re = rayleighInf T := by
  obtain ⟨x₁, _, hx₁1⟩ := exists_unit_of_ne_bot (top_ne_bot (α := Submodule ℂ H))
  have hc : Continuous (fun x : H ↦ (⟪T x, x⟫_ℂ).re) :=
    Complex.continuous_re.comp (T.continuous.inner continuous_id)
  obtain ⟨x₀, hx₀S, hx₀min⟩ :=
    (isCompact_sphere (0 : H) 1).exists_isMinOn ⟨x₁, by simpa using hx₁1⟩ hc.continuousOn
  have hx₀1 : ‖x₀‖ = 1 := by simpa using hx₀S
  exact ⟨x₀, hx₀1, le_antisymm
    (le_rayleighInf_of_forall_re_inner_le T fun x hx ↦ hx₀min (by simpa using hx))
    (rayleighInf_le_re_inner T hx₀1)⟩

end CourantMinimaxBasic

section UnitaryMinimax

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

omit [CompleteSpace H] [CompleteSpace H'] in
private lemma orthogonal_map_linearIsometryEquiv (e : H ≃ₗᵢ[ℂ] H') (L : Submodule ℂ H) :
    (L.map e.toLinearMap)ᗮ = Lᗮ.map e.toLinearMap := by
  ext y; simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨e.symm y, fun x hx ↦ ?_, e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ u ⟨v, hv, hvu⟩ ↦ ?_⟩
  · rw [← e.inner_map_map x (e.symm y), e.apply_symm_apply]; exact hy (e x) ⟨x, hx, rfl⟩
  · rw [← hxy, ← hvu]; exact (e.inner_map_map v x).trans (hx v hv)

/-- Unitary conjugation preserves `subspaceRayleighInf`. -/
theorem subspaceRayleighInf_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) (L : Submodule ℂ H) :
    subspaceRayleighInf (e.conjStarAlgEquiv T) (L.map e.toLinearMap) = subspaceRayleighInf T L := by
  rw [subspaceRayleighInf_def, subspaceRayleighInf_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨y, hy, hy1, hr⟩ ↦ ?_, fun ⟨x, hx, hx1, hr⟩ ↦ ?_⟩
  · obtain ⟨x, hxL, rfl⟩ := Submodule.mem_map.mp hy
    refine ⟨x, hxL, by simpa using hy1, hr ▸ ?_⟩
    change (⟪(e.conjStarAlgEquiv T) (e x), e x⟫_ℂ).re = (⟪T x, x⟫_ℂ).re
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.inner_map_map]
  · refine ⟨e x, Submodule.mem_map_of_mem hx, by simpa using hx1, hr ▸ ?_⟩
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.inner_map_map]

/-- Unitary conjugation preserves `courantMinimax`. -/
theorem courantMinimax_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) (n : ℕ) :
    courantMinimax (e.conjStarAlgEquiv T) n = courantMinimax T n := by
  rw [courantMinimax_def, courantMinimax_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨L', hL', hdim, hr⟩ ↦ ?_, fun ⟨L, hL, hdim, hr⟩ ↦ ?_⟩
  · have := hL'; let L := L'.map e.symm.toLinearMap
    have hmap : L.map e.toLinearMap = L' := by
      ext y; simp only [L, Submodule.mem_map]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ by simpa [← h] using hz,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    have heqv : L' ≃ₗ[ℂ] L := e.symm.toLinearEquiv.submoduleMap L'
    refine ⟨L, Module.Finite.equiv heqv, by rwa [← heqv.finrank_eq], ?_⟩
    rw [hr, ← hmap, orthogonal_map_linearIsometryEquiv, subspaceRayleighInf_conj]
  · have := hL; have heqv : L ≃ₗ[ℂ] L.map e.toLinearMap := e.toLinearEquiv.submoduleMap L
    refine ⟨L.map e.toLinearMap, Module.Finite.equiv heqv, by rwa [← heqv.finrank_eq], ?_⟩
    rw [hr, orthogonal_map_linearIsometryEquiv e L, subspaceRayleighInf_conj]

end UnitaryMinimax

/-! ### Discrete eigenvalues and total multiplicity below `essentialInf` -/

section DiscreteBelow

section Defs

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℂ E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
/-- The set of real discrete eigenvalues strictly below `essentialInf T`. -/
def discreteEigenvaluesBelow (T : E →L[ℂ] E) : Set ℝ :=
  {μ : ℝ | μ ∈ realDiscreteSpectrum T ∧ μ < essentialInf T}

/-- Definitional unfolding of `ContinuousLinearMap.discreteEigenvaluesBelow`. -/
theorem discreteEigenvaluesBelow_def (T : E →L[ℂ] E) :
    discreteEigenvaluesBelow T = {μ : ℝ | μ ∈ realDiscreteSpectrum T ∧ μ < essentialInf T} := (rfl)

/-- Membership characterization of `discreteEigenvaluesBelow`. -/
@[simp, grind =] theorem mem_discreteEigenvaluesBelow_iff {T : E →L[ℂ] E} {μ : ℝ} :
    μ ∈ discreteEigenvaluesBelow T ↔ μ ∈ realDiscreteSpectrum T ∧ μ < essentialInf T := Iff.rfl

/-- `discreteEigenvaluesBelow T = realDiscreteSpectrum T ∩ Set.Iio (essentialInf T)`. -/
theorem discreteEigenvaluesBelow_eq_inter (T : E →L[ℂ] E) :
    discreteEigenvaluesBelow T = realDiscreteSpectrum T ∩ Set.Iio (essentialInf T) := (rfl)

end Defs

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
/-- Unitary conjugation preserves `discreteEigenvaluesBelow`. -/
theorem discreteEigenvaluesBelow_conj (e : H ≃ₗᵢ[ℂ] H') (T : H →L[ℂ] H) :
    discreteEigenvaluesBelow (e.conjStarAlgEquiv T) = discreteEigenvaluesBelow T := by
  ext μ; simp only [mem_discreteEigenvaluesBelow_iff, realDiscreteSpectrum_conj, essentialInf_conj]

/-- Total geometric multiplicity (in `ℕ∞`) of discrete eigenvalues strictly below
`essentialInf T`. -/
def eigenvalueCountBelow (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : ℕ∞ :=
  ⨆ a : {a : ℝ // a < essentialInf T}, (Module.finrank ℂ (spectralSubspaceBelow T hT a.val) : ℕ∞)

/-- Definitional unfolding of `ContinuousLinearMap.eigenvalueCountBelow`. -/
theorem eigenvalueCountBelow_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    eigenvalueCountBelow T hT = ⨆ a : {a : ℝ // a < essentialInf T},
      (Module.finrank ℂ (spectralSubspaceBelow T hT a.val) : ℕ∞) := (rfl)

/-- For `a < essentialInf T`, `finrank (spectralSubspaceBelow T hT a) ≤ eigenvalueCountBelow`. -/
theorem finrank_spectralSubspaceBelow_le_eigenvalueCountBelow (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < essentialInf T) :
    (Module.finrank ℂ (spectralSubspaceBelow T hT a) : ℕ∞) ≤ eigenvalueCountBelow T hT :=
  le_iSup (fun b : {b : ℝ // b < essentialInf T} ↦
    (Module.finrank ℂ (spectralSubspaceBelow T hT b.val) : ℕ∞)) ⟨a, ha⟩

/-- Characterization of `eigenvalueCountBelow T hT ≤ n` for `n : ℕ`. -/
theorem eigenvalueCountBelow_le_iff (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (n : ℕ) :
    eigenvalueCountBelow T hT ≤ (n : ℕ∞) ↔
      ∀ a < essentialInf T, Module.finrank ℂ (spectralSubspaceBelow T hT a) ≤ n := by
  rw [eigenvalueCountBelow_def, iSup_le_iff]
  exact ⟨fun h a ha ↦ Nat.cast_le.mp (h ⟨a, ha⟩), fun h ⟨a, ha⟩ ↦ Nat.cast_le.mpr (h a ha)⟩

private lemma realSpectralPVM_proj_eq_of_eq_inter {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {B₁ B₂ : Set ℝ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (heq : ∀ x ∈ realSpectrum T, x ∈ B₁ ↔ x ∈ B₂) :
    (T.realSpectralPVM hT).proj B₁ hB₁ = (T.realSpectralPVM hT).proj B₂ hB₂ := by
  have := hT.isStarNormal
  rw [realSpectralPVM_proj T hT B₁ hB₁, realSpectralPVM_proj T hT B₂ hB₂]
  refine T.spectralPVM.proj_congr ?_ _ _
  ext z; simp only [mem_preimage]
  exact heq (z : ℂ).re
      (by rw [mem_realSpectrum_iff, ← hT.mem_spectrum_eq_re z.property]; exact z.property)

private lemma gap_of_lt_essentialInf (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < essentialInf T) :
    ∀ μ ∈ realEssentialSpectrum T, a < μ := fun _ hμ ↦
  ha.trans_le ((isLeast_realEssentialSpectrum_essentialInf hH hT).2 hμ)

private lemma mem_realDiscreteSpectrum_of_lt_essentialInf (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {x : ℝ} (hx : x ∈ realSpectrum T)
    (hlt : x < essentialInf T) : x ∈ realDiscreteSpectrum T := by
  rw [realDiscreteSpectrum_eq_sdiff]
  exact ⟨hx, fun hess ↦ not_lt.mpr ((isLeast_realEssentialSpectrum_essentialInf hH hT).2 hess) hlt⟩

private lemma inner_eq_zero_of_distinct_eigenvalues {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ ν : ℝ} (hne : μ ≠ ν) {u v : H} (hu : T u = (μ : ℂ) • u) (hv : T v = (ν : ℂ) • v) :
    ⟪u, v⟫_ℂ = 0 := by
  have hsym : ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hT) u v
  rw [hu, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
  have hmul : ((μ : ℂ) - (ν : ℂ)) * ⟪u, v⟫_ℂ = 0 := by linear_combination hsym
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

private lemma one_le_finrank_ker_of_mem_discrete {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ : ℝ} (hμ : μ ∈ realDiscreteSpectrum T) :
    1 ≤ Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have := finiteDimensional_ker_of_mem_realDiscreteSpectrum hT hμ
  have := nontrivial_ker_of_mem_realDiscreteSpectrum hT hμ
  exact Module.finrank_pos

/-- `eigenvalueCountBelow T hT` equals the `ℕ∞`-sum of geometric multiplicities over
`discreteEigenvaluesBelow T`. -/
theorem eigenvalueCountBelow_eq_tsum_finrank_ker (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    eigenvalueCountBelow T hT = ∑' μ : discreteEigenvaluesBelow T,
      (Module.finrank ℂ (T - (μ.val : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞) := by
  classical
  rw [tsum_eq_iSup_sum]
  refine le_antisymm ?_ (iSup_le fun F ↦ ?_)
  · rw [eigenvalueCountBelow_def]; refine iSup_le fun ⟨a, ha⟩ ↦ ?_
    have hgap := gap_of_lt_essentialInf hH hT ha
    have hfin' : (realSpectrum T ∩ Set.Iio a).Finite :=
      (finite_realSpectrum_inter_Iic_of_forall_lt hT hgap).subset
        (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
    rw [finrank_spectralSubspaceBelow_eq_sum_finrank_ker hT hgap hfin', Nat.cast_sum]
    have hsub : ∀ μ ∈ hfin'.toFinset, μ ∈ discreteEigenvaluesBelow T := fun μ hμ ↦
      let ⟨hspec, hlt⟩ := hfin'.mem_toFinset.mp hμ
      ⟨mem_realDiscreteSpectrum_of_lt_essentialInf hH hT hspec (lt_trans hlt ha), lt_trans hlt ha⟩
    let G : Finset (discreteEigenvaluesBelow T) := hfin'.toFinset.attach.map
      ⟨fun x ↦ ⟨x.val, hsub x.val x.property⟩, fun x y h ↦ Subtype.ext (by injection h)⟩
    have hsum_eq : (∑ μ ∈ hfin'.toFinset,
        (Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞)) =
        ∑ μ ∈ G, (Module.finrank ℂ (T - (μ.val : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞) := by
      rw [Finset.sum_map, ← Finset.sum_attach]; rfl
    exact hsum_eq ▸ le_iSup (fun s : Finset (discreteEigenvaluesBelow T) ↦
      ∑ μ ∈ s, (Module.finrank ℂ (T - (μ.val : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞)) G
  · by_cases hF : F.Nonempty
    · let S : Finset ℝ := F.image Subtype.val
      have hSne : S.Nonempty := hF.image _
      let m := S.max' hSne
      have hm_lt : m < essentialInf T := by
        obtain ⟨μ, _, hμ⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
        rw [show m = μ.val from hμ.symm]; exact μ.property.2
      let a := (m + essentialInf T) / 2
      have ha_lt : a < essentialInf T := by dsimp [a]; linarith
      have hgap := gap_of_lt_essentialInf hH hT ha_lt
      have hfin' : (realSpectrum T ∩ Set.Iio a).Finite :=
        (finite_realSpectrum_inter_Iic_of_forall_lt hT hgap).subset
          (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
      have hS_sub : S ⊆ hfin'.toFinset := fun x hx ↦ by
        rw [Set.Finite.mem_toFinset]; obtain ⟨μ, hμF, rfl⟩ := Finset.mem_image.mp hx
        have hle : μ.val ≤ m := Finset.le_max' S μ.val (Finset.mem_image_of_mem _ hμF)
        exact ⟨realDiscreteSpectrum_subset_realSpectrum T μ.property.1,
          Set.mem_Iio.mpr (by dsimp [a]; linarith)⟩
      calc ∑ μ ∈ F, (Module.finrank ℂ (T - (μ.val : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞)
          = ∑ x ∈ S, (Module.finrank ℂ (T - (x : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞) := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
        _ ≤ ∑ x ∈ hfin'.toFinset,
              (Module.finrank ℂ (T - (x : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞) :=
            Finset.sum_le_sum_of_subset hS_sub
        _ = (Module.finrank ℂ (spectralSubspaceBelow T hT a) : ℕ∞) := by
            rw [← Nat.cast_sum, finrank_spectralSubspaceBelow_eq_sum_finrank_ker hT hgap hfin']
        _ ≤ eigenvalueCountBelow T hT :=
            finrank_spectralSubspaceBelow_le_eigenvalueCountBelow T hT ha_lt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]; exact bot_le

/-- When `discreteEigenvaluesBelow T` is finite, `eigenvalueCountBelow T hT` equals the finite
sum of geometric multiplicities. -/
theorem eigenvalueCountBelow_eq_sum_of_finite (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hfin : (discreteEigenvaluesBelow T).Finite) :
    eigenvalueCountBelow T hT =
      (∑ μ ∈ hfin.toFinset, Module.finrank ℂ (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ) := by
  classical
  rw [eigenvalueCountBelow_eq_tsum_finrank_ker hH hT]
  have : Fintype (discreteEigenvaluesBelow T) := hfin.fintype
  rw [tsum_fintype, Nat.cast_sum]
  exact Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ hfin.mem_toFinset.mpr x.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hfin.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- `eigenvalueCountBelow T hT = ⊤` if and only if `discreteEigenvaluesBelow T` is infinite. -/
theorem eigenvalueCountBelow_eq_top_iff_infinite (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    eigenvalueCountBelow T hT = ⊤ ↔ (discreteEigenvaluesBelow T).Infinite := by
  classical
  refine ⟨fun htop hfin ↦ ENat.natCast_ne_top _ (by
      rwa [eigenvalueCountBelow_eq_sum_of_finite hH hT hfin] at htop), fun hinf ↦ ?_⟩
  rw [eigenvalueCountBelow_eq_tsum_finrank_ker hH hT, tsum_eq_iSup_sum, iSup_eq_top]
  intro b hb; obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb.ne
  obtain ⟨S, hS_sub, hScard⟩ := hinf.exists_subset_card_eq (n + 1)
  let F : Finset (discreteEigenvaluesBelow T) := S.attach.map
    ⟨fun x ↦ ⟨x.val, hS_sub x.property⟩, fun x y h ↦ Subtype.ext (by injection h)⟩
  refine ⟨F, lt_of_lt_of_le (b := ((n + 1 : ℕ) : ℕ∞)) (Nat.cast_lt.mpr (Nat.lt_succ_self n)) ?_⟩
  calc ((n + 1 : ℕ) : ℕ∞) = ∑ _μ ∈ F, (1 : ℕ∞) := by simp [F, hScard]
    _ ≤ ∑ μ ∈ F, (Module.finrank ℂ (T - (μ.val : ℂ) • (1 : H →L[ℂ] H)).ker : ℕ∞) :=
        Finset.sum_le_sum fun μ _ ↦ Nat.cast_le.mpr
            (one_le_finrank_ker_of_mem_discrete hT μ.property.1)

/-- `spectralSubspaceBelow T hT (essentialInf T)` is finite-dimensional if and only if
`discreteEigenvaluesBelow T` is finite. -/
theorem finiteDimensional_spectralSubspaceBelow_essentialInf_iff (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    FiniteDimensional ℂ (spectralSubspaceBelow T hT (essentialInf T)) ↔
      (discreteEigenvaluesBelow T).Finite := by
  classical
  constructor
  · intro hfd; by_contra hinf
    have : Infinite (discreteEigenvaluesBelow T) := Set.infinite_coe_iff.mpr hinf
    let seq : ℕ ↪ discreteEigenvaluesBelow T := Infinite.natEmbedding _
    choose u hu_ker hu_norm using fun k : ℕ ↦ exists_unit_of_ne_bot
      (Submodule.nontrivial_iff_ne_bot.mp
        (nontrivial_ker_of_mem_realDiscreteSpectrum hT (seq k).property.1))
    have hu_orth : Orthonormal ℂ u := ⟨hu_norm, fun {m n} hmn ↦
      inner_eq_zero_of_distinct_eigenvalues hT (fun h ↦ hmn (seq.injective (Subtype.ext h)))
        (sub_eq_zero.mp (by simpa using hu_ker m)) (sub_eq_zero.mp (by simpa using hu_ker n))⟩
    have hu_mem (k : ℕ) : u k ∈ spectralSubspaceBelow T hT (essentialInf T) := by
      rw [spectralSubspaceBelow_def]
      have hker : (T - ((seq k).val : ℂ) • (1 : H →L[ℂ] H)).ker =
          ((T.realSpectralPVM hT).proj {(seq k).val} (measurableSet_singleton _)).range := by
        simpa only [ContinuousLinearMap.one_def] using
          ker_sub_smul_eq_range_realSpectralPVM_singleton T hT (seq k).val
      exact (T.realSpectralPVM hT).range_proj_mono (Set.singleton_subset_iff.mpr (seq k).property.2)
        (measurableSet_singleton _) measurableSet_Iio (hker ▸ hu_ker k)
    have hli : LinearIndependent ℂ
        (fun k ↦ (⟨u k, hu_mem k⟩ : spectralSubspaceBelow T hT (essentialInf T))) :=
      hu_orth.linearIndependent.of_comp (spectralSubspaceBelow T hT (essentialInf T)).subtype
    exact Infinite.not_finite hli.finite
  · intro hfin
    let F := hfin.toFinset
    let M : ℝ := if hne : F.Nonempty then (F.max' hne + essentialInf T) / 2 else essentialInf T - 1
    have hM_lt : M < essentialInf T := by
      dsimp only [M]; split_ifs with hne
      · linarith [(hfin.mem_toFinset.mp (Finset.max'_mem F hne)).2]
      · linarith
    have heq : spectralSubspaceBelow T hT (essentialInf T) = spectralSubspaceBelow T hT M := by
      rw [spectralSubspaceBelow_def, spectralSubspaceBelow_def]
      refine congrArg (fun f : H →L[ℂ] H ↦ f.range)
        (realSpectralPVM_proj_eq_of_eq_inter hT measurableSet_Iio measurableSet_Iio fun x hx ↦ ?_)
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ lt_trans hlt hM_lt⟩
      have hxF : x ∈ F := hfin.mem_toFinset.mpr
        ⟨mem_realDiscreteSpectrum_of_lt_essentialInf hH hT hx hlt, hlt⟩
      have hne : F.Nonempty := ⟨x, hxF⟩
      have hle := Finset.le_max' F x hxF
      have hmax_lt := (hfin.mem_toFinset.mp (Finset.max'_mem F hne)).2
      simp only [M, hne, ↓reduceDIte, Set.mem_Iio]; linarith
    rw [heq]; exact finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf hH hT hM_lt

end DiscreteBelow

/-! ### Spectral-subspace bridge and Reed--Simon Theorem XIII.1 dichotomy -/

section MinimaxDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On an infinite-dimensional complex Hilbert space, `courantMinimax T n ≤ essentialInf T`. -/
theorem courantMinimax_le_essentialInf (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (n : ℕ) : courantMinimax T n ≤ essentialInf T := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let a := essentialInf T + ε
  have ha : essentialInf T < a := by dsimp [a]; linarith
  have hinf := not_finiteDimensional_spectralSubspaceBelow_of_essentialInf_lt hH hT ha
  set W := spectralSubspaceBelow T hT a
  have : CompleteSpace W := (isClosed_spectralSubspaceBelow T hT a).completeSpace_coe
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ W
  have hw_inf : Infinite w := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    have hsp_fin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hcl := (Submodule.span ℂ (Set.range b)).isClosed_of_finiteDimensional
    have hsp_top : Submodule.span ℂ (Set.range b) = ⊤ :=
      hcl.submodule_topologicalClosure_eq.symm.trans b.dense_span
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ W) := hsp_top ▸ hsp_fin
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := W)))
  let emb : ℕ ↪ w := Infinite.natEmbedding w
  let v : Fin (n + 1) → H := fun i ↦ (b (emb i.val) : H)
  have hv_orth : Orthonormal ℂ v := ⟨fun i ↦ b.orthonormal.1 (emb i.val),
    fun {i j} hij ↦ b.orthonormal.2 (emb.injective.ne (Fin.val_ne_of_ne hij))⟩
  have hV_dim : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = n + 1 := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hV_le : Submodule.span ℂ (Set.range v) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b (emb i.val)).property)
  exact courantMinimax_le_of_finrank_le T (FiniteDimensional.span_of_finite ℂ (Set.finite_range v))
    hV_dim.ge fun x hxV ↦ re_inner_le_of_mem_spectralSubspaceBelow T hT a (hV_le hxV)

/-- **Spectral-subspace strict bridge**: for `a < essentialInf T`,
`courantMinimax T n < a ↔ n < Module.finrank ℂ (spectralSubspaceBelow T hT a)`. -/
theorem courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < essentialInf T) (n : ℕ) :
    courantMinimax T n < a ↔ n < Module.finrank ℂ (spectralSubspaceBelow T hT a) := by
  have hfd := finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf hH hT ha
  refine ⟨fun hlt ↦ by_contra fun hle ↦ ?_, fun hdim ↦ courantMinimax_lt_of_finrank_le T hfd hdim
    fun x hx hx0 ↦ re_inner_lt_of_mem_spectralSubspaceBelow T hT a hx hx0⟩
  push Not at hle
  have hge : a ≤ courantMinimax T n := (le_subspaceRayleighInf
    (orthogonal_ne_bot_of_finiteDimensional hH (L := spectralSubspaceBelow T hT a))
    fun x hx hx1 ↦ by
      simpa [hx1] using le_re_inner_of_mem_orthogonal_spectralSubspaceBelow T hT a hx).trans
    (le_courantMinimax_of_subspace T hfd hle)
  linarith

/-- **Spectral-subspace non-strict lower bridge**: for `a < essentialInf T`,
`a ≤ courantMinimax T n ↔ Module.finrank ℂ (spectralSubspaceBelow T hT a) ≤ n`. -/
theorem le_courantMinimax_iff_finrank_spectralSubspaceBelow_le (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < essentialInf T) (n : ℕ) :
    a ≤ courantMinimax T n ↔ Module.finrank ℂ (spectralSubspaceBelow T hT a) ≤ n := by
  rw [← not_lt, courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow hH hT ha n, not_lt]

/-- **Spectral-subspace `LE` bridge**: for `a < essentialInf T`,
`courantMinimax T n ≤ a ↔ n < Module.finrank ℂ (spectralSubspaceLE T hT a)`. -/
theorem courantMinimax_le_iff_lt_finrank_spectralSubspaceLE (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < essentialInf T) (n : ℕ) :
    courantMinimax T n ≤ a ↔ n < Module.finrank ℂ (spectralSubspaceLE T hT a) := by
  classical
  have hfd := finiteDimensional_spectralSubspaceLE_of_lt_essentialInf hH hT ha
  refine ⟨fun hle ↦ by_contra fun hdim ↦ ?_, fun hdim ↦ courantMinimax_le_of_finrank_le T hfd hdim
    fun x hx ↦ re_inner_le_of_mem_spectralSubspaceLE T hT a hx⟩
  push Not at hdim
  let mid := (a + essentialInf T) / 2
  have hmid_lt : mid < essentialInf T := by dsimp [mid]; linarith
  have hfin_oc : (realSpectrum T ∩ Set.Ioc a mid).Finite :=
    (finite_realSpectrum_inter_Iic_of_forall_lt hT (gap_of_lt_essentialInf hH hT hmid_lt)).subset
      (Set.inter_subset_inter_right _ Set.Ioc_subset_Iic_self)
  let F := hfin_oc.toFinset
  let b : ℝ := if hne : F.Nonempty then (a + F.min' hne) / 2 else mid
  have hab : a < b := by
    dsimp only [b, mid]; split_ifs with hne
    · linarith [(hfin_oc.mem_toFinset.mp (Finset.min'_mem F hne)).2.1]
    · linarith
  have hb_lt : b < essentialInf T := by
    dsimp only [b, mid]; split_ifs with hne
    · linarith [(hfin_oc.mem_toFinset.mp (Finset.min'_mem F hne)).2.2]
    · linarith
  have heq_sub : spectralSubspaceBelow T hT b = spectralSubspaceLE T hT a := by
    rw [spectralSubspaceBelow_def, spectralSubspaceLE_def]
    refine congrArg (fun f : H →L[ℂ] H ↦ f.range)
      (realSpectralPVM_proj_eq_of_eq_inter hT measurableSet_Iio measurableSet_Iic fun x hx ↦ ?_)
    refine ⟨fun hxb ↦ by_contra fun hxa ↦ ?_, fun hxa ↦ lt_of_le_of_lt hxa hab⟩
    have hx_gt : a < x := lt_of_not_ge hxa
    have hx_le_mid : x ≤ mid := by
      dsimp only [b] at hxb; rw [Set.mem_Iio] at hxb; split_ifs at hxb with hne
      · have hm := (hfin_oc.mem_toFinset.mp (Finset.min'_mem F hne)).2; linarith [hm.1, hm.2]
      · exact le_of_lt hxb
    have hxF : x ∈ F := hfin_oc.mem_toFinset.mpr ⟨hx, hx_gt, hx_le_mid⟩
    have hne : F.Nonempty := ⟨x, hxF⟩
    have hmin_le : F.min' hne ≤ x := Finset.min'_le F x hxF
    simp only [b, hne, ↓reduceDIte, Set.mem_Iio] at hxb
    linarith [(hfin_oc.mem_toFinset.mp (Finset.min'_mem F hne)).2.1]
  have hb_le := (le_courantMinimax_iff_finrank_spectralSubspaceBelow_le hH hT hb_lt n).mpr
    (by rwa [heq_sub])
  linarith

/-- For `a < essentialInf T`, `spectralSubspaceLE T hT a` splits as the orthogonal direct sum
of `spectralSubspaceBelow T hT a` and `(T - (a : ℂ) • 1).ker`. -/
theorem finrank_spectralSubspaceLE_eq_add_finrank_ker (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < essentialInf T) :
    Module.finrank ℂ (spectralSubspaceLE T hT a) =
      Module.finrank ℂ (spectralSubspaceBelow T hT a) +
        Module.finrank ℂ (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker := by
  have hfd_lt := finiteDimensional_spectralSubspaceBelow_of_lt_essentialInf hH hT ha
  have hker_eq : (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker =
      ((T.realSpectralPVM hT).proj {a} (measurableSet_singleton a)).range := by
    simpa only [ContinuousLinearMap.one_def] using
      ker_sub_smul_eq_range_realSpectralPVM_singleton T hT a
  have hdisj : Disjoint (Set.Iio a) {a} := Set.disjoint_singleton_right.mpr (lt_irrefl a)
  have hsup : spectralSubspaceLE T hT a =
      spectralSubspaceBelow T hT a ⊔ (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le (spectralSubspaceBelow_le_spectralSubspaceLE T hT a)
      (by rw [hker_eq, spectralSubspaceLE_def]
          exact (T.realSpectralPVM hT).range_proj_mono (Set.singleton_subset_iff.mpr le_rfl)
            (measurableSet_singleton a) measurableSet_Iic))
    have hfix := (mem_spectralSubspaceLE_iff T hT a x).mp hx
    have hproj : (T.realSpectralPVM hT).proj (Set.Iic a) measurableSet_Iic =
        (T.realSpectralPVM hT).proj (Set.Iio a) measurableSet_Iio +
          (T.realSpectralPVM hT).proj {a} (measurableSet_singleton a) := by
      rw [← (T.realSpectralPVM hT).proj_union measurableSet_Iio (measurableSet_singleton a) hdisj]
      exact (T.realSpectralPVM hT).proj_congr Set.Iio_union_right.symm measurableSet_Iic
        (measurableSet_Iio.union (measurableSet_singleton a))
    rw [hproj, add_apply] at hfix; rw [← hfix]
    exact Submodule.add_mem_sup (by rw [spectralSubspaceBelow_def]; exact ⟨x, rfl⟩)
      (by rw [hker_eq]; exact ⟨x, rfl⟩)
  have hinf : spectralSubspaceBelow T hT a ⊓ (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    have h1 := (mem_spectralSubspaceBelow_iff T hT a x).mp hx1
    have h2 := ((T.realSpectralPVM hT).mem_range_proj_iff (measurableSet_singleton a) x).mp
      (hker_eq ▸ hx2)
    rw [Submodule.mem_bot, ← h1, ← h2, ← mul_apply_eq_comp,
      (T.realSpectralPVM hT).proj_mul_eq_zero_of_disjoint measurableSet_Iio
        (measurableSet_singleton a) hdisj, zero_apply]
  have : FiniteDimensional ℂ (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker := by
    have := finiteDimensional_spectralSubspaceLE_of_lt_essentialInf hH hT ha
    exact Submodule.finiteDimensional_of_le (hsup ▸ le_sup_right)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (spectralSubspaceBelow T hT a)
    (T - (a : ℂ) • (1 : H →L[ℂ] H)).ker
  rw [hinf, finrank_bot, add_zero] at hadd; rw [hsup, hadd]

/-- **Courant--Fischer--Weyl minimax dichotomy**: for every `n`, either `courantMinimax T n <
essentialInf T` or `courantMinimax T n = essentialInf T` (exclusively). -/
theorem courantMinimax_lt_essentialInf_or_eq (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (n : ℕ) :
    Xor (courantMinimax T n < essentialInf T) (courantMinimax T n = essentialInf T) :=
  (courantMinimax_le_essentialInf hH hT n).lt_or_eq.imp
    (fun h ↦ ⟨h, h.ne⟩) (fun h ↦ ⟨h, h.not_lt⟩)

/-- Branch (a): `finrank (spectralSubspaceBelow T hT (courantMinimax T n)) ≤ n`. -/
theorem finrank_spectralSubspaceBelow_courantMinimax_le (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {n : ℕ}
    (hn : courantMinimax T n < essentialInf T) :
    Module.finrank ℂ (spectralSubspaceBelow T hT (courantMinimax T n)) ≤ n :=
  (le_courantMinimax_iff_finrank_spectralSubspaceBelow_le hH hT hn n).mp le_rfl

/-- Branch (a): `n + 1 ≤ finrank (spectralSubspaceLE T hT (courantMinimax T n))`. -/
theorem le_finrank_spectralSubspaceLE_courantMinimax (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {n : ℕ}
    (hn : courantMinimax T n < essentialInf T) :
    n + 1 ≤ Module.finrank ℂ (spectralSubspaceLE T hT (courantMinimax T n)) :=
  (courantMinimax_le_iff_lt_finrank_spectralSubspaceLE hH hT hn n).mp le_rfl

/-- Branch (a): if `courantMinimax T n < essentialInf T`, then `courantMinimax T n` is a discrete
eigenvalue strictly below `essentialInf T`. -/
theorem courantMinimax_mem_discreteEigenvaluesBelow (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {n : ℕ}
    (hn : courantMinimax T n < essentialInf T) :
    courantMinimax T n ∈ discreteEigenvaluesBelow T := by
  have h1 := finrank_spectralSubspaceBelow_courantMinimax_le hH hT hn
  have h2 := le_finrank_spectralSubspaceLE_courantMinimax hH hT hn
  have hsplit := finrank_spectralSubspaceLE_eq_add_finrank_ker hH hT hn
  have hker_pos : 0 < Module.finrank ℂ (T - (courantMinimax T n : ℂ) • (1 : H →L[ℂ] H)).ker := by
    omega
  have hker_ne : (T - (courantMinimax T n : ℂ) • (1 : H →L[ℂ] H)).ker ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hspec : (courantMinimax T n : ℂ) ∈ spectrum ℂ T := by
    rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
    have h0 : (algebraMap ℂ (H →L[ℂ] H) (courantMinimax T n : ℂ) - T) v = 0 := by
      have : T v - (courantMinimax T n : ℂ) • v = 0 := by simpa using hv_ker
      change (courantMinimax T n : ℂ) • v - T v = 0; rw [← neg_sub, this, neg_zero]
    have hinv : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u : H →L[ℂ] H) v) = v := by
      have hm : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 := u.inv_val
      exact congrArg (fun f : H →L[ℂ] H ↦ f v) hm
    rw [hu, h0, map_zero] at hinv; exact hv0 hinv.symm
  exact ⟨mem_realDiscreteSpectrum_of_lt_essentialInf hH hT (mem_realSpectrum_iff.mpr hspec) hn, hn⟩

/-- Branch (a), orthonormal eigenvector extraction: if `courantMinimax T n < essentialInf T`, there
exist orthonormal eigenvectors `e : Fin (n + 1) → H` with
`T (e i) = (courantMinimax T i : ℂ) • e i`. -/
theorem exists_orthonormal_eigenvectors_courantMinimax (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ∀ {n : ℕ}, courantMinimax T n < essentialInf T →
      ∃ e : Fin (n + 1) → H, Orthonormal ℂ e ∧
        ∀ i : Fin (n + 1), T (e i) = (courantMinimax T i : ℂ) • e i := by
  classical
  intro n; induction n with
  | zero =>
    intro h0
    obtain ⟨u, hu_ker, hu1⟩ := exists_unit_of_ne_bot (Submodule.nontrivial_iff_ne_bot.mp
      (nontrivial_ker_of_mem_realDiscreteSpectrum hT
        (courantMinimax_mem_discreteEigenvaluesBelow hH hT h0).1))
    refine ⟨fun _ ↦ u, ⟨fun _ ↦ hu1, fun {i j} hij ↦ (hij (Fin.ext (by omega))).elim⟩, fun i ↦ ?_⟩
    rw [show i = 0 from Fin.ext (by omega)]; exact sub_eq_zero.mp (by simpa using hu_ker)
  | succ n ih =>
    intro hn
    obtain ⟨e, he_orth, he_eig⟩ := ih ((courantMinimax_mono_index T (Nat.le_succ n)).trans_lt hn)
    let μ := courantMinimax T (n + 1)
    let K := (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker
    have : FiniteDimensional ℂ K := finiteDimensional_ker_of_mem_realDiscreteSpectrum hT
      (courantMinimax_mem_discreteEigenvaluesBelow hH hT hn).1
    let idxEq : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ courantMinimax T i = μ
    have hcard_lt : idxEq.card < Module.finrank ℂ K := by
      have hk := finrank_spectralSubspaceBelow_courantMinimax_le hH hT hn
      have hle := le_finrank_spectralSubspaceLE_courantMinimax hH hT hn
      have hsplit := finrank_spectralSubspaceLE_eq_add_finrank_ker hH hT hn
      let k := Module.finrank ℂ (spectralSubspaceBelow T hT μ)
      have hsub : idxEq ⊆ Finset.univ.filter fun i : Fin (n + 1) ↦ k ≤ i.val := by
        intro i hi; simp only [idxEq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hlt; push Not at hlt
        have hlt_μ := (courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow hH hT hn i.val).mpr
            hlt
        linarith
      have hcard_le : (Finset.univ.filter fun i : Fin (n + 1) ↦ k ≤ i.val).card = n + 1 - k := by
        have himg : (Finset.univ.filter fun i : Fin (n + 1) ↦ k ≤ i.val).image Fin.val =
            Finset.Ico k (n + 1) := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          exact ⟨fun ⟨i, hki, hi⟩ ↦ hi ▸ ⟨hki, i.isLt⟩, fun ⟨hkm, hmn⟩ ↦ ⟨⟨m, hmn⟩, hkm, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      have hcard_idx : idxEq.card ≤ n + 1 - k := (Finset.card_le_card hsub).trans_eq hcard_le
      dsimp only [K, k, μ] at *; omega
    let L := Submodule.span ℂ (idxEq.image e : Set H)
    have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
    have hL_dim : Module.finrank ℂ L ≤ idxEq.card :=
      (finrank_span_le_card _).trans (by
        simpa [Fintype.card_coe] using Finset.card_image_le (f := e) (s := idxEq))
    obtain ⟨v, hvK, hvL, hv0⟩ := exists_mem_inf_orthogonal_ne_zero (V := K) (L := L)
      (lt_of_le_of_lt hL_dim hcard_lt)
    let u : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have huK : u ∈ K := K.smul_mem ((‖v‖⁻¹ : ℝ) : ℂ) hvK
    have hu_eig : T u = (μ : ℂ) • u := sub_eq_zero.mp (by simpa [K] using huK)
    have hu_orth : ∀ i : Fin (n + 1), ⟪e i, u⟫_ℂ = 0 := fun i ↦ by
      by_cases hμ : courantMinimax T i = μ
      · exact (Submodule.mem_orthogonal L u).mp (Lᗮ.smul_mem _ hvL) (e i) (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem e (by simp [idxEq, hμ]))))
      · exact inner_eq_zero_of_distinct_eigenvalues hT hμ (he_eig i) hu_eig
    refine ⟨Fin.snoc e u, orthonormal_snoc he_orth hu1 hu_orth, fun i ↦
      Fin.lastCases (by simpa [μ] using hu_eig) (fun i₀ ↦ by simpa using he_eig i₀) i⟩

/-- Branch (b), tail constancy: if `courantMinimax T n = essentialInf T`, then
`courantMinimax T (n + k) = essentialInf T` for all `k`. -/
theorem courantMinimax_add_eq_essentialInf (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {n : ℕ} (hn : courantMinimax T n = essentialInf T) (k : ℕ) :
    courantMinimax T (n + k) = essentialInf T :=
  le_antisymm (courantMinimax_le_essentialInf hH hT (n + k))
    (hn ▸ courantMinimax_mono_index T (Nat.le_add_right n k))

/-- Branch (b), multiplicity upper bound: if `courantMinimax T n = essentialInf T`, then
`eigenvalueCountBelow T hT ≤ n`. -/
theorem eigenvalueCountBelow_le_of_courantMinimax_eq (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {n : ℕ}
    (hn : courantMinimax T n = essentialInf T) :
    eigenvalueCountBelow T hT ≤ (n : ℕ∞) :=
  (eigenvalueCountBelow_le_iff T hT n).mpr fun _ ha ↦
    (le_courantMinimax_iff_finrank_spectralSubspaceBelow_le hH hT ha n).mp (hn ▸ le_of_lt ha)

/-- Branch (b), finiteness: if `courantMinimax T n = essentialInf T`, then
`discreteEigenvaluesBelow T` is finite. -/
theorem finite_discreteEigenvaluesBelow_of_courantMinimax_eq (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {n : ℕ}
    (hn : courantMinimax T n = essentialInf T) : (discreteEigenvaluesBelow T).Finite := by
  by_contra hinf
  have hle := eigenvalueCountBelow_le_of_courantMinimax_eq hH hT hn
  rw [(eigenvalueCountBelow_eq_top_iff_infinite hH hT).mpr hinf] at hle
  exact ENat.natCast_ne_top n (top_unique hle)

end MinimaxDichotomy

/-! ### Convergence, Loewner monotonicity of `essentialInf`, TFAE, and ground-state attainment -/

section LimitAndTFAE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For every bounded self-adjoint `T` on an infinite-dimensional Hilbert space,
`courantMinimax T n → essentialInf T`. -/
theorem tendsto_courantMinimax_essentialInf (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : Tendsto (courantMinimax T) atTop (𝓝 (essentialInf T)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let a := essentialInf T - ε / 2
  refine ⟨Module.finrank ℂ (spectralSubspaceBelow T hT a), fun n hn ↦ ?_⟩
  have hlo : a ≤ courantMinimax T n :=
    (le_courantMinimax_iff_finrank_spectralSubspaceBelow_le hH hT (by dsimp [a]; linarith) n).mpr hn
  have hhi := courantMinimax_le_essentialInf hH hT n
  rw [Real.dist_eq, abs_lt]; dsimp [a] at hlo; constructor <;> linarith

/-- **Loewner monotonicity of `essentialInf`**: if `A ≤ B` in quadratic form order on an
infinite-dimensional complex Hilbert space, then `essentialInf A ≤ essentialInf B`. -/
theorem essentialInf_mono (hH : ¬ FiniteDimensional ℂ H) {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAB : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ (⟪B x, x⟫_ℂ).re) : essentialInf A ≤ essentialInf B :=
  le_of_tendsto_of_tendsto (tendsto_courantMinimax_essentialInf hH hA)
    (tendsto_courantMinimax_essentialInf hH hB)
    (Eventually.of_forall fun n ↦ courantMinimax_mono hH hAB n)

/-- Five-way equivalence characterizing when a bounded self-adjoint operator `T` on an
infinite-dimensional complex Hilbert space has infinitely many discrete eigenvalues below
`essentialInf T`. -/
theorem tfae_infinite_discreteEigenvaluesBelow (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) :
    List.TFAE [
      (discreteEigenvaluesBelow T).Infinite,
      eigenvalueCountBelow T hT = ⊤,
      ∀ n : ℕ, courantMinimax T n < essentialInf T,
      ¬ FiniteDimensional ℂ (spectralSubspaceBelow T hT (essentialInf T)),
      ∀ n : ℕ, ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ n ≤ Module.finrank ℂ V ∧
        ∀ x ∈ V, x ≠ 0 → (⟪T x, x⟫_ℂ).re < essentialInf T * ‖x‖ ^ 2
    ] := by
  tfae_have 1 ↔ 2 := (eigenvalueCountBelow_eq_top_iff_infinite hH hT).symm
  tfae_have 1 ↔ 4 := by
    rw [finiteDimensional_spectralSubspaceBelow_essentialInf_iff hH hT]; rfl
  tfae_have 2 → 3 := fun htop n ↦ by
    rcases (courantMinimax_le_essentialInf hH hT n).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso; have hle := eigenvalueCountBelow_le_of_courantMinimax_eq hH hT heq
      rw [htop] at hle; exact ENat.natCast_ne_top n (top_unique hle)
  tfae_have 3 → 2 := fun hlt ↦ by_contra fun hne ↦ by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hge : essentialInf T ≤ courantMinimax T n := le_of_forall_lt fun a ha ↦
      lt_of_lt_of_le (by linarith : a < (a + essentialInf T) / 2)
        ((le_courantMinimax_iff_finrank_spectralSubspaceBelow_le hH hT (by linarith) n).mpr
          ((eigenvalueCountBelow_le_iff T hT n).mp hn.symm.le _ (by linarith)))
    linarith [hlt n]
  tfae_have 3 → 5 := fun hlt n ↦
    ⟨spectralSubspaceLE T hT (courantMinimax T n),
      finiteDimensional_spectralSubspaceLE_of_lt_essentialInf hH hT (hlt n),
      Nat.le_of_succ_le (le_finrank_spectralSubspaceLE_courantMinimax hH hT (hlt n)),
      fun x hx hx0 ↦ (re_inner_le_of_mem_spectralSubspaceLE T hT (courantMinimax T n) hx).trans_lt
        (mul_lt_mul_of_pos_right (hlt n) (sq_pos_of_pos (norm_pos_iff.mpr hx0)))⟩
  tfae_have 5 → 3 := fun hsub n ↦ by
    obtain ⟨V, hV, hdim, hlt⟩ := hsub (n + 1); exact courantMinimax_lt_of_finrank_le T hV hdim hlt
  tfae_finish

/-- Ground-state attainment: for a bounded self-adjoint operator `T`, `rayleighInf T` is attained
on the unit sphere if and only if `(rayleighInf T : ℂ)` is an eigenvalue of `T`. -/
theorem exists_norm_eq_one_inner_eq_rayleighInf_iff {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (∃ x : H, ‖x‖ = 1 ∧ (⟪T x, x⟫_ℂ).re = rayleighInf T) ↔
      (T - (rayleighInf T : ℂ) • (1 : H →L[ℂ] H)).ker ≠ ⊥ := by
  let m := rayleighInf T; constructor
  · rintro ⟨x, hx1, hxeq⟩
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx1; norm_num at hx1
    let A : H →L[ℂ] H := T - (m : ℂ) • (1 : H →L[ℂ] H)
    have hA_sym (u v : H) : ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
      have hs : ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hT) u v
      change ⟪T u - (m : ℂ) • u, v⟫_ℂ = ⟪u, T v - (m : ℂ) • v⟫_ℂ
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hs]
    have hA_re (z : H) : (⟪A z, z⟫_ℂ).re = (⟪T z, z⟫_ℂ).re - m * ‖z‖ ^ 2 := by
      change (⟪T z - (m : ℂ) • z, z⟫_ℂ).re = (⟪T z, z⟫_ℂ).re - m * ‖z‖ ^ 2
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
        Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]; simp [sq]
    have hA_nonneg (z : H) : 0 ≤ (⟪A z, z⟫_ℂ).re := by
      rw [hA_re]; linarith [rayleighInf_mul_norm_sq_le_re_inner T z]
    have hAxx : (⟪A x, x⟫_ℂ).re = 0 := by rw [hA_re, hx1, hxeq]; ring
    have hAx0 : A x = 0 := by
      by_contra hne
      let y := A x; let b := ‖y‖ ^ 2; let c := (⟪A y, y⟫_ℂ).re; let t : ℝ := -b / (c + 1)
      have hb : 0 < b := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hc : 0 ≤ c := hA_nonneg y
      have hquad := hA_nonneg (x + (t : ℂ) • y)
      have hcross : (⟪A x, y⟫_ℂ).re = b := by
        change (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2; rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      have hcross2 : (⟪A y, x⟫_ℂ).re = b := by
        rw [hA_sym y x, ← inner_conj_symm, Complex.conj_re]; exact hcross
      have hexp : (⟪A (x + (t : ℂ) • y), x + (t : ℂ) • y⟫_ℂ).re = 2 * t * b + t ^ 2 * c := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
        rw [hAxx, hcross, hcross2]; change 0 + t * b + t * (b + t * c) = 2 * t * b + t ^ 2 * c; ring
      rw [hexp] at hquad
      have hden : 0 < c + 1 := by linarith
      have hval : 2 * t * b + t ^ 2 * c = -b ^ 2 * (c + 2) / (c + 1) ^ 2 := by
        dsimp only [t]; field_simp [hden.ne']; ring
      linarith [div_neg_of_neg_of_pos (by nlinarith : -b ^ 2 * (c + 2) < 0) (sq_pos_of_pos hden)]
    intro hbot; exact hx0 ((Submodule.mem_bot ℂ).mp (hbot ▸ (LinearMap.mem_ker.mpr hAx0)))
  · intro hne; obtain ⟨x, hx_ker, hx1⟩ := exists_unit_of_ne_bot hne
    refine ⟨x, hx1, ?_⟩
    have hTx : T x = (m : ℂ) • x := sub_eq_zero.mp (by simpa using hx_ker)
    rw [hTx, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]; simp [hx1, m]

/-- If `rayleighInf T < essentialInf T` on an infinite-dimensional Hilbert space, then
`rayleighInf T` is attained on the unit sphere. -/
theorem exists_norm_eq_one_inner_eq_rayleighInf_of_lt_essentialInf
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hlt : rayleighInf T < essentialInf T) :
    ∃ x : H, ‖x‖ = 1 ∧ (⟪T x, x⟫_ℂ).re = rayleighInf T := by
  rw [exists_norm_eq_one_inner_eq_rayleighInf_iff hT]
  have hmem := courantMinimax_mem_discreteEigenvaluesBelow hH hT (n := 0) (by simpa using hlt)
  rw [courantMinimax_zero] at hmem
  exact Submodule.nontrivial_iff_ne_bot.mp (nontrivial_ker_of_mem_realDiscreteSpectrum hT hmem.1)

end LimitAndTFAE

/-! ### Glazman / off-diagonal decay Efimov criteria -/

section OffDiagEfimov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_strictMono_subseq_offDiag_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {f : ℕ → H} {Λ : ℝ} (hf_lt : ∀ k : ℕ, (⟪T (f k), f k⟫_ℂ).re < Λ)
    (hf_off : ∀ i : ℕ, Tendsto
      (fun k : ℕ ↦ ‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / (Λ - (⟪T (f k), f k⟫_ℂ).re)) atTop (𝓝 0))
    (M : ℕ) (hM : 0 < M) :
    ∀ m : ℕ, ∃ idx : Fin m → ℕ, StrictMono idx ∧ ∀ i j : Fin m, i ≠ j →
      ‖⟪T (f (idx i)), f (idx j)⟫_ℂ‖ ≤
        Real.sqrt ((Λ - (⟪T (f (idx i)), f (idx i)⟫_ℂ).re) *
          (Λ - (⟪T (f (idx j)), f (idx j)⟫_ℂ).re)) / (4 * (M : ℝ)) := by
  let η : ℕ → ℝ := fun k ↦ Λ - (⟪T (f k), f k⟫_ℂ).re
  have hη_pos : ∀ k, 0 < η k := fun k ↦ sub_pos.mpr (hf_lt k)
  intro m; induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨idx, hmono, hbd⟩ := ih
    have hev (i : Fin m) : ∀ᶠ k in atTop,
        ‖⟪T (f (idx i)), f k⟫_ℂ‖ ≤ Real.sqrt (η (idx i) * η k) / (4 * (M : ℝ)) := by
      have hpos : 0 < η (idx i) / (4 * (M : ℝ)) ^ 2 := by have := hη_pos (idx i); positivity
      filter_upwards [(hf_off (idx i)).eventually (Iio_mem_nhds hpos)] with k hk
      have hsq : ‖⟪T (f (idx i)), f k⟫_ℂ‖ ^ 2 ≤ η (idx i) * η k / (4 * (M : ℝ)) ^ 2 := by
        have h1 := (div_lt_iff₀ (hη_pos k)).mp hk
        linarith [show η (idx i) / (4 * (M : ℝ)) ^ 2 * η k =
          η (idx i) * η k / (4 * (M : ℝ)) ^ 2 by ring]
      have hrhs : (Real.sqrt (η (idx i) * η k) / (4 * (M : ℝ))) ^ 2 =
          η (idx i) * η k / (4 * (M : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (mul_nonneg (hη_pos _).le (hη_pos _).le)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans_eq hrhs.symm)
    obtain ⟨k, hlt_k, hk_bd⟩ := ((eventually_all.mpr fun i ↦ eventually_gt_atTop (idx i)).and
      (eventually_all.mpr hev)).exists
    refine ⟨Fin.snoc idx k, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · refine Fin.lastCases (Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim)
        (fun j₀ _ ↦ by simpa using hlt_k j₀) i) (fun i₀ ↦
        Fin.lastCases (fun h ↦ (not_lt.mpr (Fin.le_last i₀.castSucc) h).elim)
          (fun j₀ h ↦ by simpa using hmono (Fin.castSucc_lt_castSucc_iff.mp h)) i) j
    · refine Fin.lastCases (Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₀ _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have hs : ⟪T (f k), f (idx j₀)⟫_ℂ = ⟪f k, T (f (idx j₀))⟫_ℂ :=
          (isSelfAdjoint_iff_isSymmetric.mp hT) (f k) (f (idx j₀))
        rw [hs, norm_inner_symm, mul_comm]; exact hk_bd j₀) j) (fun i₀ ↦
        Fin.lastCases (fun _ ↦ by simpa using hk_bd i₀) (fun j₀ hij ↦ by
          simp only [Fin.snoc_castSucc]; exact hbd i₀ j₀ fun h ↦ hij (congrArg Fin.castSucc h)) j) i

/-- Subspace construction from an orthonormal sequence with controlled off-diagonal decay: for
every `N`, there exists an `N`-dimensional subspace `V` on which
`(⟪T x, x⟫_ℂ).re < Λ * ‖x‖ ^ 2` for all nonzero `x ∈ V`. -/
theorem exists_subspace_re_inner_lt_of_orthonormal_offDiag_tendsto {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {f : ℕ → H} (hf_orth : Orthonormal ℂ f) {Λ : ℝ}
    (hf_lt : ∀ k : ℕ, (⟪T (f k), f k⟫_ℂ).re < Λ)
    (hf_off : ∀ i : ℕ, Tendsto
      (fun k : ℕ ↦ ‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / (Λ - (⟪T (f k), f k⟫_ℂ).re)) atTop (𝓝 0))
    (N : ℕ) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ Module.finrank ℂ V = N ∧
      ∀ x ∈ V, x ≠ 0 → (⟪T x, x⟫_ℂ).re < Λ * ‖x‖ ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨⊥, inferInstance, finrank_bot ℂ H, fun x hx hx0 ↦
      (hx0 ((Submodule.mem_bot ℂ).mp hx)).elim⟩
  obtain ⟨idx, hmono, hbd⟩ := exists_strictMono_subseq_offDiag_le hT hf_lt hf_off N hN_pos N
  let g : Fin N → H := fun j ↦ f (idx j)
  have hg_orth : Orthonormal ℂ g := hf_orth.comp idx hmono.injective
  let V := Submodule.span ℂ (Set.range g)
  have hV_dim : Module.finrank ℂ V = N := by
    rw [finrank_span_eq_card hg_orth.linearIndependent, Fintype.card_fin]
  refine ⟨V, FiniteDimensional.span_of_finite ℂ (Set.finite_range g), hV_dim, fun x hxV hx0 ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxV
  have hnorm_sq : ‖∑ j : Fin N, c j • g j‖ ^ 2 = ∑ j : Fin N, ‖c j‖ ^ 2 := by
    have hinner : (⟪∑ i : Fin N, c i • g i, ∑ j : Fin N, c j • g j⟫_ℂ).re =
        ∑ i : Fin N, ‖c i‖ ^ 2 := by
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ⟪g i, g i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hg_orth.1 i]; norm_num
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [inner_smul_left, inner_smul_right, hg_orth.2 hji.symm, mul_zero, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), inner_smul_left, inner_smul_right, h1, mul_one,
        RCLike.conj_mul]
      norm_cast
    rw [← hinner, inner_self_eq_norm_sq_to_K]; simp [sq]
  let η : Fin N → ℝ := fun j ↦ Λ - (⟪T (g j), g j⟫_ℂ).re
  have hη_pos : ∀ j : Fin N, 0 < η j := fun j ↦ sub_pos.mpr (hf_lt (idx j))
  have hexpand : (⟪T (∑ i, c i • g i), ∑ j, c j • g j⟫_ℂ).re =
      ∑ i : Fin N, (‖c i‖ ^ 2 * (⟪T (g i), g i⟫_ℂ).re +
        ∑ j ∈ Finset.univ.erase i, (⟪c i • T (g i), c j • g j⟫_ℂ).re) := by
    rw [map_sum, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    have hci : starRingEnd ℂ (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]; push_cast; rfl
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hci, Complex.re_ofReal_mul]
  have hoff_term (i j : Fin N) (hj : j ∈ Finset.univ.erase i) :
      (⟪c i • T (g i), c j • g j⟫_ℂ).re ≤ (‖c i‖ ^ 2 * η i + ‖c j‖ ^ 2 * η j) / (8 * (N : ℝ)) := by
    have h1 : (⟪c i • T (g i), c j • g j⟫_ℂ).re ≤ ‖c i‖ * ‖c j‖ * ‖⟪T (g i), g j⟫_ℂ‖ :=
      (Complex.re_le_norm _).trans_eq (by
        rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]; ring)
    have h2 := mul_le_mul_of_nonneg_left (hbd i j (Finset.ne_of_mem_erase hj).symm)
      (mul_nonneg (norm_nonneg (c i)) (norm_nonneg (c j)))
    let a := ‖c i‖ * Real.sqrt (η i); let b := ‖c j‖ * Real.sqrt (η j)
    have ha2 : a ^ 2 = ‖c i‖ ^ 2 * η i := by dsimp [a]; rw [mul_pow, Real.sq_sqrt (hη_pos i).le]
    have hb2 : b ^ 2 = ‖c j‖ ^ 2 * η j := by dsimp [b]; rw [mul_pow, Real.sq_sqrt (hη_pos j).le]
    have hrew : ‖c i‖ * ‖c j‖ * (Real.sqrt (η i * η j) / (4 * (N : ℝ))) =
        a * b / (4 * (N : ℝ)) := by rw [Real.sqrt_mul (hη_pos i).le]; dsimp [a, b]; ring
    have hab : a * b / (4 * (N : ℝ)) ≤ (a ^ 2 + b ^ 2) / (8 * (N : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (a - b)]
    exact (h1.trans h2).trans (by rwa [hrew, ← ha2, ← hb2])
  have hoff_sum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (⟪c i • T (g i), c j • g j⟫_ℂ).re ≤
      (1 / 4 : ℝ) * ∑ i : Fin N, ‖c i‖ ^ 2 * η i :=
    calc _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (‖c i‖ ^ 2 * η i + ‖c j‖ ^ 2 * η j) / (8 * (N : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum (hoff_term i)
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, (‖c i‖ ^ 2 * η i + ‖c j‖ ^ 2 * η j) / (8 * (N : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun j ↦ by
            have := hη_pos i; have := hη_pos j; positivity
      _ = (1 / 4 : ℝ) * ∑ i : Fin N, ‖c i‖ ^ 2 * η i := by
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          field_simp; ring
  have hdiag : ∑ i : Fin N, ‖c i‖ ^ 2 * (⟪T (g i), g i⟫_ℂ).re =
      Λ * ∑ i : Fin N, ‖c i‖ ^ 2 - ∑ i : Fin N, ‖c i‖ ^ 2 * η i := by
    have hpt (i : Fin N) : ‖c i‖ ^ 2 * (⟪T (g i), g i⟫_ℂ).re = ‖c i‖ ^ 2 * Λ - ‖c i‖ ^ 2 * η i := by
      dsimp [η]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hpos_sum : 0 < ∑ i : Fin N, ‖c i‖ ^ 2 * η i := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, c i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (Finset.sum_eq_zero fun i _ ↦ by simp [h i])
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hi₀)) (hη_pos i₀))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg ‖c i‖) (hη_pos i).le)
        (Finset.mem_univ i₀))
  rw [hexpand, Finset.sum_add_distrib, hdiag, hnorm_sq]; linarith

/-- **Off-diagonal decay Efimov criterion**: if `f : ℕ → H` is orthonormal with
`(⟪T (f k), f k⟫_ℂ).re < essentialInf T` and
`‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / (essentialInf T - (⟪T (f k), f k⟫_ℂ).re) → 0` for each `i`, then
`discreteEigenvaluesBelow T` is infinite. -/
theorem infinite_discreteEigenvaluesBelow_of_orthonormal_offDiag_tendsto
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {f : ℕ → H}
    (hf_orth : Orthonormal ℂ f)
    (hf_lt : ∀ k : ℕ, (⟪T (f k), f k⟫_ℂ).re < essentialInf T)
    (hf_off : ∀ i : ℕ, Tendsto
      (fun k : ℕ ↦ ‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / (essentialInf T - (⟪T (f k), f k⟫_ℂ).re))
      atTop (𝓝 0)) : (discreteEigenvaluesBelow T).Infinite := by
  refine ((tfae_infinite_discreteEigenvaluesBelow hH hT).out 1 5).mpr fun n ↦ ?_
  obtain ⟨V, hV, hdim, hlt⟩ :=
    exists_subspace_re_inner_lt_of_orthonormal_offDiag_tendsto hT hf_orth hf_lt hf_off n
  exact ⟨V, hV, hdim.ge, hlt⟩

/-- **Pairwise `T`-orthogonal Efimov criterion**: if `f : ℕ → H` is orthonormal with
`(⟪T (f k), f k⟫_ℂ).re < essentialInf T` and `⟪T (f m), f n⟫_ℂ = 0` for `m ≠ n`, then
`discreteEigenvaluesBelow T` is infinite. -/
theorem infinite_discreteEigenvaluesBelow_of_orthonormal_orth
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {f : ℕ → H}
    (hf_orth : Orthonormal ℂ f)
    (hf_lt : ∀ k : ℕ, (⟪T (f k), f k⟫_ℂ).re < essentialInf T)
    (hf_Torth : ∀ m n : ℕ, m ≠ n → ⟪T (f m), f n⟫_ℂ = 0) :
    (discreteEigenvaluesBelow T).Infinite :=
  infinite_discreteEigenvaluesBelow_of_orthonormal_offDiag_tendsto hH hT hf_orth hf_lt fun i ↦
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop i] with k hk; simp [hf_Torth i k (ne_of_lt hk)])

/-- **Uniform spectral-gap Efimov criterion**: if `f : ℕ → H` is orthonormal and
`(⟪T (f k), f k⟫_ℂ).re ≤ essentialInf T - ε` for some `ε > 0`, then `discreteEigenvaluesBelow T`
is infinite (off-diagonal decay holds automatically by Bessel's inequality). -/
theorem infinite_discreteEigenvaluesBelow_of_orthonormal_le_sub_pos
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {f : ℕ → H}
    (hf_orth : Orthonormal ℂ f) {ε : ℝ} (hε : 0 < ε)
    (hf_le : ∀ k : ℕ, (⟪T (f k), f k⟫_ℂ).re ≤ essentialInf T - ε) :
    (discreteEigenvaluesBelow T).Infinite := by
  refine infinite_discreteEigenvaluesBelow_of_orthonormal_offDiag_tendsto hH hT hf_orth
    (fun k ↦ by linarith [hf_le k]) fun i ↦ ?_
  have h0 := (hf_orth.inner_products_summable (T (f i))).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at h0
  have htend : Tendsto (fun k : ℕ ↦ ‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / ε) atTop (𝓝 0) := by
    have := h0.div_const ε; rw [zero_div] at this
    exact this.congr fun k ↦ by rw [norm_inner_symm]
  refine squeeze_zero (fun k ↦ by
      have : 0 < essentialInf T - (⟪T (f k), f k⟫_ℂ).re := by linarith [hf_le k]
      positivity)
    (fun k ↦ div_le_div_of_nonneg_left (sq_nonneg _) hε (by linarith [hf_le k])) htend

end OffDiagEfimov

/-! ### Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private lemma not_finiteDimensional_l2 : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

private lemma orthonormal_lp_single :
    Orthonormal ℂ (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) := by
  refine ⟨fun k ↦ by simp, fun {m n} hmn ↦ ?_⟩
  change ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ), lp.single 2 n (1 : ℂ)⟫_ℂ = 0
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases hkm : k = m
  · subst hkm; simp [lp.single_apply, Ne.symm hmn]
  · simp [lp.single_apply, hkm]

private lemma re_inner_harmonicDiagOp_term (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (⟪harmonicDiagOp x k, x k⟫_ℂ).re = (1 / ((k : ℝ) + 1)) * ‖x k‖ ^ 2 := by
  rw [harmonicDiagOp_apply, ← smul_eq_mul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]; simp [sq]

private lemma re_inner_neg_harmonicDiagOp (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (⟪(-harmonicDiagOp) x, x⟫_ℂ).re = -∑' k : ℕ, (1 / ((k : ℝ) + 1)) * ‖x k‖ ^ 2 := by
  have hre : (⟪harmonicDiagOp x, x⟫_ℂ).re = ∑' k : ℕ, (1 / ((k : ℝ) + 1)) * ‖x k‖ ^ 2 := by
    rw [lp.inner_eq_tsum]
    exact (Complex.reCLM.map_tsum (lp.summable_inner (𝕜 := ℂ) (harmonicDiagOp x) x)).trans
      (tsum_congr (re_inner_harmonicDiagOp_term x))
  simp [hre]

private lemma norm_sq_lp_eq_tsum (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  have hre : (⟪x, x⟫_ℂ).re = ∑' k : ℕ, ‖x k‖ ^ 2 := by
    rw [lp.inner_eq_tsum]
    exact (Complex.reCLM.map_tsum (lp.summable_inner (𝕜 := ℂ) x x)).trans
      (tsum_congr fun k ↦ by rw [inner_self_eq_norm_sq_to_K]; simp [sq])
  rw [← hre, inner_self_eq_norm_sq_to_K]; simp [sq]

/-- Exact Courant--Fischer--Weyl minimax values of `-harmonicDiagOp`:
`courantMinimax (-harmonicDiagOp) n = -1 / (n + 1)`. -/
theorem courantMinimax_neg_harmonicDiagOp (n : ℕ) :
    courantMinimax (-harmonicDiagOp) n = -(1 / ((n : ℝ) + 1)) := by
  refine le_antisymm ?_ ?_
  · let e : Fin (n + 1) → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 i.val (1 : ℂ)
    have he_orth : Orthonormal ℂ e := orthonormal_lp_single.comp Fin.val Fin.val_injective
    have hV_dim : Module.finrank ℂ (Submodule.span ℂ (Set.range e)) = n + 1 := by
      rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
    refine courantMinimax_le_of_finrank_le (-harmonicDiagOp)
      (FiniteDimensional.span_of_finite ℂ (Set.finite_range e)) hV_dim.ge fun x hxV ↦ ?_
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxV
    have hx_zero (k : ℕ) (hk : k ≥ n + 1) : (∑ i : Fin (n + 1), c i • e i) k = 0 := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [e, lp.single_apply, show k ≠ j.val from fun h ↦ not_lt.mpr hk (h ▸ j.isLt)]
    rw [re_inner_neg_harmonicDiagOp, norm_sq_lp_eq_tsum,
      tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [hx_zero k (not_lt.mp (Finset.mem_range.not.mp hk))]; simp,
      tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [hx_zero k (not_lt.mp (Finset.mem_range.not.mp hk))]; simp,
      neg_mul, neg_le_neg_iff, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1))
      (sq_nonneg _)
  · let e : Fin n → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 i.val (1 : ℂ)
    let L := Submodule.span ℂ (Set.range e)
    have hL_fd : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
    refine (le_subspaceRayleighInf (orthogonal_ne_bot_of_finiteDimensional not_finiteDimensional_l2
      (L := L)) fun x hxL hx1 ↦ ?_).trans
      (le_courantMinimax_of_subspace _ hL_fd (finrank_span_range_le e))
    have hx_zero (k : ℕ) (hk : k < n) : x k = 0 := by
      have h0 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ), x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal L x).mp hxL (e ⟨k, hk⟩) (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      rw [lp.inner_eq_tsum, tsum_eq_single k (fun j hjk ↦ by simp [lp.single_apply, hjk])] at h0
      simpa [lp.single_apply] using h0
    rw [re_inner_neg_harmonicDiagOp]
    have hsum_norm : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) :=
      ((Complex.reCLM.hasSum (lp.summable_inner (𝕜 := ℂ) x x).hasSum).summable).congr fun k ↦ by
        change (⟪x k, x k⟫_ℂ).re = ‖x k‖ ^ 2; rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    have hsum_harm : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * ‖x k‖ ^ 2) :=
      ((Complex.reCLM.hasSum
        (lp.summable_inner (𝕜 := ℂ) (harmonicDiagOp x) x).hasSum).summable).congr
        (re_inner_harmonicDiagOp_term x)
    have hle_tsum : ∑' k : ℕ, (1 / ((k : ℝ) + 1)) * ‖x k‖ ^ 2 ≤
        ∑' k : ℕ, (1 / ((n : ℝ) + 1)) * ‖x k‖ ^ 2 :=
      hsum_harm.tsum_le_tsum (fun k ↦ by
        by_cases hkn : k < n
        · simp [hx_zero k hkn]
        · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (not_lt.mp hkn) 1)) (sq_nonneg _))
        (hsum_norm.mul_left _)
    rw [tsum_mul_left, ← norm_sq_lp_eq_tsum, hx1, one_pow, mul_one] at hle_tsum; linarith

/-- `-harmonicDiagOp` has strictly negative minimax values below `essentialInf = 0`. -/
theorem courantMinimax_neg_harmonicDiagOp_lt_essentialInf (n : ℕ) :
    courantMinimax (-harmonicDiagOp) n < essentialInf (-harmonicDiagOp) := by
  rw [courantMinimax_neg_harmonicDiagOp, essentialInf_neg_harmonicDiagOp]
  exact neg_lt_zero.mpr (by positivity)

/-- `-harmonicDiagOp` has infinitely many discrete eigenvalues below `essentialInf`. -/
theorem infinite_discreteEigenvaluesBelow_neg_harmonicDiagOp :
    (discreteEigenvaluesBelow (-harmonicDiagOp)).Infinite :=
  infinite_realDiscreteSpectrum_inter_Iio_neg_harmonicDiagOp

private lemma memℓp_geomHalf : Memℓp (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1) : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hterm : (fun k : ℕ ↦ ‖((1 / 2 : ℝ) ^ (k + 1) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) =
      fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    funext k
    simp only [ENNReal.toReal_ofNat, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm (k + 1) 2,
      pow_mul, pow_succ']; norm_num
  rw [hterm]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- The `ℓ²(ℕ, ℂ)` vector `u_k = 2^{-(k+1)}` with strictly positive coordinates. -/
def geomHalfSeq : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ ((1 / 2 : ℝ) ^ (k + 1) : ℂ), memℓp_geomHalf⟩

/-- Coordinate evaluation of `geomHalfSeq`. -/
@[simp] theorem geomHalfSeq_apply (k : ℕ) : geomHalfSeq k = ((1 / 2 : ℝ) ^ (k + 1) : ℂ) := (rfl)

/-- The negative rank-one operator `A = -|u⟩⟨u|` on `ℓ²(ℕ, ℂ)` with `u = geomHalfSeq`. -/
def negGeomRankOneOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  -((innerSL ℂ geomHalfSeq).smulRight geomHalfSeq)

/-- Definitional unfolding of `ContinuousLinearMap.negGeomRankOneOp`. -/
theorem negGeomRankOneOp_def :
    negGeomRankOneOp = -((innerSL ℂ geomHalfSeq).smulRight geomHalfSeq) := (rfl)

/-- Application formula for `negGeomRankOneOp`. -/
@[simp] theorem negGeomRankOneOp_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    negGeomRankOneOp x = -(⟪geomHalfSeq, x⟫_ℂ • geomHalfSeq) := (rfl)

/-- `negGeomRankOneOp` is self-adjoint. -/
theorem isSelfAdjoint_negGeomRankOneOp : IsSelfAdjoint negGeomRankOneOp := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪negGeomRankOneOp x, y⟫_ℂ = ⟪x, negGeomRankOneOp y⟫_ℂ
  rw [negGeomRankOneOp_apply, negGeomRankOneOp_apply, inner_neg_left, inner_neg_right,
    inner_smul_left, inner_smul_right, inner_conj_symm]; ring

/-- `negGeomRankOneOp` is a compact operator (it has rank `1`). -/
theorem isCompactOperator_negGeomRankOneOp : IsCompactOperator negGeomRankOneOp := by
  have hfac : (negGeomRankOneOp : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2) =
      -((ContinuousLinearMap.toSpanSingleton ℂ geomHalfSeq).comp (innerSL ℂ geomHalfSeq)) := by
    ext x; simp
  have h1 : IsCompactOperator ((innerSL ℂ geomHalfSeq) : lp (fun _ : ℕ ↦ ℂ) 2 → ℂ) :=
    (isCompactOperator_id (E := ℂ)).comp_clm (innerSL ℂ geomHalfSeq)
  exact hfac ▸ (h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ geomHalfSeq)).neg

/-- `essentialInf negGeomRankOneOp = 0`. -/
theorem essentialInf_negGeomRankOneOp : essentialInf negGeomRankOneOp = 0 := by
  have hess : realEssentialSpectrum negGeomRankOneOp = {0} := by
    rw [show negGeomRankOneOp = 0 + negGeomRankOneOp from (zero_add _).symm,
      realEssentialSpectrum_add_of_isCompactOperator 0 isCompactOperator_negGeomRankOneOp]
    ext x; rw [mem_realEssentialSpectrum_iff,
      essentialSpectrum_zero_of_not_finiteDimensional not_finiteDimensional_l2]; simp
  rw [essentialInf_def, hess, csInf_singleton]

/-- Along the standard basis `e_k`, `(⟪negGeomRankOneOp e_k, e_k⟫_ℂ).re = -4^{-(k+1)}`. -/
theorem re_inner_negGeomRankOneOp_single (k : ℕ) :
    (⟪negGeomRankOneOp (lp.single 2 k (1 : ℂ)), lp.single 2 k (1 : ℂ)⟫_ℂ).re =
      -((1 / 4 : ℝ) ^ (k + 1)) := by
  have hinner : ⟪geomHalfSeq, lp.single 2 k (1 : ℂ)⟫_ℂ = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, tsum_eq_single k (fun j hjk ↦ by simp [lp.single_apply, hjk]),
      lp.single_apply, Pi.single_eq_same, geomHalfSeq_apply]
    have hpow : (((1 / 2 : ℝ) : ℂ) ^ (k + 1)) = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpow, RCLike.inner_apply, one_mul, Complex.conj_ofReal]
  rw [negGeomRankOneOp_apply, inner_neg_left, inner_smul_left, hinner, Complex.conj_ofReal,
    Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re, ← mul_pow]; norm_num

/-- `courantMinimax negGeomRankOneOp 1 = 0 = essentialInf negGeomRankOneOp`. -/
theorem courantMinimax_negGeomRankOneOp_one : courantMinimax negGeomRankOneOp 1 = 0 := by
  refine le_antisymm ((courantMinimax_le_essentialInf not_finiteDimensional_l2
    isSelfAdjoint_negGeomRankOneOp 1).trans_eq essentialInf_negGeomRankOneOp) ?_
  let L := Submodule.span ℂ ({geomHalfSeq} : Set (lp (fun _ : ℕ ↦ ℂ) 2))
  have hL_fd : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hL_dim : Module.finrank ℂ L ≤ 1 := by
    simpa using finrank_span_le_card ({geomHalfSeq} : Set (lp (fun _ : ℕ ↦ ℂ) 2))
  refine (le_subspaceRayleighInf (orthogonal_ne_bot_of_finiteDimensional not_finiteDimensional_l2
    (L := L)) fun x hxL _ ↦ ?_).trans (le_courantMinimax_of_subspace _ hL_fd hL_dim)
  have h0 : ⟪geomHalfSeq, x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal L x).mp hxL geomHalfSeq (Submodule.subset_span (Set.mem_singleton _))
  simp [h0]

/-- `eigenvalueCountBelow negGeomRankOneOp = 1`. -/
theorem eigenvalueCountBelow_negGeomRankOneOp :
    eigenvalueCountBelow negGeomRankOneOp isSelfAdjoint_negGeomRankOneOp = 1 := by
  refine le_antisymm (eigenvalueCountBelow_le_of_courantMinimax_eq not_finiteDimensional_l2
    isSelfAdjoint_negGeomRankOneOp
    (courantMinimax_negGeomRankOneOp_one.trans essentialInf_negGeomRankOneOp.symm)) ?_
  have hlt0 : courantMinimax negGeomRankOneOp 0 < 0 := by
    rw [courantMinimax_zero]
    calc rayleighInf negGeomRankOneOp
        ≤ (⟪negGeomRankOneOp (lp.single 2 0 (1 : ℂ)), lp.single 2 0 (1 : ℂ)⟫_ℂ).re :=
          rayleighInf_le_re_inner _ (by simp)
      _ = -((1 / 4 : ℝ) ^ 1) := re_inner_negGeomRankOneOp_single 0
      _ < 0 := by norm_num
  let a := courantMinimax negGeomRankOneOp 0 / 2
  have ha_lt : a < essentialInf negGeomRankOneOp := by
    rw [essentialInf_negGeomRankOneOp]; dsimp [a]; linarith
  have hdim : 0 < Module.finrank ℂ
      (spectralSubspaceBelow negGeomRankOneOp isSelfAdjoint_negGeomRankOneOp a) :=
    (courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow not_finiteDimensional_l2
      isSelfAdjoint_negGeomRankOneOp ha_lt 0).mp (by dsimp [a]; linarith)
  exact (Nat.cast_le.mpr hdim).trans
    (finrank_spectralSubspaceBelow_le_eigenvalueCountBelow _ _ ha_lt)

/-- `discreteEigenvaluesBelow negGeomRankOneOp` is finite (cardinality `1`). -/
theorem finite_discreteEigenvaluesBelow_negGeomRankOneOp :
    (discreteEigenvaluesBelow negGeomRankOneOp).Finite :=
  finite_discreteEigenvaluesBelow_of_courantMinimax_eq not_finiteDimensional_l2
    isSelfAdjoint_negGeomRankOneOp
    (courantMinimax_negGeomRankOneOp_one.trans essentialInf_negGeomRankOneOp.symm)

/-- **Sharpness counterexample**: strict diagonal Rayleigh inequalities
`(⟪A (f k), f k⟫_ℂ).re < essentialInf A` along an orthonormal sequence `f : ℕ → H` do NOT imply
that `discreteEigenvaluesBelow A` is infinite without off-diagonal decay. -/
theorem not_forall_infinite_discreteEigenvaluesBelow_of_orthonormal_lt :
    ¬ ∀ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2), IsSelfAdjoint A →
      ∀ f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2, Orthonormal ℂ f →
      (∀ k : ℕ, (⟪A (f k), f k⟫_ℂ).re < essentialInf A) →
      (discreteEigenvaluesBelow A).Infinite := fun hall ↦
  (hall negGeomRankOneOp isSelfAdjoint_negGeomRankOneOp
    (fun k ↦ lp.single 2 k (1 : ℂ)) orthonormal_lp_single fun k ↦ by
      rw [re_inner_negGeomRankOneOp_single k, essentialInf_negGeomRankOneOp]
      exact neg_lt_zero.mpr (by positivity))
    finite_discreteEigenvaluesBelow_negGeomRankOneOp

end Witnesses

end ContinuousLinearMap
