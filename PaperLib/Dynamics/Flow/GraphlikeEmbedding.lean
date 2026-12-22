module

public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Graphlike Embeddings, Transverse Linear Slices, and Product Suspensions

Foundations for graphlike smooth embeddings into Euclidean space, their transverse linear-slice
characterization, smooth conjugation to super-linearizing embeddings, and hyperbolic product
suspensions of flows on Euclidean spaces:

1. **Graphlike embeddings (`Dynamics.Flow.IsGraphlikeEmbedding`,
   `Dynamics.Flow.IsGlobalGraphlikeEmbedding`)**: smooth embeddings $f : U \to \mathbb{R}^n$
   ($U \subseteq \mathbb{R}^k$ open) whose image is the graph $\{x + \varphi(x) \mid x \in N\}$
   of a $C^\infty$ map $\varphi : N \to V$ on an open subset $N$ of a $k$-dimensional subspace
   $L \subseteq \mathbb{R}^n$ into a complementary subspace $V$ ($\mathbb{R}^n = L \oplus V$).
2. **Transverse linear slices (`Dynamics.Flow.IsTransverseLinearSlice`,
   `Dynamics.Flow.isGraphlikeEmbedding_of_transverseLinearSlice`)**: sufficiency of a continuous
   linear map $\pi : \mathbb{R}^n \to \mathbb{R}^k$ such that $\pi \circ f$ is injective and a
   local diffeomorphism at every point—equivalently, affine translates of $\ker \pi$ intersect
   $\mathrm{Im}(f)$ transversely in at most one point.
3. **Conjugation to super-linearizing embeddings
   (`Dynamics.Flow.exists_globalSmoothConjugacy_globalSuperLinearizing_of_transverseLinearSlice`)**:
   every super-linearizing embedding is graphlike, and conversely any linearizing embedding
   admitting a bijective transverse linear slice yields a global super-linearizing embedding of a
   smoothly conjugate dynamical system on $\mathbb{R}^k$.
4. **Hyperbolic product suspension (`Dynamics.Flow.prodExpFlow`,
   `Dynamics.Flow.isLinearizingEmbedding_prodExpFlow`,
   `Dynamics.Flow.isGlobalSuperLinearizingEmbedding_prodExpFlow`)**: suspending a flow $\Phi$ on
   $\mathbb{R}^k$ with the expanding linear flow $\dot{w} = w$ on $\mathbb{R}^d$ preserves
   smoothness, linearizability, global super-linearizability, and the cardinality and isolation of
   equilibria.

## Main declarations

- `Dynamics.Flow.IsGraphlikeEmbedding`, `Dynamics.Flow.IsGlobalGraphlikeEmbedding`.
- `Dynamics.Flow.IsTransverseLinearSlice`,
  `Dynamics.Flow.isGraphlikeEmbedding_of_transverseLinearSlice`.
- `Dynamics.Flow.IsSuperLinearizingEmbedding.isGraphlikeEmbedding`,
  `Dynamics.Flow.IsGlobalSuperLinearizingEmbedding.isGlobalGraphlikeEmbedding`,
  `Dynamics.Flow.exists_globalSmoothConjugacy_globalSuperLinearizing_of_transverseLinearSlice`.
- `Dynamics.Flow.prodExpFlow`, `Dynamics.Flow.isSmoothFlow_prodExpFlow`,
  `Dynamics.Flow.isLinearizingEmbedding_prodExpFlow`,
  `Dynamics.Flow.isGlobalSuperLinearizingEmbedding_prodExpFlow`,
  `Dynamics.Flow.fixed_prodExpFlow_iff`, `Dynamics.Flow.isolated_fixed_prodExpFlow`.

## References

* Philip Arathoon, Matthew D. Kvalheim, *Koopman Embedding and Super-Linearization
  Counterexamples with Isolated Equilibria*, arXiv:2306.15126 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff

namespace Dynamics.Flow

/-! ### 1. Graphlike embeddings and transverse linear slices -/

section GraphlikeDefs

/-- A smooth embedding `f : U → (Fin n → ℝ)` on an open subset `U` of `Fin k → ℝ` is
**graphlike** if its image is the graph `{x + φ x | x ∈ N}` of a `C^∞` map `φ : N → V` defined
on an open subset `N` of a `k`-dimensional subspace `L` into a complementary subspace `V`. -/
def IsGraphlikeEmbedding {k n : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    (f : U → (Fin n → ℝ)) : Prop :=
  IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin n → ℝ) f ∧
    ∃ (L V : Submodule ℝ (Fin n → ℝ)), IsCompl L V ∧ Module.finrank ℝ L = k ∧
      ∃ (N : TopologicalSpace.Opens L) (φ : N → V),
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, V) ∞ φ ∧
          Set.range f = Set.range (fun x : N ↦ (x.val : Fin n → ℝ) + (φ x : Fin n → ℝ))

lemma isGraphlikeEmbedding_iff {k n : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    (f : U → (Fin n → ℝ)) :
    IsGraphlikeEmbedding U f ↔
      IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin n → ℝ) f ∧
        ∃ (L V : Submodule ℝ (Fin n → ℝ)), IsCompl L V ∧ Module.finrank ℝ L = k ∧
          ∃ (N : TopologicalSpace.Opens L) (φ : N → V),
            ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, V) ∞ φ ∧
              Set.range f = Set.range (fun x : N ↦ (x.val : Fin n → ℝ) + (φ x : Fin n → ℝ)) :=
  Iff.rfl

/-- A global smooth embedding `f : (Fin k → ℝ) → (Fin n → ℝ)` is **globally graphlike** if its
image is `{x + φ x | x ∈ L}` for a `C^∞` map `φ : L → V` between complementary subspaces `L ⊕ V`
with `finrank ℝ L = k`. -/
def IsGlobalGraphlikeEmbedding {k n : ℕ} (f : (Fin k → ℝ) → (Fin n → ℝ)) : Prop :=
  IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin n → ℝ) f ∧
    ∃ (L V : Submodule ℝ (Fin n → ℝ)), IsCompl L V ∧ Module.finrank ℝ L = k ∧
      ∃ φ : L → V, ContDiff ℝ ∞ φ ∧
        Set.range f = Set.range (fun x : L ↦ (x : Fin n → ℝ) + (φ x : Fin n → ℝ))

/-- A continuous linear map `π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)` is a **transverse linear slice**
for `f : U → (Fin n → ℝ)` if `π ∘ f` is injective and a `C^∞` local diffeomorphism at every
point of `U` (equivalently, affine translates of `ker π` intersect `range f` transversely in at
most one point). -/
def IsTransverseLinearSlice {k n : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    (f : U → (Fin n → ℝ)) (π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) : Prop :=
  Function.Injective (π ∘ f) ∧
    IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (π ∘ f)

lemma isTransverseLinearSlice_iff {k n : ℕ} (U : TopologicalSpace.Opens (Fin k → ℝ))
    (f : U → (Fin n → ℝ)) (π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)) :
    IsTransverseLinearSlice U f π ↔
      Function.Injective (π ∘ f) ∧
        IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (π ∘ f) :=
  Iff.rfl

end GraphlikeDefs

/-! ### 2. Super-linearizing embeddings are graphlike, and slice sufficiency -/

section SliceCharacterization

private noncomputable def finLeftCLM (k m : ℕ) :
    (Fin k → ℝ) →L[ℝ] (Fin (k + m) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Fin.append x 0
      map_add' := fun x₁ x₂ ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp
      map_smul' := fun c x ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp }

private noncomputable def finRightCLM (k m : ℕ) :
    (Fin m → ℝ) →L[ℝ] (Fin (k + m) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ Fin.append 0 y
      map_add' := fun y₁ y₂ ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp
      map_smul' := fun c y ↦ by ext i; refine Fin.addCases ?_ ?_ i <;> simp }

private noncomputable def finProjLeftCLM (k m : ℕ) :
    (Fin (k + m) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd m i)

private lemma finProjLeftCLM_finLeftCLM (k m : ℕ) (x : Fin k → ℝ) :
    finProjLeftCLM k m (finLeftCLM k m x) = x := by
  ext i
  simp [finProjLeftCLM, finLeftCLM, Fin.append_left]

private lemma finProjLeftCLM_finRightCLM (k m : ℕ) (y : Fin m → ℝ) :
    finProjLeftCLM k m (finRightCLM k m y) = 0 := by
  ext i
  simp [finProjLeftCLM, finRightCLM, Fin.append_left]

private lemma finLeft_add_finRight (k m : ℕ) (x : Fin k → ℝ) (y : Fin m → ℝ) :
    finLeftCLM k m x + finRightCLM k m y = Fin.append x y := by
  ext i
  refine Fin.addCases ?_ ?_ i <;> simp [finLeftCLM, finRightCLM]

private lemma finLeftRight_isCompl (k m : ℕ) :
    IsCompl
      (LinearMap.range (finLeftCLM k m : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ)))
      (LinearMap.range (finRightCLM k m : (Fin m → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))) := by
  rw [isCompl_iff, Submodule.disjoint_def, Submodule.codisjoint_iff_exists_add_eq]
  refine ⟨?_, ?_⟩
  · rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    have h0 : finProjLeftCLM k m (finLeftCLM k m x) = finProjLeftCLM k m (finRightCLM k m y) :=
      congr_arg _ hy.symm
    rw [finProjLeftCLM_finLeftCLM, finProjLeftCLM_finRightCLM] at h0
    simp [h0]
  · intro z
    refine ⟨finLeftCLM k m (fun i ↦ z (Fin.castAdd m i)),
      finRightCLM k m (fun j ↦ z (Fin.natAdd k j)),
      ⟨fun i ↦ z (Fin.castAdd m i), rfl⟩,
      ⟨fun j ↦ z (Fin.natAdd k j), rfl⟩, ?_⟩
    ext i
    refine Fin.addCases ?_ ?_ i <;> simp [finLeftCLM, finRightCLM]

private noncomputable def submoduleProjOfIsCompl {n : ℕ}
    (L V : Submodule ℝ (Fin n → ℝ)) (hcompl : IsCompl L V) :
    (Fin n → ℝ) →L[ℝ] V :=
  (Submodule.projectionOnto V L hcompl.symm).toContinuousLinearMap

private lemma submoduleProjOfIsCompl_apply {n : ℕ}
    (L V : Submodule ℝ (Fin n → ℝ)) (hcompl : IsCompl L V) (v : V) :
    submoduleProjOfIsCompl L V hcompl (v : Fin n → ℝ) = v :=
  Submodule.projectionOnto_apply_left hcompl.symm v

private lemma contMDiff_into_submodule_of_isCompl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
    {L V : Submodule ℝ (Fin n → ℝ)} (hcompl : IsCompl L V) {g : M → V}
    (hg : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ (fun x ↦ (g x : Fin n → ℝ))) :
    ContMDiff I 𝓘(ℝ, V) ∞ g := by
  have hcomp : ContMDiff I 𝓘(ℝ, V) ∞
      (fun x ↦ submoduleProjOfIsCompl L V hcompl (g x : Fin n → ℝ)) :=
    (submoduleProjOfIsCompl L V hcompl).contDiff.contMDiff.comp hg
  convert hcomp using 1
  funext x
  exact (submoduleProjOfIsCompl_apply L V hcompl (g x)).symm

private lemma contMDiff_into_opens {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : TopologicalSpace.Opens F) {g : M → U}
    (hg : ContMDiff I 𝓘(ℝ, F) ∞ (fun x ↦ (g x : F))) :
    ContMDiff I 𝓘(ℝ, F) ∞ g :=
  fun x ↦ (ContMDiffAt.subtypeVal_comp_iff U g x).mp (hg x)

/-- Every super-linearizing embedding on an open subset `U ⊆ ℝ^k` is graphlike. -/
theorem IsSuperLinearizingEmbedding.isGraphlikeEmbedding {k m : ℕ}
    {U : TopologicalSpace.Opens (Fin k → ℝ)} {Φ : _root_.Flow ℝ U}
    {f : U → (Fin (k + m) → ℝ)} (hf : IsSuperLinearizingEmbedding U Φ f) :
    IsGraphlikeEmbedding U f := by
  obtain ⟨⟨_, hemb, _⟩, p, hp, hform⟩ := hf
  have hinj : Function.Injective (finLeftCLM k m : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ)) := by
    intro x₁ x₂ hx
    have h0 := congr_arg (finProjLeftCLM k m) hx
    simpa [finProjLeftCLM_finLeftCLM] using h0
  let L := LinearMap.range (finLeftCLM k m : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))
  let V := LinearMap.range (finRightCLM k m : (Fin m → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))
  let eL : (Fin k → ℝ) ≃L[ℝ] L :=
    (LinearEquiv.ofInjective (finLeftCLM k m : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))
      hinj).toContinuousLinearEquiv
  have hcompl : IsCompl L V := finLeftRight_isCompl k m
  refine ⟨hemb, L, V, hcompl, ?_, ?_⟩
  · rw [← eL.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · let N : TopologicalSpace.Opens L :=
      ⟨eL.symm ⁻¹' (U : Set (Fin k → ℝ)), U.is_open'.preimage eL.symm.continuous⟩
    let φ : N → V :=
      fun y ↦ ⟨finRightCLM k m
          (p ⟨eL.symm y.val, y.property⟩), ⟨p ⟨eL.symm y.val, y.property⟩, rfl⟩⟩
    have hφ_diff : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, V) ∞ φ := by
      refine contMDiff_into_submodule_of_isCompl hcompl ?_
      have hsub : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, Fin k → ℝ) ∞
          (fun y : N ↦ (⟨eL.symm y.val, y.property⟩ : U)) :=
        contMDiff_into_opens U
          (eL.symm.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_subtypeVal)
      exact (finRightCLM k m).contDiff.contMDiff.comp (hp.comp hsub)
    refine ⟨N, φ, hφ_diff, ?_⟩
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx_mem : eL x ∈ N := by
        change eL.symm (eL x) ∈ U
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact x.property
      refine ⟨⟨eL x, hx_mem⟩, ?_⟩
      dsimp [φ]
      have harg : (⟨eL.symm (eL x), hx_mem⟩ : U) = x := by
        apply Subtype.ext
        exact ContinuousLinearEquiv.symm_apply_apply eL x
      have heL_val : (eL x : Fin (k + m) → ℝ) = finLeftCLM k m x := rfl
      rw [harg, heL_val, finLeft_add_finRight, ← hform x]
    · rintro ⟨y, rfl⟩
      refine ⟨⟨eL.symm y.val, y.property⟩, ?_⟩
      dsimp [φ]
      have hy1 : (y.val : Fin (k + m) → ℝ) = finLeftCLM k m (eL.symm y.val) :=
        (congr_arg Subtype.val (eL.apply_symm_apply y.val)).symm
      simp only [hy1, finLeft_add_finRight, hform]

/-- Every global super-linearizing embedding on `Fin k → ℝ` is globally graphlike. -/
theorem IsGlobalSuperLinearizingEmbedding.isGlobalGraphlikeEmbedding {k m : ℕ}
    {Φ : _root_.Flow ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → (Fin (k + m) → ℝ)}
    (hf : IsGlobalSuperLinearizingEmbedding Φ f) :
    IsGlobalGraphlikeEmbedding f := by
  obtain ⟨⟨_, hemb, _⟩, p, hp, hform⟩ := hf
  have hinj : Function.Injective (finLeftCLM k m : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ)) := by
    intro x₁ x₂ hx
    have h0 := congr_arg (finProjLeftCLM k m) hx
    simpa [finProjLeftCLM_finLeftCLM] using h0
  let L := LinearMap.range (finLeftCLM k m : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))
  let V := LinearMap.range (finRightCLM k m : (Fin m → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))
  let eL : (Fin k → ℝ) ≃L[ℝ] L :=
    (LinearEquiv.ofInjective (finLeftCLM k m : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))
      hinj).toContinuousLinearEquiv
  have hcompl : IsCompl L V := finLeftRight_isCompl k m
  refine ⟨hemb, L, V, hcompl, ?_, ?_⟩
  · rw [← eL.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · let φ : L → V := fun y ↦ ⟨finRightCLM k m (p (eL.symm y)), ⟨p (eL.symm y), rfl⟩⟩
    have hφ_diff : ContDiff ℝ ∞ φ :=
      contMDiff_iff_contDiff.mp
        (contMDiff_into_submodule_of_isCompl hcompl
          ((finRightCLM k m).contDiff.comp (hp.comp eL.symm.contDiff)).contMDiff)
    refine ⟨φ, hφ_diff, ?_⟩
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨eL x, ?_⟩
      dsimp [φ]
      have harg : eL.symm (eL x) = x := ContinuousLinearEquiv.symm_apply_apply eL x
      have heL_val : (eL x : Fin (k + m) → ℝ) = finLeftCLM k m x := rfl
      rw [harg, heL_val, finLeft_add_finRight, ← hform x]
    · rintro ⟨y, rfl⟩
      refine ⟨eL.symm y, ?_⟩
      dsimp [φ]
      have hy1 : (y : Fin (k + m) → ℝ) = finLeftCLM k m (eL.symm y) :=
        (congr_arg Subtype.val (eL.apply_symm_apply y)).symm
      simp only [hy1, finLeft_add_finRight, hform]

private lemma surjective_of_isLocalDiffeomorph_comp {k n : ℕ}
    {U : TopologicalSpace.Opens (Fin k → ℝ)} (hU : Nonempty U)
    {f : U → (Fin n → ℝ)} {π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (π ∘ f)) :
    Function.Surjective π := by
  obtain ⟨x₀⟩ := hU
  have hopen : IsOpen (Set.range (π ∘ f)) := hloc.isOpen_range
  have hmem : π (f x₀) ∈ Set.range (π ∘ f) := ⟨x₀, rfl⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hopen (π (f x₀)) hmem
  intro y
  by_cases hy : y = 0
  · subst hy; exact ⟨0, map_zero π⟩
  · have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let c : ℝ := r / (2 * ‖y‖)
    have hc : 0 < c := by positivity
    have hdist : dist (π (f x₀) + c • y) (π (f x₀)) < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
      dsimp [c]
      calc (r / (2 * ‖y‖)) * ‖y‖ = r / 2 := by field_simp [hynorm.ne']
        _ < r := by linarith
    obtain ⟨x₁, hx₁⟩ := hball hdist
    change π (f x₁) = π (f x₀) + c • y at hx₁
    refine ⟨c⁻¹ • (f x₁ - f x₀), ?_⟩
    rw [map_smul, map_sub, hx₁]
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

private noncomputable def rightInverseCLM {k n : ℕ} (π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ))
    (hsurj : Function.Surjective π) : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ i : Fin k, v i • (hsurj (Pi.single i 1)).choose
      map_add' := fun v₁ v₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

private lemma rightInverseCLM_spec {k n : ℕ} (π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ))
    (hsurj : Function.Surjective π) (v : Fin k → ℝ) :
    π (rightInverseCLM π hsurj v) = v := by
  ext j
  simp only [rightInverseCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, (hsurj _).choose_spec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

/-- **Transverse linear slice sufficiency**: if `f : U → (Fin n → ℝ)` is a smooth embedding and
`π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)` is a transverse linear slice for `f` on a nonempty open set
`U`, then `f` is graphlike. -/
theorem isGraphlikeEmbedding_of_transverseLinearSlice {k n : ℕ}
    {U : TopologicalSpace.Opens (Fin k → ℝ)} (hU : Nonempty U)
    {f : U → (Fin n → ℝ)} (hf : IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin n → ℝ) f)
    {π : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ)} (hπ : IsTransverseLinearSlice U f π) :
    IsGraphlikeEmbedding U f := by
  have hsurj : Function.Surjective π := surjective_of_isLocalDiffeomorph_comp hU hπ.2
  let s := rightInverseCLM π hsurj
  have hs : ∀ v, π (s v) = v := rightInverseCLM_spec π hsurj
  have hs_inj : Function.Injective (s : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := fun v₁ v₂ h ↦ by
    have := congr_arg π h; simpa [hs] using this
  let L : Submodule ℝ (Fin n → ℝ) := LinearMap.range (s : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  let V : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ))
  have hcompl : IsCompl L V := by
    rw [isCompl_iff, Submodule.disjoint_def, Submodule.codisjoint_iff_exists_add_eq]
    refine ⟨?_, ?_⟩
    · rintro z ⟨v, rfl⟩ hv
      have h0 : π (s v) = 0 := hv
      rw [hs] at h0
      simp [h0]
    · intro z
      refine ⟨s (π z), z - s (π z), ⟨π z, rfl⟩, ?_, add_sub_cancel _ _⟩
      change π (z - s (π z)) = 0
      rw [map_sub, hs, sub_self]
  let eL : (Fin k → ℝ) ≃L[ℝ] L :=
    (LinearEquiv.ofInjective (s : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) hs_inj).toContinuousLinearEquiv
  let M' : TopologicalSpace.Opens (Fin k → ℝ) := ⟨Set.range (π ∘ f), hπ.2.isOpen_range⟩
  let ψ : U → M' := fun x ↦ ⟨π (f x), ⟨x, rfl⟩⟩
  have hψ_cont : Continuous ψ :=
    continuous_induced_rng.mpr (π.continuous.comp hf.1.continuous)
  have hψ_loc : IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ ψ := by
    intro x
    exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) (e := ψ) (hπ.2 x)
      (TauCeti.isLocalDiffeomorph_subtype_val (U := M') (n := ∞) (ψ x))
      hψ_cont.continuousAt
  have hψ_bij : Function.Bijective ψ :=
    ⟨fun x₁ x₂ h ↦ hπ.1 (congr_arg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let hψ : Diffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) U M' ∞ :=
    hψ_loc.diffeomorphOfBijective hψ_bij
  let N : TopologicalSpace.Opens L :=
    ⟨eL.symm ⁻¹' (M' : Set (Fin k → ℝ)), M'.is_open'.preimage eL.symm.continuous⟩
  let φ : N → V := fun y ↦
    ⟨f (hψ.symm ⟨eL.symm y.val, y.property⟩) - (y.val : Fin n → ℝ), by
      change π (f (hψ.symm ⟨eL.symm y.val, y.property⟩) - (y.val : Fin n → ℝ)) = 0
      rw [map_sub]
      have h1 : π (f (hψ.symm ⟨eL.symm y.val, y.property⟩)) = eL.symm y.val := by
        have happly := congr_arg Subtype.val (hψ.apply_symm_apply ⟨eL.symm y.val, y.property⟩)
        have hcoe : (hψ (hψ.symm ⟨eL.symm y.val, y.property⟩) : Fin k → ℝ) =
            π (f (hψ.symm ⟨eL.symm y.val, y.property⟩)) := by
          rw [hψ_loc.coe_diffeomorphOfBijective]
        rw [hcoe] at happly
        exact happly
      have hy1 : (y.val : Fin n → ℝ) = s (eL.symm y.val) :=
        (congr_arg Subtype.val (eL.apply_symm_apply y.val)).symm
      rw [h1, hy1, hs, sub_self]⟩
  have hφ_diff : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, V) ∞ φ := by
    refine contMDiff_into_submodule_of_isCompl hcompl ?_
    have hsub : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, Fin k → ℝ) ∞
        (fun y : N ↦ (⟨eL.symm y.val, y.property⟩ : M')) :=
      contMDiff_into_opens M'
        (eL.symm.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_subtypeVal)
    have hcomp : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun y : N ↦ f (hψ.symm ⟨eL.symm y.val, y.property⟩)) :=
      hf.1.comp (hψ.symm.contMDiff.comp hsub)
    have hval : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, Fin n → ℝ) ∞ (fun y : N ↦ (y.val : Fin n → ℝ)) :=
      (Submodule.subtypeL L).contDiff.contMDiff.comp contMDiff_subtypeVal
    have hneg_val : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, Fin n → ℝ) ∞ (fun y : N ↦ -(y.val : Fin n → ℝ)) :=
      (-ContinuousLinearMap.id ℝ (Fin n → ℝ)).contDiff.contMDiff.comp hval
    convert hcomp.add hneg_val using 1
  refine ⟨hf, L, V, hcompl, ?_, N, φ, hφ_diff, ?_⟩
  · rw [← eL.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx_mem : eL (π (f x)) ∈ N := by
        change eL.symm (eL (π (f x))) ∈ M'
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact ⟨x, rfl⟩
      refine ⟨⟨eL (π (f x)), hx_mem⟩, ?_⟩
      dsimp [φ]
      have h1 : eL.symm (eL (π (f x))) = π (f x) :=
        ContinuousLinearEquiv.symm_apply_apply eL (π (f x))
      have h2 : (hψ x : Fin k → ℝ) = π (f x) := by
        rw [hψ_loc.coe_diffeomorphOfBijective]
      have harg : (⟨eL.symm (eL (π (f x))), hx_mem⟩ : M') = hψ x :=
        Subtype.ext (h1.trans h2.symm)
      rw [harg, hψ.symm_apply_apply, add_sub_cancel]
    · rintro ⟨y, rfl⟩
      dsimp [φ]
      exact ⟨hψ.symm ⟨eL.symm y.val, y.property⟩,
        (add_sub_cancel (y.val : Fin n → ℝ) (f (hψ.symm ⟨eL.symm y.val, y.property⟩))).symm⟩

end SliceCharacterization

/-! ### 3. Conjugating graphlike linearizing embeddings to super-linearizing embeddings -/

section SuperLinearConjugacy

/-- **Global super-linearization from a bijective transverse linear slice**: if
`f : (Fin k → ℝ) → (Fin (k + m) → ℝ)` is a linearizing embedding of `(ℝ^k, Φ)` and
`π : (Fin (k + m) → ℝ) →L[ℝ] (Fin k → ℝ)` is a continuous linear map such that `π ∘ f` is
bijective and a `C^∞` local diffeomorphism, then there exist a global `C^∞` diffeomorphism `h`
of `Fin k → ℝ` and a linear equivalence `T` of `Fin (k + m) → ℝ` such that
`g := (T ∘ f) ∘ h.symm` is a **global super-linearizing embedding** of
`(ℝ^k, h.conjSmoothFlow Φ)`. -/
theorem exists_globalSmoothConjugacy_globalSuperLinearizing_of_transverseLinearSlice
    {k m : ℕ} {Φ : _root_.Flow ℝ (Fin k → ℝ)}
    {A : (Fin (k + m) → ℝ) →L[ℝ] Fin (k + m) → ℝ}
    {f : (Fin k → ℝ) → (Fin (k + m) → ℝ)}
    (hf : IsLinearizingEmbeddingIn 𝓘(ℝ, Fin k → ℝ) Φ A f)
    {π : (Fin (k + m) → ℝ) →L[ℝ] Fin k → ℝ}
    (hbij : Function.Bijective (π ∘ f))
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (π ∘ f)) :
    ∃ (h : Diffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ) (Fin k → ℝ) ∞)
      (T : (Fin (k + m) → ℝ) ≃L[ℝ] (Fin (k + m) → ℝ)),
      IsGlobalSuperLinearizingEmbedding (h.conjSmoothFlow Φ) ((T ∘ f) ∘ h.symm) := by
  have hsurj : Function.Surjective π := fun y ↦
    let ⟨x, hx⟩ := hbij.2 y
    ⟨f x, hx⟩
  let s := rightInverseCLM π hsurj
  have hs : ∀ v, π (s v) = v := rightInverseCLM_spec π hsurj
  let L : Submodule ℝ (Fin (k + m) → ℝ) :=
    LinearMap.range (s : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + m) → ℝ))
  let V : Submodule ℝ (Fin (k + m) → ℝ) :=
    LinearMap.ker (π : (Fin (k + m) → ℝ) →ₗ[ℝ] (Fin k → ℝ))
  have hcompl : IsCompl L V := by
    rw [isCompl_iff, Submodule.disjoint_def, Submodule.codisjoint_iff_exists_add_eq]
    refine ⟨?_, ?_⟩
    · rintro z ⟨v, rfl⟩ hv
      have h0 : π (s v) = 0 := hv
      rw [hs] at h0
      simp [h0]
    · intro z
      refine ⟨s (π z), z - s (π z), ⟨π z, rfl⟩, ?_, add_sub_cancel _ _⟩
      change π (z - s (π z)) = 0
      rw [map_sub, hs, sub_self]
  have hV_dim : Module.finrank ℝ V = m := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (π : (Fin (k + m) → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    have hr : LinearMap.range (π : (Fin (k + m) → ℝ) →ₗ[ℝ] (Fin k → ℝ)) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hr, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin] at h
    have hker : Module.finrank ℝ V =
        Module.finrank ℝ (LinearMap.ker (π : (Fin (k + m) → ℝ) →ₗ[ℝ] (Fin k → ℝ))) := rfl
    omega
  let eV : V ≃L[ℝ] (Fin m → ℝ) :=
    ((Module.finBasis ℝ V).equivFun.trans
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hV_dim.symm))).toContinuousLinearEquiv
  let T : (Fin (k + m) → ℝ) ≃L[ℝ] (Fin (k + m) → ℝ) :=
    { toFun := fun z ↦ Fin.append (π z) (eV ⟨z - s (π z), by
        change π (z - s (π z)) = 0
        rw [map_sub, hs, sub_self]⟩)
      invFun := fun w ↦ s (fun i ↦ w (Fin.castAdd m i)) +
        (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ)
      left_inv := fun z ↦ by
        simp only [Fin.append_left, Fin.append_right, ContinuousLinearEquiv.symm_apply_apply,
          add_sub_cancel]
      right_inv := fun w ↦ by
        have hker : π (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ) = 0 :=
          (eV.symm (fun j ↦ w (Fin.natAdd k j))).property
        have hπ_sum : π (s (fun i ↦ w (Fin.castAdd m i)) +
            (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ)) =
            fun i ↦ w (Fin.castAdd m i) := by
          rw [map_add, hs, hker, add_zero]
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro j
          simp only [Fin.append_left, hπ_sum]
        · intro j
          simp only [Fin.append_right]
          have hsub : s (fun i ↦ w (Fin.castAdd m i)) +
              (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ) -
              s (π (s (fun i ↦ w (Fin.castAdd m i)) +
              (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ))) =
              (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ) := by
            rw [hπ_sum, add_sub_cancel_left]
          have hmem_sub : s (fun i ↦ w (Fin.castAdd m i)) +
              (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ) -
              s (π (s (fun i ↦ w (Fin.castAdd m i)) +
              (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ))) ∈ V := by
            rw [hsub]
            exact (eV.symm (fun j ↦ w (Fin.natAdd k j))).property
          have hsub_sub : (⟨s (fun i ↦ w (Fin.castAdd m i)) +
              (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ) -
              s (π (s (fun i ↦ w (Fin.castAdd m i)) +
              (eV.symm (fun j ↦ w (Fin.natAdd k j)) : Fin (k + m) → ℝ))), hmem_sub⟩ : V) =
              eV.symm (fun j ↦ w (Fin.natAdd k j)) :=
            Subtype.ext hsub
          rw [hsub_sub, eV.apply_symm_apply]
      map_add' := fun z₁ z₂ ↦ by
        have hmem1 : z₁ - s (π z₁) ∈ V := by
          change π (z₁ - s (π z₁)) = 0; rw [map_sub, hs, sub_self]
        have hmem2 : z₂ - s (π z₂) ∈ V := by
          change π (z₂ - s (π z₂)) = 0; rw [map_sub, hs, sub_self]
        have hmem12 : (z₁ + z₂) - s (π (z₁ + z₂)) ∈ V := by
          change π ((z₁ + z₂) - s (π (z₁ + z₂))) = 0; rw [map_sub, hs, sub_self]
        have hsub : (⟨(z₁ + z₂) - s (π (z₁ + z₂)), hmem12⟩ : V) =
            ⟨z₁ - s (π z₁), hmem1⟩ + ⟨z₂ - s (π z₂), hmem2⟩ := by
          ext i; simp [map_add]; ring
        have heV : eV ⟨(z₁ + z₂) - s (π (z₁ + z₂)), hmem12⟩ =
            eV ⟨z₁ - s (π z₁), hmem1⟩ + eV ⟨z₂ - s (π z₂), hmem2⟩ := by
          rw [hsub, map_add]
        have hπ_add : π (z₁ + z₂) = π z₁ + π z₂ := map_add π z₁ z₂
        ext idx
        change (Fin.append _ _ idx : ℝ) = (Fin.append _ _ idx : ℝ) + (Fin.append _ _ idx : ℝ)
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp only [Fin.append_left]; exact congr_fun hπ_add i
        · intro r; simp only [Fin.append_right, heV]; rfl
      map_smul' := fun c z ↦ by
        have hmem : z - s (π z) ∈ V := by change π (z - s (π z)) = 0; rw [map_sub, hs, sub_self]
        have hmemc : (c • z) - s (π (c • z)) ∈ V := by
          change π ((c • z) - s (π (c • z))) = 0; rw [map_sub, hs, sub_self]
        have hsub : (⟨(c • z) - s (π (c • z)), hmemc⟩ : V) = c • ⟨z - s (π z), hmem⟩ := by
          ext i; simp [map_smul]; ring
        have heV : eV ⟨(c • z) - s (π (c • z)), hmemc⟩ =
            c • eV ⟨z - s (π z), hmem⟩ := by
          rw [hsub, map_smul]
        have hπ_smul : π (c • z) = c • π z := map_smul π c z
        simp only [RingHom.id_apply]
        ext idx
        change (Fin.append _ _ idx : ℝ) = c * (Fin.append _ _ idx : ℝ)
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp only [Fin.append_left]; exact congr_fun hπ_smul i
        · intro r; simp only [Fin.append_right, heV]; rfl }
  let h : Diffeomorph 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ) (Fin k → ℝ) ∞ :=
    hloc.diffeomorphOfBijective hbij
  have hh_apply : ∀ x : Fin k → ℝ, h x = π (f x) := fun x ↦ by
    rw [hloc.coe_diffeomorphOfBijective]
    rfl
  let p : (Fin k → ℝ) → (Fin m → ℝ) := fun u ↦
    eV ⟨f (h.symm u) - s u, by
      change π (f (h.symm u) - s u) = 0
      rw [map_sub, ← hh_apply (h.symm u), h.apply_symm_apply, hs, sub_self]⟩
  have hp_diff : ContDiff ℝ ∞ p := by
    have hcomp : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (k + m) → ℝ) ∞ (f ∘ h.symm) :=
      hf.1.1.comp h.symm.contMDiff
    rw [contMDiff_iff_contDiff] at hcomp
    have hsub : ContDiff ℝ ∞ (fun u : Fin k → ℝ ↦ f (h.symm u) - s u) :=
      hcomp.sub s.contDiff
    exact eV.contDiff.comp (contMDiff_iff_contDiff.mp
      (contMDiff_into_submodule_of_isCompl hcompl hsub.contMDiff))
  have hform : ∀ u : Fin k → ℝ, ((T ∘ f) ∘ h.symm) u = Fin.append u (p u) := by
    intro u
    change T (f (h.symm u)) = Fin.append u (p u)
    dsimp [T, p]
    have hπu : π (f (h.symm u)) = u := by
      rw [← hh_apply, h.apply_symm_apply]
    simp only [hπu]
  refine ⟨h, T, ?_⟩
  let B : (Fin (k + m) → ℝ) →L[ℝ] (Fin (k + m) → ℝ) :=
    (T.toContinuousLinearMap.comp A).comp T.symm.toContinuousLinearMap
  have heq_Tf : IsEquivariantFlow Φ (linearFlow B) (T ∘ f) :=
    (continuousLinearEquiv_isEquivariantFlow_linearFlow T A).comp hf.2
  have heq_conj : IsEquivariantFlow (h.conjSmoothFlow Φ) (linearFlow B) ((T ∘ f) ∘ h.symm) :=
    heq_Tf.comp (h.isSmoothConjugacy_conjSmoothFlow Φ).symm
  have hglob := isGlobalSuperLinearizingEmbedding_of_equivariant
    (Φ := h.conjSmoothFlow Φ) (A := B) hp_diff
    (fun t u ↦ by
      dsimp only
      rw [← hform u, ← hform ((h.conjSmoothFlow Φ) t u)]
      exact heq_conj t u)
  convert hglob using 1
  exact funext hform

end SuperLinearConjugacy

/-! ### 4. Hyperbolic product suspensions on Euclidean spaces -/

section ProductSuspension

private def finProdHomeomorph (k d : ℕ) :
    (Fin k → ℝ) × (Fin d → ℝ) ≃ₜ (Fin (k + d) → ℝ) where
  toFun q := Fin.append q.1 q.2
  invFun z := (fun i ↦ z (Fin.castAdd d i), fun j ↦ z (Fin.natAdd k j))
  left_inv := fun ⟨x, y⟩ ↦ by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv := fun z ↦ by
    ext i
    refine Fin.addCases ?_ ?_ i <;> simp [Fin.append_left, Fin.append_right]
  continuous_toFun := continuous_pi fun i ↦ Fin.addCases
    (fun j ↦ by simp only [Fin.append_left]; exact (continuous_apply j).comp continuous_fst)
    (fun j ↦ by simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd)
    i
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd d i))
    (continuous_pi fun j ↦ continuous_apply (Fin.natAdd k j))

/-- Suspending a flow `Φ` on `Fin k → ℝ` with the expanding linear flow `ẇ = w` (`w ↦ exp t • w`)
on `Fin d → ℝ` yields a flow on `Fin (k + d) → ℝ`. -/
noncomputable def prodExpFlow {k : ℕ} (Φ : _root_.Flow ℝ (Fin k → ℝ)) (d : ℕ) :
    _root_.Flow ℝ (Fin (k + d) → ℝ) where
  toFun t z :=
    Fin.append (Φ t (fun i ↦ z (Fin.castAdd d i)))
      (Real.exp t • (fun j ↦ z (Fin.natAdd k j)))
  cont' := by
    have hp1 : Continuous (fun p : ℝ × (Fin (k + d) → ℝ) ↦ fun i ↦ p.2 (Fin.castAdd d i)) :=
      continuous_pi fun i ↦ (continuous_apply (Fin.castAdd d i)).comp continuous_snd
    have h1 : Continuous (fun p : ℝ × (Fin (k + d) → ℝ) ↦
        Φ p.1 (fun i ↦ p.2 (Fin.castAdd d i))) :=
      Φ.continuous continuous_fst hp1
    have h2 : Continuous (fun p : ℝ × (Fin (k + d) → ℝ) ↦
        Real.exp p.1 • (fun j ↦ p.2 (Fin.natAdd k j))) :=
      (Real.continuous_exp.comp continuous_fst).smul
        (continuous_pi fun j ↦ (continuous_apply (Fin.natAdd k j)).comp continuous_snd)
    exact (finProdHomeomorph k d).continuous.comp (h1.prodMk h2)
  map_add' t₁ t₂ z := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      simp [Φ.map_add, Fin.append_left]
    · intro j
      simp [Fin.append_right, Real.exp_add, mul_assoc]
  map_zero' z := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      simp [Φ.map_zero_apply, Fin.append_left]
    · intro j
      simp [Fin.append_right]

@[simp]
theorem prodExpFlow_apply {k : ℕ} (Φ : _root_.Flow ℝ (Fin k → ℝ)) (d : ℕ)
    (t : ℝ) (z : Fin (k + d) → ℝ) :
    prodExpFlow Φ d t z =
      Fin.append (Φ t (fun i ↦ z (Fin.castAdd d i)))
        (Real.exp t • (fun j ↦ z (Fin.natAdd k j))) := rfl

private lemma exp_smul_id_apply {d : ℕ} (t : ℝ) (y : Fin d → ℝ) :
    linearFlow (ContinuousLinearMap.id ℝ (Fin d → ℝ)) t y = Real.exp t • y := by
  have hid : NormedSpace.exp (t • ContinuousLinearMap.id ℝ (Fin d → ℝ)) =
      Real.exp t • ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    have h1 : t • ContinuousLinearMap.id ℝ (Fin d → ℝ) =
        algebraMap ℝ ((Fin d → ℝ) →L[ℝ] Fin d → ℝ) t := by
      ext z i; simp [Algebra.algebraMap_eq_smul_one]
    rw [h1, ← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := (Fin d → ℝ) →L[ℝ] Fin d → ℝ),
      Real.exp_eq_exp_ℝ]
    ext z i; simp [Algebra.algebraMap_eq_smul_one]
  rw [linearFlow_apply, hid]
  simp

/-- If `Φ` is a smooth flow on `Fin k → ℝ`, then `prodExpFlow Φ d` is a smooth flow on
`Fin (k + d) → ℝ`. -/
theorem isSmoothFlow_prodExpFlow {k : ℕ} {Φ : _root_.Flow ℝ (Fin k → ℝ)}
    (hΦ : IsSmoothFlow 𝓘(ℝ, Fin k → ℝ) Φ) (d : ℕ) :
    IsSmoothFlow 𝓘(ℝ, Fin (k + d) → ℝ) (prodExpFlow Φ d) := by
  rw [isSmoothFlow_iff] at hΦ ⊢
  let proj₁ : (Fin (k + d) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd d i)
  let proj₂ : (Fin (k + d) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.natAdd k j)
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (k + d) → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun p : ℝ × (Fin (k + d) → ℝ) ↦ Φ p.1 (proj₁ p.2)) :=
    hΦ.comp (contMDiff_fst.prodMk (proj₁.contDiff.contMDiff.comp contMDiff_snd))
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (k + d) → ℝ)) 𝓘(ℝ, Fin d → ℝ) ∞
      (fun p : ℝ × (Fin (k + d) → ℝ) ↦ Real.exp p.1 • proj₂ p.2) :=
    contMDiff_pi_module_iff.mpr fun j ↦
      (Real.contDiff_exp.contMDiff.comp contMDiff_fst).mul
        (((ContinuousLinearMap.proj j).comp proj₂).contDiff.contMDiff.comp contMDiff_snd)
  have hfn : (fun p : ℝ × (Fin (k + d) → ℝ) ↦ prodExpFlow Φ d p.1 p.2) =
      fun p : ℝ × (Fin (k + d) → ℝ) ↦
        finLeftCLM k d (Φ p.1 (proj₁ p.2)) + finRightCLM k d (Real.exp p.1 • proj₂ p.2) := by
    funext p
    exact (finLeft_add_finRight k d _ _).symm
  rw [hfn]
  intro p
  exact ContMDiffAt.add (((finLeftCLM k d).contDiff.contMDiff.comp h1) p)
    (((finRightCLM k d).contDiff.contMDiff.comp h2) p)

private lemma linearFlow_prodMap_apply {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [CompleteSpace W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    (A₁ : W₁ →L[ℝ] W₁) (A₂ : W₂ →L[ℝ] W₂) (t : ℝ) (w₁ : W₁) (w₂ : W₂) :
    linearFlow (A₁.prodMap A₂) t (w₁, w₂) = (linearFlow A₁ t w₁, linearFlow A₂ t w₂) := by
  let γ : ℝ → W₁ × W₂ := fun s ↦ (linearFlow A₁ s w₁, linearFlow A₂ s w₂)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ ((A₁.prodMap A₂) (γ s)) s := fun s ↦
    (hasDerivAt_linearFlow A₁ w₁ s).prodMk (hasDerivAt_linearFlow A₂ w₂ s)
  let δ : ℝ → W₁ × W₂ := fun s ↦ NormedSpace.exp ((t - s) • A₁.prodMap A₂) (γ s)
  have hδ_deriv : ∀ s : ℝ, HasDerivAt δ 0 s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hleft : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A₁.prodMap A₂))
        (-(NormedSpace.exp ((t - s) • A₁.prodMap A₂) * A₁.prodMap A₂)) s := by
      have h1 := HasDerivAt.scomp (g₁ := fun u ↦ NormedSpace.exp (u • A₁.prodMap A₂))
        (h := fun u ↦ t - u) s (hasDerivAt_exp_smul_const (A₁.prodMap A₂) (t - s)) hsub
      convert h1 using 1
      · rfl
      · rw [neg_one_smul]
    have hfull := hleft.clm_apply (hγ_deriv s)
    convert hfull using 1
    simp only [neg_apply, mul_apply_eq_comp]
    abel
  have hδ0 : δ t = δ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hδ_deriv s).differentiableAt)
      (fun s ↦ (hδ_deriv s).deriv) t 0
  simp only [δ, sub_self, sub_zero, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, γ, linearFlow_apply] at hδ0
  rw [linearFlow_apply, linearFlow_apply, linearFlow_apply]
  exact hδ0.symm

/-- Suspending a linearizing embedding on `Fin k → ℝ` with `ẇ = w` on `Fin d → ℝ` yields a
linearizing embedding on `Fin (k + d) → ℝ`. -/
theorem isLinearizingEmbedding_prodExpFlow {k n : ℕ}
    {Φ : _root_.Flow ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → (Fin n → ℝ)}
    (hf : IsLinearizingEmbedding 𝓘(ℝ, Fin k → ℝ) Φ f) (d : ℕ) :
    ∃ g : (Fin (k + d) → ℝ) → (Fin (n + d) → ℝ),
      IsLinearizingEmbedding 𝓘(ℝ, Fin (k + d) → ℝ) (prodExpFlow Φ d) g := by
  obtain ⟨A, hemb, heq⟩ := hf
  let g : (Fin (k + d) → ℝ) → (Fin (n + d) → ℝ) := fun z ↦
    Fin.append (f (fun i ↦ z (Fin.castAdd d i))) (fun j ↦ z (Fin.natAdd k j))
  let Tcoord : (Fin (n + d) → ℝ) ≃L[ℝ] (Fin n → ℝ) × (Fin d → ℝ) :=
    { toFun := fun w ↦ (fun i ↦ w (Fin.castAdd d i), fun j ↦ w (Fin.natAdd n j))
      invFun := fun q ↦ Fin.append q.1 q.2
      left_inv := fun w ↦ by
        ext idx; refine Fin.addCases ?_ ?_ idx <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun ⟨u, y⟩ ↦ by ext i <;> simp [Fin.append_left, Fin.append_right]
      map_add' := fun w₁ w₂ ↦ rfl
      map_smul' := fun c w ↦ rfl }
  let Aprod : ((Fin n → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin d → ℝ)) :=
    A.prodMap (ContinuousLinearMap.id ℝ (Fin d → ℝ))
  let B : (Fin (n + d) → ℝ) →L[ℝ] (Fin (n + d) → ℝ) :=
    (Tcoord.symm.toContinuousLinearMap.comp Aprod).comp Tcoord.toContinuousLinearMap
  have hg_eq : g =
      fun z ↦ Tcoord.symm (f (fun i ↦ z (Fin.castAdd d i)), fun j ↦ z (Fin.natAdd k j)) :=
    rfl
  let p₁ : (Fin (k + d) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd d i)
  let p₂ : (Fin (k + d) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.natAdd k j)
  have hproj_emb : IsSmoothEmbedding 𝓘(ℝ, Fin (k + d) → ℝ)
      𝓘(ℝ, (Fin n → ℝ) × (Fin d → ℝ))
      (fun z : Fin (k + d) → ℝ ↦ (f (p₁ z), p₂ z)) := by
    have hf_cd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hemb.1
    have h1 : ContDiff ℝ ∞ (fun z : Fin (k + d) → ℝ ↦ (f (p₁ z), p₂ z)) :=
      (hf_cd.comp p₁.contDiff).prodMk p₂.contDiff
    have h2 : Topology.IsEmbedding (fun z : Fin (k + d) → ℝ ↦ (f (p₁ z), p₂ z)) :=
      (hemb.2.2.prodMap Topology.IsEmbedding.id).comp (finProdHomeomorph k d).symm.isEmbedding
    refine isSmoothEmbedding_of_contDiff h1 (fun z ↦ ?_) h2
    intro v₁ v₂ hv
    have hdiffAt : DifferentiableAt ℝ f (p₁ z) :=
      (hf_cd.contDiffAt).differentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hfd : fderiv ℝ (fun w : Fin (k + d) → ℝ ↦ (f (p₁ w), p₂ w)) z =
        ((fderiv ℝ f (p₁ z)).comp p₁).prod p₂ :=
      ((hdiffAt.hasFDerivAt.comp z p₁.hasFDerivAt).prodMk p₂.hasFDerivAt).fderiv
    rw [hfd] at hv
    have hv1 : p₁ v₁ = p₁ v₂ := by
      have hinj_mf : Function.Injective
          (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin n → ℝ) f (p₁ z)) :=
        (hemb.2.1 (p₁ z)).mfderiv_injective
      rw [mfderiv_eq_fderiv] at hinj_mf
      have hfst : (fderiv ℝ f (p₁ z)) (p₁ v₁) = (fderiv ℝ f (p₁ z)) (p₁ v₂) :=
        congr_arg Prod.fst hv
      have harg : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p₁ z))).symm
          (fderiv ℝ f (p₁ z) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p₁ z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p₁ z)).symm (p₁ v₁)))) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (p₁ z))).symm
          (fderiv ℝ f (p₁ z) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p₁ z)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p₁ z)).symm (p₁ v₂)))) := by
        simp only [ContinuousLinearEquiv.apply_symm_apply, hfst]
      have h1' := hinj_mf harg
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p₁ z)).symm.injective h1'
    have hv2 : p₂ v₁ = p₂ v₂ := congr_arg Prod.snd hv
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; exact congr_fun hv1 i
    · intro j; exact congr_fun hv2 j
  refine ⟨g, B, ?_, fun t z ↦ ?_⟩
  · rw [hg_eq]
    exact Tcoord.symm.toDiffeomorph.isSmoothEmbedding.comp hproj_emb
  · have hconj := continuousLinearEquiv_isEquivariantFlow_linearFlow Tcoord.symm Aprod t
      (f (p₁ z), p₂ z)
    have hB_eq : (Tcoord.symm.toContinuousLinearMap.comp Aprod).comp
        Tcoord.symm.symm.toContinuousLinearMap = B := rfl
    rw [hB_eq] at hconj
    change linearFlow B t (Tcoord.symm (f (p₁ z), p₂ z)) =
      Tcoord.symm (f (p₁ (prodExpFlow Φ d t z)), p₂ (prodExpFlow Φ d t z))
    have heq_z : linearFlow A t (f (p₁ z)) = f (Φ t (p₁ z)) := heq t (p₁ z)
    rw [hconj, linearFlow_prodMap_apply, heq_z, exp_smul_id_apply]
    congr 1
    ext idx
    · simp [p₁, prodExpFlow_apply, Fin.append_left]
    · simp [p₂, prodExpFlow_apply, Fin.append_right]

/-- Suspending a global super-linearizing embedding on `Fin k → ℝ` with `ẇ = w` on `Fin d → ℝ`
yields a global super-linearizing embedding on `Fin (k + d) → ℝ`. -/
theorem isGlobalSuperLinearizingEmbedding_prodExpFlow {k m : ℕ}
    {Φ : _root_.Flow ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → (Fin (k + m) → ℝ)}
    (hf : IsGlobalSuperLinearizingEmbedding Φ f) (d : ℕ) :
    ∃ g : (Fin (k + d) → ℝ) → (Fin ((k + d) + m) → ℝ),
      IsGlobalSuperLinearizingEmbedding (prodExpFlow Φ d) g := by
  obtain ⟨⟨A, _, heq⟩, p, hp, hform⟩ := hf
  let p₁ : (Fin (k + d) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd d i)
  let p₂ : (Fin (k + d) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.natAdd k j)
  let p' : (Fin (k + d) → ℝ) → (Fin m → ℝ) := fun z ↦ p (p₁ z)
  have hp' : ContDiff ℝ ∞ p' := hp.comp p₁.contDiff
  let Tcoord : (Fin ((k + d) + m) → ℝ) ≃L[ℝ] (Fin (k + m) → ℝ) × (Fin d → ℝ) :=
    { toFun := fun w ↦
        (Fin.append (fun i ↦ w (Fin.castAdd m (Fin.castAdd d i)))
          (fun r ↦ w (Fin.natAdd (k + d) r)),
         fun j ↦ w (Fin.castAdd m (Fin.natAdd k j)))
      invFun := fun q ↦
        Fin.append (Fin.append (fun i ↦ q.1 (Fin.castAdd m i)) q.2)
          (fun r ↦ q.1 (Fin.natAdd k r))
      left_inv := fun w ↦ by
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro kd
          refine Fin.addCases ?_ ?_ kd <;> intro r <;>
            simp [Fin.append_left, Fin.append_right]
        · intro r
          simp [Fin.append_right]
      right_inv := fun ⟨u, y⟩ ↦ by
        ext idx
        · refine Fin.addCases ?_ ?_ idx <;> intro r <;>
            simp [Fin.append_left, Fin.append_right]
        · simp [Fin.append_left, Fin.append_right]
      map_add' := fun w₁ w₂ ↦ by
        ext idx
        · refine Fin.addCases ?_ ?_ idx <;> intro r <;> simp
        · simp
      map_smul' := fun c w ↦ by
        ext idx
        · refine Fin.addCases ?_ ?_ idx <;> intro r <;> simp
        · simp }
  let Aprod : ((Fin (k + m) → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin (k + m) → ℝ) × (Fin d → ℝ)) :=
    A.prodMap (ContinuousLinearMap.id ℝ (Fin d → ℝ))
  let B : (Fin ((k + d) + m) → ℝ) →L[ℝ] (Fin ((k + d) + m) → ℝ) :=
    (Tcoord.symm.toContinuousLinearMap.comp Aprod).comp Tcoord.toContinuousLinearMap
  have hT_graph : ∀ z : Fin (k + d) → ℝ,
      Tcoord (Fin.append z (p' z)) = (f (p₁ z), p₂ z) := by
    intro z
    ext idx
    · rw [hform]
      refine Fin.addCases ?_ ?_ idx <;> intro r <;>
        simp [Tcoord, p', p₁, Fin.append_left, Fin.append_right]
    · simp [Tcoord, p₂, Fin.append_left]
  refine ⟨fun z ↦ Fin.append z (p' z),
    isGlobalSuperLinearizingEmbedding_of_equivariant (A := B) hp' fun t z ↦ ?_⟩
  have hconj := continuousLinearEquiv_isEquivariantFlow_linearFlow Tcoord.symm Aprod t
    (f (p₁ z), p₂ z)
  have hB_eq : (Tcoord.symm.toContinuousLinearMap.comp Aprod).comp
      Tcoord.symm.symm.toContinuousLinearMap = B := rfl
  rw [hB_eq] at hconj
  have hleft : Tcoord.symm (f (p₁ z), p₂ z) = Fin.append z (p' z) := by
    rw [← hT_graph z, Tcoord.symm_apply_apply]
  change linearFlow B t (Fin.append z (p' z)) =
    Fin.append (prodExpFlow Φ d t z) (p' (prodExpFlow Φ d t z))
  have heq_z : linearFlow A t (f (p₁ z)) = f (Φ t (p₁ z)) := heq t (p₁ z)
  rw [← hleft, hconj, linearFlow_prodMap_apply, heq_z, exp_smul_id_apply]
  apply Tcoord.injective
  rw [Tcoord.apply_symm_apply, hT_graph]
  ext idx
  · refine Fin.addCases ?_ ?_ idx <;> intro r <;>
      simp [p₁, prodExpFlow_apply, Fin.append_left]
  · simp [p₂, prodExpFlow_apply, Fin.append_right]

/-- Equilibria of `prodExpFlow Φ d` are precisely the points `(x_*, 0)` where `x_*` is an
equilibrium of `Φ`. -/
theorem fixed_prodExpFlow_iff {k : ℕ} (Φ : _root_.Flow ℝ (Fin k → ℝ)) (d : ℕ)
    (z : Fin (k + d) → ℝ) :
    (∀ t : ℝ, prodExpFlow Φ d t z = z) ↔
      (∀ t : ℝ, Φ t (fun i ↦ z (Fin.castAdd d i)) = fun i ↦ z (Fin.castAdd d i)) ∧
        (fun j ↦ z (Fin.natAdd k j)) = 0 := by
  constructor
  · intro hz
    refine ⟨fun t ↦ ?_, ?_⟩
    · ext i
      have hi := congr_fun (hz t) (Fin.castAdd d i)
      simpa [prodExpFlow_apply, Fin.append_left] using hi
    · ext j
      have hj := congr_fun (hz 1) (Fin.natAdd k j)
      simp only [prodExpFlow_apply, Fin.append_right, Pi.smul_apply, smul_eq_mul] at hj
      have hexp1 : Real.exp 1 ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)
      have hmul : (Real.exp 1 - 1) * z (Fin.natAdd k j) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hexp1)
  · rintro ⟨hx, hy⟩ t
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      have hxi : Φ t (fun i' ↦ z (Fin.castAdd d i')) i = z (Fin.castAdd d i) :=
        congr_fun (hx t) i
      simp [prodExpFlow_apply, Fin.append_left, hxi]
    · intro j
      have hj : z (Fin.natAdd k j) = 0 := congr_fun hy j
      simp [prodExpFlow_apply, Fin.append_right, hj]

/-- If `x₀` is an isolated equilibrium of `Φ`, then `Fin.append x₀ 0` is an isolated equilibrium
of `prodExpFlow Φ d`. -/
theorem isolated_fixed_prodExpFlow {k : ℕ} {Φ : _root_.Flow ℝ (Fin k → ℝ)} (d : ℕ)
    {x₀ : Fin k → ℝ}
    (hiso : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, (∀ t : ℝ, Φ t x = x) → x = x₀) :
    ∃ V ∈ 𝓝 (Fin.append x₀ (0 : Fin d → ℝ)),
      ∀ z ∈ V, (∀ t : ℝ, prodExpFlow Φ d t z = z) → z = Fin.append x₀ 0 := by
  obtain ⟨U, hU, hU_iso⟩ := hiso
  let proj : (Fin (k + d) → ℝ) → (Fin k → ℝ) := fun z i ↦ z (Fin.castAdd d i)
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_apply (Fin.castAdd d i)
  have hproj_x₀ : proj (Fin.append x₀ (0 : Fin d → ℝ)) = x₀ := by
    ext i; simp [proj, Fin.append_left]
  refine ⟨proj ⁻¹' U, hproj_cont.continuousAt.preimage_mem_nhds (by rw [hproj_x₀]; exact hU),
    fun z hz hfix ↦ ?_⟩
  rw [fixed_prodExpFlow_iff] at hfix
  have h1 : proj z = x₀ := hU_iso (proj z) hz hfix.1
  ext idx
  refine Fin.addCases ?_ ?_ idx
  · intro i; simpa [proj, Fin.append_left] using congr_fun h1 i
  · intro j; simpa [Fin.append_right] using congr_fun hfix.2 j

end ProductSuspension

end Dynamics.Flow
