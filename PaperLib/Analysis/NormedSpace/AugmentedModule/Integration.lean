module

public import PaperLib.Analysis.NormedSpace.AugmentedModule.Dyadic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Initiality of `Lp` Integral Banach Modules and Categorical Integration

This module establishes the universal property of `lpIntegralBanachModule` in the integral Banach
module category $\mathscr{A}^p_\Lambda$ (`1 ≤ p < ∞`) and identifies the resulting canonical
morphism into the scalar integral Banach module $(\mathbb{K}, \mu^n(\mathbb{I}^n), m)$ with
Bochner and Lebesgue integration.

## Main declarations

* `NormedSpace.NormedAugmentedModule.smul_eq_tau_smul`: in any normed `(Λ, τ)`-module `M`, the
  `Λ`-action satisfies `a • m = τ a • m`.
* `NormedSpace.IntegralNormedHom.ofContinuousLinearMap`: promotes a continuous `𝕜`-linear map
  preserving `point` and intertwining `merge` to a morphism in $\mathscr{N}^p_\Lambda$.
* `MeasureTheory.SubdivisionMeasureSpace.stepLinearMap`,
  `MeasureTheory.SubdivisionMeasureSpace.elemSimpleLinearMap`: recursive `𝕜`-linear evaluation
  maps on the step submodules $E_u$ and elementary simple submodule
  $\mathbf{S}_\tau(\mathbb{I}_\Lambda)$.
* `NormedSpace.initialIntegralHom`, `NormedSpace.lpIntegralBanachModuleIsInitial`: for any
  `N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight`, there is a unique morphism
  `lpIntegralBanachModule I τ n p hp ⟶ N` in $\mathscr{A}^p_\Lambda$.
* `NormedSpace.scalarIntegralBanachModule`, `NormedSpace.bochnerIntegralHom`,
  `NormedSpace.initialIntegralHom_eq_bochnerIntegral`,
  `NormedSpace.initialIntegralHom_lebesgue_eq_intervalIntegral`: identification of the unique
  morphism into $(\mathbb{K}, \mu^n(\mathbb{I}^n), m)$ with the Bochner integral on `I.Cube n` and,
  under the 1-dimensional Lebesgue subdivision structure, with `intervalIntegral`.
* `MeasureTheory.integral_extend_eq_integral_comap`, `MeasureTheory.comap_eq_of_image_eq`:
  measure-theoretic pushforward and zero-extension identities for measurable embeddings.

## References

* Hanpeng Gao, Shengda Liu, Yu-Zhe Liu, Yucheng Wang, *Normed modules and The Stieltjes
  integrations of functions defined on finite-dimensional algebras*, arXiv:2406.00161 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace NormedSpace

section AugmentedScalar

variable {𝕜 Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]

/-- In any `NormedAugmentedModule 𝕜 Λ τ M`, the left `Λ`-action agrees with scalar
multiplication by `τ a : 𝕜`. -/
theorem NormedAugmentedModule.smul_eq_tau_smul (τ : Λ →ₐ[𝕜] 𝕜) {M : Type*} [NormedAddCommGroup M]
    [NormedSpace 𝕜 M] [Module Λ M] [IsScalarTower 𝕜 Λ M] [NormedAugmentedModule 𝕜 Λ τ M]
    (a : Λ) (m : M) :
    a • m = τ a • m := by
  rw [← sub_eq_zero]
  refine norm_eq_zero.mp ?_
  have hsub : a • m - τ a • m = (a - algebraMap 𝕜 Λ (τ a)) • m := by
    rw [sub_smul, algebraMap_smul]
  rw [hsub, norm_augmented_smul (𝕜 := 𝕜) (τ := τ)]
  simp

/-- Promotes any continuous `𝕜`-linear map between `IntegralNormedModule`s that preserves `point`
and commutes with `merge` to a morphism in $\mathscr{N}^p_\Lambda$. -/
def IntegralNormedHom.ofContinuousLinearMap {τ : Λ →ₐ[𝕜] 𝕜} {n : ℕ} {p : ℝ}
    {weights : (Fin n → Bool) → ℝ} {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (φ : N₁ →L[𝕜] N₂) (hpt : φ N₁.point = N₂.point)
    (hmerge : ∀ x : (Fin n → Bool) → N₁, φ (N₁.merge x) = N₂.merge (fun δ ↦ φ (x δ))) :
    IntegralNormedHom N₁ N₂ where
  toContinuousLinearMap := φ
  map_smul_algebra a x := by
    rw [NormedAugmentedModule.smul_eq_tau_smul (𝕜 := 𝕜) τ a x,
      NormedAugmentedModule.smul_eq_tau_smul (𝕜 := 𝕜) τ a (φ x),
      φ.map_smul]
  map_point := hpt
  map_merge := hmerge

@[simp]
theorem IntegralNormedHom.coe_ofContinuousLinearMap {τ : Λ →ₐ[𝕜] 𝕜} {n : ℕ} {p : ℝ}
    {weights : (Fin n → Bool) → ℝ} {N₁ N₂ : IntegralNormedModule 𝕜 Λ τ n p weights}
    (φ : N₁ →L[𝕜] N₂) (hpt : φ N₁.point = N₂.point)
    (hmerge : ∀ x : (Fin n → Bool) → N₁, φ (N₁.merge x) = N₂.merge (fun δ ↦ φ (x δ))) :
    (IntegralNormedHom.ofContinuousLinearMap φ hpt hmerge : N₁ → N₂) = φ := rfl

/-- Views a morphism `f : N₁ ⟶ N₂` in $\mathscr{A}^p_\Lambda$ as an `IntegralNormedHom`. -/
abbrev IntegralBanachModule.toHom {τ : Λ →ₐ[𝕜] 𝕜} {n : ℕ} {p : ℝ}
    {weights : (Fin n → Bool) → ℝ} {N₁ N₂ : IntegralBanachModule 𝕜 Λ τ n p weights}
    (f : N₁ ⟶ N₂) :
    IntegralNormedHom N₁.toIntegralNormedModule N₂.toIntegralNormedModule :=
  f

end AugmentedScalar

end NormedSpace

namespace MeasureTheory

namespace SubdivisionMeasureSpace

open NormedSpace

section StepInduction

variable (I : SubdivisionMeasureSpace)

theorem norm_const_one_pos (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    0 < ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hconst : (Function.const (I.Cube n) (1 : 𝕜)) = fun _ : I.Cube n ↦ (1 : 𝕜) := rfl
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_const p (I.cubeMeasure n) (1 : 𝕜)), hconst,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp aestronglyMeasurable_const]
  have hint : ∫⁻ _ : I.Cube n, ‖(1 : 𝕜)‖ₑ ^ p.toReal ∂(I.cubeMeasure n) =
      I.cubeMeasure n univ := by
    simp
  rw [hint, ← ENNReal.toReal_rpow]
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (I.cubeMeasure_univ_ne_zero n)
    (I.cubeMeasure_univ_ne_top n)) _

theorem norm_const_one_ne_zero (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖ ≠ 0 :=
  (norm_const_one_pos I 𝕜 n p hp).ne'

/-- Canonical `𝕜`-linear equivalence identifying the level-`0` step submodule $E_0$ with `𝕜`. -/
noncomputable def stepZeroEquiv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    𝕜 ≃ₗ[𝕜] I.stepSubmodule n 𝕜 p hp 0 := by
  let c₀ : I.stepSubmodule n 𝕜 p hp 0 :=
    ⟨Lp.const p (I.cubeMeasure n) (1 : 𝕜),
      by rw [stepSubmodule_zero]; exact Submodule.subset_span (mem_singleton _)⟩
  refine LinearEquiv.ofBijective (LinearMap.toSpanSingleton 𝕜 (I.stepSubmodule n 𝕜 p hp 0) c₀)
    ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro k hk
    have hk1 : k • Lp.const p (I.cubeMeasure n) (1 : 𝕜) = 0 := Subtype.ext_iff.mp hk
    have hnorm : ‖k • Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖ = 0 := by
      rw [hk1, norm_zero]
    rw [norm_smul, mul_eq_zero] at hnorm
    rcases hnorm with hk0 | h10
    · exact norm_eq_zero.mp hk0
    · exact False.elim (norm_const_one_ne_zero I 𝕜 n p hp h10)
  · rintro ⟨f, hf⟩
    rw [stepSubmodule_zero, Submodule.mem_span_singleton] at hf
    rcases hf with ⟨k, rfl⟩
    exact ⟨k, Subtype.ext rfl⟩

theorem stepZeroEquiv_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : 𝕜) :
    ((I.stepZeroEquiv 𝕜 n p hp k : I.stepSubmodule n 𝕜 p hp 0) : Lp 𝕜 p (I.cubeMeasure n)) =
      k • Lp.const p (I.cubeMeasure n) (1 : 𝕜) := rfl

theorem stepZeroEquiv_symm_smul_const (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : 𝕜)
    (hk : k • Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.stepSubmodule n 𝕜 p hp 0) :
    (I.stepZeroEquiv 𝕜 n p hp).symm ⟨k • Lp.const p (I.cubeMeasure n) (1 : 𝕜), hk⟩ = k :=
  (I.stepZeroEquiv 𝕜 n p hp).symm_apply_apply k

/-- Canonical `𝕜`-linear equivalence identifying `(Fin n → Bool) → E_u` with $E_{u+1}$ via
juxtaposition `I.juxtaposeLp`. -/
noncomputable def stepSuccEquiv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : ℕ) :
    ((Fin n → Bool) → I.stepSubmodule n 𝕜 p hp u) ≃ₗ[𝕜] I.stepSubmodule n 𝕜 p hp (u + 1) := by
  refine LinearEquiv.ofBijective
    { toFun := fun x ↦
        ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n)),
          (I.mem_stepSubmodule_succ n 𝕜 p hp).mpr ⟨_, fun δ ↦ (x δ).property, rfl⟩⟩
      map_add' := fun x y ↦ by
        refine Subtype.ext ?_
        dsimp only
        have hadd : (fun δ : Fin n → Bool ↦ ((x + y) δ : Lp 𝕜 p (I.cubeMeasure n))) =
            (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))) +
              (fun δ ↦ (y δ : Lp 𝕜 p (I.cubeMeasure n))) := rfl
        rw [hadd, map_add]
        rfl
      map_smul' := fun k x ↦ by
        refine Subtype.ext ?_
        simp only [RingHom.id_apply]
        have hsmul : (fun δ : Fin n → Bool ↦ ((k • x) δ : Lp 𝕜 p (I.cubeMeasure n))) =
            k • (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))) := rfl
        rw [hsmul, map_smul]
        rfl }
    ⟨?_, ?_⟩
  · intro x y hxy
    have hval : I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))) =
        I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (y δ : Lp 𝕜 p (I.cubeMeasure n))) :=
      congrArg Subtype.val hxy
    have hinj := I.juxtaposeLp_injective (𝕜 := 𝕜) n 𝕜 p hp hval
    funext δ
    exact Subtype.ext (congrFun hinj δ)
  · rintro ⟨f, hf⟩
    rw [I.mem_stepSubmodule_succ n 𝕜 p hp] at hf
    rcases hf with ⟨x, hx, rfl⟩
    exact ⟨fun δ ↦ ⟨x δ, hx δ⟩, Subtype.ext rfl⟩

theorem stepSuccEquiv_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : ℕ)
    (x : (Fin n → Bool) → I.stepSubmodule n 𝕜 p hp u) :
    ((I.stepSuccEquiv 𝕜 n p hp u x : I.stepSubmodule n 𝕜 p hp (u + 1)) :
        Lp 𝕜 p (I.cubeMeasure n)) =
      I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n)) := rfl

variable {𝕜 Λ : Type*} [NontriviallyNormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]

/-- Recursive `𝕜`-linear evaluation map $T_u : E_u \to N$ on the level-`u` step submodule into
any object `N` of $\mathscr{N}^p_\Lambda$. -/
noncomputable def stepLinearMap (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    ∀ u : ℕ, I.stepSubmodule n 𝕜 p hp u →ₗ[𝕜] N
  | 0 => (LinearMap.id.smulRight N.point).comp (I.stepZeroEquiv 𝕜 n p hp).symm.toLinearMap
  | u + 1 =>
    let stepU : I.stepSubmodule n 𝕜 p hp u →ₗ[𝕜] N := stepLinearMap τ n p hp N u
    let liftMap : ((Fin n → Bool) → I.stepSubmodule n 𝕜 p hp u) →ₗ[𝕜]
        ((Fin n → Bool) → N) :=
      { toFun := fun x δ ↦ stepU (x δ)
        map_add' := fun x y ↦ by ext δ; simp
        map_smul' := fun k x ↦ by ext δ; simp }
    N.merge.toLinearMap.comp (liftMap.comp (I.stepSuccEquiv 𝕜 n p hp u).symm.toLinearMap)

theorem stepLinearMap_zero_smul_const (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight) (k : 𝕜)
    (hk : k • Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.stepSubmodule n 𝕜 p hp 0) :
    I.stepLinearMap τ n p hp N 0 ⟨k • Lp.const p (I.cubeMeasure n) (1 : 𝕜), hk⟩ =
      k • N.point := by
  rw [stepLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    I.stepZeroEquiv_symm_smul_const, LinearMap.smulRight_apply, LinearMap.id_apply]

theorem stepLinearMap_succ_juxtapose (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight) (u : ℕ)
    (x : (Fin n → Bool) → I.stepSubmodule n 𝕜 p hp u) :
    I.stepLinearMap τ n p hp N (u + 1) (I.stepSuccEquiv 𝕜 n p hp u x) =
      N.merge (fun δ ↦ I.stepLinearMap τ n p hp N u (x δ)) := by
  rw [stepLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    (I.stepSuccEquiv 𝕜 n p hp u).symm_apply_apply]
  rfl

private theorem stepLinearMap_succ_self (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight) (u : ℕ)
    (f : Lp 𝕜 p (I.cubeMeasure n)) (hf : f ∈ I.stepSubmodule n 𝕜 p hp u) :
    I.stepLinearMap τ n p hp N (u + 1)
        ⟨f, I.stepSubmodule_mono n 𝕜 p hp (Nat.le_succ u) hf⟩ =
      I.stepLinearMap τ n p hp N u ⟨f, hf⟩ := by
  induction u generalizing f with
  | zero =>
    rw [stepSubmodule_zero, Submodule.mem_span_singleton] at hf
    rcases hf with ⟨k, rfl⟩
    let x : (Fin n → Bool) → I.stepSubmodule n 𝕜 p hp 0 :=
      fun _ ↦ ⟨k • Lp.const p (I.cubeMeasure n) (1 : 𝕜), hf⟩
    have hx_eq :
        ⟨k • Lp.const p (I.cubeMeasure n) (1 : 𝕜),
          I.stepSubmodule_mono n 𝕜 p hp (Nat.le_succ 0) hf⟩ =
        I.stepSuccEquiv 𝕜 n p hp 0 x := by
      refine Subtype.ext ?_
      rw [I.stepSuccEquiv_apply]
      have hsmul :
          (fun _ : Fin n → Bool ↦ k • Lp.const p (I.cubeMeasure n) (1 : 𝕜)) =
            k • fun _ : Fin n → Bool ↦ Lp.const p (I.cubeMeasure n) (1 : 𝕜) := rfl
      rw [hsmul, map_smul, I.juxtaposeLp_const (𝕜 := 𝕜)]
    rw [hx_eq, I.stepLinearMap_succ_juxtapose]
    have hmerge :
        (fun δ : Fin n → Bool ↦ I.stepLinearMap τ n p hp N 0 (x δ)) =
          k • fun _ : Fin n → Bool ↦ N.point := by
      ext δ
      exact I.stepLinearMap_zero_smul_const τ n p hp N k hf
    rw [hmerge, N.merge.map_smul, N.merge_point,
      I.stepLinearMap_zero_smul_const τ n p hp N k hf]
  | succ u ih =>
    rw [I.mem_stepSubmodule_succ n 𝕜 p hp] at hf
    rcases hf with ⟨y, hy, rfl⟩
    let x : (Fin n → Bool) → I.stepSubmodule n 𝕜 p hp (u + 1) :=
      fun δ ↦ ⟨y δ, I.stepSubmodule_mono n 𝕜 p hp (Nat.le_succ u) (hy δ)⟩
    have hx_eq :
        ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp y,
          I.stepSubmodule_mono n 𝕜 p hp (Nat.le_succ (u + 1))
            ((I.mem_stepSubmodule_succ n 𝕜 p hp).mpr ⟨y, hy, rfl⟩)⟩ =
        I.stepSuccEquiv 𝕜 n p hp (u + 1) x := Subtype.ext rfl
    have hy_eq :
        ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp y,
          (I.mem_stepSubmodule_succ n 𝕜 p hp).mpr ⟨y, hy, rfl⟩⟩ =
        I.stepSuccEquiv 𝕜 n p hp u (fun δ ↦ ⟨y δ, hy δ⟩) := Subtype.ext rfl
    rw [hx_eq, I.stepLinearMap_succ_juxtapose, hy_eq, I.stepLinearMap_succ_juxtapose]
    congr 1
    funext δ
    exact ih (y δ) (hy δ)

theorem stepLinearMap_mono (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    {u v : ℕ} (huv : u ≤ v) (f : Lp 𝕜 p (I.cubeMeasure n))
    (hf : f ∈ I.stepSubmodule n 𝕜 p hp u) :
    I.stepLinearMap τ n p hp N v ⟨f, I.stepSubmodule_mono n 𝕜 p hp huv hf⟩ =
      I.stepLinearMap τ n p hp N u ⟨f, hf⟩ := by
  induction huv with
  | refl => rfl
  | @step m hm ih =>
    have hm_mem : f ∈ I.stepSubmodule n 𝕜 p hp m := I.stepSubmodule_mono n 𝕜 p hp hm hf
    exact (stepLinearMap_succ_self I τ n p hp N m f hm_mem).trans ih

theorem norm_stepLinearMap_le (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (u : ℕ) (f : I.stepSubmodule n 𝕜 p hp u) :
    ‖I.stepLinearMap τ n p hp N u f‖ ≤
      (‖N.point‖ / ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖) *
        ‖(f : Lp 𝕜 p (I.cubeMeasure n))‖ := by
  let C : ℝ := ‖N.point‖ / ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc₀_pos : 0 < ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖ := norm_const_one_pos I 𝕜 n p hp
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  induction u with
  | zero =>
    rcases f with ⟨f, hf⟩
    have hf' := hf
    rw [stepSubmodule_zero, Submodule.mem_span_singleton] at hf'
    rcases hf' with ⟨k, rfl⟩
    rw [I.stepLinearMap_zero_smul_const τ n p hp N k hf, norm_smul, norm_smul]
    have hmul : C * (‖k‖ * ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖) = ‖k‖ * ‖N.point‖ := by
      dsimp only [C]
      rw [mul_comm ‖k‖ _, ← mul_assoc, div_mul_cancel₀ _ hc₀_pos.ne', mul_comm]
    exact hmul.symm.le
  | succ u ih =>
    obtain ⟨x, rfl⟩ := (I.stepSuccEquiv 𝕜 n p hp u).surjective f
    rw [I.stepLinearMap_succ_juxtapose, I.stepSuccEquiv_apply,
      I.norm_juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp]
    calc
      ‖N.merge (fun δ ↦ I.stepLinearMap τ n p hp N u (x δ))‖
          ≤ (∑ δ : Fin n → Bool,
              I.cubeWeight δ * ‖I.stepLinearMap τ n p hp N u (x δ)‖ ^ p.toReal) ^
              (1 / p.toReal) :=
            N.merge_norm_le _
      _ ≤ (∑ δ : Fin n → Bool,
              I.cubeWeight δ * (C * ‖(x δ : Lp 𝕜 p (I.cubeMeasure n))‖) ^ p.toReal) ^
              (1 / p.toReal) := by
            refine Real.rpow_le_rpow
              (Finset.sum_nonneg fun δ _ ↦ mul_nonneg (I.cubeWeight_nonneg δ) (by positivity))
              (Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) (ih (x δ)) hp_pos.le)
                (I.cubeWeight_nonneg δ))
              (by positivity)
      _ = (C ^ p.toReal * ∑ δ : Fin n → Bool,
              I.cubeWeight δ * ‖(x δ : Lp 𝕜 p (I.cubeMeasure n))‖ ^ p.toReal) ^
              (1 / p.toReal) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [Real.mul_rpow hC (norm_nonneg _)]
            ring
      _ = C * (∑ δ : Fin n → Bool,
              I.cubeWeight δ * ‖(x δ : Lp 𝕜 p (I.cubeMeasure n))‖ ^ p.toReal) ^
              (1 / p.toReal) := by
            rw [Real.mul_rpow (by positivity)
              (Finset.sum_nonneg fun δ _ ↦ mul_nonneg (I.cubeWeight_nonneg δ) (by positivity)),
              ← Real.rpow_mul hC, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Canonical `𝕜`-linear evaluation map
$T_{(N,v,\delta)} : \mathbf{S}_\tau(\mathbb{I}_\Lambda) \to N$ on the elementary simple
submodule into any object `N` of $\mathscr{N}^p_\Lambda$. -/
noncomputable def elemSimpleLinearMap (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    I.elemSimpleSubmodule n 𝕜 p hp →ₗ[𝕜] N := by
  classical
  refine
    { toFun := fun f ↦
        I.stepLinearMap τ n p hp N
          (Nat.find ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp f.property))
          ⟨f.val, Nat.find_spec ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp f.property)⟩
      map_add' := fun f₁ f₂ ↦ ?_
      map_smul' := fun k f ↦ ?_ }
  · let h₁ := (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp f₁.property
    let h₂ := (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp f₂.property
    let h₁₂ := (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (f₁ + f₂).property
    let u₁ := Nat.find h₁
    let u₂ := Nat.find h₂
    let u₁₂ := Nat.find h₁₂
    have e₁ := (I.stepLinearMap_mono τ n p hp N
      ((le_max_left u₁ u₂).trans (le_max_left _ u₁₂)) f₁.val (Nat.find_spec h₁)).symm
    have e₂ := (I.stepLinearMap_mono τ n p hp N
      ((le_max_right u₁ u₂).trans (le_max_left _ u₁₂)) f₂.val (Nat.find_spec h₂)).symm
    have e₁₂ := (I.stepLinearMap_mono τ n p hp N
      (le_max_right (max u₁ u₂) u₁₂) (f₁ + f₂).val (Nat.find_spec h₁₂)).symm
    rw [e₁₂, e₁, e₂, ← map_add]
    rfl
  · let hf := (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp f.property
    let hkf := (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (k • f).property
    let u := Nat.find hf
    let uk := Nat.find hkf
    have e₁ := (I.stepLinearMap_mono τ n p hp N
      (le_max_left u uk) f.val (Nat.find_spec hf)).symm
    have ek := (I.stepLinearMap_mono τ n p hp N
      (le_max_right u uk) (k • f).val (Nat.find_spec hkf)).symm
    simp only [RingHom.id_apply]
    rw [ek, e₁, ← map_smul]
    rfl

theorem elemSimpleLinearMap_apply_of_mem (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    {u : ℕ} (f : I.stepSubmodule n 𝕜 p hp u) :
    I.elemSimpleLinearMap τ n p hp N
        ⟨f.val, I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp u f.property⟩ =
      I.stepLinearMap τ n p hp N u f := by
  classical
  let h := (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp
    (I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp u f.property)
  let u₀ := Nat.find h
  have e₀ := (I.stepLinearMap_mono τ n p hp N (le_max_left u₀ u) f.val (Nat.find_spec h)).symm
  have eu := (I.stepLinearMap_mono τ n p hp N (le_max_right u₀ u) f.val f.property).symm
  change I.stepLinearMap τ n p hp N u₀ ⟨f.val, Nat.find_spec h⟩ = I.stepLinearMap τ n p hp N u f
  rw [e₀, eu]

@[simp]
theorem elemSimpleLinearMap_point (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (hpt : Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.elemSimpleSubmodule n 𝕜 p hp) :
    I.elemSimpleLinearMap τ n p hp N ⟨Lp.const p (I.cubeMeasure n) (1 : 𝕜), hpt⟩ = N.point := by
  have h0 : Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.stepSubmodule n 𝕜 p hp 0 := by
    rw [stepSubmodule_zero]
    exact Submodule.subset_span (mem_singleton _)
  have h0' : (1 : 𝕜) • Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.stepSubmodule n 𝕜 p hp 0 := by
    rwa [one_smul]
  have h1 :
      (⟨Lp.const p (I.cubeMeasure n) (1 : 𝕜), h0⟩ : I.stepSubmodule n 𝕜 p hp 0) =
        ⟨(1 : 𝕜) • Lp.const p (I.cubeMeasure n) (1 : 𝕜), h0'⟩ :=
    Subtype.ext (one_smul 𝕜 _).symm
  rw [I.elemSimpleLinearMap_apply_of_mem τ n p hp N ⟨Lp.const p (I.cubeMeasure n) (1 : 𝕜), h0⟩,
    h1, I.stepLinearMap_zero_smul_const τ n p hp N 1 h0', one_smul]

theorem elemSimpleLinearMap_juxtapose (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (x : (Fin n → Bool) → I.elemSimpleSubmodule n 𝕜 p hp)
    (hx : I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))) ∈
      I.elemSimpleSubmodule n 𝕜 p hp) :
    I.elemSimpleLinearMap τ n p hp N
        ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))), hx⟩ =
      N.merge (fun δ ↦ I.elemSimpleLinearMap τ n p hp N (x δ)) := by
  classical
  let idx : (Fin n → Bool) → ℕ := fun δ ↦
    Nat.find ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (x δ).property)
  let u : ℕ := Finset.univ.sup idx
  have hx_mem : ∀ δ : Fin n → Bool,
      (x δ : Lp 𝕜 p (I.cubeMeasure n)) ∈ I.stepSubmodule n 𝕜 p hp u := fun δ ↦
    I.stepSubmodule_mono n 𝕜 p hp (Finset.le_sup (Finset.mem_univ δ))
      (Nat.find_spec ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (x δ).property))
  let x_u : (Fin n → Bool) → I.stepSubmodule n 𝕜 p hp u := fun δ ↦ ⟨(x δ).val, hx_mem δ⟩
  have hL := I.elemSimpleLinearMap_apply_of_mem τ n p hp N (I.stepSuccEquiv 𝕜 n p hp u x_u)
  rw [I.stepLinearMap_succ_juxtapose] at hL
  have hL' : I.elemSimpleLinearMap τ n p hp N
      ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))), hx⟩ =
      N.merge (fun δ ↦ I.stepLinearMap τ n p hp N u (x_u δ)) := hL
  rw [hL']
  congr 1
  funext δ
  exact (I.elemSimpleLinearMap_apply_of_mem τ n p hp N (x_u δ)).symm

theorem norm_elemSimpleLinearMap_le (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (f : I.elemSimpleSubmodule n 𝕜 p hp) :
    ‖I.elemSimpleLinearMap τ n p hp N f‖ ≤
      (‖N.point‖ / ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖) *
        ‖(f : Lp 𝕜 p (I.cubeMeasure n))‖ := by
  classical
  let h := (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp f.property
  exact I.norm_stepLinearMap_le τ n p hp N (Nat.find h) ⟨f.val, Nat.find_spec h⟩

theorem eq_elemSimpleLinearMap (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (N : IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (g : I.elemSimpleSubmodule n 𝕜 p hp →ₗ[𝕜] N)
    (hpt : ∀ hmem : Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.elemSimpleSubmodule n 𝕜 p hp,
      g ⟨Lp.const p (I.cubeMeasure n) (1 : 𝕜), hmem⟩ = N.point)
    (hmerge : ∀ (x : (Fin n → Bool) → I.elemSimpleSubmodule n 𝕜 p hp)
      (hx : I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))) ∈
        I.elemSimpleSubmodule n 𝕜 p hp),
      g ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))), hx⟩ =
        N.merge (fun δ ↦ g (x δ))) :
    g = I.elemSimpleLinearMap τ n p hp N := by
  have hstep : ∀ (u : ℕ) (f : I.stepSubmodule n 𝕜 p hp u),
      g ⟨f.val, I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp u f.property⟩ =
        I.stepLinearMap τ n p hp N u f := by
    intro u
    induction u with
    | zero =>
      rintro ⟨f, hf⟩
      have hf' := hf
      rw [stepSubmodule_zero, Submodule.mem_span_singleton] at hf'
      rcases hf' with ⟨k, rfl⟩
      have hc₀_step : Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.stepSubmodule n 𝕜 p hp 0 := by
        rw [stepSubmodule_zero]
        exact Submodule.subset_span (mem_singleton _)
      have hc₀_elem := I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp 0 hc₀_step
      have hsmul : (⟨k • Lp.const p (I.cubeMeasure n) (1 : 𝕜),
          I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp 0 hf⟩ :
            I.elemSimpleSubmodule n 𝕜 p hp) =
          k • ⟨Lp.const p (I.cubeMeasure n) (1 : 𝕜), hc₀_elem⟩ := rfl
      rw [hsmul, g.map_smul, hpt hc₀_elem, I.stepLinearMap_zero_smul_const τ n p hp N k hf]
    | succ u ih =>
      intro f
      obtain ⟨x, rfl⟩ := (I.stepSuccEquiv 𝕜 n p hp u).surjective f
      let x_elem : (Fin n → Bool) → I.elemSimpleSubmodule n 𝕜 p hp :=
        fun δ ↦ ⟨(x δ).val, I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp u (x δ).property⟩
      have hx_elem : I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp
          (fun δ ↦ (x_elem δ : Lp 𝕜 p (I.cubeMeasure n))) ∈
          I.elemSimpleSubmodule n 𝕜 p hp :=
        I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp (u + 1)
          (I.stepSuccEquiv 𝕜 n p hp u x).property
      have hsub : (⟨(I.stepSuccEquiv 𝕜 n p hp u x : Lp 𝕜 p (I.cubeMeasure n)),
          I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp (u + 1)
            (I.stepSuccEquiv 𝕜 n p hp u x).property⟩ :
            I.elemSimpleSubmodule n 𝕜 p hp) =
          ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x_elem δ : Lp 𝕜 p (I.cubeMeasure n))),
            hx_elem⟩ := rfl
      rw [hsub, hmerge x_elem hx_elem, I.stepLinearMap_succ_juxtapose]
      congr 1
      funext δ
      exact ih (x δ)
  ext ⟨f, hf⟩
  rcases (I.mem_elemSimpleSubmodule n 𝕜 p hp).mp hf with ⟨u, huf⟩
  exact (hstep u ⟨f, huf⟩).trans (I.elemSimpleLinearMap_apply_of_mem τ n p hp N ⟨f, huf⟩).symm

end StepInduction

end SubdivisionMeasureSpace

end MeasureTheory

namespace NormedSpace

open MeasureTheory SubdivisionMeasureSpace

/-- Continuous `𝕜`-linear equivalence map `AugmentedModule τ M →L[𝕜] M`. -/
def AugmentedModule.toUnderlyingCLM {𝕜 Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (M : Type*) [NormedAddCommGroup M] [NormedSpace 𝕜 M] :
    AugmentedModule τ M →L[𝕜] M where
  toLinearMap :=
    { toFun := AugmentedModule.toUnderlying
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_id

/-- Continuous `𝕜`-linear equivalence map `M →L[𝕜] AugmentedModule τ M`. -/
def AugmentedModule.ofUnderlyingCLM {𝕜 Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (M : Type*) [NormedAddCommGroup M] [NormedSpace 𝕜 M] :
    M →L[𝕜] AugmentedModule τ M where
  toLinearMap :=
    { toFun := AugmentedModule.ofUnderlying
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := continuous_id

section Initiality

variable (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [Ring Λ] [Algebra 𝕜 Λ] (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞)
  [Fact (1 ≤ p)]

omit [CompleteSpace 𝕜] in
/-- Continuous `𝕜`-linear extension of `I.elemSimpleLinearMap` to `Lp 𝕜 p (I.cubeMeasure n)`. -/
noncomputable def initialIntegralCLM (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    Lp 𝕜 p (I.cubeMeasure n) →L[𝕜] N :=
  (I.elemSimpleLinearMap τ n p hp N.toIntegralNormedModule).extendOfNorm
    (I.elemSimpleSubmodule n 𝕜 p hp).subtype

omit [CompleteSpace 𝕜] in
theorem initialIntegralCLM_eq_elemSimple (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (f : I.elemSimpleSubmodule n 𝕜 p hp) :
    initialIntegralCLM I τ n p hp N f =
      I.elemSimpleLinearMap τ n p hp N.toIntegralNormedModule f :=
  LinearMap.extendOfNorm_eq (I.denseRange_elemSimpleSubmodule n 𝕜 p hp)
    ⟨‖N.point‖ / ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖,
      I.norm_elemSimpleLinearMap_le τ n p hp N.toIntegralNormedModule⟩ f

/-- The unique morphism $\widehat{T}_{(N,v,\delta)}$ from `lpIntegralBanachModule I τ n p hp`
to any object `N` in $\mathscr{A}^p_\Lambda$. -/
noncomputable def initialIntegralHom (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    lpIntegralBanachModule I τ n p hp ⟶ N :=
  IntegralNormedHom.ofContinuousLinearMap
    ((initialIntegralCLM I τ n p hp N).comp
      (AugmentedModule.toUnderlyingCLM τ (Lp 𝕜 p (I.cubeMeasure n))))
    (by
      have hpt : Lp.const p (I.cubeMeasure n) (1 : 𝕜) ∈ I.elemSimpleSubmodule n 𝕜 p hp :=
        I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp 0
          (by rw [stepSubmodule_zero]; exact Submodule.subset_span (mem_singleton _))
      change initialIntegralCLM I τ n p hp N (Lp.const p (I.cubeMeasure n) (1 : 𝕜)) = N.point
      rw [initialIntegralCLM_eq_elemSimple I τ n p hp N ⟨_, hpt⟩,
        I.elemSimpleLinearMap_point τ n p hp N.toIntegralNormedModule hpt])
    (by
      intro x
      change initialIntegralCLM I τ n p hp N
          (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp
            fun δ ↦ AugmentedModule.toUnderlying (τ := τ) (M := Lp 𝕜 p (I.cubeMeasure n)) (x δ)) =
        N.merge (fun δ ↦ initialIntegralCLM I τ n p hp N
          (AugmentedModule.toUnderlying (τ := τ) (M := Lp 𝕜 p (I.cubeMeasure n)) (x δ)))
      let e := (I.elemSimpleSubmodule n 𝕜 p hp).subtype
      have hdense_pi : DenseRange (Pi.map fun _ : Fin n → Bool ↦ e) :=
        DenseRange.piMap fun _ : Fin n → Bool ↦ I.denseRange_elemSimpleSubmodule n 𝕜 p hp
      have hcont₁ : Continuous (fun y : (Fin n → Bool) → Lp 𝕜 p (I.cubeMeasure n) ↦
          initialIntegralCLM I τ n p hp N (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp y)) :=
        (initialIntegralCLM I τ n p hp N).continuous.comp
          (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp).continuous
      have hcont₂ : Continuous (fun y : (Fin n → Bool) → Lp 𝕜 p (I.cubeMeasure n) ↦
          N.merge (fun δ ↦ initialIntegralCLM I τ n p hp N (y δ))) :=
        N.merge.continuous.comp
          (continuous_pi fun δ ↦
            (initialIntegralCLM I τ n p hp N).continuous.comp (continuous_apply δ))
      refine congrFun (hdense_pi.equalizer hcont₁ hcont₂ (funext fun y ↦ ?_))
        (fun δ ↦ AugmentedModule.toUnderlying (τ := τ) (M := Lp 𝕜 p (I.cubeMeasure n)) (x δ))
      have hy_mem : I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (y δ : Lp 𝕜 p (I.cubeMeasure n))) ∈
          I.elemSimpleSubmodule n 𝕜 p hp := by
        classical
        let u := Finset.univ.sup fun δ ↦
          Nat.find ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (y δ).property)
        refine I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp (u + 1) ?_
        rw [I.mem_stepSubmodule_succ n 𝕜 p hp]
        exact ⟨fun δ ↦ (y δ : Lp 𝕜 p (I.cubeMeasure n)), fun δ ↦
          I.stepSubmodule_mono n 𝕜 p hp (Finset.le_sup (Finset.mem_univ δ))
            (Nat.find_spec ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (y δ).property)), rfl⟩
      let fy : I.elemSimpleSubmodule n 𝕜 p hp :=
        ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ (y δ : Lp 𝕜 p (I.cubeMeasure n)), hy_mem⟩
      change initialIntegralCLM I τ n p hp N fy =
        N.merge fun δ ↦ initialIntegralCLM I τ n p hp N (y δ)
      rw [initialIntegralCLM_eq_elemSimple I τ n p hp N fy,
        I.elemSimpleLinearMap_juxtapose τ n p hp N.toIntegralNormedModule y hy_mem]
      congr 1
      funext δ
      exact (initialIntegralCLM_eq_elemSimple I τ n p hp N (y δ)).symm)

@[simp]
theorem initialIntegralHom_apply_elemSimple (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (f : I.elemSimpleSubmodule n 𝕜 p hp) :
    IntegralNormedHom.toContinuousLinearMap (initialIntegralHom I τ n p hp N)
        (AugmentedModule.ofUnderlying (τ := τ) (f : Lp 𝕜 p (I.cubeMeasure n))) =
      I.elemSimpleLinearMap τ n p hp N.toIntegralNormedModule f :=
  initialIntegralCLM_eq_elemSimple I τ n p hp N f

/-- Uniqueness of morphisms out of the initial object in $\mathscr{A}^p_\Lambda$. -/
theorem unique_initialIntegralHom (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (φ : lpIntegralBanachModule I τ n p hp ⟶ N) :
    φ = initialIntegralHom I τ n p hp N := by
  let ψ : Lp 𝕜 p (I.cubeMeasure n) →L[𝕜] N :=
    φ.toContinuousLinearMap.comp
      (AugmentedModule.ofUnderlyingCLM τ (Lp 𝕜 p (I.cubeMeasure n)))
  let g : I.elemSimpleSubmodule n 𝕜 p hp →ₗ[𝕜] N :=
    ψ.toLinearMap.comp (I.elemSimpleSubmodule n 𝕜 p hp).subtype
  have hg : g = I.elemSimpleLinearMap τ n p hp N.toIntegralNormedModule := by
    refine I.eq_elemSimpleLinearMap τ n p hp N.toIntegralNormedModule g ?_ ?_
    · intro _
      change φ.toContinuousLinearMap (lpIntegralBanachModule I τ n p hp).point = N.point
      exact φ.map_point
    · intro x _
      change φ.toContinuousLinearMap
          ((lpIntegralBanachModule I τ n p hp).merge
            fun δ ↦ AugmentedModule.ofUnderlying (τ := τ) (x δ : Lp 𝕜 p (I.cubeMeasure n))) =
        N.merge (fun δ ↦ φ.toContinuousLinearMap
          (AugmentedModule.ofUnderlying (τ := τ) (x δ : Lp 𝕜 p (I.cubeMeasure n))))
      exact φ.map_merge
        fun δ ↦ AugmentedModule.ofUnderlying (τ := τ) (x δ : Lp 𝕜 p (I.cubeMeasure n))
  have hψ : initialIntegralCLM I τ n p hp N = ψ :=
    LinearMap.extendOfNorm_unique (I.denseRange_elemSimpleSubmodule n 𝕜 p hp)
      (‖N.point‖ / ‖Lp.const p (I.cubeMeasure n) (1 : 𝕜)‖)
      (I.norm_elemSimpleLinearMap_le τ n p hp N.toIntegralNormedModule) ψ hg
  refine IntegralNormedHom.ext_apply fun x ↦ ?_
  exact DFunLike.congr_fun hψ.symm
    (AugmentedModule.toUnderlying (τ := τ) (M := Lp 𝕜 p (I.cubeMeasure n)) x)

/-- `lpIntegralBanachModule I τ n p hp` is an initial object in $\mathscr{A}^p_\Lambda$
(`1 ≤ p < ∞`). -/
noncomputable def lpIntegralBanachModuleIsInitial (hp : p ≠ ⊤) :
    IsInitial (lpIntegralBanachModule I τ n p hp) :=
  IsInitial.ofUniqueHom (initialIntegralHom I τ n p hp) (unique_initialIntegralHom I τ n p hp)

end Initiality

section BochnerComparison

/-- Continuous `𝕜`-linear weighted-average merge map on `(Fin n → Bool) → AugmentedModule τ 𝕜`. -/
noncomputable def scalarMergeCLM (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) :
    ((Fin n → Bool) → AugmentedModule τ 𝕜) →L[𝕜] AugmentedModule τ 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        AugmentedModule.ofUnderlying (τ := τ)
          (∑ δ : Fin n → Bool,
            algebraMap ℝ 𝕜 (I.cubeWeight δ) • AugmentedModule.toUnderlying (M := 𝕜) (x δ))
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, AugmentedModule.toUnderlying_add, smul_add,
          Finset.sum_add_distrib, AugmentedModule.ofUnderlying_add]
      map_smul' := fun k x ↦ by
        simp_rw [Pi.smul_apply, AugmentedModule.toUnderlying_smul_𝕜]
        dsimp only [RingHom.id_apply]
        rw [← AugmentedModule.ofUnderlying_smul_𝕜 (τ := τ), Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        exact smul_comm (algebraMap ℝ 𝕜 (I.cubeWeight δ)) k
          (AugmentedModule.toUnderlying (M := 𝕜) (x δ)) }
    1
    fun x ↦ by
      rw [one_mul]
      change ‖AugmentedModule.ofUnderlying (τ := τ)
          (∑ δ : Fin n → Bool,
            algebraMap ℝ 𝕜 (I.cubeWeight δ) • AugmentedModule.toUnderlying (M := 𝕜) (x δ))‖ ≤ ‖x‖
      rw [AugmentedModule.norm_ofUnderlying]
      calc
        ‖∑ δ : Fin n → Bool,
            algebraMap ℝ 𝕜 (I.cubeWeight δ) • AugmentedModule.toUnderlying (M := 𝕜) (x δ)‖
            ≤ ∑ δ : Fin n → Bool,
                ‖algebraMap ℝ 𝕜 (I.cubeWeight δ) •
                  AugmentedModule.toUnderlying (M := 𝕜) (x δ)‖ :=
              norm_sum_le _ _
        _ = ∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ := by
              refine Finset.sum_congr rfl fun δ _ ↦ ?_
              rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (I.cubeWeight_nonneg δ)]
              rfl
        _ ≤ ∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x‖ :=
              Finset.sum_le_sum fun δ _ ↦
                mul_le_mul_of_nonneg_left (norm_le_pi_norm x δ) (I.cubeWeight_nonneg δ)
        _ = ‖x‖ := by
              rw [← Finset.sum_mul, I.sum_cubeWeight n, one_mul]

/-- The canonical scalar integral Banach `(Λ, τ)`-module $(\kk, \mu^n(\mathbb{I}^n), m)$ in
$\mathscr{A}^1_\Lambda$. -/
noncomputable def scalarIntegralBanachModule (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) :
    IntegralBanachModule 𝕜 Λ τ n 1 I.cubeWeight where
  carrier := AugmentedModule τ 𝕜
  point := AugmentedModule.ofUnderlying (τ := τ) (algebraMap ℝ 𝕜 ((I.cubeMeasure n).real univ))
  merge := scalarMergeCLM I τ n
  merge_smul := fun a x ↦ by
    change AugmentedModule.ofUnderlying (τ := τ)
        (∑ δ : Fin n → Bool,
          algebraMap ℝ 𝕜 (I.cubeWeight δ) • (τ a • AugmentedModule.toUnderlying (M := 𝕜) (x δ))) =
      a • AugmentedModule.ofUnderlying (τ := τ)
        (∑ δ : Fin n → Bool,
          algebraMap ℝ 𝕜 (I.cubeWeight δ) • AugmentedModule.toUnderlying (M := 𝕜) (x δ))
    rw [← AugmentedModule.ofUnderlying_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    exact smul_comm (algebraMap ℝ 𝕜 (I.cubeWeight δ)) (τ a)
      (AugmentedModule.toUnderlying (M := 𝕜) (x δ))
  merge_point := by
    change AugmentedModule.ofUnderlying (τ := τ)
        (∑ δ : Fin n → Bool,
          algebraMap ℝ 𝕜 (I.cubeWeight δ) •
            algebraMap ℝ 𝕜 ((I.cubeMeasure n).real univ)) =
      AugmentedModule.ofUnderlying (τ := τ) (algebraMap ℝ 𝕜 ((I.cubeMeasure n).real univ))
    congr 1
    simp only [← Finset.sum_smul, ← map_sum, I.sum_cubeWeight n, map_one, one_smul]
  merge_norm_le := fun x ↦ by
    change ‖AugmentedModule.ofUnderlying (τ := τ)
        (∑ δ : Fin n → Bool,
          algebraMap ℝ 𝕜 (I.cubeWeight δ) • AugmentedModule.toUnderlying (M := 𝕜) (x δ))‖ ≤
      (∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ ^ (1 : ℝ)) ^ ((1 : ℝ) / 1)
    rw [AugmentedModule.norm_ofUnderlying]
    simp only [Real.rpow_one, one_div, inv_one]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ ?_)
    rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (I.cubeWeight_nonneg δ)]
    rfl

/-- Continuous `𝕜`-linear Bochner integral functional on `Lp 𝕜 1 (I.cubeMeasure n)`. -/
noncomputable def bochnerIntegralCLM (I : SubdivisionMeasureSpace) {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] (n : ℕ) :
    Lp 𝕜 1 (I.cubeMeasure n) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ y : I.Cube n, f y ∂(I.cubeMeasure n)
      map_add' := fun f g ↦ by
        rw [integral_congr_ae (Lp.coeFn_add f g)]
        exact integral_add ((Lp.memLp f).integrable le_rfl) ((Lp.memLp g).integrable le_rfl)
      map_smul' := fun k f ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul k f)]
        simp_rw [Pi.smul_apply]
        rw [integral_smul]
        rfl }
    1
    fun f ↦ by
      rw [one_mul]
      refine (norm_integral_le_integral_norm (f : I.Cube n → 𝕜)).trans_eq ?_
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ norm_nonneg (f y))
        (Lp.aestronglyMeasurable f).norm]
      simp_rw [ofReal_norm]
      rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]

variable (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ] [Algebra 𝕜 Λ] (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ)

/-- The Bochner integration morphism from `lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top`
to `scalarIntegralBanachModule I τ n`. -/
noncomputable def bochnerIntegralHom :
    lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top ⟶ scalarIntegralBanachModule I τ n :=
  IntegralNormedHom.ofContinuousLinearMap
    ((AugmentedModule.ofUnderlyingCLM τ 𝕜).comp
      ((bochnerIntegralCLM (𝕜 := 𝕜) I n).comp
        (AugmentedModule.toUnderlyingCLM τ (Lp 𝕜 1 (I.cubeMeasure n)))))
    (by
      change AugmentedModule.ofUnderlying (τ := τ)
          (∫ _ : I.Cube n, (Lp.const 1 (I.cubeMeasure n) (1 : 𝕜)) _ ∂(I.cubeMeasure n)) =
        AugmentedModule.ofUnderlying (τ := τ) (algebraMap ℝ 𝕜 ((I.cubeMeasure n).real univ))
      congr 1
      rw [integral_congr_ae (Lp.coeFn_const 1 (I.cubeMeasure n) (1 : 𝕜))]
      change (∫ _ : I.Cube n, (1 : 𝕜) ∂(I.cubeMeasure n)) =
        algebraMap ℝ 𝕜 ((I.cubeMeasure n).real univ)
      rw [integral_const, Algebra.smul_def, mul_one])
    (by
      intro x
      change AugmentedModule.ofUnderlying (τ := τ)
          (∫ y : I.Cube n,
            (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 1 ENNReal.one_ne_top
              fun δ ↦ AugmentedModule.toUnderlying (τ := τ) (M := Lp 𝕜 1 (I.cubeMeasure n)) (x δ))
              y ∂(I.cubeMeasure n)) =
        AugmentedModule.ofUnderlying (τ := τ)
          (∑ δ : Fin n → Bool,
            algebraMap ℝ 𝕜 (I.cubeWeight δ) •
              ∫ u : I.Cube n,
                ((AugmentedModule.toUnderlying (τ := τ) (M := Lp 𝕜 1 (I.cubeMeasure n)) (x δ) :
                  Lp 𝕜 1 (I.cubeMeasure n)) u)
                  ∂(I.cubeMeasure n))
      congr 1
      rw [I.integral_juxtaposeLp (𝕜 := 𝕜) n 𝕜 1 ENNReal.one_ne_top]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      exact (algebraMap_smul 𝕜 (I.cubeWeight δ) _).symm)

/-- The unique morphism out of `lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top` into
`scalarIntegralBanachModule I τ n` coincides with the Bochner integral morphism. -/
theorem initialIntegralHom_eq_bochnerIntegral :
    initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n) =
      bochnerIntegralHom I τ n :=
  (unique_initialIntegralHom I τ n 1 ENNReal.one_ne_top
    (scalarIntegralBanachModule I τ n) (bochnerIntegralHom I τ n)).symm

theorem initialIntegralHom_scalar_apply (f : Lp 𝕜 1 (I.cubeMeasure n)) :
    AugmentedModule.toUnderlying (τ := τ) (M := 𝕜)
        (IntegralNormedHom.toContinuousLinearMap
          (initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n))
          (AugmentedModule.ofUnderlying (τ := τ) f)) =
      ∫ y : I.Cube n, f y ∂(I.cubeMeasure n) := by
  rw [initialIntegralHom_eq_bochnerIntegral]
  rfl

theorem initialIntegralHom_scalar_point :
    IntegralNormedHom.toContinuousLinearMap
        (initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n))
        (lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top).point =
      AugmentedModule.ofUnderlying (τ := τ) (algebraMap ℝ 𝕜 ((I.cubeMeasure n).real univ)) :=
  (initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n)).map_point

theorem initialIntegralHom_scalar_smul (a : Λ)
    (f : lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top) :
    IntegralNormedHom.toContinuousLinearMap
        (initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n))
        (a • f) =
      a • IntegralNormedHom.toContinuousLinearMap
        (initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n)) f :=
  (initialIntegralHom I τ n 1 ENNReal.one_ne_top
    (scalarIntegralBanachModule I τ n)).map_smul_algebra a f

theorem norm_initialIntegralHom_scalar_le (f : Lp 𝕜 1 (I.cubeMeasure n)) :
    ‖IntegralNormedHom.toContinuousLinearMap
        (initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n))
        (AugmentedModule.ofUnderlying (τ := τ) f)‖ ≤
      ∫ y : I.Cube n, ‖f y‖ ∂(I.cubeMeasure n) := by
  change ‖AugmentedModule.toUnderlying (τ := τ) (M := 𝕜)
      (IntegralNormedHom.toContinuousLinearMap
        (initialIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ n))
        (AugmentedModule.ofUnderlying (τ := τ) f))‖ ≤
    ∫ y : I.Cube n, ‖f y‖ ∂(I.cubeMeasure n)
  rw [initialIntegralHom_scalar_apply]
  exact norm_integral_le_integral_norm _

/-- Triangle inequality for the canonical real scalar integral morphism:
$|\widehat{T}(f)| \le \int |f| \, d\mu^n$. -/
theorem abs_realIntegralHom_le {Λ₀ : Type*} [Ring Λ₀] [Algebra ℝ Λ₀] (τ₀ : Λ₀ →ₐ[ℝ] ℝ)
    (f : Lp ℝ 1 (I.cubeMeasure n)) :
    |AugmentedModule.toUnderlying (τ := τ₀) (M := ℝ)
        (IntegralNormedHom.toContinuousLinearMap
          (initialIntegralHom I τ₀ n 1 ENNReal.one_ne_top (scalarIntegralBanachModule I τ₀ n))
          (AugmentedModule.ofUnderlying (τ := τ₀) f))| ≤
      ∫ y : I.Cube n, |f y| ∂(I.cubeMeasure n) :=
  norm_initialIntegralHom_scalar_le I τ₀ n f

/-- Under the 1-dimensional Lebesgue `SubdivisionMeasureSpace`, the canonical integral morphism
agrees with `intervalIntegral` over `[c, d]`. -/
theorem initialIntegralHom_lebesgue_eq_intervalIntegral
    {c ξ d : ℝ} (hcξ : c < ξ) (hξd : ξ < d)
    (f : Lp 𝕜 1 ((SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd).cubeMeasure 1))
    (F : ℝ → 𝕜)
    (hF : ∀ᵐ y : (SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd).Cube 1
      ∂((SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd).cubeMeasure 1),
      f y = F (y 0 : ℝ)) :
    AugmentedModule.toUnderlying (τ := τ) (M := 𝕜)
        (IntegralNormedHom.toContinuousLinearMap
          (initialIntegralHom (SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd) τ 1 1
            ENNReal.one_ne_top
            (scalarIntegralBanachModule (SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd) τ 1))
          (AugmentedModule.ofUnderlying (τ := τ) f)) =
      ∫ x in c..d, F x := by
  let I₀ := SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd
  rw [initialIntegralHom_scalar_apply I₀ τ 1 f, integral_congr_ae hF]
  have hpi : MeasurePreserving
      (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ Icc c d) (I₀.cubeMeasure 1) I₀.measure :=
    measurePreserving_piUnique fun _ : Fin 1 ↦ I₀.measure
  have heq1 : (∫ y : I₀.Cube 1, F (y 0 : ℝ) ∂(I₀.cubeMeasure 1)) =
      ∫ x : Icc c d, F x.val ∂I₀.measure := by
    have hcomp : (fun y : I₀.Cube 1 ↦ F (y 0 : ℝ)) =
        (fun x : Icc c d ↦ F x.val) ∘ (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ Icc c d) := rfl
    rw [hcomp]
    exact hpi.integral_comp' (f := MeasurableEquiv.piUnique fun _ : Fin 1 ↦ Icc c d)
      (g := fun x : Icc c d ↦ F x.val)
  have hEmb : MeasurableEmbedding (Subtype.val : Icc c d → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have heq2 : (∫ x : Icc c d, F x.val ∂I₀.measure) = ∫ x in Icc c d, F x := by
    change (∫ x : Icc c d, F x.val ∂(volume.comap Subtype.val)) = ∫ x in Icc c d, F x
    rw [← hEmb.integral_map, hEmb.map_comap, Subtype.range_coe]
  rw [heq1, heq2, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hcξ.trans hξd).le]

end BochnerComparison

end NormedSpace

namespace MeasureTheory

section MeasureTransfer

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extending a function `f : α → E` by `0` outside the range of a `MeasurableEmbedding ω : α → β`
preserves Bochner integrals with respect to the pullback measure `Measure.comap ω μ₂`. -/
theorem integral_extend_eq_integral_comap {ω : α → β} (hEmb : MeasurableEmbedding ω)
    (μ₂ : Measure β) (f : α → E) :
    ∫ y : β, Function.extend ω f 0 y ∂μ₂ =
      ∫ x : α, f x ∂(Measure.comap ω μ₂) := by
  have hind : Function.extend ω f 0 = (range ω).indicator (Function.extend ω f 0) := by
    ext y
    by_cases hy : y ∈ range ω
    · simp [hy]
    · simp [hy, Function.extend_apply' (f := ω) f 0 y hy]
  rw [hind, integral_indicator hEmb.measurableSet_range, ← hEmb.map_comap, hEmb.integral_map]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact hEmb.injective.extend_apply f 0 x

omit [NormedSpace ℝ E] in
/-- Extending `f : α → E` by `0` outside the range of a `MeasurableEmbedding ω : α → β` preserves
Bochner integrability with respect to `Measure.comap ω μ₂`. -/
theorem integrable_extend_iff_integrable_comap {ω : α → β} (hEmb : MeasurableEmbedding ω)
    (μ₂ : Measure β) (f : α → E) :
    Integrable (Function.extend ω f 0) μ₂ ↔ Integrable f (Measure.comap ω μ₂) := by
  have hind : Function.extend ω f 0 = (range ω).indicator (Function.extend ω f 0) := by
    ext y
    by_cases hy : y ∈ range ω
    · simp [hy]
    · simp [hy, Function.extend_apply' (f := ω) f 0 y hy]
  rw [hind, integrable_indicator_iff hEmb.measurableSet_range, hEmb.integrableOn_range_iff_comap]
  have hcomp : (Function.extend ω f 0) ∘ ω = f := by
    ext x
    exact hEmb.injective.extend_apply f 0 x
  rw [hcomp]

/-- If a `MeasurableEmbedding ω : α → β` satisfies `μ₂ (ω '' s) = ν s` on all measurable sets `s`,
then `Measure.comap ω μ₂ = ν`. -/
theorem comap_eq_of_image_eq {ω : α → β} (hEmb : MeasurableEmbedding ω)
    {μ₂ : Measure β} {ν : Measure α}
    (h : ∀ s : Set α, MeasurableSet s → μ₂ (ω '' s) = ν s) :
    Measure.comap ω μ₂ = ν := by
  ext s hs
  rw [hEmb.comap_apply μ₂ s, h s hs]

end MeasureTransfer

end MeasureTheory
