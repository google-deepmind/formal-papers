module

public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# $M$-Grothendieck Spaces, $\ell^\infty$-Grothendieck Subspaces, and Phillips's Lemma

This module formalizes $M$-Grothendieck spaces (`NormedSpace.IsMGrothendieck`), Grothendieck Banach
spaces (`NormedSpace.IsGrothendieck`), the $\ell^\infty$-Grothendieck property for closed
subspaces $c_0 \subseteq S \subseteq \ell^\infty$ (`SequenceSpace.IsLInftyGrothendieck`) via the
bidual inclusion $\iota^{**} \colon c_0^{**} \cong \ell^\infty \hookrightarrow S^{**}$, and
**Phillips's Lemma** (`SequenceSpace.phillips_lemma`), yielding that $\ell^\infty$ itself is an
$\ell^\infty$-Grothendieck space (`SequenceSpace.isLInftyGrothendieck_lp_infty`).

## Main declarations

* `NormedSpace.IsMGrothendieck`: for a normed space `E` and subspace `M` of the bidual `E**`,
  every `σ(E*, E)`-convergent sequence in `E*` is `σ(E*, M)`-convergent to the same limit.
* `NormedSpace.IsGrothendieck`: Grothendieck property `IsMGrothendieck 𝕜 E ⊤`.
* `SequenceSpace.lp_dual_summable_single`: for `ψ ∈ S*` (`c₀ ⊆ S`), `(ψ (e_k))` is in `ℓ¹`.
* `SequenceSpace.lInftyBidualMap`: the canonical map `ℓ^∞(ℕ, 𝕜) →L[𝕜] S**` induced by
  `ι : C₀(ℕ, 𝕜) →L[𝕜] S` and `C₀** ≅ ℓ^∞`, mapping `b` to `ψ ↦ ∑' k, b k * ψ (e_k)`.
* `SequenceSpace.IsLInftyGrothendieck`: `IsMGrothendieck 𝕜 S M` for
  `M = LinearMap.range (lInftyBidualMap hc0).toLinearMap`.
* `SequenceSpace.phillips_lemma`: if `φ : ℕ → StrongDual 𝕜 ℓ^∞(ℕ, 𝕜)` converges weak* to `0` on
  `ℓ^∞`, then `∑' k, ‖φ n (lp.single ∞ k 1)‖ → 0`.
* `SequenceSpace.isLInftyGrothendieck_lp_infty`: `ℓ^∞(ℕ, 𝕜)` is $\ell^\infty$-Grothendieck.
* `SequenceSpace.IsLInftyGrothendieck.tendsto_tsum_norm_single_zero`: weak* convergence to `0` in
  `S*` implies `ℓ¹`-norm convergence of the `c₀`-restriction `(φ n (e_k))_k` to `0`.

## References

* Fernando León-Saavedra, M. del Carmen Listán-García, María Pilar Romero de la Rosa, *Classical
  theorems through convergence methods*, arXiv:2307.02237 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped ENNReal ZeroAtInfty

namespace NormedSpace

section MGrothendieck

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A normed space `E` over `𝕜` is *`M`-Grothendieck* (with respect to a subspace `M` of the
bidual `E**`) if every `σ(E*, E)`-convergent sequence in `E*` converges in `σ(E*, M)` to the
same weak* limit. -/
def IsMGrothendieck (M : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) : Prop :=
  ∀ (φ : ℕ → StrongDual 𝕜 E) (φ₀ : StrongDual 𝕜 E),
    (∀ x : E, Tendsto (fun n ↦ φ n x) atTop (𝓝 (φ₀ x))) →
    ∀ Φ ∈ M, Tendsto (fun n ↦ Φ (φ n)) atTop (𝓝 (Φ φ₀))

/-- Definitional unfolding of `NormedSpace.IsMGrothendieck`. -/
theorem isMGrothendieck_def (M : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :
    IsMGrothendieck 𝕜 E M ↔
      ∀ (φ : ℕ → StrongDual 𝕜 E) (φ₀ : StrongDual 𝕜 E),
        (∀ x : E, Tendsto (fun n ↦ φ n x) atTop (𝓝 (φ₀ x))) →
        ∀ Φ ∈ M, Tendsto (fun n ↦ Φ (φ n)) atTop (𝓝 (Φ φ₀)) := Iff.rfl

@[simp, grind =]
theorem isMGrothendieck_iff (M : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :
    IsMGrothendieck 𝕜 E M ↔
      ∀ (φ : ℕ → StrongDual 𝕜 E) (φ₀ : StrongDual 𝕜 E),
        (∀ x : E, Tendsto (fun n ↦ φ n x) atTop (𝓝 (φ₀ x))) →
        ∀ Φ ∈ M, Tendsto (fun n ↦ Φ (φ n)) atTop (𝓝 (Φ φ₀)) := Iff.rfl

/-- A normed space `E` is a *Grothendieck space* if every `σ(E*, E)`-convergent sequence in `E*`
is weakly (`σ(E*, E**)`) convergent. -/
def IsGrothendieck : Prop :=
  IsMGrothendieck 𝕜 E ⊤

/-- Definitional unfolding of `NormedSpace.IsGrothendieck`. -/
theorem isGrothendieck_def :
    IsGrothendieck 𝕜 E ↔ IsMGrothendieck 𝕜 E ⊤ := Iff.rfl

@[simp, grind =]
theorem isGrothendieck_iff :
    IsGrothendieck 𝕜 E ↔ IsMGrothendieck 𝕜 E ⊤ := Iff.rfl

end MGrothendieck

section MGrothendieckLemmas

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Monotonicity of `IsMGrothendieck` under inclusion of bidual subspaces. -/
theorem IsMGrothendieck.mono {M₁ M₂ : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))}
    (hE : IsMGrothendieck 𝕜 E M₂) (hM : M₁ ≤ M₂) : IsMGrothendieck 𝕜 E M₁ :=
  fun φ φ₀ hφ Φ hΦ ↦ hE φ φ₀ hφ Φ (hM hΦ)

/-- Every Grothendieck space is `M`-Grothendieck for every subspace `M` of its bidual. -/
theorem IsGrothendieck.isMGrothendieck (hE : IsGrothendieck 𝕜 E)
    (M : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) : IsMGrothendieck 𝕜 E M :=
  hE.mono le_top

/-- Every reflexive normed space is a Grothendieck space. -/
theorem isGrothendieck_of_surjective_inclusionInDoubleDual
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    IsGrothendieck 𝕜 E := fun φ φ₀ hφ Φ _ ↦ by
  obtain ⟨x, rfl⟩ := hsurj Φ
  simpa only [dual_def] using hφ x

/-- Zero-limit criterion for `IsMGrothendieck` by translation invariance. -/
theorem isMGrothendieck_iff_tendsto_zero (M : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :
    IsMGrothendieck 𝕜 E M ↔
      ∀ φ : ℕ → StrongDual 𝕜 E,
        (∀ x : E, Tendsto (fun n ↦ φ n x) atTop (𝓝 0)) →
        ∀ Φ ∈ M, Tendsto (fun n ↦ Φ (φ n)) atTop (𝓝 0) := by
  refine ⟨fun h φ hφ Φ hΦ ↦ by simpa using h φ 0 hφ Φ hΦ, fun h φ φ₀ hφ Φ hΦ ↦ ?_⟩
  have hsub : ∀ x : E, Tendsto (fun n ↦ (φ n - φ₀) x) atTop (𝓝 0) := fun x ↦ by
    simpa using (hφ x).sub_const (φ₀ x)
  have hlim := h (fun n ↦ φ n - φ₀) hsub Φ hΦ
  simpa using hlim.add_const (Φ φ₀)

end MGrothendieckLemmas

end NormedSpace

namespace SequenceSpace

section LInftyBidual

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every standard unit coordinate vector `e_k` lies in any subspace `S ≤ ℓ^∞(ℕ, 𝕜)` containing
the range of `C₀(ℕ, 𝕜)`. -/
theorem lp_single_mem_of_c0_subset {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S) (k : ℕ) :
    lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k 1 ∈ S := by
  have heq : ZeroAtInftyContinuousMap.toLpInfty 𝕜 (ZeroAtInftyContinuousMap.single k (1 : 𝕜)) =
      lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k 1 := by
    ext n
    simp [ZeroAtInftyContinuousMap.toLpInfty_apply, lp.single_apply, Pi.single_apply]
  exact heq ▸ hc0 (Set.mem_range_self _)

/-- Canonical bounded linear functional on `StrongDual 𝕜 S` coming from `c₀ ↪ S` and `c₀** ≅ ℓ^∞`:
to `b ∈ ℓ^∞` and `ψ ∈ S*`, it assigns `∑' k, b k * ψ (e_k)`. -/
noncomputable def lInftyBidualEval {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S)
    (b : lp (fun _ : ℕ ↦ 𝕜) ∞) (ψ : StrongDual 𝕜 S) : 𝕜 :=
  ∑' k : ℕ, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩

/-- Definitional unfolding of `SequenceSpace.lInftyBidualEval`. -/
theorem lInftyBidualEval_def {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S)
    (b : lp (fun _ : ℕ ↦ 𝕜) ∞) (ψ : StrongDual 𝕜 S) :
    lInftyBidualEval hc0 b ψ =
      ∑' k : ℕ, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩ := rfl

/-- For any bounded linear functional `ψ : StrongDual 𝕜 S` on a subspace `S` of `ℓ^∞(ℕ, 𝕜)`
containing `c₀`, the coordinates `(ψ (e_k))` are absolutely summable with `ℓ¹`-sum bounded by
`‖ψ‖`. -/
theorem lp_dual_summable_single {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S)
    (ψ : StrongDual 𝕜 S) :
    Summable (fun k : ℕ ↦ ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖) ∧
      (∑' k : ℕ, ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖) ≤ ‖ψ‖ := by
  let ι : C₀(ℕ, 𝕜) →L[𝕜] S :=
    { toLinearMap :=
        { toFun := fun g ↦ ⟨ZeroAtInftyContinuousMap.toLpInfty 𝕜 g, hc0 (Set.mem_range_self g)⟩
          map_add' := fun f g ↦ Subtype.ext (map_add _ f g)
          map_smul' := fun c f ↦ Subtype.ext (map_smul _ c f) }
      cont := ((ZeroAtInftyContinuousMap.toLpInfty 𝕜).continuous).subtype_mk _ }
  have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
    change ‖ZeroAtInftyContinuousMap.toLpInfty 𝕜 g‖ ≤ 1 * ‖g‖
    rw [(ZeroAtInftyContinuousMap.toLpInfty 𝕜).norm_map, one_mul]
  let ψ₀ : lp (fun _ : ℕ ↦ 𝕜) 1 :=
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm (ψ.comp ι)
  have hψ₀_coord (k : ℕ) : ψ₀ k = ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩ := by
    dsimp [ψ₀]
    rw [ZeroAtInftyContinuousMap.dualEquiv_symm_apply, ContinuousLinearMap.comp_apply]
    congr 1
    ext n
    simp [ι, ZeroAtInftyContinuousMap.toLpInfty_apply, lp.single_apply, Pi.single_apply]
  have hsum : Summable (fun k : ℕ ↦ ‖ψ₀ k‖) := (lp.hasSum_norm_one ψ₀).summable
  have hnorm_le : ∑' k : ℕ, ‖ψ₀ k‖ ≤ ‖ψ‖ := by
    rw [(lp.hasSum_norm_one ψ₀).tsum_eq,
      (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm.norm_map]
    calc ‖ψ.comp ι‖ ≤ ‖ψ‖ * ‖ι‖ := ContinuousLinearMap.opNorm_comp_le ψ ι
      _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hι_norm (norm_nonneg ψ)
      _ = ‖ψ‖ := mul_one _
  exact ⟨hsum.congr (fun k ↦ by rw [hψ₀_coord k]), by simpa only [hψ₀_coord] using hnorm_le⟩

/-- The canonical bounded `𝕜`-linear embedding `ℓ^∞(ℕ, 𝕜) →L[𝕜] S**` corresponding to
`ι** : c₀** → S**` for any subspace `S` of `ℓ^∞(ℕ, 𝕜)` containing `c₀`. -/
noncomputable def lInftyBidualMap {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S) :
    lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 S) :=
  let toDual : lp (fun _ : ℕ ↦ 𝕜) ∞ → StrongDual 𝕜 (StrongDual 𝕜 S) := fun b ↦
    LinearMap.mkContinuous
      { toFun := lInftyBidualEval hc0 b
        map_add' := fun ψ₁ ψ₂ ↦ by
          obtain ⟨hs₁, -⟩ := lp_dual_summable_single hc0 ψ₁
          obtain ⟨hs₂, -⟩ := lp_dual_summable_single hc0 ψ₂
          have hm₁ :
              Summable fun k ↦ b k * ψ₁ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩ :=
            (hs₁.mul_left ‖b‖).of_norm_bounded fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
                (norm_nonneg _)
          have hm₂ :
              Summable fun k ↦ b k * ψ₂ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩ :=
            (hs₂.mul_left ‖b‖).of_norm_bounded fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
                (norm_nonneg _)
          simp only [lInftyBidualEval_def, add_apply, mul_add]
          exact hm₁.tsum_add hm₂
        map_smul' := fun c ψ ↦ by
          simp only [lInftyBidualEval_def, smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ by ring }
      ‖b‖ fun ψ ↦ by
        obtain ⟨hs, hle⟩ := lp_dual_summable_single hc0 ψ
        have hm :
            Summable fun k ↦ ‖b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
          (hs.mul_left ‖b‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
              (norm_nonneg _)
        change ‖∑' k, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ ≤ ‖b‖ * ‖ψ‖
        calc ‖∑' k, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖
            ≤ ∑' k, ‖b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
              norm_tsum_le_tsum_norm hm
          _ ≤ ∑' k, ‖b‖ * ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
              hm.tsum_le_tsum (fun k ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
                  (norm_nonneg _)) (hs.mul_left ‖b‖)
          _ = ‖b‖ * ∑' k, ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ := tsum_mul_left
          _ ≤ ‖b‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg b)
  LinearMap.mkContinuous
    { toFun := toDual
      map_add' := fun b₁ b₂ ↦ ContinuousLinearMap.ext fun ψ ↦ by
        obtain ⟨hs, -⟩ := lp_dual_summable_single hc0 ψ
        have hm₁ :
            Summable fun k ↦ b₁ k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩ :=
          (hs.mul_left ‖b₁‖).of_norm_bounded fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b₁ k)
              (norm_nonneg _)
        have hm₂ :
            Summable fun k ↦ b₂ k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩ :=
          (hs.mul_left ‖b₂‖).of_norm_bounded fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b₂ k)
              (norm_nonneg _)
        change (∑' k, (b₁ + b₂) k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩) =
          (∑' k, b₁ k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩) +
            ∑' k, b₂ k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩
        simp only [FunLike.coe_add, Pi.add_apply, add_mul]
        exact hm₁.tsum_add hm₂
      map_smul' := fun c b ↦ ContinuousLinearMap.ext fun ψ ↦ by
        change (∑' k, (c • b) k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩) =
          c * ∑' k, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left] }
    1 fun b ↦ by
      rw [one_mul]
      dsimp only [toDual]
      refine LinearMap.mkContinuous_norm_le _ (norm_nonneg b) fun ψ ↦ ?_
      obtain ⟨hs, hle⟩ := lp_dual_summable_single hc0 ψ
      have hm :
          Summable fun k ↦ ‖b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
        (hs.mul_left ‖b‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
            (norm_nonneg _)
      change ‖∑' k, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ ≤ ‖b‖ * ‖ψ‖
      calc ‖∑' k, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖
          ≤ ∑' k, ‖b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
            norm_tsum_le_tsum_norm hm
        _ ≤ ∑' k, ‖b‖ * ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
            hm.tsum_le_tsum (fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
                (norm_nonneg _)) (hs.mul_left ‖b‖)
        _ = ‖b‖ * ∑' k, ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ := tsum_mul_left
        _ ≤ ‖b‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg b)

@[simp, grind =]
theorem lInftyBidualMap_apply {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S)
    (b : lp (fun _ : ℕ ↦ 𝕜) ∞) (ψ : StrongDual 𝕜 S) :
    lInftyBidualMap hc0 b ψ =
      ∑' k : ℕ, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩ :=
  rfl

/-- The canonical bidual map `SequenceSpace.lInftyBidualMap` preserves norms on `ℓ^∞(ℕ, 𝕜)`. -/
@[simp, grind =]
theorem norm_lInftyBidualMap {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S)
    (b : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    ‖lInftyBidualMap hc0 b‖ = ‖b‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun ψ ↦ ?_
    obtain ⟨hs, hle⟩ := lp_dual_summable_single hc0 ψ
    have hm :
        Summable fun k ↦ ‖b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
      (hs.mul_left ‖b‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
          (norm_nonneg _)
    rw [lInftyBidualMap_apply]
    calc ‖∑' k, b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖
        ≤ ∑' k, ‖b k * ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
          norm_tsum_le_tsum_norm hm
      _ ≤ ∑' k, ‖b‖ * ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
          hm.tsum_le_tsum (fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
              (norm_nonneg _)) (hs.mul_left ‖b‖)
      _ = ‖b‖ * ∑' k, ‖ψ ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ := tsum_mul_left
      _ ≤ ‖b‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg b)
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun j ↦ ?_
    let coordS : StrongDual 𝕜 S :=
      LinearMap.mkContinuous
        { toFun := fun s ↦ s.val j
          map_add' := fun s₁ s₂ ↦ rfl
          map_smul' := fun c s ↦ rfl }
        1 fun s ↦ by
          rw [one_mul]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero s.val j
    have hcoord_norm : ‖coordS‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    have heval : lInftyBidualMap hc0 b coordS = b j := by
      rw [lInftyBidualMap_apply, tsum_eq_single j]
      · have hj1 : (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ j 1 : lp (fun _ : ℕ ↦ 𝕜) ∞) j = 1 := by
          simp [lp.single_apply]
        change b j * (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ j 1 : lp (fun _ : ℕ ↦ 𝕜) ∞) j = b j
        rw [hj1, mul_one]
      · intro k hkj
        have hkj0 : (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k 1 : lp (fun _ : ℕ ↦ 𝕜) ∞) j = 0 := by
          simp [lp.single_apply, Ne.symm hkj]
        change b k * (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k 1 : lp (fun _ : ℕ ↦ 𝕜) ∞) j = 0
        rw [hkj0, mul_zero]
    calc ‖b j‖ = ‖lInftyBidualMap hc0 b coordS‖ := by rw [heval]
      _ ≤ ‖lInftyBidualMap hc0 b‖ * ‖coordS‖ := (lInftyBidualMap hc0 b).le_opNorm coordS
      _ ≤ ‖lInftyBidualMap hc0 b‖ * 1 :=
          mul_le_mul_of_nonneg_left hcoord_norm (norm_nonneg _)
      _ = ‖lInftyBidualMap hc0 b‖ := mul_one _

/-- The canonical bidual map `SequenceSpace.lInftyBidualMap` is an isometry into `S**`. -/
theorem isometry_lInftyBidualMap {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S) :
    Isometry (lInftyBidualMap hc0) :=
  AddMonoidHomClass.isometry_of_norm (lInftyBidualMap hc0) (norm_lInftyBidualMap hc0)

/-- A subspace `S` of `ℓ^∞(ℕ, 𝕜)` containing `c₀` is *`ℓ^∞`-Grothendieck* if it is
`M`-Grothendieck with respect to `M = range (lInftyBidualMap hc0) ⊆ S**`. -/
def IsLInftyGrothendieck {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S) : Prop :=
  NormedSpace.IsMGrothendieck 𝕜 S (LinearMap.range (lInftyBidualMap hc0).toLinearMap)

/-- Definitional unfolding of `SequenceSpace.IsLInftyGrothendieck`. -/
theorem isLInftyGrothendieck_def {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S) :
    IsLInftyGrothendieck hc0 ↔
      NormedSpace.IsMGrothendieck 𝕜 S (LinearMap.range (lInftyBidualMap hc0).toLinearMap) :=
  Iff.rfl

/-- Characterization of `IsLInftyGrothendieck` via `σ(S*, S)`-to-`ℓ¹`-norm convergence of
coordinates on `c₀`. -/
theorem IsLInftyGrothendieck.tendsto_tsum_norm_single_zero
    {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    {hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S}
    (hS : IsLInftyGrothendieck hc0) {φ : ℕ → StrongDual 𝕜 S}
    (hφ : ∀ a : S, Tendsto (fun n ↦ φ n a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' k : ℕ, ‖φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖)
      atTop (𝓝 0) := by
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦
    ⟨fun k ↦ φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩,
      memℓp_gen (by simpa using (lp_dual_summable_single hc0 (φ n)).1)⟩
  have hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 _ (u n)) atTop (𝓝 (toWeakSpace 𝕜 _ 0)) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun g ↦ ?_
    rw [map_zero]
    let b : lp (fun _ : ℕ ↦ 𝕜) ∞ := (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm g
    have hg (n : ℕ) : g (u n) = lInftyBidualMap hc0 b (φ n) := by
      have h := congrArg (fun f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) ↦ f (u n))
        ((lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).apply_symm_apply g)
      rw [← h, lp.dualEquiv_apply]
      rfl
    have hlim := ((NormedSpace.isMGrothendieck_iff_tendsto_zero _).1 hS φ hφ)
      (lInftyBidualMap hc0 b) ⟨b, rfl⟩
    exact hlim.congr fun n ↦ (hg n).symm
  have hnorm := (lp.tendsto_of_tendsto_toWeakSpace_one hweak).norm
  rw [norm_zero] at hnorm
  refine hnorm.congr fun n ↦ ?_
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp [u]

/-- Conversely, if every sequence in `S*` tending weak* to `0` has `ℓ¹`-coordinate norm tending to
`0`, then `S` is `ℓ^∞`-Grothendieck. -/
theorem isLInftyGrothendieck_of_forall_weakStar_tendsto_zero
    {S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty 𝕜 (α := ℕ) (E := 𝕜)) ⊆ S)
    (h : ∀ φ : ℕ → StrongDual 𝕜 S, (∀ a : S, Tendsto (fun n ↦ φ n a) atTop (𝓝 0)) →
      Tendsto (fun n ↦ ∑' k : ℕ, ‖φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖)
        atTop (𝓝 0)) :
    IsLInftyGrothendieck hc0 := by
  rw [isLInftyGrothendieck_def, NormedSpace.isMGrothendieck_iff_tendsto_zero]
  rintro φ hφ _ ⟨b, rfl⟩
  have h1 := h φ hφ
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using h1.const_mul ‖b‖)
  obtain ⟨hs, -⟩ := lp_dual_summable_single hc0 (φ n)
  have hm : Summable fun k ↦ ‖b k * φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
    (hs.mul_left ‖b‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
        (norm_nonneg _)
  change ‖lInftyBidualMap hc0 b (φ n)‖ ≤ _
  rw [lInftyBidualMap_apply]
  calc ‖∑' k, b k * φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖
      ≤ ∑' k, ‖b k * φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
        norm_tsum_le_tsum_norm hm
    _ ≤ ∑' k, ‖b‖ * ‖φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ :=
        hm.tsum_le_tsum (fun k ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero b k)
            (norm_nonneg _)) (hs.mul_left ‖b‖)
    _ = ‖b‖ * ∑' k, ‖φ n ⟨lp.single ∞ k 1, lp_single_mem_of_c0_subset hc0 k⟩‖ := tsum_mul_left

end LInftyBidual

section PhillipsLemma

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def lpInftySupportFun (B : Set ℕ) (g : ℕ → 𝕜) (hg : ∀ k, ‖g k‖ ≤ 1) :
    lp (fun _ : ℕ ↦ 𝕜) ∞ := by
  classical
  exact ⟨fun k ↦ if k ∈ B then g k else 0, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs <;> simp [hg k]⟩⟩

private lemma lpInftySupportFun_apply (B : Set ℕ) (g : ℕ → 𝕜) (hg : ∀ k, ‖g k‖ ≤ 1) (k : ℕ) :
    lpInftySupportFun B g hg k = by classical exact if k ∈ B then g k else 0 := rfl

private lemma lpInftySupportFun_finset_sum {m : ℕ} (P : Fin m → Set ℕ)
    (hdisj : Pairwise (Function.onFun Disjoint P)) (B : Fin m → Set ℕ) (hB : ∀ t, B t ⊆ P t)
    (g : Fin m → ℕ → 𝕜) (hg : ∀ t k, ‖g t k‖ ≤ 1) :
    ‖∑ t : Fin m, lpInftySupportFun (B t) (g t) (hg t)‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
  classical
  rw [FunLike.coe_sum, Finset.sum_apply]
  change ‖∑ t : Fin m, lpInftySupportFun (B t) (g t) (hg t) k‖ ≤ 1
  simp_rw [lpInftySupportFun_apply]
  by_cases hex : ∃ t₀ : Fin m, k ∈ B t₀
  · obtain ⟨t₀, ht₀⟩ := hex
    have huniq : ∀ t : Fin m, t ≠ t₀ → k ∉ B t := fun t ht hkt ↦
      (hdisj ht).le_bot ⟨hB t hkt, hB t₀ ht₀⟩
    rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ by simp [huniq t ht])
        (fun h ↦ absurd (Finset.mem_univ t₀) h)]
    simp [ht₀, hg t₀ k]
  · push Not at hex
    rw [Finset.sum_eq_zero fun t _ ↦ by simp [hex t], norm_zero]
    exact zero_le_one

private lemma exists_infinite_partition_mod (A : Set ℕ) (hA : A.Infinite) (K : ℕ) (hK : 0 < K) :
    ∃ P : Fin K → Set ℕ, (∀ t, P t ⊆ A) ∧ (∀ t, (P t).Infinite) ∧
      Pairwise (Function.onFun Disjoint P) := by
  let P : Fin K → Set ℕ := fun t ↦ Nat.nth (· ∈ A) '' {m : ℕ | m % K = t.val}
  refine ⟨P, fun t _ hm ↦ ?_, fun t ↦ ?_, fun t₁ t₂ hne ↦ ?_⟩
  · obtain ⟨m, -, rfl⟩ := hm
    exact Nat.nth_mem_of_infinite hA m
  · have hinj : Function.Injective (fun j : ℕ ↦ Nat.nth (· ∈ A) (j * K + t.val)) :=
      (Nat.nth_strictMono hA).injective.comp fun a b hab ↦ by
        have : a * K = b * K := by omega
        exact Nat.mul_right_cancel hK this
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨j * K + t.val, by simp [Nat.add_mod, Nat.mod_eq_of_lt t.isLt], rfl⟩
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
    have hm : m₁ = m₂ := (Nat.nth_strictMono hA).injective heq.symm
    subst hm
    have h1 : m₁ % K = t₁.val := hm₁
    have h2 : m₁ % K = t₂.val := hm₂
    exact hne (Fin.ext (h1.symm.trans h2))

private lemma exists_tail_small_piece {M δ : ℝ} (hδ : 0 < δ)
    {ψ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hψ : ‖ψ‖ ≤ M) {A : Set ℕ} (hA : A.Infinite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
      ∀ (C : Set ℕ) (g : ℕ → 𝕜) (hg : ∀ k, ‖g k‖ ≤ 1),
        C ⊆ B → ‖ψ (lpInftySupportFun C g hg)‖ < δ := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg ψ).trans hψ
  let K : ℕ := Nat.floor (M / δ) + 1
  have hK : 0 < K := Nat.succ_pos _
  obtain ⟨P, hPA, hPinf, hPdisj⟩ := exists_infinite_partition_mod A hA K hK
  by_contra hnone
  push Not at hnone
  have hnoneP : ∀ t : Fin K, ∃ (C : Set ℕ) (g : ℕ → 𝕜) (hg : ∀ k, ‖g k‖ ≤ 1),
      C ⊆ P t ∧ δ ≤ ‖ψ (lpInftySupportFun C g hg)‖ :=
    fun t ↦ hnone (P t) (hPA t) (hPinf t)
  choose C g hg hCP hlarge using hnoneP
  choose s hs_norm hs_mul using RCLike.exists_norm_eq_mul_self (K := 𝕜)
  let g' : Fin K → ℕ → 𝕜 := fun t k ↦ s (ψ (lpInftySupportFun (C t) (g t) (hg t))) * g t k
  have hg' (t : Fin K) (k : ℕ) : ‖g' t k‖ ≤ 1 := by
    dsimp [g']
    rw [norm_mul]
    exact (mul_le_mul (hs_norm _).le (hg t k) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let F := ∑ t : Fin K, lpInftySupportFun (C t) (g' t) (hg' t)
  have hF_norm : ‖F‖ ≤ 1 := lpInftySupportFun_finset_sum P hPdisj C hCP g' hg'
  have hF_eval :
      ψ F = ((∑ t : Fin K, ‖ψ (lpInftySupportFun (C t) (g t) (hg t))‖ : ℝ) : 𝕜) := by
    have hterm (t : Fin K) :
        lpInftySupportFun (C t) (g' t) (hg' t) =
          s (ψ (lpInftySupportFun (C t) (g t) (hg t))) •
            lpInftySupportFun (C t) (g t) (hg t) := by
      ext k
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lpInftySupportFun_apply,
        lpInftySupportFun_apply]
      dsimp [g']
      split_ifs <;> ring
    simp only [F, map_sum, hterm, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (hs_mul _).symm
  have hsum_ge : (K : ℝ) * δ ≤ ‖ψ F‖ := by
    rw [hF_eval, RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc (K : ℝ) * δ = ∑ _t : Fin K, δ := by simp
      _ ≤ ∑ t : Fin K, ‖ψ (lpInftySupportFun (C t) (g t) (hg t))‖ :=
        Finset.sum_le_sum fun t _ ↦ hlarge t
  have hle_M : ‖ψ F‖ ≤ M :=
    (ψ.le_opNorm F).trans ((mul_le_of_le_one_right (norm_nonneg ψ) hF_norm).trans hψ)
  have hK_gt : M / δ < (K : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (M / δ)
  have hKM : M < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK_gt
  linarith

private structure PhilState where
  prev : ℕ
  used : Finset ℕ
  tail : Set ℕ
  tail_inf : tail.Infinite

private lemma sum_single_idx_apply {idx : ℕ → ℕ} (hinj : Function.Injective idx)
    (r k : ℕ) :
    (∑ t ∈ Finset.range r, lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ (idx t) 1) k =
      if ∃ t < r, idx t = k then (1 : 𝕜) else 0 := by
  classical
  rw [FunLike.coe_sum, Finset.sum_apply]
  split_ifs with hex
  · obtain ⟨t, ht, htk⟩ := hex
    rw [Finset.sum_eq_single t]
    · simp [lp.single_apply, htk]
    · intro u _ hut
      simp [lp.single_apply, Ne.symm (htk ▸ hinj.ne hut)]
    · intro hmem; exact absurd (Finset.mem_range.mpr ht) hmem
  · refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : k ≠ idx t := fun h ↦ hex ⟨t, Finset.mem_range.mp ht, h.symm⟩
    simp [lp.single_apply, hne]

private lemma phillips_diagonal_contradiction
    {ν : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} {M ε : ℝ}
    (hM : ∀ n, ‖ν n‖ ≤ M) (hε : 0 < ε)
    (hlim : ∀ a : lp (fun _ : ℕ ↦ 𝕜) ∞, Tendsto (fun n ↦ ν n a) atTop (𝓝 0))
    (hdiag : ∀ i, 3 * ε ≤ ‖ν i (lp.single ∞ i 1)‖) :
    False := by
  classical
  have hcoord : ∀ k : ℕ, Tendsto (fun n ↦ ‖ν n (lp.single ∞ k 1)‖) atTop (𝓝 0) := fun k ↦ by
    simpa only [norm_zero] using (hlim (lp.single ∞ k 1)).norm
  have hstep :
      ∀ (prev : ℕ) (S : Finset ℕ) (A : Set ℕ) (_hA : A.Infinite),
        ∃ (i : ℕ) (B : Set ℕ),
          i ∈ A ∧ prev < i ∧ B ⊆ A \ {i} ∧ B.Infinite ∧
            (∑ k ∈ S, ‖ν i (lp.single ∞ k 1)‖ < ε) ∧
            ∀ (C : Set ℕ) (g : ℕ → 𝕜) (hg : ∀ k, ‖g k‖ ≤ 1),
              C ⊆ B → ‖ν i (lpInftySupportFun C g hg)‖ < ε := by
    intro prev S A hA
    have hsum_zero : Tendsto (fun n ↦ ∑ k ∈ S, ‖ν n (lp.single ∞ k 1)‖) atTop (𝓝 0) := by
      have : (0 : ℝ) = ∑ _k ∈ S, 0 := by simp
      rw [this]
      exact tendsto_finsetSum S fun k _ ↦ hcoord k
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hsum_zero.eventually (gt_mem_nhds hε))
    obtain ⟨i, hiA, higt⟩ := hA.exists_gt (max prev N₀)
    have hA' : (A \ {i}).Infinite := hA.sdiff (Set.finite_singleton i)
    obtain ⟨B, hBA', hBinf, hBsmall⟩ := exists_tail_small_piece hε (hM i) hA'
    exact ⟨i, B, hiA, (le_max_left prev N₀).trans_lt higt, hBA', hBinf,
      hN₀ i ((le_max_right prev N₀).trans higt.le), hBsmall⟩
  let pick (st : PhilState) := hstep st.prev st.used st.tail st.tail_inf
  let nextIdx (st : PhilState) : ℕ := Classical.choose (pick st)
  let nextTail (st : PhilState) : Set ℕ := Classical.choose (Classical.choose_spec (pick st))
  have next_spec (st : PhilState) := Classical.choose_spec (Classical.choose_spec (pick st))
  let nextState (st : PhilState) : PhilState :=
    ⟨nextIdx st, insert (nextIdx st) st.used, nextTail st, (next_spec st).2.2.2.1⟩
  let st : ℕ → PhilState := Nat.rec ⟨0, ∅, Set.univ, Set.infinite_univ⟩ fun _ s ↦ nextState s
  let idx : ℕ → ℕ := fun r ↦ nextIdx (st r)
  have hst_succ (r : ℕ) : st (r + 1) = nextState (st r) := rfl
  have hidx_mem (r : ℕ) : idx r ∈ (st r).tail := (next_spec (st r)).1
  have hidx_gt_prev (r : ℕ) : (st r).prev < idx r := (next_spec (st r)).2.1
  have htail_sub (r : ℕ) : (st (r + 1)).tail ⊆ (st r).tail \ {idx r} := (next_spec (st r)).2.2.1
  have htail_antitone : Antitone (fun r ↦ (st r).tail) := antitone_nat_of_succ_le fun r ↦
    (htail_sub r).trans Set.sdiff_subset
  have hused_eq (r : ℕ) : (st r).used = (Finset.range r).image idx := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Finset.range_add_one, Finset.image_insert, ← ih, hst_succ]
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun r ↦ hidx_gt_prev (r + 1)
  have hidx_tail (r s : ℕ) (hrs : r < s) : idx s ∈ (st (r + 1)).tail :=
    htail_antitone hrs (hidx_mem s)
  let ones : ℕ → 𝕜 := fun _ ↦ 1
  have hones : ∀ k : ℕ, ‖ones k‖ ≤ 1 := fun _ ↦ by simp [ones]
  let fJ : lp (fun _ : ℕ ↦ 𝕜) ∞ := lpInftySupportFun (Set.range idx) ones hones
  have hfJ_split (r : ℕ) :
      fJ = (∑ s ∈ Finset.range r, lp.single ∞ (idx s) 1) + lp.single ∞ (idx r) 1 +
        lpInftySupportFun (idx '' Set.Ioi r) ones hones := by
    ext k
    rw [FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
      sum_single_idx_apply hidx_strict.injective r k]
    simp only [fJ, lpInftySupportFun_apply, ones, lp.single_apply, Pi.single_apply]
    by_cases hk : k ∈ Set.range idx
    · obtain ⟨s, rfl⟩ := hk
      rcases lt_trichotomy s r with hlt | rfl | hgt
      · have h1 : ∃ t < r, idx t = idx s := ⟨s, hlt, rfl⟩
        have h2 : idx s ≠ idx r := hidx_strict.injective.ne hlt.ne
        have h3 : idx s ∉ idx '' Set.Ioi r := fun ⟨u, hu, huq⟩ ↦ by
          have := hidx_strict.injective huq; rw [Set.mem_Ioi] at hu; omega
        simp only [Set.mem_range_self s, h1, h2, h3, ↓reduceIte]; ring
      · have h1 : ¬ ∃ t < s, idx t = idx s := fun ⟨t, ht, hts⟩ ↦ by
          have := hidx_strict.injective hts; omega
        have h3 : idx s ∉ idx '' Set.Ioi s := fun ⟨u, hu, huq⟩ ↦ by
          have := hidx_strict.injective huq; rw [Set.mem_Ioi] at hu; omega
        simp only [Set.mem_range_self s, h1, h3, ↓reduceIte]; ring
      · have h1 : ¬ ∃ t < r, idx t = idx s := fun ⟨t, ht, hts⟩ ↦ by
          have := hidx_strict.injective hts; omega
        have h2 : idx s ≠ idx r := hidx_strict.injective.ne hgt.ne'
        have h3 : idx s ∈ idx '' Set.Ioi r := ⟨s, hgt, rfl⟩
        simp only [Set.mem_range_self s, h1, h2, h3, ↓reduceIte]; ring
    · have h1 : ¬ ∃ t < r, idx t = k := fun ⟨t, _, htk⟩ ↦ hk ⟨t, htk⟩
      have h2 : k ≠ idx r := fun h ↦ hk ⟨r, h.symm⟩
      have h3 : k ∉ idx '' Set.Ioi r := fun ⟨u, _, huq⟩ ↦ hk ⟨u, huq⟩
      simp only [hk, h1, h2, h3, ↓reduceIte]; ring
  have hfJ_lim : Tendsto (fun r ↦ ‖ν (idx r) fJ‖) atTop (𝓝 0) := by
    have h := ((hlim fJ).comp hidx_strict.tendsto_atTop).norm
    simpa only [Function.comp_apply, norm_zero] using h
  obtain ⟨r, hr⟩ := (hfJ_lim.eventually (gt_mem_nhds hε)).exists
  have hhead : ‖ν (idx r) (∑ s ∈ Finset.range r, lp.single ∞ (idx s) 1)‖ < ε := by
    rw [map_sum]
    calc ‖∑ s ∈ Finset.range r, ν (idx r) (lp.single ∞ (idx s) 1)‖
        ≤ ∑ s ∈ Finset.range r, ‖ν (idx r) (lp.single ∞ (idx s) 1)‖ := norm_sum_le _ _
      _ = ∑ k ∈ (st r).used, ‖ν (idx r) (lp.single ∞ k 1)‖ := by
          rw [hused_eq r, Finset.sum_image (fun a _ b _ hab ↦ hidx_strict.injective hab)]
      _ < ε := (next_spec (st r)).2.2.2.2.1
  have htail : ‖ν (idx r) (lpInftySupportFun (idx '' Set.Ioi r) ones hones)‖ < ε := by
    refine (next_spec (st r)).2.2.2.2.2 _ ones hones ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hidx_tail r s hs
  have hge : 3 * ε ≤ ‖ν (idx r) fJ‖ + ‖ν (idx r) (∑ s ∈ Finset.range r, lp.single ∞ (idx s) 1)‖ +
      ‖ν (idx r) (lpInftySupportFun (idx '' Set.Ioi r) ones hones)‖ := by
    have hsingle_eq : lp.single ∞ (idx r) 1 =
        fJ - ∑ s ∈ Finset.range r, lp.single ∞ (idx s) 1 -
          lpInftySupportFun (idx '' Set.Ioi r) ones hones := by
      rw [hfJ_split r]; abel
    calc 3 * ε ≤ ‖ν (idx r) (lp.single ∞ (idx r) 1)‖ := hdiag (idx r)
      _ = ‖ν (idx r) fJ - ν (idx r) (∑ s ∈ Finset.range r, lp.single ∞ (idx s) 1) -
            ν (idx r) (lpInftySupportFun (idx '' Set.Ioi r) ones hones)‖ := by
          rw [hsingle_eq, map_sub, map_sub]
      _ ≤ ‖ν (idx r) fJ - ν (idx r) (∑ s ∈ Finset.range r, lp.single ∞ (idx s) 1)‖ +
            ‖ν (idx r) (lpInftySupportFun (idx '' Set.Ioi r) ones hones)‖ := norm_sub_le _ _
      _ ≤ ‖ν (idx r) fJ‖ + ‖ν (idx r) (∑ s ∈ Finset.range r, lp.single ∞ (idx s) 1)‖ +
            ‖ν (idx r) (lpInftySupportFun (idx '' Set.Ioi r) ones hones)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
  linarith

private structure BlockState where
  row : ℕ
  cut : ℕ

private noncomputable def blockWeightMap (F : ℕ → Finset ℕ) (x : ℕ → ℕ → 𝕜)
    (hx : ∀ i m, ‖x i m‖ ≤ 1) :
    lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ := by
  classical
  refine LinearMap.mkContinuous
    { toFun := fun b ↦
        ⟨fun m ↦ if h : ∃ i, m ∈ F i then b (Nat.find h) * x (Nat.find h) m else 0,
          memℓp_infty ⟨‖b‖, by
            rintro _ ⟨m, rfl⟩
            dsimp only
            split_ifs with h
            · rw [norm_mul]
              exact (mul_le_mul_of_nonneg_left (hx _ _) (norm_nonneg _)).trans
                ((mul_one _).trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero b _))
            · simp⟩⟩
      map_add' := fun b₁ b₂ ↦ by
        ext m
        change (if h : ∃ i, m ∈ F i then (b₁ + b₂) (Nat.find h) * x (Nat.find h) m else 0) =
          (if h : ∃ i, m ∈ F i then b₁ (Nat.find h) * x (Nat.find h) m else 0) +
          (if h : ∃ i, m ∈ F i then b₂ (Nat.find h) * x (Nat.find h) m else 0)
        split_ifs with h <;> simp [add_mul]
      map_smul' := fun c b ↦ by
        ext m
        change (if h : ∃ i, m ∈ F i then (c • b) (Nat.find h) * x (Nat.find h) m else 0) =
          c * (if h : ∃ i, m ∈ F i then b (Nat.find h) * x (Nat.find h) m else 0)
        split_ifs with h <;> simp [mul_assoc] }
    1 fun b ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_le (norm_nonneg b) fun m ↦ ?_
      change ‖if h : ∃ i, m ∈ F i then b (Nat.find h) * x (Nat.find h) m else 0‖ ≤ ‖b‖
      split_ifs with h
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hx _ _) (norm_nonneg _)).trans
          ((mul_one _).trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero b _))
      · simp

private lemma blockWeightMap_apply (F : ℕ → Finset ℕ) (x : ℕ → ℕ → 𝕜) (hx : ∀ i m, ‖x i m‖ ≤ 1)
    (b : lp (fun _ : ℕ ↦ 𝕜) ∞) (m : ℕ) :
    blockWeightMap F x hx b m =
      by classical exact if h : ∃ i, m ∈ F i then b (Nat.find h) * x (Nat.find h) m else 0 := rfl

private lemma blockWeightMap_single (F : ℕ → Finset ℕ)
    (hF : Pairwise (Function.onFun Disjoint F)) (x : ℕ → ℕ → 𝕜) (hx : ∀ i m, ‖x i m‖ ≤ 1)
    (i : ℕ) :
    blockWeightMap F x hx (lp.single ∞ i 1) = ∑ m ∈ F i, x i m • lp.single ∞ m 1 := by
  classical
  ext m
  rw [blockWeightMap_apply, FunLike.coe_sum, Finset.sum_apply]
  by_cases hm : m ∈ F i
  · have hex : ∃ j, m ∈ F j := ⟨i, hm⟩
    have huniq : Nat.find hex = i := by
      apply le_antisymm
      · exact Nat.find_min' hex hm
      · by_contra hlt
        push Not at hlt
        exact Finset.disjoint_left.mp (hF hlt.ne) (Nat.find_spec hex) hm
    simp only [hex, ↓reduceDIte, huniq, lp.single_apply_self, one_mul]
    rw [Finset.sum_eq_single m]
    · simp [lp.single_apply]
    · intro j _ hjm; simp [lp.single_apply, Ne.symm hjm]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have hjm : m ≠ j := fun h ↦ hm (h ▸ hj)
      simp [lp.single_apply, hjm]]
    split_ifs with hex
    · have hne : Nat.find hex ≠ i := fun h ↦ hm (h ▸ Nat.find_spec hex)
      simp [lp.single_apply, hne]
    · rfl

/-- **Phillips's Lemma (1940)**: if a sequence of continuous linear functionals
`φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` converges weak* to `0` (`∀ a ∈ ℓ^∞, φ n a → 0`),
then the `ℓ¹`-norms of their restrictions to `c₀` converge to `0` (`∑' k, ‖φ n e_k‖ → 0`). -/
theorem phillips_lemma {φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)}
    (hφ : ∀ a : lp (fun _ : ℕ ↦ 𝕜) ∞, Tendsto (fun n ↦ φ n a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' k : ℕ, ‖φ n (lp.single ∞ k 1)‖) atTop (𝓝 0) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  let ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  have hsum_single (n : ℕ) : Summable (fun k : ℕ ↦ ‖φ n (lp.single ∞ k 1)‖) := by
    let e : (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
      { Submodule.topEquiv with
        continuous_toFun := continuous_subtypeVal
        continuous_invFun := continuous_id.subtype_mk _ }
    have h := (lp_dual_summable_single (S := (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)))
      (fun _ _ ↦ trivial) ((φ n).comp e.toContinuousLinearMap)).1
    exact h.congr fun k ↦ rfl
  have hcoord (k : ℕ) : Tendsto (fun n ↦ ‖φ n (lp.single ∞ k 1)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hφ (lp.single ∞ k 1)).norm
  have hstep :
      ∀ prevRow prevCut : ℕ,
        ∃ n nextCut : ℕ,
          prevRow < n ∧ prevCut < nextCut ∧
            3 * ε ≤ ∑ m ∈ Finset.Ico prevCut nextCut, ‖φ n (lp.single ∞ m 1)‖ := by
    intro prevRow prevCut
    have hpref_zero :
        Tendsto (fun n ↦ ∑ m ∈ Finset.range prevCut, ‖φ n (lp.single ∞ m 1)‖) atTop (𝓝 0) := by
      have : (0 : ℝ) = ∑ _m ∈ Finset.range prevCut, 0 := by simp
      rw [this]
      exact tendsto_finsetSum _ fun m _ ↦ hcoord m
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hpref_zero.eventually (gt_mem_nhds hε))
    obtain ⟨n, hn_ge, hn_large⟩ := hfreq (max (prevRow + 1) N₀)
    have hn_gt : prevRow < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self prevRow)
      ((le_max_left (prevRow + 1) N₀).trans hn_ge)
    have hδ_le : 4 * ε ≤ ∑' m, ‖φ n (lp.single ∞ m 1)‖ := by
      simpa only [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _), ε,
        show 4 * (δ / 4) = δ by ring] using hn_large
    have hpref_lt : ∑ m ∈ Finset.range prevCut, ‖φ n (lp.single ∞ m 1)‖ < ε :=
      hN₀ n ((le_max_right _ _).trans hn_ge)
    have htail_ge : 3 * ε < ∑' m, ‖φ n (lp.single ∞ (m + prevCut) 1)‖ := by
      have hsplit := (hsum_single n).sum_add_tsum_nat_add prevCut
      linarith
    have htend :=
      ((hsum_single n).comp_injective (add_left_injective prevCut)).hasSum.tendsto_sum_nat
    obtain ⟨L, hL⟩ := (htend.eventually (lt_mem_nhds htail_ge)).exists
    have hL_pos : 0 < L := by
      by_contra hL0
      have h0 : L = 0 := by omega
      rw [h0] at hL
      simp only [Finset.range_zero, Finset.sum_empty] at hL
      linarith
    have hsum_Ico : 3 * ε ≤ ∑ m ∈ Finset.Ico prevCut (prevCut + L), ‖φ n (lp.single ∞ m 1)‖ := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine hL.le.trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
      simp [add_comm prevCut m]
    exact ⟨n, prevCut + L, hn_gt, Nat.lt_add_of_pos_right hL_pos, hsum_Ico⟩
  let nextBlock (b : BlockState) : BlockState :=
    let h := hstep b.row b.cut
    ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩
  have hnext_spec (b : BlockState) :=
    Classical.choose_spec (Classical.choose_spec (hstep b.row b.cut))
  let bs : ℕ → BlockState := Nat.rec ⟨0, 0⟩ fun _ b ↦ nextBlock b
  let n : ℕ → ℕ := fun k ↦ (bs (k + 1)).row
  let N : ℕ → ℕ := fun k ↦ (bs k).cut
  let F : ℕ → Finset ℕ := fun k ↦ Finset.Ico (N k) (N (k + 1))
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ (hnext_spec (bs k)).2.1
  have hF_disj : Pairwise (Function.onFun Disjoint F) := fun i j hij ↦ by
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro m hi hj
    simp only [F, Finset.mem_Ico] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : N (i + 1) ≤ N j := hN_strict.monotone hlt
      omega
    · have : N (j + 1) ≤ N i := hN_strict.monotone hgt
      omega
  choose s hs_norm hs_mul using RCLike.exists_norm_eq_mul_self (K := 𝕜)
  let x : ℕ → ℕ → 𝕜 := fun i m ↦ if m ∈ F i then s (φ (n i) (lp.single ∞ m 1)) else 0
  have hx_norm (i m : ℕ) : ‖x i m‖ ≤ 1 := by
    dsimp [x]
    split_ifs
    · exact (hs_norm _).le
    · simp
  let Φ := blockWeightMap F x hx_norm
  let ν : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := fun i ↦ (φ (n i)).comp Φ
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ (hnext_spec (bs (k + 1))).1
  have hν_lim (a : lp (fun _ : ℕ ↦ 𝕜) ∞) : Tendsto (fun i ↦ ν i a) atTop (𝓝 0) :=
    (hφ (Φ a)).comp hn_strict.tendsto_atTop
  obtain ⟨M, hM⟩ := banach_steinhaus (g := ν) fun a ↦ by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (hν_lim a)).exists_norm_le
    exact ⟨B, fun i ↦ hB _ (Set.mem_range_self i)⟩
  have hdiag (i : ℕ) : 3 * ε ≤ ‖ν i (lp.single ∞ i 1)‖ := by
    have heval : ν i (lp.single ∞ i 1) =
        ((∑ m ∈ F i, ‖φ (n i) (lp.single ∞ m 1)‖ : ℝ) : 𝕜) := by
      change φ (n i) (Φ (lp.single ∞ i 1)) = _
      rw [show Φ (lp.single ∞ i 1) = ∑ m ∈ F i, x i m • lp.single ∞ m 1 from
          blockWeightMap_single F hF_disj x hx_norm i,
        map_sum,
        show ((∑ m ∈ F i, ‖φ (n i) (lp.single ∞ m 1)‖ : ℝ) : 𝕜) =
          ∑ m ∈ F i, (‖φ (n i) (lp.single ∞ m 1)‖ : 𝕜) by push_cast; rfl]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_smul, smul_eq_mul]
      simp only [x, hm, ↓reduceIte]
      exact (hs_mul _).symm
    rw [heval, RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact (hnext_spec (bs i)).2.2
  exact phillips_diagonal_contradiction hM hε hν_lim hdiag

end PhillipsLemma

/-- **`ℓ^∞` is `ℓ^∞`-Grothendieck**: every `σ((ℓ^∞)*, ℓ^∞)`-convergent sequence in `(ℓ^∞)*`
converges in `σ((ℓ^∞)*, ι**(ℓ^∞))`, proved unconditionally from Phillips's Lemma. -/
theorem isLInftyGrothendieck_lp_infty (𝕜 : Type*) [RCLike 𝕜] :
    IsLInftyGrothendieck (S := (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)))
      (fun _ _ ↦ trivial) := by
  refine isLInftyGrothendieck_of_forall_weakStar_tendsto_zero _ fun φ hφ ↦ ?_
  let e : (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    { Submodule.topEquiv with
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  let φ' : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    fun n ↦ (φ n).comp e.symm.toContinuousLinearMap
  have hφ' (a : lp (fun _ : ℕ ↦ 𝕜) ∞) : Tendsto (fun n ↦ φ' n a) atTop (𝓝 0) :=
    hφ (e.symm a)
  exact (phillips_lemma hφ').congr fun n ↦ rfl

end SequenceSpace
