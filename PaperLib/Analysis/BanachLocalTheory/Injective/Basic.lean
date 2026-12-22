module

public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import PaperLib.Topology.Connected.Pelczynski

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# $\lambda$-Injective Banach Spaces and Complemented Subspaces

This module develops the foundational metric extension and complementation theory of
$\lambda$-injective and $\lambda^+$-injective normed and Banach spaces, isometric $\ell_\infty$-sum
stability, coordinatewise Hahn–Banach $1$-injectivity of $\ell_\infty(I, \mathbb{K})$, isometric
squareness ($X \simeq_{\mathrm{iso}} X \oplus_\infty X$) with its canonical instance on
$\ell_\infty(\mathbb{N}, E)$, $\lambda$-complemented subspaces, attainment of relative projection
constants, and the bridge from unattained relative projection constants inside $1$-injective ambient
Banach spaces to $\lambda^+$-injective spaces that are not $\lambda$-injective.

All definitions and theorems are established under standard Lean axioms.

## Main declarations

- `NormedSpace.IsBanachInjective`: $\lambda$-injectivity of a normed $\mathbb{K}$-space `X : Type v`
  with respect to arbitrary subspaces of Banach spaces `Z : Type v`, together with monotonicity
  `NormedSpace.IsBanachInjective.mono`, isometric invariance
  `LinearIsometryEquiv.isBanachInjective_iff`, unit lower bound
  `NormedSpace.IsBanachInjective.one_le` on nontrivial complete spaces, and equivalence with
  extension from closed subspaces `NormedSpace.isBanachInjective_iff_forall_isClosed`.
- `NormedSpace.IsBanachPlusInjective`: $\lambda^+$-injectivity
  (`∀ ε > 0, IsBanachInjective 𝕜 (lam + ε) X`), with monotonicity, isometric invariance, and unit
  lower bound `NormedSpace.IsBanachPlusInjective.one_le`.
- `NormedSpace.IsBanachInjective.piLp_infty`, `NormedSpace.isBanachInjective_one_piLp_infty`,
  `NormedSpace.exists_extension_lp_infty_norm_eq`, `NormedSpace.isBanachInjective_lp_infty`,
  `NormedSpace.isBanachInjective_self`: finite $\ell_\infty$-product stability of
  $\lambda$-injectivity and coordinatewise Hahn–Banach $1$-injectivity of
  $\ell_\infty(I, \mathbb{K})$ and $\mathbb{K}$.
- `NormedSpace.withLpInftyProdEquiv`, `NormedSpace.IsIsometricallySquare`,
  `NormedSpace.isIsometricallySquare_lp_infty_nat`: canonical linear isometric equivalence
  `WithLp ∞ (X × Y) ≃ₗᵢ[𝕜] X × Y`, the isometric squareness predicate
  `Nonempty (X ≃ₗᵢ[𝕜] WithLp ∞ (X × X))`, and isometric squareness of `lp (fun _ : ℕ ↦ E) ∞`.
- `Submodule.IsLambdaComplemented`, `Submodule.IsContractiveComplemented`,
  `Submodule.isLambdaComplemented_iff_exists_isIdempotentElem`,
  `Submodule.IsLambdaComplemented.isClosed`,
  `NormedSpace.IsBanachInjective.isLambdaComplemented_range_linearIsometry`,
  `NormedSpace.IsBanachInjective.isContractiveComplemented_range_linearIsometry`: $\lambda$- and
  $1$-complemented subspaces, idempotent projection characterizations, closedness, and
  complementation of isometric copies of $\lambda$-injective spaces inside Banach spaces.
- `Submodule.IsRelativeProjConstAttained`,
  `Submodule.nontrivial_of_not_isRelativeProjConstAttained`,
  `Submodule.one_le_relativeProjectionConstant_of_not_attained`,
  `Submodule.one_le_toReal_relativeProjectionConstant_of_not_attained`,
  `Submodule.relativeProjectionConstant_lt_enorm_of_not_attained`,
  `Submodule.toReal_relativeProjectionConstant_lt_norm_of_not_attained`,
  `Submodule.isBanachPlusInjective_of_isBanachInjective_one`,
  `Submodule.isBanachPlusInjective_of_eq_ofReal`,
  `Submodule.not_isBanachInjective_of_not_isRelativeProjConstAttained`,
  `Submodule.not_isBanachInjective_of_eq_ofReal`,
  `Submodule.isBanachPlusInjective_and_not_isBanachInjective_of_not_attained`,
  `Submodule.isBanachPlusInjective_and_not_isBanachInjective_of_eq_ofReal`: attainment of relative
  projection constants and the projection-constant-to-injectivity bridge in both guarded `.toReal`
  and explicit `ENNReal.ofReal` forms.
- `NormedSpace.isBanachInjective_lp_infty_nat_real`,
  `NormedSpace.exists_nontrivial_banach_not_isBanachInjective_one`: positive and negative
  non-vacuity benchmark witnesses on nontrivial Banach spaces.

## References

* Tomasz Kania, Grzegorz Lewicki, *$(λ^+)$-injective Banach spaces*, arXiv:2603.09710 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

universe u v w

namespace NormedSpace

section LambdaInjective

/-- A normed `𝕜`-space `X : Type v` is **`λ`-injective** if for every Banach `𝕜`-space `Z : Type v`,
every `𝕜`-linear subspace `E ⊆ Z`, and every continuous `𝕜`-linear operator `T : E →L[𝕜] X`, there
exists a continuous `𝕜`-linear operator `T' : Z →L[𝕜] X` extending `T` (`T' e = T e` for all
`e : E`) with operator norm `‖T'‖ ≤ lam * ‖T‖`. -/
def IsBanachInjective (𝕜 : Type u) (lam : ℝ) (X : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (E : Submodule 𝕜 Z) (T : E →L[𝕜] X),
    ∃ T' : Z →L[𝕜] X, (∀ e : E, T' e = T e) ∧ ‖T'‖ ≤ lam * ‖T‖

/-- Defining formula for `NormedSpace.IsBanachInjective`. -/
theorem isBanachInjective_def (𝕜 : Type u) (lam : ℝ) (X : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsBanachInjective 𝕜 lam X =
      ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
        (E : Submodule 𝕜 Z) (T : E →L[𝕜] X),
        ∃ T' : Z →L[𝕜] X, (∀ e : E, T' e = T e) ∧ ‖T'‖ ≤ lam * ‖T‖ :=
  (rfl)

/-- Logical unfolding equivalence for `NormedSpace.IsBanachInjective`. -/
@[simp, grind =]
theorem isBanachInjective_iff {𝕜 : Type u} {lam : ℝ} {X : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsBanachInjective 𝕜 lam X ↔
      ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
        (E : Submodule 𝕜 Z) (T : E →L[𝕜] X),
        ∃ T' : Z →L[𝕜] X, (∀ e : E, T' e = T e) ∧ ‖T'‖ ≤ lam * ‖T‖ :=
  Iff.rfl

/-- Monotonicity of `NormedSpace.IsBanachInjective` in the constant `lam`. -/
theorem IsBanachInjective.mono {𝕜 : Type u} {lam₁ lam₂ : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h : lam₁ ≤ lam₂) (hX : IsBanachInjective 𝕜 lam₁ X) :
    IsBanachInjective 𝕜 lam₂ X := by
  intro Z _ _ _ E T
  obtain ⟨T', hT', hnorm⟩ := hX Z E T
  exact ⟨T', hT', hnorm.trans (mul_le_mul_of_nonneg_right h (norm_nonneg T))⟩

/-- Every subsingleton normed space is `lam`-injective for every nonnegative `lam ≥ 0`. -/
theorem isBanachInjective_subsingleton {𝕜 : Type u} {lam : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Subsingleton X]
    (hlam : 0 ≤ lam) : IsBanachInjective 𝕜 lam X := by
  intro Z _ _ _ E T
  refine ⟨0, fun _ ↦ Subsingleton.elim _ _, ?_⟩
  rw [norm_zero]
  exact mul_nonneg hlam (norm_nonneg T)

/-- Every nontrivial `lam`-injective Banach space satisfies `1 ≤ lam`. -/
theorem IsBanachInjective.one_le {𝕜 : Type u} {lam : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] [CompleteSpace X] (hX : IsBanachInjective 𝕜 lam X) : 1 ≤ lam := by
  let E : Submodule 𝕜 X := ⊤
  let eTop : E ≃ₗᵢ[𝕜] X :=
    { toLinearEquiv := LinearEquiv.ofTop ⊤ rfl
      norm_map' := fun _ ↦ rfl }
  let T : E →L[𝕜] X := eTop.toLinearIsometry.toContinuousLinearMap
  obtain ⟨T', hT', hnorm⟩ := hX X E T
  have hT'_id : T' = ContinuousLinearMap.id 𝕜 X := by
    ext x
    exact hT' ⟨x, Submodule.mem_top⟩
  have hid_norm : ‖ContinuousLinearMap.id 𝕜 X‖ = 1 := ContinuousLinearMap.norm_id
  have hT_le : ‖T‖ ≤ 1 := eTop.toLinearIsometry.norm_toContinuousLinearMap_le
  have hT_eq : ‖T‖ = 1 := by
    refine le_antisymm hT_le ?_
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hTx : ‖x‖ ≤ ‖T‖ * ‖x‖ := by
      simpa [T, eTop] using T.le_opNorm ⟨x, Submodule.mem_top⟩
    exact (le_mul_iff_one_le_left hx_pos).1 hTx
  rw [hT'_id, hid_norm, hT_eq, mul_one] at hnorm
  exact hnorm

/-- For a complete target space `X`, `lam`-injectivity with respect to arbitrary subspaces of Banach
spaces is equivalent to extending bounded operators defined on *closed* subspaces of Banach spaces
with the same norm bound `lam`. -/
theorem isBanachInjective_iff_forall_isClosed {𝕜 : Type u} {lam : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] :
    IsBanachInjective 𝕜 lam X ↔
      ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
        (E : Submodule 𝕜 Z), IsClosed (E : Set Z) → ∀ T : E →L[𝕜] X,
          ∃ T' : Z →L[𝕜] X, (∀ e : E, T' e = T e) ∧ ‖T'‖ ≤ lam * ‖T‖ := by
  refine ⟨fun h Z _ _ _ E _ T ↦ h Z E T, fun hclosed Z _ _ _ E T ↦ ?_⟩
  let Ebar : Submodule 𝕜 Z := E.topologicalClosure
  let j : E →ₗ[𝕜] Ebar := E.inclusion E.le_topologicalClosure
  have hj_dense : DenseRange j := by
    rw [DenseRange, Subtype.dense_iff]
    have hrange : Subtype.val '' Set.range j = (E : Set Z) := by
      ext z
      constructor
      · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
        exact ha
      · intro hz
        exact ⟨⟨z, E.le_topologicalClosure hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
    exact E.topologicalClosure_coe.subset.trans (hrange ▸ Set.Subset.rfl)
  have hj_norm : ∀ e : E, ‖T e‖ ≤ ‖T‖ * ‖j e‖ := fun e ↦ T.le_opNorm e
  let Tbar : Ebar →L[𝕜] X := T.toLinearMap.extendOfNorm j
  have hTbar_eq : ∀ e : E, Tbar (j e) = T e :=
    LinearMap.extendOfNorm_eq hj_dense ⟨‖T‖, hj_norm⟩
  have hTbar_le : ‖Tbar‖ ≤ ‖T‖ :=
    LinearMap.opNorm_extendOfNorm_le hj_dense (norm_nonneg T) hj_norm
  have hTbar_norm : ‖Tbar‖ = ‖T‖ := by
    refine le_antisymm hTbar_le ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Tbar) fun e ↦ ?_
    rw [← hTbar_eq e]
    exact Tbar.le_opNorm (j e)
  obtain ⟨T', hT', hT'_norm⟩ := hclosed Z Ebar E.isClosed_topologicalClosure Tbar
  refine ⟨T', fun e ↦ ?_, ?_⟩
  · calc T' e = T' (j e) := rfl
      _ = Tbar (j e) := hT' (j e)
      _ = T e := hTbar_eq e
  · rwa [hTbar_norm] at hT'_norm

/-- A normed `𝕜`-space `X : Type v` is **`λ⁺`-injective** if it is `(lam + ε)`-injective for every
`ε > 0`. -/
def IsBanachPlusInjective (𝕜 : Type u) (lam : ℝ) (X : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ ε : ℝ, 0 < ε → IsBanachInjective 𝕜 (lam + ε) X

/-- Defining formula for `NormedSpace.IsBanachPlusInjective`. -/
theorem isBanachPlusInjective_def (𝕜 : Type u) (lam : ℝ) (X : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsBanachPlusInjective 𝕜 lam X = ∀ ε : ℝ, 0 < ε → IsBanachInjective 𝕜 (lam + ε) X :=
  (rfl)

/-- Logical unfolding equivalence for `NormedSpace.IsBanachPlusInjective`. -/
@[simp, grind =]
theorem isBanachPlusInjective_iff {𝕜 : Type u} {lam : ℝ} {X : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsBanachPlusInjective 𝕜 lam X ↔ ∀ ε : ℝ, 0 < ε → IsBanachInjective 𝕜 (lam + ε) X :=
  Iff.rfl

/-- Every `lam`-injective normed space is `lam⁺`-injective. -/
theorem IsBanachInjective.isBanachPlusInjective {𝕜 : Type u} {lam : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsBanachInjective 𝕜 lam X) : IsBanachPlusInjective 𝕜 lam X :=
  fun _ hε ↦ hX.mono (le_add_of_nonneg_right hε.le)

/-- Monotonicity of `NormedSpace.IsBanachPlusInjective` in the constant `lam`. -/
theorem IsBanachPlusInjective.mono {𝕜 : Type u} {lam₁ lam₂ : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h : lam₁ ≤ lam₂) (hX : IsBanachPlusInjective 𝕜 lam₁ X) :
    IsBanachPlusInjective 𝕜 lam₂ X :=
  fun ε hε ↦ (hX ε hε).mono (by gcongr)

/-- Every nontrivial `lam⁺`-injective Banach space satisfies `1 ≤ lam`. -/
theorem IsBanachPlusInjective.one_le {𝕜 : Type u} {lam : ℝ} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] [CompleteSpace X] (hX : IsBanachPlusInjective 𝕜 lam X) : 1 ≤ lam := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (1 - lam) / 2 := by linarith
  have h1 : 1 ≤ lam + (1 - lam) / 2 := (hX ((1 - lam) / 2) hε).one_le
  linarith

end LambdaInjective

end NormedSpace

namespace LinearIsometryEquiv

/-- Linear isometric invariance of `NormedSpace.IsBanachInjective` between normed spaces in the
same universe. -/
theorem isBanachInjective_iff {𝕜 : Type u} {lam : ℝ} {X Y : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsBanachInjective 𝕜 lam X ↔ NormedSpace.IsBanachInjective 𝕜 lam Y := by
  have htransfer : ∀ {A B : Type v} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
      [NormedAddCommGroup B] [NormedSpace 𝕜 B], (A ≃ₗᵢ[𝕜] B) →
        NormedSpace.IsBanachInjective 𝕜 lam A → NormedSpace.IsBanachInjective 𝕜 lam B := by
    intro A B _ _ _ _ f hA Z _ _ _ E T
    let TA : E →L[𝕜] A := f.symm.toLinearIsometry.toContinuousLinearMap.comp T
    have hTA_norm : ‖TA‖ = ‖T‖ := by
      refine le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
          simpa [TA] using T.le_opNorm x)
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg TA) fun x ↦ by
          simpa [TA] using TA.le_opNorm x)
    obtain ⟨SA, hSA, hSA_norm⟩ := hA Z E TA
    let SB : Z →L[𝕜] B := f.toLinearIsometry.toContinuousLinearMap.comp SA
    refine ⟨SB, fun x ↦ ?_, ?_⟩
    · change f (SA x) = T x
      rw [hSA x]
      exact f.apply_symm_apply (T x)
    · have hSB_le : ‖SB‖ ≤ ‖SA‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg SA) fun z ↦ by
          simpa [SB] using SA.le_opNorm z
      exact hSB_le.trans (hSA_norm.trans_eq (by rw [hTA_norm]))
  exact ⟨htransfer e, htransfer e.symm⟩

/-- Linear isometric invariance of `NormedSpace.IsBanachPlusInjective` between normed spaces in the
same universe. -/
theorem isBanachPlusInjective_iff {𝕜 : Type u} {lam : ℝ} {X Y : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsBanachPlusInjective 𝕜 lam X ↔ NormedSpace.IsBanachPlusInjective 𝕜 lam Y :=
  forall₂_congr fun _ _ ↦ e.isBanachInjective_iff

end LinearIsometryEquiv

namespace NormedSpace

section ProductAndLpInfty

/-- **Finite `ℓ_∞`-product stability of `λ`-injectivity.** If `X i` is `lam`-injective for every
`i : ι` (`[Fintype ι]`) and `0 ≤ lam`, then `PiLp ∞ X` is `lam`-injective. -/
theorem IsBanachInjective.piLp_infty {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {ι : Type w} [Fintype ι] {X : ι → Type (max v w)} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace 𝕜 (X i)] {lam : ℝ} (hlam : 0 ≤ lam)
    (hX : ∀ i, IsBanachInjective 𝕜 lam (X i)) :
    IsBanachInjective 𝕜 lam (PiLp ∞ X) := by
  intro Z _ _ _ E T
  let π : ∀ i, PiLp ∞ X →L[𝕜] X i := fun i ↦ PiLp.proj ∞ X i
  choose g hg hgnorm using fun i ↦ hX i Z E ((π i).comp T)
  have hg_le : ∀ i, ‖g i‖ ≤ lam * ‖T‖ := by
    intro i
    refine (hgnorm i).trans (mul_le_mul_of_nonneg_left ?_ hlam)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun e ↦ ?_
    exact (PiLp.norm_apply_le (T e) i).trans (T.le_opNorm e)
  let T'_lin : Z →ₗ[𝕜] PiLp ∞ X :=
    (WithLp.linearEquiv ∞ 𝕜 (∀ i, X i)).symm.toLinearMap.comp
      (LinearMap.pi fun i ↦ (g i).toLinearMap)
  have hbound : ∀ z : Z, ‖T'_lin z‖ ≤ (lam * ‖T‖) * ‖z‖ := by
    intro z
    rw [PiLp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [mul_nonneg (mul_nonneg hlam (norm_nonneg T)) (norm_nonneg z)]
    · refine ciSup_le fun i ↦ ?_
      change ‖g i z‖ ≤ (lam * ‖T‖) * ‖z‖
      exact ((g i).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg z))
  let T' : Z →L[𝕜] PiLp ∞ X :=
    T'_lin.mkContinuous (lam * ‖T‖) hbound
  refine ⟨T', fun e ↦ ?_, LinearMap.mkContinuous_norm_le _ (mul_nonneg hlam (norm_nonneg T)) _⟩
  ext i
  change g i e = T e i
  exact hg i e

/-- Specialization of `NormedSpace.IsBanachInjective.piLp_infty` to `1`-injectivity (`lam = 1`). -/
theorem isBanachInjective_one_piLp_infty {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {ι : Type w} [Fintype ι] {X : ι → Type (max v w)} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace 𝕜 (X i)] (hX : ∀ i, IsBanachInjective 𝕜 1 (X i)) :
    IsBanachInjective 𝕜 1 (PiLp ∞ X) :=
  IsBanachInjective.piLp_infty zero_le_one hX

/-- **Coordinatewise Hahn–Banach metric extension into `ℓ_∞(ι, 𝕜)`.** Over `𝕜 ∈ {ℝ, ℂ}`, every
continuous `𝕜`-linear operator `T : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞` defined on a subspace `E` of an
arbitrary seminormed `𝕜`-space `Z` extends to `T' : Z →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞` with exact norm
preservation `‖T'‖ = ‖T‖`. -/
theorem exists_extension_lp_infty_norm_eq {𝕜 : Type u} [RCLike 𝕜] {ι : Type*} {Z : Type*}
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] (E : Submodule 𝕜 Z)
    (T : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞) :
    ∃ T' : Z →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞, (∀ e : E, T' e = T e) ∧ ‖T'‖ = ‖T‖ := by
  let evalCLM : ι → StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ f i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun f ↦ by
        rw [one_mul]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero f i)
  choose g hg hgnorm using fun i ↦ exists_extension_norm_eq E ((evalCLM i).comp T)
  have hg_le : ∀ i, ‖g i‖ ≤ ‖T‖ := by
    intro i
    rw [hgnorm i]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun e ↦ ?_
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (T e) i).trans (T.le_opNorm e)
  have hmem : ∀ z : Z, Memℓp (fun i ↦ g i z) ∞ := fun z ↦
    lp.memℓp_infty_of_forall_le (‖T‖ * ‖z‖) fun i ↦
      ((g i).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg z))
  let T'_lin : Z →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) ∞ :=
    { toFun := fun z ↦ ⟨fun i ↦ g i z, hmem z⟩
      map_add' := fun x y ↦ by ext i; exact map_add (g i) x y
      map_smul' := fun c x ↦ by ext i; exact map_smul (g i) c x }
  have hbound : ∀ z : Z, ‖T'_lin z‖ ≤ ‖T‖ * ‖z‖ := by
    intro z
    refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg T) (norm_nonneg z)) fun i ↦ ?_
    change ‖g i z‖ ≤ ‖T‖ * ‖z‖
    exact ((g i).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hg_le i) (norm_nonneg z))
  let T' : Z →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞ := T'_lin.mkContinuous ‖T‖ hbound
  have hT'_ext : ∀ e : E, T' e = T e := by
    intro e
    ext i
    change g i e = T e i
    exact hg i e
  refine ⟨T', hT'_ext, le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T') fun e ↦ ?_
  rw [← hT'_ext e]
  exact T'.le_opNorm e

/-- **`1`-injectivity of `ℓ_∞(ι, 𝕜)`.** Over `𝕜 ∈ {ℝ, ℂ}`, `lp (fun _ : ι ↦ 𝕜) ∞` is `1`-injective
for every index type `ι : Type v`. -/
theorem isBanachInjective_lp_infty {𝕜 : Type u} [RCLike 𝕜] (ι : Type v) :
    IsBanachInjective 𝕜 1 (lp (fun _ : ι ↦ 𝕜) ∞) := by
  intro Z _ _ _ E T
  obtain ⟨T', hT', hnorm⟩ := exists_extension_lp_infty_norm_eq E T
  exact ⟨T', hT', by rw [one_mul, hnorm]⟩

/-- **`1`-injectivity of the base scalar field `𝕜 ∈ {ℝ, ℂ}`.** -/
theorem isBanachInjective_self (𝕜 : Type u) [RCLike 𝕜] : IsBanachInjective 𝕜 1 𝕜 := by
  intro Z _ _ _ E T
  obtain ⟨T', hT', hnorm⟩ := exists_extension_norm_eq E T
  exact ⟨T', hT', by rw [one_mul, hnorm]⟩

end ProductAndLpInfty

section IsometricallySquare

/-- Canonical `𝕜`-linear isometric equivalence between `WithLp ∞ (X × Y)` and the standard maximum
product `X × Y` of seminormed `𝕜`-modules. -/
noncomputable def withLpInftyProdEquiv (𝕜 : Type*) (X Y : Type*) [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y] [Module 𝕜 Y] :
    WithLp ∞ (X × Y) ≃ₗᵢ[𝕜] X × Y where
  toLinearEquiv := WithLp.linearEquiv ∞ 𝕜 (X × Y)
  norm_map' := WithLp.prod_norm_ofLp

/-- Defining formula for `NormedSpace.withLpInftyProdEquiv`. -/
theorem withLpInftyProdEquiv_def (𝕜 : Type*) (X Y : Type*) [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y] [Module 𝕜 Y] :
    (withLpInftyProdEquiv 𝕜 X Y).toLinearEquiv = WithLp.linearEquiv ∞ 𝕜 (X × Y) :=
  (rfl)

@[simp, grind =]
theorem withLpInftyProdEquiv_apply {𝕜 : Type*} {X Y : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (p : WithLp ∞ (X × Y)) :
    withLpInftyProdEquiv 𝕜 X Y p = WithLp.ofLp p :=
  (rfl)

@[simp, grind =]
theorem withLpInftyProdEquiv_symm_apply {𝕜 : Type*} {X Y : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y] [Module 𝕜 Y]
    (p : X × Y) :
    (withLpInftyProdEquiv 𝕜 X Y).symm p = WithLp.toLp ∞ p :=
  (rfl)

/-- A seminormed `𝕜`-module `X` is **isometrically square** if it is linearly isometric to its
`ℓ_∞`-direct square `WithLp ∞ (X × X)`. -/
def IsIsometricallySquare (𝕜 : Type u) (X : Type v) [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] : Prop :=
  Nonempty (X ≃ₗᵢ[𝕜] WithLp ∞ (X × X))

/-- Defining formula for `NormedSpace.IsIsometricallySquare`. -/
theorem isIsometricallySquare_def (𝕜 : Type u) (X : Type v) [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] :
    IsIsometricallySquare 𝕜 X = Nonempty (X ≃ₗᵢ[𝕜] WithLp ∞ (X × X)) :=
  (rfl)

@[simp, grind =]
theorem isIsometricallySquare_iff {𝕜 : Type u} {X : Type v} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] :
    IsIsometricallySquare 𝕜 X ↔ Nonempty (X ≃ₗᵢ[𝕜] WithLp ∞ (X × X)) :=
  Iff.rfl

/-- Characterization of `NormedSpace.IsIsometricallySquare` via the standard maximum-norm product
`X × X`. -/
theorem isIsometricallySquare_iff_prod {𝕜 : Type u} {X : Type v} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] :
    IsIsometricallySquare 𝕜 X ↔ Nonempty (X ≃ₗᵢ[𝕜] X × X) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.trans (withLpInftyProdEquiv 𝕜 X X)⟩,
    fun ⟨e⟩ ↦ ⟨e.trans (withLpInftyProdEquiv 𝕜 X X).symm⟩⟩

/-- **Isometric squareness of `ℓ_∞(ℕ, E)`.** For every normed `𝕜`-space `E`, the sequence space
`lp (fun _ : ℕ ↦ E) ∞` is linearly isometric to its `ℓ_∞`-square via the parity splitting
`ℕ ≃ ℕ ⊕ ℕ`. -/
theorem isIsometricallySquare_lp_infty_nat {𝕜 : Type*} [NormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsIsometricallySquare 𝕜 (lp (fun _ : ℕ ↦ E) ∞) := by
  rw [isIsometricallySquare_iff_prod]
  exact ⟨(lp.inftyCongr (𝕜 := 𝕜) (E := E) Equiv.natSumNatEquivNat.symm).trans
    (lp.inftySumEquivProd (𝕜 := 𝕜) (E := E) ℕ ℕ)⟩

end IsometricallySquare

end NormedSpace

namespace LinearIsometryEquiv

/-- Linear isometric invariance of `NormedSpace.IsIsometricallySquare`. -/
theorem isIsometricallySquare_iff {𝕜 : Type u} {X Y : Type*}
    [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsIsometricallySquare 𝕜 X ↔ NormedSpace.IsIsometricallySquare 𝕜 Y := by
  rw [NormedSpace.isIsometricallySquare_iff_prod, NormedSpace.isIsometricallySquare_iff_prod]
  let eProd : X × X ≃ₗᵢ[𝕜] Y × Y :=
    { toLinearEquiv := e.toLinearEquiv.prodCongr e.toLinearEquiv
      norm_map' := fun p ↦ by simp [Prod.norm_def] }
  exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans (f.trans eProd)⟩,
    fun ⟨g⟩ ↦ ⟨e.trans (g.trans eProd.symm)⟩⟩

end LinearIsometryEquiv

namespace Submodule

section Complemented

/-- A `𝕜`-linear subspace `M` of a seminormed `𝕜`-space `X` is **`λ`-complemented** in `X` if there
exists a continuous `𝕜`-linear retraction `P : X →L[𝕜] M` (`P y = y` for all `y : M`) with operator
norm `‖P‖ ≤ lam`. -/
def IsLambdaComplemented {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) (lam : ℝ) : Prop :=
  ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ ≤ lam

/-- Defining formula for `Submodule.IsLambdaComplemented`. -/
theorem isLambdaComplemented_def {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) (lam : ℝ) :
    M.IsLambdaComplemented lam = ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ ≤ lam :=
  (rfl)

@[simp, grind =]
theorem isLambdaComplemented_iff {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {M : Submodule 𝕜 X} {lam : ℝ} :
    M.IsLambdaComplemented lam ↔ ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ ≤ lam :=
  Iff.rfl

/-- Monotonicity of `Submodule.IsLambdaComplemented` in the bound `lam`. -/
theorem IsLambdaComplemented.mono {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {M : Submodule 𝕜 X} {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) (hM : M.IsLambdaComplemented lam₁) :
    M.IsLambdaComplemented lam₂ := by
  obtain ⟨P, hP, hnorm⟩ := hM
  exact ⟨P, hP, hnorm.trans h⟩

/-- Any `lam`-complemented subspace `M ⊆ X` has relative projection constant at most
`ENNReal.ofReal lam`. -/
theorem IsLambdaComplemented.relativeProjectionConstant_le {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} {lam : ℝ} (hM : M.IsLambdaComplemented lam) :
    M.relativeProjectionConstant ≤ ENNReal.ofReal lam := by
  obtain ⟨P, hP, hnorm⟩ := hM
  refine (M.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- A `𝕜`-linear subspace `M ⊆ X` is **`1`-complemented** (contractive-complemented) if it is
`1`-complemented in the sense of `Submodule.IsLambdaComplemented`. -/
def IsContractiveComplemented {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) : Prop :=
  M.IsLambdaComplemented 1

/-- Defining formula for `Submodule.IsContractiveComplemented`. -/
theorem isContractiveComplemented_def {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) :
    M.IsContractiveComplemented = M.IsLambdaComplemented 1 :=
  (rfl)

@[simp, grind =]
theorem isContractiveComplemented_iff {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {M : Submodule 𝕜 X} :
    M.IsContractiveComplemented ↔ ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ ≤ 1 :=
  Iff.rfl

/-- Characterization of `Submodule.IsLambdaComplemented` via idempotent bounded endomorphisms
`Q : X →L[𝕜] X` with `LinearMap.range Q.toLinearMap = M` and `‖Q‖ ≤ lam`. -/
theorem isLambdaComplemented_iff_exists_isIdempotentElem {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} {lam : ℝ} :
    M.IsLambdaComplemented lam ↔
      ∃ Q : X →L[𝕜] X, IsIdempotentElem Q ∧ LinearMap.range Q.toLinearMap = M ∧ ‖Q‖ ≤ lam := by
  constructor
  · rintro ⟨P, hP, hnorm⟩
    let Q : X →L[𝕜] X := M.subtypeL.comp P
    have hQ_idem : IsIdempotentElem Q := by
      ext x
      change (P (P x : X) : X) = (P x : X)
      exact congrArg Subtype.val (hP (P x))
    have hQ_range : LinearMap.range Q.toLinearMap = M := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact (P x).property
      · intro y hy
        exact ⟨y, congrArg Subtype.val (hP ⟨y, hy⟩)⟩
    have hQ_norm : ‖Q‖ ≤ lam := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ ?_).trans hnorm
      exact P.le_opNorm x
    exact ⟨Q, hQ_idem, hQ_range, hQ_norm⟩
  · rintro ⟨Q, hQ_idem, hQ_range, hQ_norm⟩
    let P : X →L[𝕜] M := Q.codRestrict M fun x ↦ hQ_range ▸ LinearMap.mem_range_self Q.toLinearMap x
    have hP : ∀ y : M, P y = y := by
      rintro ⟨y, hy⟩
      rw [← hQ_range] at hy
      obtain ⟨x, rfl⟩ := hy
      apply Subtype.ext
      exact DFunLike.congr_fun hQ_idem.eq x
    have hP_norm : ‖P‖ ≤ lam := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_).trans hQ_norm
      exact Q.le_opNorm x
    exact ⟨P, hP, hP_norm⟩

/-- Characterization of `Submodule.IsContractiveComplemented` via norm-at-most-one idempotent
continuous linear endomorphisms with range `M`. -/
theorem isContractiveComplemented_iff_exists_isIdempotentElem {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} :
    M.IsContractiveComplemented ↔
      ∃ Q : X →L[𝕜] X, IsIdempotentElem Q ∧ LinearMap.range Q.toLinearMap = M ∧ ‖Q‖ ≤ 1 :=
  isLambdaComplemented_iff_exists_isIdempotentElem

/-- Every `lam`-complemented subspace of a normed `𝕜`-space is closed. -/
theorem IsLambdaComplemented.isClosed {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} {lam : ℝ} (hM : M.IsLambdaComplemented lam) :
    IsClosed (M : Set X) := by
  obtain ⟨Q, hQ_idem, rfl, _⟩ := isLambdaComplemented_iff_exists_isIdempotentElem.1 hM
  exact ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ_idem

end Complemented

section AttainmentAndBridge

/-- A subspace `M` of a seminormed `𝕜`-space `X` **attains its relative projection constant** if
there exists a continuous `𝕜`-linear retraction `P : X →L[𝕜] M` onto `M` whose extended operator
norm `‖P‖ₑ` equals `M.relativeProjectionConstant`. -/
def IsRelativeProjConstAttained {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) : Prop :=
  ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ₑ = M.relativeProjectionConstant

/-- Defining formula for `Submodule.IsRelativeProjConstAttained`. -/
theorem isRelativeProjConstAttained_def {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 X) :
    M.IsRelativeProjConstAttained =
      ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ₑ = M.relativeProjectionConstant :=
  (rfl)

@[simp, grind =]
theorem isRelativeProjConstAttained_iff {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {M : Submodule 𝕜 X} :
    M.IsRelativeProjConstAttained ↔
      ∃ P : X →L[𝕜] M, (∀ y : M, P y = y) ∧ ‖P‖ₑ = M.relativeProjectionConstant :=
  Iff.rfl

/-- The zero subspace `{0}` always attains its relative projection constant (`0`) via the zero
operator. -/
@[grind .]
theorem isRelativeProjConstAttained_bot {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (⊥ : Submodule 𝕜 X).IsRelativeProjConstAttained := by
  refine ⟨0, fun _ ↦ Subsingleton.elim _ _, ?_⟩
  rw [relativeProjectionConstant_bot, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]

/-- The full ambient space `⊤ : Submodule 𝕜 X` of a nontrivial normed space `X` attains its relative
projection constant (`1`) via the identity map. -/
@[grind .]
theorem isRelativeProjConstAttained_top {𝕜 : Type u} {X : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] :
    (⊤ : Submodule 𝕜 X).IsRelativeProjConstAttained := by
  let P : X →L[𝕜] (⊤ : Submodule 𝕜 X) :=
    (ContinuousLinearMap.id 𝕜 X).codRestrict ⊤ fun _ ↦ Submodule.mem_top
  have hP : ∀ y : (⊤ : Submodule 𝕜 X), P y = y := fun _ ↦ Subtype.ext rfl
  refine ⟨P, hP, le_antisymm ?_ (relativeProjectionConstant_le_of_retraction P hP)⟩
  rw [relativeProjectionConstant_top, ← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 <|
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact le_rfl

/-- Linear isometric invariance of `Submodule.IsRelativeProjConstAttained` under ambient linear
isometric equivalences. -/
theorem isRelativeProjConstAttained_map_linearIsometryEquiv {𝕜 : Type u} {X Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (M : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Y) :
    (M.map U.toLinearEquiv.toLinearMap).IsRelativeProjConstAttained ↔
      M.IsRelativeProjConstAttained := by
  let M' : Submodule 𝕜 Y := M.map U.toLinearEquiv.toLinearMap
  let eM : M ≃ₗᵢ[𝕜] M' :=
    { toLinearEquiv := U.toLinearEquiv.submoduleMap M
      norm_map' := fun y ↦ U.norm_map y }
  have hconst : M'.relativeProjectionConstant = M.relativeProjectionConstant :=
    M.relativeProjectionConstant_map_linearIsometryEquiv U
  constructor
  · rintro ⟨Q, hQ, hQnorm⟩
    let P : X →L[𝕜] M :=
      eM.symm.toLinearIsometry.toContinuousLinearMap.comp
        (Q.comp U.toLinearIsometry.toContinuousLinearMap)
    have hP : ∀ y : M, P y = y := by
      intro y
      have hQy : Q (U y) = eM y := hQ (eM y)
      change eM.symm (Q (U y)) = y
      rw [hQy, eM.symm_apply_apply]
    refine ⟨P, hP, le_antisymm ?_ (M.relativeProjectionConstant_le_of_retraction P hP)⟩
    have hPle : ‖P‖ ≤ ‖Q‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ by
        calc ‖P x‖ = ‖Q (U x)‖ := eM.symm.norm_map _
          _ ≤ ‖Q‖ * ‖U x‖ := Q.le_opNorm _
          _ = ‖Q‖ * ‖x‖ := by rw [U.norm_map]
    calc ‖P‖ₑ = ENNReal.ofReal ‖P‖ := (ofReal_norm P).symm
      _ ≤ ENNReal.ofReal ‖Q‖ := ENNReal.ofReal_le_ofReal hPle
      _ = ‖Q‖ₑ := ofReal_norm Q
      _ = M.relativeProjectionConstant := hQnorm.trans hconst
  · rintro ⟨P, hP, hPnorm⟩
    let Q : Y →L[𝕜] M' :=
      eM.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp U.symm.toLinearIsometry.toContinuousLinearMap)
    have hQ : ∀ z : M', Q z = z := by
      rintro ⟨_, y, hy, rfl⟩
      apply Subtype.ext
      change U (P (U.symm (U y))) = U y
      rw [U.symm_apply_apply]
      exact congrArg U (congrArg Subtype.val (hP ⟨y, hy⟩))
    refine ⟨Q, hQ, le_antisymm ?_ (M'.relativeProjectionConstant_le_of_retraction Q hQ)⟩
    have hQle : ‖Q‖ ≤ ‖P‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun y ↦ by
        calc ‖Q y‖ = ‖P (U.symm y)‖ := eM.norm_map _
          _ ≤ ‖P‖ * ‖U.symm y‖ := P.le_opNorm _
          _ = ‖P‖ * ‖y‖ := by rw [U.symm.norm_map]
    calc ‖Q‖ₑ = ENNReal.ofReal ‖Q‖ := (ofReal_norm Q).symm
      _ ≤ ENNReal.ofReal ‖P‖ := ENNReal.ofReal_le_ofReal hQle
      _ = ‖P‖ₑ := ofReal_norm P
      _ = M'.relativeProjectionConstant := hPnorm.trans hconst.symm

/-- Every subspace `M ⊆ X` that fails to attain its relative projection constant is nontrivial
(`M ≠ ⊥`). -/
theorem nontrivial_of_not_isRelativeProjConstAttained {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} (hnot : ¬ M.IsRelativeProjConstAttained) : Nontrivial M := by
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · exfalso
    refine hnot ⟨0, fun _ ↦ Subsingleton.elim _ _, ?_⟩
    refine le_antisymm ?_
      (M.relativeProjectionConstant_le_of_retraction 0 fun _ ↦ Subsingleton.elim _ _)
    rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    exact bot_le
  · exact hnt

/-- If a complemented subspace `M ⊆ X` (`M.relativeProjectionConstant ≠ ⊤`) of a normed space fails
to attain its relative projection constant, then `1 ≤ M.relativeProjectionConstant` and
`1 ≤ M.relativeProjectionConstant.toReal`. -/
theorem one_le_relativeProjectionConstant_of_not_attained {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} (hfin : M.relativeProjectionConstant ≠ ⊤)
    (hnot : ¬ M.IsRelativeProjConstAttained) :
    1 ≤ M.relativeProjectionConstant ∧ 1 ≤ M.relativeProjectionConstant.toReal := by
  have : Nontrivial M := nontrivial_of_not_isRelativeProjConstAttained hnot
  have h1 : 1 ≤ M.relativeProjectionConstant := M.one_le_relativeProjectionConstant
  exact ⟨h1, by simpa using ENNReal.toReal_mono hfin h1⟩

/-- Real-valued unit lower bound `1 ≤ M.relativeProjectionConstant.toReal` when `M` has finite
unattained relative projection constant. -/
theorem one_le_toReal_relativeProjectionConstant_of_not_attained {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} (hfin : M.relativeProjectionConstant ≠ ⊤)
    (hnot : ¬ M.IsRelativeProjConstAttained) :
    1 ≤ M.relativeProjectionConstant.toReal :=
  (one_le_relativeProjectionConstant_of_not_attained hfin hnot).2

/-- When `M` does not attain its relative projection constant, every continuous linear retraction
`P : X →L[𝕜] M` onto `M` has extended operator norm strictly greater than
`M.relativeProjectionConstant`. -/
theorem relativeProjectionConstant_lt_enorm_of_not_attained {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} (hnot : ¬ M.IsRelativeProjConstAttained)
    (P : X →L[𝕜] M) (hP : ∀ y : M, P y = y) :
    M.relativeProjectionConstant < ‖P‖ₑ :=
  lt_of_le_of_ne (M.relativeProjectionConstant_le_of_retraction P hP) fun heq ↦
    hnot ⟨P, hP, heq.symm⟩

/-- When `M` has finite unattained relative projection constant
(`M.relativeProjectionConstant ≠ ⊤`), every continuous linear retraction `P : X →L[𝕜] M` onto `M`
satisfies `M.relativeProjectionConstant.toReal < ‖P‖`. -/
theorem toReal_relativeProjectionConstant_lt_norm_of_not_attained {𝕜 : Type u} {X : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : Submodule 𝕜 X} (hfin : M.relativeProjectionConstant ≠ ⊤)
    (hnot : ¬ M.IsRelativeProjConstAttained) (P : X →L[𝕜] M) (hP : ∀ y : M, P y = y) :
    M.relativeProjectionConstant.toReal < ‖P‖ := by
  have hlt : M.relativeProjectionConstant < ‖P‖ₑ :=
    relativeProjectionConstant_lt_enorm_of_not_attained hnot P hP
  have htoReal := (ENNReal.toReal_lt_toReal hfin eNorm_ne_top).2 hlt
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg P)] at htoReal

/-- **Projection-to-injectivity bridge (upper half, `.toReal` form).** Any complemented subspace `Y`
(`Y.relativeProjectionConstant ≠ ⊤`) of a `1`-injective normed `𝕜`-space `Z : Type v` is
`(Y.relativeProjectionConstant.toReal)⁺`-injective. -/
theorem isBanachPlusInjective_of_isBanachInjective_one {𝕜 : Type u} {Z : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {Y : Submodule 𝕜 Z} (hZ : NormedSpace.IsBanachInjective 𝕜 1 Z)
    (hfin : Y.relativeProjectionConstant ≠ ⊤) :
    NormedSpace.IsBanachPlusInjective 𝕜 Y.relativeProjectionConstant.toReal Y := by
  intro ε hε W _ _ _ E T
  set c : ℝ := Y.relativeProjectionConstant.toReal
  have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
  have hlt : Y.relativeProjectionConstant < ENNReal.ofReal (c + ε) := by
    calc Y.relativeProjectionConstant = ENNReal.ofReal c := (ENNReal.ofReal_toReal hfin).symm
      _ < ENNReal.ofReal (c + ε) :=
          (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hc_nonneg hε)).2
            (lt_add_of_pos_right c hε)
  obtain ⟨P, hP, hP_lt⟩ := Y.relativeProjectionConstant_lt_iff.1 hlt
  have hP_le : ‖P‖ ≤ c + ε := by
    rw [← ofReal_norm] at hP_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hc_nonneg hε)).1 hP_lt |>.le
  let TZ : E →L[𝕜] Z := Y.subtypeL.comp T
  obtain ⟨SZ, hSZ, hSZ_norm⟩ := hZ W E TZ
  let T' : W →L[𝕜] Y := P.comp SZ
  refine ⟨T', fun e ↦ ?_, ?_⟩
  · change P (SZ e) = T e
    rw [hSZ e]
    exact hP (T e)
  · have hTZ_le : ‖TZ‖ ≤ ‖T‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun e ↦ T.le_opNorm e
    calc ‖T'‖ ≤ ‖P‖ * ‖SZ‖ := ContinuousLinearMap.opNorm_comp_le P SZ
      _ ≤ (c + ε) * (1 * ‖TZ‖) :=
          mul_le_mul hP_le hSZ_norm (norm_nonneg SZ) (add_nonneg hc_nonneg hε.le)
      _ = (c + ε) * ‖TZ‖ := by rw [one_mul]
      _ ≤ (c + ε) * ‖T‖ :=
          mul_le_mul_of_nonneg_left hTZ_le (add_nonneg hc_nonneg hε.le)

/-- **Projection-to-injectivity bridge (upper half, `ENNReal.ofReal` form).** If a subspace `Y` of a
`1`-injective normed `𝕜`-space `Z : Type v` satisfies
`Y.relativeProjectionConstant = ENNReal.ofReal a` (`0 ≤ a`), then `Y` is `a⁺`-injective. -/
theorem isBanachPlusInjective_of_eq_ofReal {𝕜 : Type u} {Z : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {Y : Submodule 𝕜 Z} {a : ℝ} (hZ : NormedSpace.IsBanachInjective 𝕜 1 Z)
    (ha : 0 ≤ a) (hY : Y.relativeProjectionConstant = ENNReal.ofReal a) :
    NormedSpace.IsBanachPlusInjective 𝕜 a Y := by
  have hfin : Y.relativeProjectionConstant ≠ ⊤ := by simp [hY]
  have htoReal : Y.relativeProjectionConstant.toReal = a := by
    rw [hY, ENNReal.toReal_ofReal ha]
  rw [← htoReal]
  exact isBanachPlusInjective_of_isBanachInjective_one hZ hfin

/-- **Projection-to-injectivity bridge (lower half, `.toReal` form).** If `Z : Type v` is a Banach
space and `Y ⊆ Z` has finite unattained relative projection constant
(`Y.relativeProjectionConstant ≠ ⊤`, `¬ Y.IsRelativeProjConstAttained`), then `Y` is not
`(Y.relativeProjectionConstant.toReal)`-injective. -/
theorem not_isBanachInjective_of_not_isRelativeProjConstAttained {𝕜 : Type u} {Z : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    {Y : Submodule 𝕜 Z} (hfin : Y.relativeProjectionConstant ≠ ⊤)
    (hnot : ¬ Y.IsRelativeProjConstAttained) :
    ¬ NormedSpace.IsBanachInjective 𝕜 Y.relativeProjectionConstant.toReal Y := by
  intro hinj
  obtain ⟨P, hP, hP_le⟩ := hinj Z Y (ContinuousLinearMap.id 𝕜 Y)
  have hnorm_id : ‖ContinuousLinearMap.id 𝕜 Y‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hP_bound : ‖P‖ ≤ Y.relativeProjectionConstant.toReal := by
    calc ‖P‖ ≤ Y.relativeProjectionConstant.toReal * ‖ContinuousLinearMap.id 𝕜 Y‖ := hP_le
      _ ≤ Y.relativeProjectionConstant.toReal * 1 :=
          mul_le_mul_of_nonneg_left hnorm_id ENNReal.toReal_nonneg
      _ = Y.relativeProjectionConstant.toReal := mul_one _
  exact not_lt_of_ge hP_bound
    (toReal_relativeProjectionConstant_lt_norm_of_not_attained hfin hnot P hP)

/-- **Projection-to-injectivity bridge (lower half, `ENNReal.ofReal` form).** If `Z : Type v` is a
Banach space and `Y ⊆ Z` satisfies `Y.relativeProjectionConstant = ENNReal.ofReal a` (`0 ≤ a`) and
`¬ Y.IsRelativeProjConstAttained`, then `Y` is not `a`-injective. -/
theorem not_isBanachInjective_of_eq_ofReal {𝕜 : Type u} {Z : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    {Y : Submodule 𝕜 Z} {a : ℝ} (ha : 0 ≤ a)
    (hY : Y.relativeProjectionConstant = ENNReal.ofReal a)
    (hnot : ¬ Y.IsRelativeProjConstAttained) :
    ¬ NormedSpace.IsBanachInjective 𝕜 a Y := by
  have hfin : Y.relativeProjectionConstant ≠ ⊤ := by simp [hY]
  have htoReal : Y.relativeProjectionConstant.toReal = a := by
    rw [hY, ENNReal.toReal_ofReal ha]
  rw [← htoReal]
  exact not_isBanachInjective_of_not_isRelativeProjConstAttained hfin hnot

/-- **Combined projection-to-injectivity bridge (`.toReal` form).** If `Z : Type v` is a
`1`-injective Banach space and `Y ⊆ Z` has finite unattained relative projection constant, then `Y`
is `(Y.relativeProjectionConstant.toReal)⁺`-injective and not
`(Y.relativeProjectionConstant.toReal)`-injective. -/
theorem isBanachPlusInjective_and_not_isBanachInjective_of_not_attained
    {𝕜 : Type u} {Z : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    {Y : Submodule 𝕜 Z} (hZ : NormedSpace.IsBanachInjective 𝕜 1 Z)
    (hfin : Y.relativeProjectionConstant ≠ ⊤)
    (hnot : ¬ Y.IsRelativeProjConstAttained) :
    NormedSpace.IsBanachPlusInjective 𝕜 Y.relativeProjectionConstant.toReal Y ∧
      ¬ NormedSpace.IsBanachInjective 𝕜 Y.relativeProjectionConstant.toReal Y :=
  ⟨isBanachPlusInjective_of_isBanachInjective_one hZ hfin,
    not_isBanachInjective_of_not_isRelativeProjConstAttained hfin hnot⟩

/-- **Combined projection-to-injectivity bridge (`ENNReal.ofReal` form).** If `Z : Type v` is a
`1`-injective Banach space and `Y ⊆ Z` satisfies `Y.relativeProjectionConstant = ENNReal.ofReal a`
(`0 ≤ a`) and `¬ Y.IsRelativeProjConstAttained`, then `Y` is `a⁺`-injective and not `a`-injective.
-/
theorem isBanachPlusInjective_and_not_isBanachInjective_of_eq_ofReal
    {𝕜 : Type u} {Z : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    {Y : Submodule 𝕜 Z} {a : ℝ} (hZ : NormedSpace.IsBanachInjective 𝕜 1 Z)
    (ha : 0 ≤ a) (hY : Y.relativeProjectionConstant = ENNReal.ofReal a)
    (hnot : ¬ Y.IsRelativeProjConstAttained) :
    NormedSpace.IsBanachPlusInjective 𝕜 a Y ∧ ¬ NormedSpace.IsBanachInjective 𝕜 a Y :=
  ⟨isBanachPlusInjective_of_eq_ofReal hZ ha hY,
    not_isBanachInjective_of_eq_ofReal ha hY hnot⟩

end AttainmentAndBridge

end Submodule

namespace NormedSpace

section ComplementationFromInjectivity

/-- **Complementation of isometric copies of `λ`-injective spaces.** If `X : Type v` is
`lam`-injective (`0 ≤ lam`), `Y : Type v` is a Banach space, and `j : X →ₗᵢ[𝕜] Y` is a linear
isometric embedding, then `LinearMap.range j.toLinearMap` is `lam`-complemented in `Y`. -/
theorem IsBanachInjective.isLambdaComplemented_range_linearIsometry
    {𝕜 : Type u} {lam : ℝ} {X Y : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (hlam : 0 ≤ lam) (hX : IsBanachInjective 𝕜 lam X)
    (j : X →ₗᵢ[𝕜] Y) :
    (LinearMap.range j.toLinearMap).IsLambdaComplemented lam := by
  let M : Submodule 𝕜 Y := LinearMap.range j.toLinearMap
  let e : X ≃ₗᵢ[𝕜] M := j.equivRange
  obtain ⟨T', hT', hT'_norm⟩ := hX Y M e.symm.toLinearIsometry.toContinuousLinearMap
  let P : Y →L[𝕜] M := e.toLinearIsometry.toContinuousLinearMap.comp T'
  refine ⟨P, fun y ↦ ?_, ?_⟩
  · change e (T' y) = y
    rw [hT' y]
    exact e.apply_symm_apply y
  · have hP_le : ‖P‖ ≤ ‖T'‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T') fun y ↦ by
        simpa [P] using T'.le_opNorm y
    refine hP_le.trans (hT'_norm.trans ?_)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left e.symm.toLinearIsometry.norm_toContinuousLinearMap_le hlam

/-- **`1`-complementation of isometric copies of `1`-injective spaces.** If `X : Type v` is
`1`-injective, `Y : Type v` is a Banach space, and `j : X →ₗᵢ[𝕜] Y` is a linear isometric embedding,
then `LinearMap.range j.toLinearMap` is `1`-complemented in `Y`. -/
theorem IsBanachInjective.isContractiveComplemented_range_linearIsometry
    {𝕜 : Type u} {X Y : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (hX : IsBanachInjective 𝕜 1 X) (j : X →ₗᵢ[𝕜] Y) :
    (LinearMap.range j.toLinearMap).IsContractiveComplemented :=
  hX.isLambdaComplemented_range_linearIsometry zero_le_one j

end ComplementationFromInjectivity

section Witnesses

/-- **Positive benchmark witness on an infinite-dimensional nontrivial Banach space:** `ℓ_∞(ℕ, ℝ)`
is `1`-injective over `ℝ`. -/
theorem isBanachInjective_lp_infty_nat_real :
    IsBanachInjective ℝ 1 (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  isBanachInjective_lp_infty ℕ

/-- **Negative benchmark witness on a nontrivial Banach space:** there exists a nontrivial real
Banach space `E` (specifically the two-dimensional zero-sum hyperplane inside `ℓ_1^3(ℝ)`) that is
not `1`-injective. -/
theorem exists_nontrivial_banach_not_isBanachInjective_one :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      Nontrivial E ∧ ¬ IsBanachInjective ℝ 1 E := by
  obtain ⟨M, hnt, hlt⟩ := exists_nontrivial_one_lt_relativeProjectionConstant
  have hcomplete : CompleteSpace M := FiniteDimensional.completeSpace ℝ M
  refine ⟨M, inferInstance, inferInstance, hcomplete, hnt, fun hinj ↦ ?_⟩
  have hrange : LinearMap.range M.subtypeₗᵢ.toLinearMap = M := M.range_subtype
  have hone : M.IsContractiveComplemented := by
    rw [← hrange]
    exact hinj.isContractiveComplemented_range_linearIsometry M.subtypeₗᵢ
  have hle : M.relativeProjectionConstant ≤ 1 := by
    simpa using hone.relativeProjectionConstant_le
  exact not_le_of_gt hlt hle

end Witnesses

end NormedSpace
