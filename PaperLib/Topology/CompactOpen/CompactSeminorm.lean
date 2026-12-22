module

public import PaperLib.Topology.Compactness.Hemicompact
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.ContinuousMap.Polynormable

import Mathlib.Topology.ContinuousMap.LocallyConvex

/-!
# Compact Supremum Seminorms, Fréchet Presentation, and Kolmogorov Non-Normability

For a topological space `X`, a normed field `𝕜`, and a seminormed `𝕜`-space `E`, every compact
subset `K : TopologicalSpace.Compacts X` induces the *compact supremum seminorm*
`PaperLib.ContinuousMap.compactSeminorm 𝕜 E K : Seminorm 𝕜 C(X, E)` given by `f ↦ ‖f.restrict K‖`.

This module develops three pillars of the locally convex theory of `C(X, E)` with the compact-open
topology:

1. **Order, lattice, and pullback calculus of `compactSeminorm`**: vanishing at `⊥`, singleton
   evaluation, pointwise bounds, closed and open ball characterizations, monotonicity, binary and
   finite suprema (`compactSeminorm_sup`, `compactSeminorm_finset_sup`), contravariant pullback
   along continuous maps (`compactSeminorm_comp`), and separation on normed targets.
2. **Locally convex seminorm generation and Fréchet presentation**: `WithSeminorms` for the full
   family `compactSeminorm 𝕜 E` on arbitrary topological spaces `X` (hence `PolynormableSpace 𝕜
   C(X, E)`), countable cofinal seminorms `exhaustionSeminorm 𝕜 E` on hemicompact spaces `X`, and
   the Fréchet presentation combining `WithSeminorms (exhaustionSeminorm 𝕜 E)`, `MetrizableSpace
   C(X, E)`, and `CompleteSpace C(X, E)` when `X` is hemicompact and compactly coherent and `E` is
   complete.
3. **Kolmogorov–Bourbaki normability and local boundedness criterion**: `IsNormableSpace 𝕜 C(X, E)`
   via `compactSeminorm 𝕜 E ⊤` when `X` is compact, the three-way equivalence on Tychonoff spaces
   `X` over `RCLike` scalars `𝕜` with nontrivial normed target `E` equating `CompactSpace X`,
   `IsNormableSpace 𝕜 C(X, E)`, and existence of a von Neumann bounded neighborhood of `0`, and
   explicit `[Nontrivial]` witnesses `C(unitInterval, ℝ)` versus `C(ℝ, ℝ)`.

## Main declarations

* `PaperLib.ContinuousMap.restrictLinearMap`: `R`-linear restriction `C(X, E) →ₗ[R] C(s, E)`.
* `PaperLib.ContinuousMap.compactSeminorm`: compact supremum seminorm `f ↦ ‖f.restrict K‖` on
  `C(X, E)`.
* `PaperLib.ContinuousMap.withSeminorms_compactSeminorm`: compact-open seminorm generation on
  arbitrary topological spaces `X` (bridging `TauCeti`'s `ContinuousMap.instPolynormableSpace`).
* `PaperLib.ContinuousMap.exhaustionCompacts`, `PaperLib.ContinuousMap.exhaustionSeminorm`,
  `PaperLib.ContinuousMap.withSeminorms_exhaustionSeminorm`,
  `PaperLib.ContinuousMap.frechet_exhaustion_package`: countable cofinal seminorms and Fréchet
  presentation over hemicompact domains.
* `PaperLib.ContinuousMap.withSeminorms_compactSeminorm_top`,
  `PaperLib.ContinuousMap.instIsNormableSpaceOfCompactSpace`,
  `PaperLib.ContinuousMap.isNormableSpace_tfae`,
  `PaperLib.ContinuousMap.isNormableSpace_iff_compactSpace`,
  `PaperLib.ContinuousMap.exists_isVonNBounded_nhds_zero_iff_compactSpace`,
  `PaperLib.ContinuousMap.not_isNormableSpace_real_real`: Kolmogorov–Bourbaki normability
  characterization and non-normability of `C(ℝ, ℝ)`.
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped NNReal unitInterval

namespace PaperLib.ContinuousMap

/-! ### Linear restriction to subsets -/

section RestrictLinearMap

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- Restriction of continuous maps to a subset `s : Set X` bundled as an `R`-linear map
`C(X, E) →ₗ[R] C(s, E)`. -/
@[expose] def restrictLinearMap (R : Type*) [Semiring R] [AddCommMonoid E] [ContinuousAdd E]
    [Module R E] [ContinuousConstSMul R E] (s : Set X) : C(X, E) →ₗ[R] C(s, E) where
  toFun f := f.restrict s
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

@[simp, grind =]
theorem restrictLinearMap_apply (R : Type*) [Semiring R] [AddCommMonoid E] [ContinuousAdd E]
    [Module R E] [ContinuousConstSMul R E] (s : Set X) (f : C(X, E)) :
    restrictLinearMap R s f = f.restrict s := rfl

end RestrictLinearMap

/-! ### Compact supremum seminorms and their lattice/pullback calculus -/

section CompactSeminorm

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- For a compact subset `K : Compacts X`, the *compact supremum seminorm*
`compactSeminorm 𝕜 E K : Seminorm 𝕜 C(X, E)` sends `f` to `‖f.restrict K‖`. -/
@[expose] noncomputable def compactSeminorm (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (K : Compacts X) : Seminorm 𝕜 C(X, E) :=
  (normSeminorm 𝕜 C(K, E)).comp (restrictLinearMap 𝕜 (K : Set X))

theorem compactSeminorm_def (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (K : Compacts X) :
    compactSeminorm 𝕜 E K =
      (normSeminorm 𝕜 C(K, E)).comp (restrictLinearMap 𝕜 (K : Set X)) := rfl

section Seminormed

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

@[simp, grind =]
theorem compactSeminorm_apply (K : Compacts X) (f : C(X, E)) :
    compactSeminorm 𝕜 E K f = ‖f.restrict (K : Set X)‖ := rfl

/-- Over the empty compact set `⊥`, `compactSeminorm 𝕜 E ⊥` vanishes identically. -/
@[simp, grind =]
theorem compactSeminorm_bot : compactSeminorm 𝕜 E (⊥ : Compacts X) = 0 := by
  ext f
  rw [compactSeminorm_apply, _root_.zero_apply]
  refine le_antisymm ?_ (norm_nonneg _)
  exact (_root_.ContinuousMap.norm_le _ le_rfl).mpr fun x ↦ False.elim x.property

/-- Over a singleton `{x} : Compacts X`, `compactSeminorm` evaluates to the pointwise norm `‖f x‖`.
-/
@[grind =]
theorem compactSeminorm_singleton (x : X) (f : C(X, E)) :
    compactSeminorm 𝕜 E ({x} : Compacts X) f = ‖f x‖ := by
  rw [compactSeminorm_apply]
  refine le_antisymm ?_ ?_
  · refine (_root_.ContinuousMap.norm_le _ (norm_nonneg (f x))).mpr fun y ↦ ?_
    have hy : (y : X) = x := y.property
    simp [hy]
  · exact (f.restrict ({x} : Set X)).norm_coe_le_norm ⟨x, Set.mem_singleton x⟩

/-- Pointwise norm bound on a compact set `K`: `‖f x‖ ≤ compactSeminorm 𝕜 E K f` for `x ∈ K`. -/
theorem norm_apply_le_compactSeminorm {K : Compacts X} (f : C(X, E)) {x : X} (hx : x ∈ K) :
    ‖f x‖ ≤ compactSeminorm 𝕜 E K f :=
  (f.restrict (K : Set X)).norm_coe_le_norm ⟨x, hx⟩

/-- Closed-ball characterization of `compactSeminorm` for `0 ≤ C`. -/
theorem compactSeminorm_le_iff {K : Compacts X} {f : C(X, E)} {C : ℝ} (hC : 0 ≤ C) :
    compactSeminorm 𝕜 E K f ≤ C ↔ ∀ x ∈ K, ‖f x‖ ≤ C := by
  rw [compactSeminorm_apply, _root_.ContinuousMap.norm_le _ hC]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h ⟨x, hx⟩ ↦ h x hx⟩

/-- Strict-inequality characterization of `compactSeminorm` for `0 < r` (valid even when `K = ⊥`).
-/
theorem compactSeminorm_lt_iff {K : Compacts X} {f : C(X, E)} {r : ℝ} (hr : 0 < r) :
    compactSeminorm 𝕜 E K f < r ↔ ∀ x ∈ K, ‖f x‖ < r := by
  rw [compactSeminorm_apply, _root_.ContinuousMap.norm_lt_iff _ hr]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h ⟨x, hx⟩ ↦ h x hx⟩

/-- For `0 < r`, the open `r`-ball of `compactSeminorm 𝕜 E K` around `0` is the compact-open
subbasic set `{f : C(X, E) | MapsTo f K (Metric.ball 0 r)}`. -/
theorem compactSeminorm_ball_zero_eq (K : Compacts X) {r : ℝ} (hr : 0 < r) :
    (compactSeminorm 𝕜 E K).ball 0 r = {f : C(X, E) | MapsTo f (K : Set X) (Metric.ball 0 r)} := by
  ext f
  simp only [Seminorm.mem_ball_zero, compactSeminorm_lt_iff hr, mem_ofPred_eq, MapsTo,
    SetLike.mem_coe, Metric.mem_ball, dist_zero_right]

/-- `compactSeminorm` is monotone in the compact set `K`. -/
theorem compactSeminorm_mono {K₁ K₂ : Compacts X} (h : K₁ ≤ K₂) :
    compactSeminorm 𝕜 E K₁ ≤ compactSeminorm 𝕜 E K₂ :=
  fun f ↦ f.norm_restrict_mono_set h

/-- Binary union law:
`compactSeminorm 𝕜 E (K₁ ⊔ K₂) = compactSeminorm 𝕜 E K₁ ⊔ compactSeminorm 𝕜 E K₂`.
-/
@[simp, grind =]
theorem compactSeminorm_sup (K₁ K₂ : Compacts X) :
    compactSeminorm 𝕜 E (K₁ ⊔ K₂) = compactSeminorm 𝕜 E K₁ ⊔ compactSeminorm 𝕜 E K₂ := by
  ext f
  simp only [Seminorm.sup_apply]
  refine le_antisymm ?_ (max_le (compactSeminorm_mono le_sup_left f)
    (compactSeminorm_mono le_sup_right f))
  rw [compactSeminorm_le_iff (le_max_of_le_left (apply_nonneg _ f))]
  rintro x (hx | hx)
  · exact (norm_apply_le_compactSeminorm f hx).trans (le_max_left _ _)
  · exact (norm_apply_le_compactSeminorm f hx).trans (le_max_right _ _)

/-- Finite supremum law: `compactSeminorm` commutes with `Finset.sup` on `Compacts X`. -/
theorem compactSeminorm_finset_sup {ι : Type*} (s : Finset ι) (K : ι → Compacts X) :
    compactSeminorm 𝕜 E (s.sup K) = s.sup (fun i ↦ compactSeminorm 𝕜 E (K i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty, compactSeminorm_bot]
    rfl
  | insert i s _hi ih => rw [Finset.sup_insert, Finset.sup_insert, compactSeminorm_sup, ih]

/-- Contravariant pullback identity: `compactSeminorm 𝕜 E K (f.comp φ)` equals
`compactSeminorm 𝕜 E (K.map φ φ.continuous) f`. -/
theorem compactSeminorm_comp (φ : C(X', X)) (K : Compacts X') (f : C(X, E)) :
    compactSeminorm 𝕜 E K (f.comp φ) = compactSeminorm 𝕜 E (K.map φ φ.continuous) f := by
  refine le_antisymm ?_ ?_
  · rw [compactSeminorm_le_iff (apply_nonneg _ f)]
    intro x hx
    exact norm_apply_le_compactSeminorm f (x := φ x) ⟨x, hx, rfl⟩
  · rw [compactSeminorm_le_iff (apply_nonneg _ (f.comp φ))]
    rintro y ⟨x, hx, rfl⟩
    exact norm_apply_le_compactSeminorm (f.comp φ) hx

end Seminormed

/-- Over a normed space `E`, the family `compactSeminorm 𝕜 E` separates points of `C(X, E)`. -/
theorem eq_zero_iff_forall_compactSeminorm_eq_zero {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : C(X, E)} :
    f = 0 ↔ ∀ K : Compacts X, compactSeminorm 𝕜 E K f = 0 := by
  refine ⟨by rintro rfl K; exact map_zero _, fun h ↦ ?_⟩
  ext x
  have hx := h ({x} : Compacts X)
  rw [compactSeminorm_singleton, norm_eq_zero] at hx
  exact hx

end CompactSeminorm

/-! ### `WithSeminorms` generation, polynormability, and hemicompact exhaustion seminorms -/

section WithSeminorms

variable {X : Type*} [TopologicalSpace X]

/-- For every topological space `X`, normed field `𝕜`, and seminormed `𝕜`-space `E`, the family
`compactSeminorm 𝕜 E : Compacts X → Seminorm 𝕜 C(X, E)` generates the compact-open topology on
`C(X, E)`. -/
theorem withSeminorms_compactSeminorm (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    WithSeminorms (compactSeminorm 𝕜 E : SeminormFamily 𝕜 C(X, E) (Compacts X)) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf,
    _root_.ContinuousMap.nhds_compactOpen_eq_iInf_nhds_induced]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun K ↦ (iInf₂_le (K : Set X) K.isCompact).trans ?_
    have h0 : (0 : C(X, E)).restrict (K : Set X) = 0 := rfl
    have hc : Filter.comap (compactSeminorm 𝕜 E K) (𝓝 0) =
        Filter.comap (_root_.ContinuousMap.restrict (K : Set X))
          (Filter.comap (norm : C(K, E) → ℝ) (𝓝 0)) := by
      rw [Filter.comap_comap]
      rfl
    rw [h0, hc, comap_norm_nhds_zero (E := C(K, E))]
  · refine le_iInf₂ fun s hs ↦ ?_
    let K : Compacts X := ⟨s, hs⟩
    refine (iInf_le _ K).trans ?_
    have h0 : (0 : C(X, E)).restrict (K : Set X) = 0 := rfl
    have hc : Filter.comap (compactSeminorm 𝕜 E K) (𝓝 0) =
        Filter.comap (_root_.ContinuousMap.restrict (K : Set X))
          (Filter.comap (norm : C(K, E) → ℝ) (𝓝 0)) := by
      rw [Filter.comap_comap]
      rfl
    rw [hc, comap_norm_nhds_zero (E := C(K, E)), ← h0]
    rfl

/-- Every `compactSeminorm 𝕜 E K` is continuous on `C(X, E)`. -/
@[fun_prop]
theorem continuous_compactSeminorm (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (K : Compacts X) :
    Continuous (compactSeminorm 𝕜 E K) :=
  (withSeminorms_compactSeminorm 𝕜 E).continuous_seminorm K

/-- Over a nontrivially normed field `𝕜`, a subset `S ⊆ C(X, E)` is von Neumann bounded if and only
if every compact supremum seminorm `compactSeminorm 𝕜 E K` is bounded on `S`. -/
theorem isVonNBounded_iff_forall_compactSeminorm_bounded {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set C(X, E)} :
    Bornology.IsVonNBounded 𝕜 S ↔
      ∀ K : Compacts X, ∃ r > 0, ∀ f ∈ S, compactSeminorm 𝕜 E K f < r :=
  (withSeminorms_compactSeminorm (X := X) 𝕜 E).isVonNBounded_iff_seminorm_bounded

section Hemicompact

variable [HemicompactSpace X]

variable (X) in
/-- Bundled monotone cofinal sequence of `Compacts X` in a hemicompact space `X`. -/
@[expose] noncomputable def exhaustionCompacts (n : ℕ) : Compacts X :=
  ⟨compactCofinalSeq X n, isCompact_compactCofinalSeq X n⟩

theorem exhaustionCompacts_def (n : ℕ) :
    exhaustionCompacts X n = ⟨compactCofinalSeq X n, isCompact_compactCofinalSeq X n⟩ := rfl

@[simp, grind =]
theorem coe_exhaustionCompacts (n : ℕ) :
    (exhaustionCompacts X n : Set X) = compactCofinalSeq X n := rfl

/-- The bundled cofinal compact exhaustion `exhaustionCompacts X` is monotone in `n : ℕ`. -/
theorem monotone_exhaustionCompacts : Monotone (exhaustionCompacts X) :=
  fun _ _ hmn ↦ monotone_compactCofinalSeq X hmn

/-- Countable sequence of exhaustion seminorms `p^{(n)} = p_{K_n}` on `C(X, E)` over a hemicompact
space `X`. -/
@[expose] noncomputable def exhaustionSeminorm (𝕜 E : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) : Seminorm 𝕜 C(X, E) :=
  compactSeminorm 𝕜 E (exhaustionCompacts X n)

theorem exhaustionSeminorm_def (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (n : ℕ) :
    exhaustionSeminorm 𝕜 E (X := X) n = compactSeminorm 𝕜 E (exhaustionCompacts X n) := rfl

@[simp, grind =]
theorem exhaustionSeminorm_apply (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (n : ℕ) (f : C(X, E)) :
    exhaustionSeminorm 𝕜 E (X := X) n f = ‖f.restrict (exhaustionCompacts X n : Set X)‖ := rfl

/-- The sequence `exhaustionSeminorm 𝕜 E` is monotone in `n : ℕ`. -/
theorem monotone_exhaustionSeminorm (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Monotone (exhaustionSeminorm 𝕜 E (X := X)) :=
  fun _ _ hmn ↦ compactSeminorm_mono (monotone_exhaustionCompacts hmn)

/-- Over a hemicompact space `X`, the countable seminorm family `exhaustionSeminorm 𝕜 E` generates
the compact-open topology on `C(X, E)`. -/
theorem withSeminorms_exhaustionSeminorm (𝕜 E : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    WithSeminorms (exhaustionSeminorm 𝕜 E : SeminormFamily 𝕜 C(X, E) ℕ) := by
  have hfull := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf
    (compactSeminorm 𝕜 E : SeminormFamily 𝕜 C(X, E) (Compacts X))).mp
      (withSeminorms_compactSeminorm 𝕜 E)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, hfull]
  refine le_antisymm (le_iInf fun n ↦ iInf_le _ (exhaustionCompacts X n)) ?_
  refine le_iInf fun K ↦ ?_
  obtain ⟨n, hn⟩ := exists_subset_compactCofinalSeq K.isCompact
  have hle : compactSeminorm 𝕜 E K ≤ exhaustionSeminorm 𝕜 E n := compactSeminorm_mono hn
  refine (iInf_le _ n).trans ?_
  refine ((Metric.nhds_basis_ball.comap _).le_basis_iff (Metric.nhds_basis_ball.comap _)).mpr ?_
  intro r hr
  refine ⟨r, hr, fun f hf ↦ ?_⟩
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right,
    Real.norm_of_nonneg (apply_nonneg _ f)] at hf ⊢
  exact (hle f).trans_lt hf

/-- **Fréchet presentation of `C(X, E)`**: when `X` is hemicompact and compactly coherent and `E`
is a Banach space over `𝕜`, `C(X, E)` has topology generated by the countable seminorm sequence
`exhaustionSeminorm 𝕜 E`, is metrizable, and is complete. -/
theorem frechet_exhaustion_package (𝕜 E : Type*) [CompactlyCoherentSpace X] [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    WithSeminorms (exhaustionSeminorm 𝕜 E : SeminormFamily 𝕜 C(X, E) ℕ) ∧
      MetrizableSpace C(X, E) ∧ CompleteSpace C(X, E) :=
  ⟨withSeminorms_exhaustionSeminorm 𝕜 E, inferInstance, inferInstance⟩

end Hemicompact

end WithSeminorms

/-! ### Kolmogorov–Bourbaki normability and local boundedness criterion -/

section Normability

/-- Over a compact space `X`, the single supremum seminorm `compactSeminorm 𝕜 E ⊤` generates the
compact-open topology on `C(X, E)`. -/
theorem withSeminorms_compactSeminorm_top (X 𝕜 E : Type*) [TopologicalSpace X] [CompactSpace X]
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    WithSeminorms (fun _ : Unit ↦ compactSeminorm 𝕜 E (⊤ : Compacts X)) := by
  have hfull := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf
    (compactSeminorm 𝕜 E : SeminormFamily 𝕜 C(X, E) (Compacts X))).mp
      (withSeminorms_compactSeminorm 𝕜 E)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, hfull]
  refine le_antisymm (iInf_le _ ⊤) ?_
  refine le_iInf fun K ↦ ?_
  have hle : compactSeminorm 𝕜 E K ≤ compactSeminorm 𝕜 E ⊤ := compactSeminorm_mono le_top
  refine ((Metric.nhds_basis_ball.comap _).le_basis_iff (Metric.nhds_basis_ball.comap _)).mpr ?_
  intro r hr
  refine ⟨r, hr, fun f hf ↦ ?_⟩
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right,
    Real.norm_of_nonneg (apply_nonneg _ f)] at hf ⊢
  exact (hle f).trans_lt hf

/-- Over a compact space `X`, `C(X, E)` is normable over `𝕜`. -/
scoped instance (priority := 100) instIsNormableSpaceOfCompactSpace {X 𝕜 E : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    IsNormableSpace 𝕜 C(X, E) :=
  ⟨⟨compactSeminorm 𝕜 E ⊤, withSeminorms_compactSeminorm_top X 𝕜 E⟩⟩

section Tychonoff

variable {X 𝕜 E : Type*} [TopologicalSpace X] [T35Space X] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- **Kolmogorov–Bourbaki local boundedness obstruction**: if `X` is a Tychonoff space, `𝕜` is
`RCLike`, `E` is a nontrivial normed `𝕜`-space, and `0 ∈ C(X, E)` admits a von Neumann bounded
neighborhood, then `X` is compact. -/
theorem compactSpace_of_exists_isVonNBounded_nhds_zero
    (h : ∃ U ∈ 𝓝 (0 : C(X, E)), Bornology.IsVonNBounded 𝕜 U) :
    CompactSpace X := by
  obtain ⟨U, hU, hUbdd⟩ := h
  rw [(withSeminorms_compactSeminorm (X := X) 𝕜 E).mem_nhds_iff] at hU
  obtain ⟨s, r, hr, hsrU⟩ := hU
  let K : Compacts X := s.sup id
  have hKU : (compactSeminorm 𝕜 E K).ball 0 r ⊆ U := by
    intro f hf
    apply hsrU
    rw [Seminorm.mem_ball_zero] at hf ⊢
    have hsup : compactSeminorm 𝕜 E K = s.sup (compactSeminorm 𝕜 E) :=
      compactSeminorm_finset_sup s id
    rwa [← hsup]
  by_contra hnc
  rw [← isCompact_univ_iff] at hnc
  have hK_ne : (K : Set X) ≠ Set.univ := fun heq ↦ hnc (heq ▸ K.isCompact)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ (K : Set X) := by
    by_contra hall
    push Not at hall
    exact hK_ne (Set.eq_univ_of_forall hall)
  obtain ⟨u, huc, hux₀, huK⟩ :=
    CompletelyRegularSpace.completely_regular x₀ (K : Set X) K.isCompact.isClosed hx₀
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let g : C(X, E) :=
    { toFun := fun x ↦ (algebraMap ℝ 𝕜 (1 - (u x : ℝ))) • v
      continuous_toFun :=
        (RCLike.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtypeVal.comp huc))).smul continuous_const }
  have hgK : compactSeminorm 𝕜 E K g = 0 := by
    refine le_antisymm ?_ (apply_nonneg _ g)
    rw [compactSeminorm_le_iff le_rfl]
    intro x hx
    have hux : (u x : ℝ) = 1 := congrArg Subtype.val (huK hx)
    simp [g, hux]
  have hgx₀ : ‖g x₀‖ = ‖v‖ := by
    have hux : (u x₀ : ℝ) = 0 := congrArg Subtype.val hux₀
    simp [g, hux]
  rw [isVonNBounded_iff_forall_compactSeminorm_bounded] at hUbdd
  obtain ⟨R, _hRpos, hR⟩ := hUbdd ({x₀} : Compacts X)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (R / ‖v‖)
  have hcgU : c • g ∈ U := by
    apply hKU
    rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hgK, mul_zero]
    exact hr
  have hcgR := hR (c • g) hcgU
  rw [map_smul_eq_mul, compactSeminorm_singleton, hgx₀] at hcgR
  have hle : R < ‖c‖ * ‖v‖ := (div_lt_iff₀ hv_pos).mp hc
  exact lt_irrefl R (hle.trans hcgR)

variable (X 𝕜 E) in
/-- **Kolmogorov–Bourbaki three-way normability equivalence** for `C(X, E)` over a Tychonoff space
`X`, `RCLike` scalar field `𝕜`, and nontrivial normed `𝕜`-space `E`. -/
theorem isNormableSpace_tfae :
    List.TFAE [
      CompactSpace X,
      IsNormableSpace 𝕜 C(X, E),
      ∃ U ∈ 𝓝 (0 : C(X, E)), Bornology.IsVonNBounded 𝕜 U] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun ⟨⟨p, hp⟩⟩ ↦ by
    obtain ⟨hmem, hbdd⟩ := withSeminorms_iff_mem_nhds_isVonNBounded.mp hp
    exact ⟨p.ball 0 1, hmem, hbdd⟩
  tfae_have 3 → 1 := compactSpace_of_exists_isVonNBounded_nhds_zero
  tfae_finish

/-- Over a Tychonoff space `X`, `RCLike` field `𝕜`, and nontrivial normed `𝕜`-space `E`,
`C(X, E)` is normable over `𝕜` if and only if `X` is compact. -/
theorem isNormableSpace_iff_compactSpace :
    IsNormableSpace 𝕜 C(X, E) ↔ CompactSpace X :=
  (isNormableSpace_tfae X 𝕜 E).out 2 1

/-- Over a Tychonoff space `X`, `RCLike` field `𝕜`, and nontrivial normed `𝕜`-space `E`,
`0 ∈ C(X, E)` admits a von Neumann bounded neighborhood if and only if `X` is compact. -/
theorem exists_isVonNBounded_nhds_zero_iff_compactSpace :
    (∃ U ∈ 𝓝 (0 : C(X, E)), Bornology.IsVonNBounded 𝕜 U) ↔ CompactSpace X :=
  (isNormableSpace_tfae X 𝕜 E).out 3 1

end Tychonoff

/-! ### Explicit `[Nontrivial]` witnesses -/

/-- `C(I, ℝ)` over the compact unit interval `I = [0, 1]` is nontrivial and normable over `ℝ`. -/
theorem isNormableSpace_unitInterval_real : IsNormableSpace ℝ C(I, ℝ) := inferInstance

/-- `C(ℝ, ℝ)` with the compact-open topology is not normable over `ℝ`. -/
theorem not_isNormableSpace_real_real : ¬ IsNormableSpace ℝ C(ℝ, ℝ) := by
  rw [isNormableSpace_iff_compactSpace]
  exact not_compactSpace_iff.mpr inferInstance

/-- `0 ∈ C(ℝ, ℝ)` admits no von Neumann bounded neighborhood in the compact-open topology. -/
theorem not_exists_isVonNBounded_nhds_zero_real_real :
    ¬ ∃ U ∈ 𝓝 (0 : C(ℝ, ℝ)), Bornology.IsVonNBounded ℝ U := by
  rw [exists_isVonNBounded_nhds_zero_iff_compactSpace]
  exact not_compactSpace_iff.mpr inferInstance

end Normability

end PaperLib.ContinuousMap
