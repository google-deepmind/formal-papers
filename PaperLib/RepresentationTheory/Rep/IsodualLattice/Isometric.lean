module

public import TauCeti.Algebra.Module.ZLattice.Level

/-!
# Isometric Equivalence and Isoduality of Euclidean Lattices

For `ℤ`-submodules `L ⊆ E` and `M ⊆ F` of real inner product spaces, `L` and `M` are *isometric*
(`PaperLib.ZLattice.IsIsometric L M`) if some linear isometry equivalence `e: E ≃ₗᵢ[ℝ] F` pulls
`M` back to `L` via `ZLattice.comap ℝ M e.toLinearEquiv.toLinearMap = L` (equivalently, maps `L`
onto `M`). A `ℤ`-submodule `L ⊆ E` is *isodual* (`PaperLib.ZLattice.IsIsodual L`) if it is
isometric to its dual lattice `ZLattice.dual L`.

We establish that `PaperLib.ZLattice.IsIsometric` is an equivalence relation compatible with
pullbacks, duality, orthogonal direct sums, and real scaling, and that it preserves discreteness,
full rank, ambient dimension, integrality, evenness, unimodularity, level, discriminant group
isomorphism type, covolume, and determinant. As a consequence, every full isodual lattice in a
finite-dimensional real inner product space has covolume `1` and determinant `1`, and a full
lattice is unimodular if and only if it is both integral and isodual. In dimension `1`, every
linear isometry equivalence is `±id`, so isoduality and unimodularity coincide for arbitrary
`ℤ`-submodules; in dimension `2`, orthogonal sums `cℤ ⊕ c⁻¹ℤ` (`|c| ≠ 1`, `c ≠ 0`) provide
explicit non-integral (hence non-unimodular) full isodual lattices.

## Main declarations

* `PaperLib.ZLattice.IsIsometric`: isometric equivalence of `ℤ`-submodules of real inner product
  spaces.
* `PaperLib.ZLattice.IsIsodual`: isoduality predicate `IsIsometric L (dual L)`.
* `PaperLib.ZLattice.IsIsodual.covolume_eq_one`, `PaperLib.ZLattice.IsIsodual.det_eq_one`: every
  full isodual lattice in finite dimension has covolume `1` and determinant `1`.
* `PaperLib.ZLattice.isUnimodular_iff_isIntegral_and_isIsodual`: unimodularity rigidity for full
  lattices (`IsUnimodular L ↔ IsIntegral L ∧ IsIsodual L`).
* `PaperLib.ZLattice.isIsodual_span_singleton_iff`,
  `PaperLib.ZLattice.isIsodual_iff_isUnimodular_of_finrank_eq_one`: rank-one classification of
  isodual lattices.
* `PaperLib.ZLattice.isIsodual_orthSum_span_singleton_inv`,
  `PaperLib.ZLattice.not_isIntegral_orthSum_span_singleton_inv`,
  `PaperLib.ZLattice.not_isUnimodular_orthSum_span_singleton_inv`,
  `PaperLib.ZLattice.not_isIsodual_orthSum_span_two`,
  `PaperLib.ZLattice.exists_isIsodual_and_not_isIsodual`: rank-two non-integral isodual witnesses
  and general `[Nontrivial]` positive and negative witnesses.

## Source correspondence

* `PaperLib.ZLattice.IsIsometric`,
  `PaperLib.ZLattice.IsIsodual`.
* `PaperLib.ZLattice.IsIsometric.refl`,
  `PaperLib.ZLattice.IsIsometric.symm`, `PaperLib.ZLattice.IsIsometric.trans`,
  `PaperLib.ZLattice.IsIsometric.discreteTopology`, `PaperLib.ZLattice.IsIsometric.isZLattice`,
  `PaperLib.ZLattice.IsIsometric.finrank_ambient_eq`, `PaperLib.ZLattice.IsIsometric.dual`,
  `PaperLib.ZLattice.isIsometric_dual_iff`, `PaperLib.ZLattice.IsIsometric.orthSum`,
  `PaperLib.ZLattice.isIsometric_orthSum_comm`, `PaperLib.ZLattice.IsIsometric.smul`,
  `PaperLib.ZLattice.isIsometric_smul_iff`, `PaperLib.ZLattice.IsIsometric.isIntegral_iff`,
  `PaperLib.ZLattice.IsIsometric.isEven_iff`, `PaperLib.ZLattice.IsIsometric.isUnimodular_iff`,
  `PaperLib.ZLattice.IsIsometric.level_eq`,
  `PaperLib.ZLattice.IsIsometric.discriminantGroupEquiv`,
  `PaperLib.ZLattice.IsIsometric.card_discriminantGroup_eq`,
  `PaperLib.ZLattice.IsIsometric.covolume_eq`, `PaperLib.ZLattice.IsIsometric.det_eq`,
  `PaperLib.ZLattice.IsUnimodular.isIsodual`, `PaperLib.ZLattice.IsIsometric.isIsodual_iff`,
  `PaperLib.ZLattice.isIsodual_dual_iff`, `PaperLib.ZLattice.IsIsodual.orthSum`,
  `PaperLib.ZLattice.isIsodual_orthSum_dual`.
* `PaperLib.ZLattice.IsIsodual.covolume_eq_one`,
  `PaperLib.ZLattice.IsIsodual.det_eq_one`,
  `PaperLib.ZLattice.isUnimodular_iff_isIntegral_and_isIsodual`.
* `PaperLib.ZLattice.isIsodual_span_singleton_iff`,
  `PaperLib.ZLattice.isIsodual_iff_isUnimodular_of_finrank_eq_one`,
  `PaperLib.ZLattice.isIsodual_orthSum_span_singleton_inv`,
  `PaperLib.ZLattice.not_isIntegral_orthSum_span_singleton_inv`,
  `PaperLib.ZLattice.not_isUnimodular_orthSum_span_singleton_inv`,
  `PaperLib.ZLattice.not_isIsodual_orthSum_span_two`,
  `PaperLib.ZLattice.exists_isIsodual_and_not_isIsodual`.
-/

public section

open Module Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.ZLattice

open _root_.ZLattice

/-! ### Isometric equivalence of Euclidean `ℤ`-submodules -/

section IsIsometric

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two `ℤ`-submodules `L ⊆ E` and `M ⊆ F` of real inner product spaces are *isometric* if some
linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` pulls `M` back to `L` via `ZLattice.comap`. -/
def IsIsometric (L : Submodule ℤ E) (M : Submodule ℤ F) : Prop :=
  ∃ e : E ≃ₗᵢ[ℝ] F, _root_.ZLattice.comap ℝ M e.toLinearEquiv.toLinearMap = L

/-- Definitional expansion of `PaperLib.ZLattice.IsIsometric`. -/
theorem isIsometric_def {L : Submodule ℤ E} {M : Submodule ℤ F} :
    IsIsometric L M ↔
      ∃ e : E ≃ₗᵢ[ℝ] F, _root_.ZLattice.comap ℝ M e.toLinearEquiv.toLinearMap = L :=
  Iff.rfl

/-- Pushforward characterization of `PaperLib.ZLattice.IsIsometric`: `L` and `M` are isometric if
and only if some linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F` maps `L` onto `M`. -/
theorem isIsometric_iff_exists_map {L : Submodule ℤ E} {M : Submodule ℤ F} :
    IsIsometric L M ↔
      ∃ e : E ≃ₗᵢ[ℝ] F, L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) = M := by
  refine exists_congr fun e ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext y
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← h, mem_comap] at hx
      exact hx
    · rw [← h, mem_comap]
      simpa using hy
  · ext x
    rw [mem_comap, ← h]
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨x', hx', hxx'⟩ ↦ e.injective hxx' ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Pointwise membership characterization of `PaperLib.ZLattice.IsIsometric`. -/
theorem isIsometric_iff_forall_mem {L : Submodule ℤ E} {M : Submodule ℤ F} :
    IsIsometric L M ↔ ∃ e : E ≃ₗᵢ[ℝ] F, ∀ x : E, e x ∈ M ↔ x ∈ L := by
  refine exists_congr fun e ↦ ?_
  simp only [SetLike.ext_iff, mem_comap, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]

/-- Every `ℤ`-submodule of a real inner product space is isometric to itself. -/
@[simp]
theorem IsIsometric.refl (L : Submodule ℤ E) : IsIsometric L L :=
  ⟨LinearIsometryEquiv.refl ℝ E, Submodule.comap_id L⟩

/-- Isometric equivalence of `ℤ`-submodules is symmetric. -/
theorem IsIsometric.symm {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) :
    IsIsometric M L := by
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp h
  refine isIsometric_iff_forall_mem.mpr ⟨e.symm, fun y ↦ ?_⟩
  rw [← he (e.symm y), e.apply_symm_apply]

/-- Isometric equivalence of `ℤ`-submodules is commutative. -/
theorem isIsometric_comm {L : Submodule ℤ E} {M : Submodule ℤ F} :
    IsIsometric L M ↔ IsIsometric M L :=
  ⟨IsIsometric.symm, IsIsometric.symm⟩

/-- Isometric equivalence of `ℤ`-submodules is transitive. -/
theorem IsIsometric.trans {L : Submodule ℤ E} {M : Submodule ℤ F} {N : Submodule ℤ G}
    (hLM : IsIsometric L M) (hMN : IsIsometric M N) : IsIsometric L N := by
  obtain ⟨e₁, he₁⟩ := isIsometric_iff_forall_mem.mp hLM
  obtain ⟨e₂, he₂⟩ := isIsometric_iff_forall_mem.mp hMN
  refine isIsometric_iff_forall_mem.mpr ⟨e₁.trans e₂, fun x ↦ ?_⟩
  rw [LinearIsometryEquiv.trans_apply, he₂, he₁]

/-- Pulling a lattice back along a linear isometry equivalence yields an isometric lattice. -/
@[simp]
theorem isIsometric_comap_self (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    IsIsometric (_root_.ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) L :=
  ⟨e, rfl⟩

/-- Pulling the left submodule back along a linear isometry equivalence preserves and reflects
isometric equivalence. -/
@[simp, grind =]
theorem isIsometric_comap_left_iff (L : Submodule ℤ E) (M : Submodule ℤ G) (e : F ≃ₗᵢ[ℝ] E) :
    IsIsometric (_root_.ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) M ↔ IsIsometric L M :=
  ⟨(isIsometric_comap_self L e).symm.trans, (isIsometric_comap_self L e).trans⟩

/-- Pulling the right submodule back along a linear isometry equivalence preserves and reflects
isometric equivalence. -/
@[simp, grind =]
theorem isIsometric_comap_right_iff (L : Submodule ℤ G) (M : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    IsIsometric L (_root_.ZLattice.comap ℝ M e.toLinearEquiv.toLinearMap) ↔ IsIsometric L M :=
  ⟨fun h ↦ h.trans (isIsometric_comap_self M e),
    fun h ↦ h.trans (isIsometric_comap_self M e).symm⟩

/-- Discreteness is preserved under isometric equivalence. -/
theorem IsIsometric.discreteTopology {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) [DiscreteTopology L] : DiscreteTopology M := by
  obtain ⟨e, rfl⟩ := h.symm
  infer_instance

/-- Fullness (`IsZLattice ℝ`) is preserved under isometric equivalence. -/
theorem IsIsometric.isZLattice {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] :
    IsZLattice ℝ M := by
  obtain ⟨e, he⟩ := h.symm
  exact ⟨by rw [← he]; exact (instIsZLatticeComapLinearIsometryEquiv L e).span_top⟩

/-- Isometric `ℤ`-submodules live in ambient spaces of the same `ℝ`-`finrank` (including `0` when
both ambient spaces are infinite-dimensional). -/
theorem IsIsometric.finrank_ambient_eq {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : finrank ℝ E = finrank ℝ F := by
  obtain ⟨e, -⟩ := h
  exact e.toLinearEquiv.finrank_eq

/-- Taking dual lattices preserves isometric equivalence. -/
theorem IsIsometric.dual {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) :
    IsIsometric (_root_.ZLattice.dual L) (_root_.ZLattice.dual M) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, (dual_comap M e).symm⟩

/-- For full lattices in finite-dimensional real inner product spaces, `dual L` and `dual M` are
isometric if and only if `L` and `M` are isometric. -/
@[simp, grind =]
theorem isIsometric_dual_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F}
    [DiscreteTopology L] [DiscreteTopology M] :
    IsIsometric (dual L) (dual M) ↔ IsIsometric L M :=
  ⟨fun h ↦ by simpa [dual_dual] using h.dual, IsIsometric.dual⟩

/-- Orthogonal direct sums preserve isometric equivalence in both summands. -/
theorem IsIsometric.orthSum {L₁ : Submodule ℤ E} {L₂ : Submodule ℤ F}
    {M₁ : Submodule ℤ G} {M₂ : Submodule ℤ H}
    (h₁ : IsIsometric L₁ L₂) (h₂ : IsIsometric M₁ M₂) :
    IsIsometric (orthSum L₁ M₁) (orthSum L₂ M₂) := by
  obtain ⟨e₁, he₁⟩ := isIsometric_iff_forall_mem.mp h₁
  obtain ⟨e₂, he₂⟩ := isIsometric_iff_forall_mem.mp h₂
  refine isIsometric_iff_forall_mem.mpr ⟨e₁.withLpProdCongr 2 e₂, fun x ↦ ?_⟩
  simp [mem_orthSum, he₁, he₂]

/-- Orthogonal direct sum of lattices is commutative up to isometric equivalence. -/
theorem isIsometric_orthSum_comm (L : Submodule ℤ E) (M : Submodule ℤ F) :
    IsIsometric (orthSum L M) (orthSum M L) := by
  refine isIsometric_iff_forall_mem.mpr ⟨LinearIsometryEquiv.withLpProdComm 2 ℝ E F, fun x ↦ ?_⟩
  simp [mem_orthSum, and_comm]

/-- Real scaling preserves isometric equivalence. -/
theorem IsIsometric.smul {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) (c : ℝ) : IsIsometric (c • L) (c • M) := by
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp h
  refine isIsometric_iff_forall_mem.mpr ⟨e, fun x ↦ ?_⟩
  simp only [mem_smul_pointwise_iff_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨e.symm y, (he (e.symm y)).mp (by simpa using hy), ?_⟩
    apply e.injective
    rw [e.map_smul, e.apply_symm_apply, hyx]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e z, (he z).mpr hz, (e.map_smul c z).symm⟩

/-- Scaling by a nonzero real number preserves and reflects isometric equivalence. -/
@[simp, grind =]
theorem isIsometric_smul_iff {L : Submodule ℤ E} {M : Submodule ℤ F} {c : ℝ} (hc : c ≠ 0) :
    IsIsometric (c • L) (c • M) ↔ IsIsometric L M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  simpa [inv_smul_smul₀ hc] using h.smul c⁻¹

/-- Integrality is invariant under isometric equivalence. -/
theorem IsIsometric.isIntegral_iff {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsIntegral L ↔ IsIntegral M := by
  obtain ⟨e, rfl⟩ := h
  exact isIntegral_comap_iff M e

/-- Evenness is invariant under isometric equivalence. -/
theorem IsIsometric.isEven_iff {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsEven L ↔ IsEven M := by
  obtain ⟨e, rfl⟩ := h
  exact isEven_comap_iff M e

/-- Unimodularity is invariant under isometric equivalence. -/
theorem IsIsometric.isUnimodular_iff {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsUnimodular L ↔ IsUnimodular M := by
  obtain ⟨e, rfl⟩ := h
  exact isUnimodular_comap_iff M e

/-- The level of a lattice (`ZLattice.level`) is invariant under isometric equivalence. -/
theorem IsIsometric.level_eq {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : level L = level M := by
  obtain ⟨e, rfl⟩ := h
  exact level_comap e

/-- Isometric lattices have `ℤ`-linearly isomorphic discriminant groups. -/
theorem IsIsometric.discriminantGroupEquiv {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : Nonempty (DiscriminantGroup L ≃ₗ[ℤ] DiscriminantGroup M) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨discriminantGroupComapEquiv M e⟩

/-- Isometric lattices have discriminant groups of equal `Nat.card` (including `0` when both
discriminant groups are infinite). -/
theorem IsIsometric.card_discriminantGroup_eq {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) :
    Nat.card (DiscriminantGroup L) = Nat.card (DiscriminantGroup M) := by
  obtain ⟨e, rfl⟩ := h
  exact card_discriminantGroup_comap M e

/-- Isometric full lattices in finite-dimensional real inner product spaces have equal covolume. -/
theorem IsIsometric.covolume_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
    (h : IsIsometric L M) : covolume L = covolume M := by
  have : DiscreteTopology M := h.discreteTopology
  have : IsZLattice ℝ M := h.isZLattice
  obtain ⟨e, rfl⟩ := h
  exact covolume_comap M volume volume (e := e.toContinuousLinearEquiv) e.measurePreserving

/-- Isometric full lattices in finite-dimensional real inner product spaces have equal
determinant. -/
theorem IsIsometric.det_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
    (h : IsIsometric L M) : det L = det M := by
  rw [det_def, det_def, h.covolume_eq]

end IsIsometric

/-! ### Isodual lattices and unimodularity rigidity -/

section IsIsodual

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A `ℤ`-submodule `L ⊆ E` of a real inner product space is *isodual* if it is isometric to its
dual lattice `ZLattice.dual L`. -/
def IsIsodual (L : Submodule ℤ E) : Prop :=
  IsIsometric L (dual L)

/-- Definitional expansion of `PaperLib.ZLattice.IsIsodual`. -/
theorem isIsodual_def {L : Submodule ℤ E} : IsIsodual L ↔ IsIsometric L (dual L) :=
  Iff.rfl

/-- Pullback characterization of `PaperLib.ZLattice.IsIsodual`. -/
theorem isIsodual_iff_exists_comap {L : Submodule ℤ E} :
    IsIsodual L ↔
      ∃ e : E ≃ₗᵢ[ℝ] E, _root_.ZLattice.comap ℝ (dual L) e.toLinearEquiv.toLinearMap = L :=
  Iff.rfl

/-- Pushforward characterization of `PaperLib.ZLattice.IsIsodual`. -/
theorem isIsodual_iff_exists_map {L : Submodule ℤ E} :
    IsIsodual L ↔
      ∃ e : E ≃ₗᵢ[ℝ] E, L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) = dual L :=
  isIsometric_iff_exists_map

/-- Every unimodular lattice is isodual (via the identity isometry). -/
theorem IsUnimodular.isIsodual {L : Submodule ℤ E} (h : IsUnimodular L) : IsIsodual L := by
  rw [isIsodual_def, h.dual_eq]
  exact IsIsometric.refl L

/-- Isoduality is invariant under isometric equivalence. -/
theorem IsIsometric.isIsodual_iff {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsIsodual L ↔ IsIsodual M :=
  ⟨fun hL ↦ h.symm.trans (hL.trans h.dual), fun hM ↦ h.trans (hM.trans h.dual.symm)⟩

/-- Pulling a lattice back along a linear isometry equivalence preserves and reflects
isoduality. -/
@[simp, grind =]
theorem isIsodual_comap_iff (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    IsIsodual (_root_.ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) ↔ IsIsodual L :=
  (isIsometric_comap_self L e).isIsodual_iff

/-- A full lattice in a finite-dimensional real inner product space is isodual if and only if its
dual lattice is isodual. -/
@[simp, grind =]
theorem isIsodual_dual_iff [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] : IsIsodual (dual L) ↔ IsIsodual L := by
  rw [isIsodual_def, isIsodual_def, dual_dual, isIsometric_comm]

/-- The orthogonal direct sum of two isodual lattices is isodual. -/
theorem IsIsodual.orthSum {L : Submodule ℤ E} {M : Submodule ℤ F}
    (hL : IsIsodual L) (hM : IsIsodual M) : IsIsodual (orthSum L M) := by
  rw [isIsodual_def, dual_orthSum]
  exact IsIsometric.orthSum hL hM

/-- For every discrete lattice `L` in a finite-dimensional real inner product space, the orthogonal
direct sum `L ⊕ L^∨` is isodual (by swapping the two orthogonal summands). -/
theorem isIsodual_orthSum_dual [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] : IsIsodual (orthSum L (dual L)) := by
  rw [isIsodual_def, dual_orthSum, dual_dual]
  exact isIsometric_orthSum_comm L (dual L)

/-- Every full isodual lattice in a finite-dimensional real inner product space has covolume `1`. -/
theorem IsIsodual.covolume_eq_one [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (h : IsIsodual L) :
    covolume L = 1 := by
  have hcov : covolume L = (covolume L)⁻¹ := by
    simpa [covolume_dual] using h.covolume_eq
  have hpos : 0 < covolume L := covolume_pos L volume
  have hsq : covolume L ^ 2 = 1 := by
    rw [sq, ← mul_inv_cancel₀ hpos.ne']
    conv_lhs => enter [2]; rw [hcov]
  exact (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).mp hsq

/-- Every full isodual lattice in a finite-dimensional real inner product space has determinant
`1`. -/
theorem IsIsodual.det_eq_one [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (h : IsIsodual L) :
    det L = 1 := by
  rw [det_def, h.covolume_eq_one, one_pow]

/-- **Unimodularity rigidity of isodual lattices**: a full lattice in a finite-dimensional real
inner product space is unimodular if and only if it is both integral and isodual. -/
theorem isUnimodular_iff_isIntegral_and_isIsodual [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] :
    IsUnimodular L ↔ IsIntegral L ∧ IsIsodual L := by
  borelize E
  refine ⟨fun h ↦ ⟨h.isIntegral, IsUnimodular.isIsodual h⟩, fun ⟨hint, hiso⟩ ↦ ?_⟩
  exact hint.isUnimodular_iff_det_eq_one.mpr hiso.det_eq_one

end IsIsodual

/-! ### Rank-one classification and rank-two non-integral isodual witnesses -/

section LowDimension

private lemma eq_or_eq_neg_of_linearIsometryEquiv_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h1 : finrank ℝ E = 1) (e : E ≃ₗᵢ[ℝ] E) :
    (∀ x : E, e x = x) ∨ (∀ x : E, e x = -x) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h1
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hspan : Submodule.span ℝ ({v} : Set E) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans h1.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : e v ∈ _)
  have hnorm : |c| = 1 := by
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have h1' : ‖e v‖ = ‖v‖ := e.norm_map v
    rw [← hc, norm_smul, Real.norm_eq_abs] at h1'
    exact mul_right_cancel₀ hnv (h1'.trans (one_mul ‖v‖).symm)
  have he_eq (x : E) : e x = c • x := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : x ∈ _)
    rw [e.map_smul, ← hc, smul_comm]
  rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with rfl | rfl
  · exact Or.inl fun x ↦ by rw [he_eq, one_smul]
  · exact Or.inr fun x ↦ by rw [he_eq, neg_one_smul]

/-- In a one-dimensional real inner product space, every linear isometry equivalence is `±id`,
which fixes every `ℤ`-submodule setwise; therefore isoduality and unimodularity coincide for
arbitrary `ℤ`-submodules. -/
theorem isIsodual_iff_isUnimodular_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h1 : finrank ℝ E = 1) (L : Submodule ℤ E) :
    IsIsodual L ↔ IsUnimodular L := by
  refine ⟨fun h ↦ ?_, IsUnimodular.isIsodual⟩
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp h
  rw [isUnimodular_iff_eq_dual]
  rcases eq_or_eq_neg_of_linearIsometryEquiv_finrank_eq_one h1 e with hid | hneg
  · ext x
    exact (he x).symm.trans (by rw [hid x])
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hnx : e (-x) ∈ dual L := (he (-x)).mpr (neg_mem hx)
      simpa [hneg (-x)] using hnx
    · have hnx : -x ∈ dual L := neg_mem hx
      rw [← hneg x] at hnx
      exact (he x).mp hnx

private lemma span_singleton_eq_smul_span_one (c : ℝ) :
    (span ℤ {c} : Submodule ℤ ℝ) = c • (span ℤ {1} : Submodule ℤ ℝ) := by
  rw [smul_span, Set.smul_set_singleton, smul_eq_mul, mul_one]

/-- The standard integer lattice `ℤ = span ℤ {1} ⊆ ℝ` is a full `ℤ`-lattice in `ℝ`. -/
theorem isZLattice_span_one : IsZLattice ℝ (span ℤ {1} : Submodule ℤ ℝ) :=
  ⟨isUnimodular_span_one.span_eq_top⟩

/-- For every nonzero real scalar `c`, the rank-one submodule `cℤ ⊆ ℝ` is discrete. -/
theorem discreteTopology_span_singleton {c : ℝ} (hc : c ≠ 0) :
    DiscreteTopology (span ℤ {c} : Submodule ℤ ℝ) := by
  have : NeZero c := ⟨hc⟩
  rw [span_singleton_eq_smul_span_one c]
  infer_instance

/-- For every nonzero real scalar `c`, the rank-one submodule `cℤ ⊆ ℝ` is a full `ℤ`-lattice
in `ℝ`. -/
theorem isZLattice_span_singleton {c : ℝ} (hc : c ≠ 0)
    [DiscreteTopology (span ℤ {c} : Submodule ℤ ℝ)] :
    IsZLattice ℝ (span ℤ {c} : Submodule ℤ ℝ) := by
  have : NeZero c := ⟨hc⟩
  have : IsZLattice ℝ (span ℤ {1} : Submodule ℤ ℝ) := isZLattice_span_one
  refine ⟨?_⟩
  rw [span_singleton_eq_smul_span_one c]
  exact IsZLattice.span_top (K := ℝ) (L := c • (span ℤ {1} : Submodule ℤ ℝ))

/-- The rank-one submodule `cℤ ⊆ ℝ` is isodual if and only if `|c| = 1` (`c = 1` or `c = -1`). -/
@[simp, grind =]
theorem isIsodual_span_singleton_iff {c : ℝ} :
    IsIsodual (span ℤ {c} : Submodule ℤ ℝ) ↔ |c| = 1 := by
  have : IsZLattice ℝ (span ℤ {1} : Submodule ℤ ℝ) := isZLattice_span_one
  rw [isIsodual_iff_isUnimodular_of_finrank_eq_one (Module.finrank_self ℝ),
    span_singleton_eq_smul_span_one c]
  refine ⟨fun hu ↦ by_contra fun hc1 ↦ isUnimodular_span_one.not_isUnimodular_smul hc1 hu,
    fun hc1 ↦ ?_⟩
  rcases abs_eq (zero_le_one' ℝ) |>.mp hc1 with rfl | rfl
  · simpa using isUnimodular_span_one
  · simpa [Submodule.neg_smul_eq_smul] using isUnimodular_span_one

/-- For every nonzero real scalar `c`, the rank-two orthogonal direct sum `cℤ ⊕ c⁻¹ℤ` in
`WithLp 2 (ℝ × ℝ)` is isodual. -/
theorem isIsodual_orthSum_span_singleton_inv {c : ℝ} (hc : c ≠ 0) :
    IsIsodual (orthSum (span ℤ {c} : Submodule ℤ ℝ) (span ℤ {c⁻¹} : Submodule ℤ ℝ)) := by
  have : DiscreteTopology (span ℤ {c} : Submodule ℤ ℝ) := discreteTopology_span_singleton hc
  have : IsZLattice ℝ (span ℤ {c} : Submodule ℤ ℝ) := isZLattice_span_singleton hc
  rw [← dual_span_singleton hc]
  exact isIsodual_orthSum_dual (span ℤ {c} : Submodule ℤ ℝ)

/-- Whenever `c ≠ 0` and `|c| ≠ 1`, the rank-two isodual lattice `cℤ ⊕ c⁻¹ℤ` is not integral:
either `c² ∉ ℤ` or `c⁻² ∉ ℤ`. -/
theorem not_isIntegral_orthSum_span_singleton_inv {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| ≠ 1) :
    ¬ IsIntegral (orthSum (span ℤ {c} : Submodule ℤ ℝ) (span ℤ {c⁻¹} : Submodule ℤ ℝ)) := by
  rw [isIntegral_orthSum_iff]
  rintro ⟨h1, h2⟩
  obtain ⟨m, hm⟩ := isIntegral_iff.mp h1 c (Submodule.mem_span_singleton_self c)
    c (Submodule.mem_span_singleton_self c)
  obtain ⟨n, hn⟩ := isIntegral_iff.mp h2 c⁻¹ (Submodule.mem_span_singleton_self c⁻¹)
    c⁻¹ (Submodule.mem_span_singleton_self c⁻¹)
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hm hn
  have hmn_real : ((m * n : ℤ) : ℝ) = 1 := by
    push_cast
    rw [← hm, ← hn, ← mul_pow, mul_inv_cancel₀ hc0, one_pow]
  have hmn : m * n = 1 := Int.cast_injective (α := ℝ) (by simpa using hmn_real)
  have hc_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < m := hm ▸ hc_pos
    exact_mod_cast this
  have hm1 : m = 1 := by nlinarith [Int.eq_one_of_mul_eq_one_right hm_pos.le hmn]
  have hcsq : |c| ^ 2 = 1 := by
    rw [sq_abs, hm, hm1, Int.cast_one]
  exact hc1 ((pow_eq_one_iff_of_nonneg (abs_nonneg c) two_ne_zero).mp hcsq)

/-- Whenever `c ≠ 0` and `|c| ≠ 1`, the rank-two isodual lattice `cℤ ⊕ c⁻¹ℤ` is not unimodular. -/
theorem not_isUnimodular_orthSum_span_singleton_inv {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| ≠ 1) :
    ¬ IsUnimodular (orthSum (span ℤ {c} : Submodule ℤ ℝ) (span ℤ {c⁻¹} : Submodule ℤ ℝ)) :=
  fun hu ↦ not_isIntegral_orthSum_span_singleton_inv hc0 hc1 hu.isIntegral

/-- The even rank-two lattice `2ℤ ⊕ 2ℤ` in `WithLp 2 (ℝ × ℝ)` is not isodual (its determinant is
`16 ≠ 1`). -/
theorem not_isIsodual_orthSum_span_two :
    ¬ IsIsodual (orthSum (span ℤ {(2 : ℝ)} : Submodule ℤ ℝ)
        (span ℤ {(2 : ℝ)} : Submodule ℤ ℝ)) := by
  have : NeZero (2 : ℝ) := ⟨two_ne_zero⟩
  have : DiscreteTopology (span ℤ {(2 : ℝ)} : Submodule ℤ ℝ) :=
    discreteTopology_span_singleton two_ne_zero
  have : IsZLattice ℝ (span ℤ {(2 : ℝ)} : Submodule ℤ ℝ) :=
    isZLattice_span_singleton two_ne_zero
  have : IsZLattice ℝ (span ℤ {1} : Submodule ℤ ℝ) := isZLattice_span_one
  intro hiso
  have hdet1 := hiso.det_eq_one
  have hdet2 : det (span ℤ {(2 : ℝ)} : Submodule ℤ ℝ) = 4 := by
    rw [span_singleton_eq_smul_span_one 2, det_smul, Module.finrank_self,
      isUnimodular_span_one.det_eq_one]
    norm_num
  rw [det_orthSum, hdet2] at hdet1
  norm_num at hdet1

/-- Every nontrivial finite-dimensional real inner product space admits both an isodual full
lattice (namely the `ℤ`-span of an orthonormal basis) and a non-isodual full lattice (its scaling
by `2`). -/
theorem exists_isIsodual_and_not_isIsodual
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] :
    (∃ (L : Submodule ℤ E) (_ : DiscreteTopology L), IsZLattice ℝ L ∧ IsIsodual L) ∧
      (∃ (M : Submodule ℤ E) (_ : DiscreteTopology M), IsZLattice ℝ M ∧ ¬ IsIsodual M) := by
  borelize E
  let b := stdOrthonormalBasis ℝ E
  set L : Submodule ℤ E := span ℤ (Set.range b)
  have hu : IsUnimodular L := isUnimodular_span_orthonormalBasis b
  refine ⟨⟨L, inferInstance, inferInstance, IsUnimodular.isIsodual hu⟩, ?_⟩
  have : NeZero (2 : ℝ) := ⟨two_ne_zero⟩
  refine ⟨(2 : ℝ) • L, inferInstance, inferInstance, fun hiso ↦ ?_⟩
  have hdet := hiso.det_eq_one
  rw [det_smul L, hu.det_eq_one, mul_one] at hdet
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 * finrank ℝ E) :=
    one_lt_pow₀ (by norm_num) (mul_ne_zero two_ne_zero finrank_pos.ne')
  linarith

end LowDimension

end PaperLib.ZLattice

end
