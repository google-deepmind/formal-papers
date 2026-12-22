module

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.TietzeExtension
public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.JordanCurve.Basic

import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Circle.Arc

/-!
# Absolute Neighborhood Retracts for Normal Spaces and Cell-Like Spaces and Maps

This module develops absolute neighborhood retracts for normal spaces
(`TopologicalSpace.IsANRForNormal`, extending Mathlib's `TietzeExtension`), cell-like compact
metrizable spaces, subsets, and maps (`TopologicalSpace.IsCellLikeSpace`,
`TopologicalSpace.IsCellLikeSet`, `TopologicalSpace.IsCellLikeMap`) via neighborhood nullhomotopy
using `ContinuousMap.codRestrict` into `TopologicalSpace.HilbertCube`, ANR embedding independence,
contractibility and connectedness properties, non-cell-likeness of `Circle` and `UnitAddCircle`
(reusing `Circle.not_contractibleSpace` from
`TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected`), and cell-likeness of closed
connected proper subsets of `Circle` and of Jordan curves (`TauCeti.IsJordanCurve`).

## Main declarations

- `IsANRForNormal`, `IsANRForNormal.of_tietzeExtension`, `IsANRForNormal.of_isOpen`,
  `IsANRForNormal.of_retract`, `IsANRForNormal.prod`, `not_tietzeExtension_bool`: ANR theory for
  normal spaces and bridge from `TietzeExtension`.
- `IsCellLikeSpace`, `IsCellLikeSet`, `IsCellLikeMap`: cell-like spaces, subsets, and maps via
  `ContinuousMap.codRestrict`.
- `forall_open_nullhomotopic_of_isClosedEmbedding_anr`, `isCellLikeSpace_iff_of_isEmbedding_anr`,
  `isCellLikeSpace_iff_contractibleSpace_of_anr`, `IsCellLikeSpace.connectedSpace`,
  `IsCellLikeMap.isMonotoneSurjection`: ANR embedding independence, contractibility equivalence on
  ANRs, connectedness, and monotone surjectivity.
- `not_isCellLikeSpace_circle`, `not_isCellLikeSpace_unitAddCircle`,
  `isCellLikeSet_of_isConnected_isClosed_subset_circle`,
  `isCellLikeSet_of_isConnected_isClosed_ssubset_jordanCurve`,
  `isCellLikeSet_of_isConnected_isClosed_ssubset_isJordanCurve`: non-cell-likeness of `Circle` and
  cell-likeness of proper subcontinua of `Circle` and Jordan curves.
-/

@[expose] public section

namespace TopologicalSpace

open Filter Metric Set Topology

universe u

section ANRForNormal

/-- A topological space `M` in universe `u` is an *absolute neighborhood retract for normal spaces*
if every continuous map `f : C(A, M)` on a closed subset `A` of a normal space `Z` in `Type u`
extends to `F : C(U, M)` on some open neighborhood `U ⊇ A` in `Z`. -/
def IsANRForNormal (M : Type u) [TopologicalSpace M] : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [NormalSpace Z] (A : Set Z),
    IsClosed A → ∀ f : C(A, M),
      ∃ U : Set Z, IsOpen U ∧
          ∃ (hAU : A ⊆ U) (F : C(U, M)), ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a

lemma isANRForNormal_def (M : Type u) [TopologicalSpace M] :
    IsANRForNormal M =
      (∀ (Z : Type u) [TopologicalSpace Z] [NormalSpace Z] (A : Set Z),
        IsClosed A → ∀ f : C(A, M),
          ∃ U : Set Z, IsOpen U ∧ ∃ (hAU : A ⊆ U) (F : C(U, M)),
            ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a) := rfl

@[simp, grind =]
lemma isANRForNormal_iff {M : Type u} [TopologicalSpace M] :
    IsANRForNormal M ↔
      ∀ (Z : Type u) [TopologicalSpace Z] [NormalSpace Z] (A : Set Z),
        IsClosed A → ∀ f : C(A, M),
          ∃ U : Set Z, IsOpen U ∧ ∃ (hAU : A ⊆ U) (F : C(U, M)),
            ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a := Iff.rfl

/-- Every space satisfying `TietzeExtension` (an absolute retract for normal spaces) is an absolute
neighborhood retract for normal spaces. -/
theorem IsANRForNormal.of_tietzeExtension {M : Type u} [TopologicalSpace M]
    [TietzeExtension.{u, u} M] : IsANRForNormal M := by
  intro Z _ _ A hA f
  obtain ⟨F, hF⟩ := TietzeExtension.exists_restrict_eq' A hA f
  exact ⟨univ, isOpen_univ, subset_univ A, F.restrict univ, fun a ↦ congr($(hF) a)⟩

/-- Open subspaces of absolute neighborhood retracts for normal spaces are absolute neighborhood
retracts for normal spaces. -/
theorem IsANRForNormal.of_isOpen {M : Type u} [TopologicalSpace M] (hM : IsANRForNormal M)
    {W : Set M} (hW : IsOpen W) : IsANRForNormal W := by
  intro Z _ _ A hA f
  let incl : C(W, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨U₀, hU₀_open, hAU₀, F₀, hF₀⟩ := hM Z A hA (incl.comp f)
  obtain ⟨W', hW'_open, hW'_eq⟩ := isOpen_induced_iff.mp (hW.preimage F₀.continuous)
  have hmem_W : ∀ {z : Z} (hz₀ : z ∈ U₀), z ∈ W' ↔ F₀ ⟨z, hz₀⟩ ∈ W := fun {z} hz₀ ↦ by
    simpa only [mem_preimage] using Set.ext_iff.mp hW'_eq ⟨z, hz₀⟩
  let U : Set Z := U₀ ∩ W'
  have hAU : A ⊆ U := fun z hz ↦
    ⟨hAU₀ hz, (hmem_W (hAU₀ hz)).mpr <| by
      have hval := hF₀ ⟨z, hz⟩
      simpa using hval.symm ▸ (f ⟨z, hz⟩).property⟩
  refine ⟨U, hU₀_open.inter hW'_open, hAU,
    ⟨fun u ↦ ⟨F₀ ⟨u.val, u.property.1⟩, (hmem_W u.property.1).mp u.property.2⟩,
      (F₀.continuous.comp (continuous_subtypeVal.subtype_mk fun u : U ↦ u.property.1)).subtype_mk
          _⟩,
    fun a ↦ Subtype.ext (hF₀ a)⟩

/-- Retracts (in the same universe) of absolute neighborhood retracts for normal spaces are
absolute neighborhood retracts for normal spaces. -/
theorem IsANRForNormal.of_retract {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsANRForNormal M) (hret : IsRetract N M) : IsANRForNormal N := by
  obtain ⟨i, r, hri⟩ := hret
  intro Z _ _ A hA f
  obtain ⟨U, hU_open, hAU, F₀, hF₀⟩ := hM Z A hA (i.comp f)
  exact ⟨U, hU_open, hAU, r.comp F₀, fun a ↦
    (congrArg r (hF₀ a)).trans congr($(hri) (f a))⟩

/-- Binary products of absolute neighborhood retracts for normal spaces are absolute neighborhood
retracts for normal spaces. -/
theorem IsANRForNormal.prod {M₁ M₂ : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂]
    (h₁ : IsANRForNormal M₁) (h₂ : IsANRForNormal M₂) : IsANRForNormal (M₁ × M₂) := by
  intro Z _ _ A hA f
  obtain ⟨U₁, hU₁_open, hAU₁, F₁, hF₁⟩ := h₁ Z A hA (ContinuousMap.fst.comp f)
  obtain ⟨U₂, hU₂_open, hAU₂, F₂, hF₂⟩ := h₂ Z A hA (ContinuousMap.snd.comp f)
  let U : Set Z := U₁ ∩ U₂
  let j₁ : C(U, U₁) := ⟨fun u ↦ ⟨u.val, u.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
  let j₂ : C(U, U₂) := ⟨fun u ↦ ⟨u.val, u.property.2⟩, continuous_subtypeVal.subtype_mk _⟩
  exact ⟨U, hU₁_open.inter hU₂_open, subset_inter hAU₁ hAU₂, (F₁.comp j₁).prodMk (F₂.comp j₂),
    fun a ↦ Prod.ext (hF₁ a) (hF₂ a)⟩

/-- `ℝ` is an absolute neighborhood retract for normal spaces. -/
theorem isANRForNormal_real : IsANRForNormal ℝ :=
  IsANRForNormal.of_tietzeExtension

/-- `HilbertCube` is an absolute neighborhood retract for normal spaces. -/
theorem isANRForNormal_hilbertCube : IsANRForNormal HilbertCube := by
  have : TietzeExtension.{0, 0} HilbertCube := tietzeExtension_hilbertCube
  exact IsANRForNormal.of_tietzeExtension

/-- The complex unit circle `Circle` is an absolute neighborhood retract for normal spaces. -/
theorem isANRForNormal_circle : IsANRForNormal Circle := by
  let eP : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let e_nz : {z : ℂ // z ≠ 0} ≃ₜ ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) :=
    { toFun := fun z ↦ ⟨eP z.val, fun h ↦ z.property (eP.map_eq_zero_iff.mp h)⟩
      invFun := fun p ↦ ⟨eP.symm p.val, fun h ↦ p.property (eP.symm.map_eq_zero_iff.mp h)⟩
      left_inv := fun z ↦ Subtype.ext (eP.symm_apply_apply z.val)
      right_inv := fun p ↦ Subtype.ext (eP.apply_symm_apply p.val)
      continuous_toFun := (eP.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (eP.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  have hanr_compl : IsANRForNormal {z : ℂ // z ≠ 0} :=
    ((isANRForNormal_real.prod isANRForNormal_real).of_isOpen
      isClosed_singleton.isOpen_compl).of_retract (IsRetract.of_homeomorph e_nz)
  have hmem_sphere : ∀ z : {z : ℂ // z ≠ 0}, z.val / ‖z.val‖ ∈ Submonoid.unitSphere ℂ := fun z ↦ by
    change z.val / ‖z.val‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.property)]
  have hcont_div : Continuous (fun z : {z : ℂ // z ≠ 0} ↦ z.val / (‖z.val‖ : ℂ)) :=
    continuous_subtypeVal.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtypeVal))
      fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)
  let rC : C({z : ℂ // z ≠ 0}, Circle) := ⟨fun z ↦ ⟨z.val / ‖z.val‖, hmem_sphere z⟩,
    hcont_div.subtype_mk hmem_sphere⟩
  let iC : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨z.val, z.coe_ne_zero⟩, continuous_subtypeVal.subtype_mk _⟩
  refine hanr_compl.of_retract ⟨iC, rC, ContinuousMap.ext fun z ↦ Subtype.ext ?_⟩
  change (z : ℂ) / ‖(z : ℂ)‖ = z
  rw [z.norm_coe, Complex.ofReal_one, div_one]

/-- The additive unit circle `UnitAddCircle` is an absolute neighborhood retract for normal spaces.
-/
theorem isANRForNormal_unitAddCircle : IsANRForNormal UnitAddCircle :=
  isANRForNormal_circle.of_retract
    (IsRetract.of_homeomorph (AddCircle.homeomorphCircle one_ne_zero))

/-- Discrete `Bool` does not satisfy `TietzeExtension` (is not an absolute retract for normal
spaces). -/
theorem not_tietzeExtension_bool : ¬ TietzeExtension.{0, 0} Bool := by
  intro h
  let A : Set unitInterval := {0, 1}
  have hA : IsClosed A := isClosed_singleton.union isClosed_singleton
  have hdisc : DiscreteTopology A := by
    rw [discreteTopology_iff_forall_isOpen]
    intro S
    by_cases h0 : (⟨0, Or.inl rfl⟩ : A) ∈ S <;> by_cases h1 : (⟨1, Or.inr rfl⟩ : A) ∈ S
    · have hS : S = univ := by
        ext ⟨x, hx⟩; rcases hx with rfl | rfl <;> simp [h0, h1]
      exact hS ▸ isOpen_univ
    · have hS : S = Subtype.val ⁻¹' Iio (1 : unitInterval) := by
        ext ⟨x, hx⟩; rcases hx with rfl | rfl <;> simp [h0, h1, zero_lt_one]
      exact hS ▸ isOpen_Iio.preimage continuous_subtypeVal
    · have hS : S = Subtype.val ⁻¹' Ioi (0 : unitInterval) := by
        ext ⟨x, hx⟩; rcases hx with rfl | rfl <;> simp [h0, h1, zero_lt_one]
      exact hS ▸ isOpen_Ioi.preimage continuous_subtypeVal
    · have hS : S = ∅ := by
        ext ⟨x, hx⟩; rcases hx with rfl | rfl <;> simp [h0, h1]
      exact hS ▸ isOpen_empty
  let f : C(A, Bool) := ⟨fun a ↦ decide ((a : unitInterval) = 1), continuous_of_discreteTopology⟩
  obtain ⟨F, hF⟩ := TietzeExtension.exists_restrict_eq' A hA f
  have h01 : F 0 = F 1 :=
    TotallyDisconnectedSpace.eq_of_continuous F F.continuous 0 1
  have hf0 : F 0 = false := congr($(hF) ⟨0, Or.inl rfl⟩).trans (by simp [f])
  have hf1 : F 1 = true := congr($(hF) ⟨1, Or.inr rfl⟩).trans (by simp [f])
  exact Bool.false_ne_true (hf0.symm.trans (h01.trans hf1))

/-- The compact harmonic sequence `insert 0 {1 / (n + 1) | n : ℕ} ⊆ ℝ` is not an absolute
neighborhood retract for normal spaces. -/
theorem not_isANRForNormal_harmonicSeq :
    ¬ IsANRForNormal (insert (0 : ℝ) (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) : Set ℝ) := by
  set H : Set ℝ := insert (0 : ℝ) (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
  have hH_closed : IsClosed H :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed
  intro hH
  obtain ⟨U, hU_open, hHU, F, hF⟩ := hH ℝ H hH_closed (ContinuousMap.id H)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 0 (hHU (Or.inl rfl))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  set x₁ : ℝ := 1 / ((n : ℝ) + 2)
  set x₂ : ℝ := 1 / ((n : ℝ) + 1)
  have hx₁_pos : 0 < x₁ := by positivity
  have hx₁₂ : x₁ < x₂ := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hx₁H : x₁ ∈ H := Or.inr ⟨n + 1, by push_cast; ring⟩
  have hx₂H : x₂ ∈ H := Or.inr ⟨n, rfl⟩
  have hIcc_U : Icc x₁ x₂ ⊆ U := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hx₁_pos.trans_le ht.1)]
    exact ht.2.trans_lt hn
  let g : Icc x₁ x₂ → ℝ := fun t ↦ (F ⟨t.val, hIcc_U t.property⟩ : ℝ)
  have hg_cont : Continuous g :=
    continuous_subtypeVal.comp (F.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have : ConnectedSpace (Icc x₁ x₂) := isConnected_iff_connectedSpace.mp (isConnected_Icc hx₁₂.le)
  have hg_conn : IsConnected (range g) := isConnected_range hg_cont
  have hx₁_mem : x₁ ∈ range g :=
    ⟨⟨x₁, left_mem_Icc.mpr hx₁₂.le⟩, congrArg Subtype.val (hF ⟨x₁, hx₁H⟩)⟩
  have hx₂_mem : x₂ ∈ range g :=
    ⟨⟨x₂, right_mem_Icc.mpr hx₁₂.le⟩, congrArg Subtype.val (hF ⟨x₂, hx₂H⟩)⟩
  have hmid_Icc : (x₁ + x₂) / 2 ∈ Icc x₁ x₂ := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀⟩ := hg_conn.isPreconnected.Icc_subset hx₁_mem hx₂_mem hmid_Icc
  have hmid_H : (x₁ + x₂) / 2 ∈ H := ht₀ ▸ (F ⟨t₀.val, hIcc_U t₀.property⟩).property
  rcases hmid_H with hzero | ⟨k, hk⟩
  · linarith
  · have hlt₁ : x₁ < 1 / ((k : ℝ) + 1) := by linarith
    have hlt₂ : 1 / ((k : ℝ) + 1) < x₂ := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : (k : ℝ) + 1 < (n : ℝ) + 2 := (one_div_lt_one_div (by positivity) hk_pos).mp hlt₁
    have h2 : (n : ℝ) + 1 < (k : ℝ) + 1 := (one_div_lt_one_div hk_pos (by positivity)).mp hlt₂
    have h1' : k + 1 < n + 2 := by exact_mod_cast h1
    have h2' : n + 1 < k + 1 := by exact_mod_cast h2
    omega

/-- Non-vacuity witness for `IsANRForNormal` on a `[Nontrivial]` space. -/
theorem exists_nontrivial_isANRForNormal :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : Nontrivial M), IsANRForNormal M :=
  ⟨Circle, inferInstance, ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩, isANRForNormal_circle⟩

/-- Non-tautology witness for `IsANRForNormal` on a `[Nontrivial]` compact metrizable space. -/
theorem exists_nontrivial_not_isANRForNormal :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : Nontrivial M), ¬ IsANRForNormal M := by
  let H : Set ℝ := insert (0 : ℝ) (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
  refine ⟨H, inferInstance, ⟨⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr ⟨0, by norm_num⟩⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩, not_isANRForNormal_harmonicSeq⟩

end ANRForNormal

section CellLike

/-- A topological space `X` is *cell-like* if `X` is nonempty, compact, and metrizable, and admits
a topological embedding `j : C(X, HilbertCube)` that is nullhomotopic in every open neighborhood
`U` containing `range j` in `HilbertCube`. -/
def IsCellLikeSpace (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧
    ∃ (j : C(X, HilbertCube)), IsEmbedding j ∧
      ∀ (U : Set HilbertCube), IsOpen U → ∀ (hU : ∀ x, j x ∈ U),
        (j.codRestrict U hU).Nullhomotopic

lemma isCellLikeSpace_def (X : Type*) [TopologicalSpace X] :
    IsCellLikeSpace X =
      (Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧
        ∃ (j : C(X, HilbertCube)), IsEmbedding j ∧
          ∀ (U : Set HilbertCube), IsOpen U → ∀ (hU : ∀ x, j x ∈ U),
            (j.codRestrict U hU).Nullhomotopic) := rfl

@[simp, grind =]
lemma isCellLikeSpace_iff {X : Type*} [TopologicalSpace X] :
    IsCellLikeSpace X ↔
      Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧
        ∃ (j : C(X, HilbertCube)), IsEmbedding j ∧
          ∀ (U : Set HilbertCube), IsOpen U → ∀ (hU : ∀ x, j x ∈ U),
            (j.codRestrict U hU).Nullhomotopic := Iff.rfl

/-- A subset `K ⊆ X` is a *cell-like subset* if the subspace `K` is a cell-like space. -/
def IsCellLikeSet {X : Type*} [TopologicalSpace X] (K : Set X) : Prop := IsCellLikeSpace K

lemma isCellLikeSet_def {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsCellLikeSet K = IsCellLikeSpace K := rfl

@[simp, grind =]
lemma isCellLikeSet_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    IsCellLikeSet K ↔ IsCellLikeSpace K := Iff.rfl

/-- A map `f : X → Y` is a *cell-like map* if `f` is continuous, surjective, and every point fiber
`f ⁻¹' {y}` is a cell-like subset of `X`. -/
def IsCellLikeMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  Continuous f ∧ Function.Surjective f ∧ ∀ y : Y, IsCellLikeSet (f ⁻¹' {y})

lemma isCellLikeMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    IsCellLikeMap f =
      (Continuous f ∧ Function.Surjective f ∧ ∀ y : Y, IsCellLikeSet (f ⁻¹' {y})) := rfl

@[simp, grind =]
lemma isCellLikeMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsCellLikeMap f ↔ Continuous f ∧ Function.Surjective f ∧ ∀ y : Y, IsCellLikeSet (f ⁻¹' {y}) :=
  Iff.rfl

/-- Transfer of neighborhood nullhomotopy from a closed embedding into a normal space `M₁` to any
continuous map into an absolute neighborhood retract `M₂` for normal spaces in the same universe. -/
theorem forall_open_nullhomotopic_of_isClosedEmbedding_anr {X : Type*} {M₁ M₂ : Type u}
    [TopologicalSpace X] [TopologicalSpace M₁] [TopologicalSpace M₂] [NormalSpace M₁]
    (hM₂ : IsANRForNormal M₂) {j₁ : C(X, M₁)} (hj₁ : IsClosedEmbedding j₁)
    (j₂ : C(X, M₂))
    (h₁ : ∀ (U₁ : Set M₁), IsOpen U₁ → ∀ (hU₁ : ∀ x, j₁ x ∈ U₁),
      (j₁.codRestrict U₁ hU₁).Nullhomotopic)
    (U₂ : Set M₂) (hU₂_open : IsOpen U₂) (hU₂ : ∀ x, j₂ x ∈ U₂) :
    (j₂.codRestrict U₂ hU₂).Nullhomotopic := by
  let e₁ : X ≃ₜ range j₁ := hj₁.isEmbedding.toHomeomorph
  let f₀ : C(range j₁, U₂) := (j₂.codRestrict U₂ hU₂).comp e₁.symm.toContinuousMap
  obtain ⟨U₁, hU₁_open, hrange₁_sub, F, hF_rest⟩ :=
    (hM₂.of_isOpen hU₂_open) M₁ (range j₁) hj₁.isClosed_range f₀
  have hU₁ : ∀ x, j₁ x ∈ U₁ := fun x ↦ hrange₁_sub (mem_range_self x)
  obtain ⟨c, hc⟩ := h₁ U₁ hU₁_open hU₁
  refine ⟨F c, ?_⟩
  have hcomp := (ContinuousMap.Homotopic.refl F).comp hc
  rw [ContinuousMap.comp_const] at hcomp
  refine ContinuousMap.Homotopic.trans ?_ hcomp
  suffices heq : j₂.codRestrict U₂ hU₂ = F.comp (j₁.codRestrict U₁ hU₁) by rw [heq]
  ext1 x
  have hF_x : F (j₁.codRestrict U₁ hU₁ x) =
      f₀ ⟨j₁ x, mem_range_self x⟩ := by
    have hpt : j₁.codRestrict U₁ hU₁ x = ⟨j₁ x, hrange₁_sub (mem_range_self x)⟩ :=
      Subtype.ext (ContinuousMap.coe_codRestrict_apply j₁ U₁ hU₁ x)
    rw [hpt]
    exact hF_rest ⟨j₁ x, mem_range_self x⟩
  rw [ContinuousMap.comp_apply, hF_x]
  apply Subtype.ext
  simp only [f₀, ContinuousMap.comp_apply, ContinuousMap.coe_codRestrict_apply,
    Homeomorph.coe_toContinuousMap]
  exact congrArg j₂ (e₁.symm_apply_apply x).symm

/-- **ANR Embedding Independence of Cell-Like Spaces**: for any nonempty compact metrizable `X` in
`Type` and any embedding `j : C(X, M)` into a normal Hausdorff `IsANRForNormal M` in `Type`, `X` is
cell-like if and only if `j` is nullhomotopic in every open neighborhood of `range j` in `M`. -/
theorem isCellLikeSpace_iff_of_isEmbedding_anr {X M : Type} [TopologicalSpace X]
    [TopologicalSpace M] [NormalSpace M] [T2Space M]
    [Nonempty X] [CompactSpace X] [MetrizableSpace X]
    (hM : IsANRForNormal M) {j : C(X, M)} (hj : IsEmbedding j) :
    IsCellLikeSpace X ↔
      ∀ (U : Set M), IsOpen U → ∀ (hU : ∀ x, j x ∈ U),
        (j.codRestrict U hU).Nullhomotopic := by
  let : MetricSpace X := metrizableSpaceMetric X
  have hj_closed : IsClosedEmbedding j := j.continuous.isClosedEmbedding hj.injective
  refine ⟨fun ⟨_, _, _, jQ, hjQ, hQ⟩ U hU_open hU ↦ ?_, fun h ↦ ?_⟩
  · exact forall_open_nullhomotopic_of_isClosedEmbedding_anr hM
      (jQ.continuous.isClosedEmbedding hjQ.injective) j hQ U hU_open hU
  · obtain ⟨jQ, hjQ⟩ := exists_isEmbedding_hilbertCube X
    let jQc : C(X, HilbertCube) := ⟨jQ, hjQ.continuous⟩
    exact ⟨inferInstance, inferInstance, ‹MetrizableSpace X›, jQc, hjQ, fun U hU_open hU ↦
      forall_open_nullhomotopic_of_isClosedEmbedding_anr isANRForNormal_hilbertCube
        hj_closed jQc h U hU_open hU⟩

/-- Every cell-like topological space is nonempty. -/
theorem IsCellLikeSpace.nonempty {X : Type*} [TopologicalSpace X] (h : IsCellLikeSpace X) :
    Nonempty X := h.1

/-- Every cell-like topological space is compact. -/
theorem IsCellLikeSpace.compactSpace {X : Type*} [TopologicalSpace X] (h : IsCellLikeSpace X) :
    CompactSpace X := h.2.1

/-- Every cell-like topological space is metrizable. -/
theorem IsCellLikeSpace.metrizableSpace {X : Type*} [TopologicalSpace X] (h : IsCellLikeSpace X) :
    MetrizableSpace X := h.2.2.1

/-- Every cell-like subset `K ⊆ X` is nonempty. -/
theorem IsCellLikeSet.nonempty {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCellLikeSet K) : K.Nonempty := nonempty_subtype.mp hK.1

/-- Every cell-like subset `K ⊆ X` is compact. -/
theorem IsCellLikeSet.isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCellLikeSet K) : IsCompact K := isCompact_iff_compactSpace.mpr hK.2.1

private lemma isCellLikeSpace_imp_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (h : A ≃ₜ B) (hA : IsCellLikeSpace A) : IsCellLikeSpace B := by
  rcases hA with ⟨hne, hcomp, hmet, j, hj, hnull⟩
  have : Nonempty A := hne
  have : CompactSpace A := hcomp
  have : MetrizableSpace A := hmet
  have : Nonempty B := Nonempty.map h inferInstance
  have : CompactSpace B := h.compactSpace
  refine ⟨inferInstance, inferInstance, h.symm.isEmbedding.metrizableSpace,
    j.comp h.symm.toContinuousMap, hj.comp h.symm.isEmbedding, fun U hU_open hU ↦ ?_⟩
  have hrange : ∀ a, j a ∈ U := fun a ↦ by simpa using hU (h a)
  obtain ⟨c, hc⟩ := hnull U hU_open hrange
  have hcomp_hom := hc.comp (ContinuousMap.Homotopic.refl h.symm.toContinuousMap)
  rw [ContinuousMap.const_comp] at hcomp_hom
  have heq : (j.comp h.symm.toContinuousMap).codRestrict U hU =
      (j.codRestrict U hrange).comp h.symm.toContinuousMap := by
    ext x
    simp
  exact ⟨c, heq ▸ hcomp_hom⟩

/-- Homeomorphism invariance of `TopologicalSpace.IsCellLikeSpace`. -/
theorem _root_.Homeomorph.isCellLikeSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsCellLikeSpace X ↔ IsCellLikeSpace Y :=
  ⟨isCellLikeSpace_imp_of_homeomorph e, isCellLikeSpace_imp_of_homeomorph e.symm⟩

/-- Every compact metrizable contractible space is cell-like. -/
theorem IsCellLikeSpace.of_contractibleSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [ContractibleSpace X] : IsCellLikeSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube X
  let jc : C(X, HilbertCube) := ⟨j, hj.continuous⟩
  refine ⟨inferInstance, inferInstance, ‹MetrizableSpace X›, jc, hj, fun U _ hU ↦ ?_⟩
  simpa only [ContinuousMap.comp_id] using (id_nullhomotopic X).comp_right (jc.codRestrict U hU)

/-- A compact metrizable absolute neighborhood retract `X` in `Type` is cell-like if and only if
`X` is contractible. -/
theorem isCellLikeSpace_iff_contractibleSpace_of_anr {X : Type} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] (hX : IsANRForNormal X) :
    IsCellLikeSpace X ↔ ContractibleSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsCellLikeSpace.of_contractibleSpace⟩
  have : Nonempty X := h.nonempty
  have : NormalSpace X := letI := metrizableSpaceMetric X; inferInstance
  have : T2Space X := letI := metrizableSpaceMetric X; inferInstance
  obtain ⟨c, hc⟩ :=
    (isCellLikeSpace_iff_of_isEmbedding_anr hX (j := ContinuousMap.id X) IsEmbedding.id).mp
      h univ isOpen_univ (fun _ ↦ trivial)
  rw [contractible_iff_id_nullhomotopic]
  have hcomp := (ContinuousMap.Homotopic.refl (ContinuousMap.subtypeVal univ)).comp hc
  rw [ContinuousMap.subtypeVal_comp_codRestrict (ContinuousMap.id X) univ (fun _ ↦ trivial),
    ContinuousMap.comp_const] at hcomp
  exact ⟨c.val, hcomp⟩

/-- Every cell-like space is connected (`ConnectedSpace`). -/
theorem IsCellLikeSpace.connectedSpace {X : Type*} [TopologicalSpace X] (h : IsCellLikeSpace X) :
    ConnectedSpace X := by
  rcases h with ⟨hne, hcomp, hmet, j, hj, hnull⟩
  have : Nonempty X := hne
  have : CompactSpace X := hcomp
  let : MetricSpace X := @metrizableSpaceMetric X _ hmet
  rw [connectedSpace_iff_clopen]
  refine ⟨hne, fun A hA ↦ ?_⟩
  by_contra! h_nontriv
  rcases h_nontriv with ⟨⟨a, ha⟩, hne_univ⟩
  obtain ⟨b, hb⟩ : Aᶜ.Nonempty := nonempty_compl.mpr hne_univ
  have hj_closed : IsClosedEmbedding j := j.continuous.isClosedEmbedding hj.injective
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hAU₁, hBU₂, hU_disj⟩ := normal_separation
    (hj_closed.isClosedMap A hA.isClosed) (hj_closed.isClosedMap Aᶜ hA.compl.isClosed)
    (disjoint_image_of_injective hj.injective disjoint_compl_right)
  let U : Set HilbertCube := U₁ ∪ U₂
  have hrange_U : ∀ x, j x ∈ U := fun x ↦ by
    by_cases hx : x ∈ A
    · exact Or.inl (hAU₁ (mem_image_of_mem j hx))
    · exact Or.inr (hBU₂ (mem_image_of_mem j hx))
  obtain ⟨c, ⟨H⟩⟩ := hnull U (hU₁_open.union hU₂_open) hrange_U
  let ind : U → Bool := fun u ↦ (Classical.propDecidable (u.val ∈ U₁)).decide
  have hclopen_U₁ : IsClopen (Subtype.val ⁻¹' U₁ : Set U) := by
    refine ⟨?_, hU₁_open.preimage continuous_subtypeVal⟩
    have heq : (Subtype.val ⁻¹' U₁ : Set U) = (Subtype.val ⁻¹' U₂ : Set U)ᶜ := by
      ext u
      exact ⟨fun hu₁ hu₂ ↦ disjoint_left.mp hU_disj hu₁ hu₂, fun hu₂ ↦ u.property.resolve_right hu₂⟩
    exact heq ▸ (hU₂_open.preimage continuous_subtypeVal).isClosed_compl
  have hind_cont : Continuous ind := by
    rw [continuous_def]; intro S _
    have hpre_t : ind ⁻¹' {true} = Subtype.val ⁻¹' U₁ := by ext u; simp [ind]
    have hpre_f : ind ⁻¹' {false} = (Subtype.val ⁻¹' U₁)ᶜ := by ext u; simp [ind]
    by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
    · have hS : S = univ := by ext b; cases b <;> simp [ht, hf]
      rw [hS, preimage_univ]; exact isOpen_univ
    · have hS : S = {true} := by ext b; cases b <;> simp [ht, hf]
      rw [hS, hpre_t]; exact hclopen_U₁.isOpen
    · have hS : S = {false} := by ext b; cases b <;> simp [ht, hf]
      rw [hS, hpre_f]; exact hclopen_U₁.compl.isOpen
    · have hS : S = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [hS, preimage_empty]; exact isOpen_empty
  have hpath_const : ∀ x : X, ind (H (0, x)) = ind (H (1, x)) := fun x ↦
    TotallyDisconnectedSpace.eq_of_continuous (fun t : unitInterval ↦ ind (H (t, x)))
      (hind_cont.comp (H.continuous.comp (Continuous.prodMk_left x))) 0 1
  have ha1 : ind c = true := by
    have h := (hpath_const a).symm
    rw [H.apply_one, H.apply_zero] at h
    exact h.trans (by simp [ind, hAU₁ (mem_image_of_mem j ha)])
  have hb1 : ind c = false := by
    have h := (hpath_const b).symm
    rw [H.apply_one, H.apply_zero] at h
    have hjb : j b ∉ U₁ := fun hjb₁ ↦ disjoint_left.mp hU_disj hjb₁ (hBU₂ (mem_image_of_mem j hb))
    exact h.trans (by simp [ind, hjb])
  exact Bool.false_ne_true (hb1.symm.trans ha1)

/-- Every cell-like subset `K ⊆ X` is connected (`IsConnected K`). -/
theorem IsCellLikeSet.isConnected {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCellLikeSet K) : IsConnected K := by
  have : ConnectedSpace K := hK.connectedSpace
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- The complex unit circle `Circle` is not cell-like. -/
theorem not_isCellLikeSpace_circle : ¬ IsCellLikeSpace Circle := by
  rw [isCellLikeSpace_iff_contractibleSpace_of_anr isANRForNormal_circle]
  exact Circle.not_contractibleSpace

/-- The unit additive circle `UnitAddCircle` is not cell-like. -/
theorem not_isCellLikeSpace_unitAddCircle : ¬ IsCellLikeSpace UnitAddCircle := by
  rw [(AddCircle.homeomorphCircle one_ne_zero).isCellLikeSpace_iff]
  exact not_isCellLikeSpace_circle

/-- The unit interval `Icc (0 : ℝ) 1` is cell-like. -/
theorem isCellLikeSpace_unitInterval : IsCellLikeSpace (Icc (0 : ℝ) 1) := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  exact IsCellLikeSpace.of_contractibleSpace

/-- Positive non-vacuity witness for `IsCellLikeSpace` on a `[Nontrivial]` space. -/
theorem exists_nontrivial_isCellLikeSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), IsCellLikeSpace X :=
  ⟨Icc (0 : ℝ) 1, inferInstance, inferInstance, isCellLikeSpace_unitInterval⟩

/-- Negative non-tautology witness for `IsCellLikeSpace` on a `[Nontrivial]` compact metrizable
space (`Circle`). -/
theorem exists_nontrivial_not_isCellLikeSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : CompactSpace X)
      (_ : MetrizableSpace X), ¬ IsCellLikeSpace X :=
  ⟨Circle, inferInstance, ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩, inferInstance, inferInstance,
    not_isCellLikeSpace_circle⟩

/-- Every cell-like map `f : X → Y` is a monotone surjection (`IsMonotoneSurjection f`). -/
theorem IsCellLikeMap.isMonotoneSurjection {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsCellLikeMap f) : IsMonotoneSurjection f :=
  isMonotoneSurjection_iff.mpr ⟨hf.1, hf.2.1, fun y ↦ (hf.2.2 y).isConnected⟩

/-- The second projection `Prod.snd : Circle × ℝ → ℝ` is not a cell-like map. -/
theorem not_isCellLikeMap_snd_circle_prod_real :
    ¬ IsCellLikeMap (Prod.snd : Circle × ℝ → ℝ) := by
  intro h
  let e : Circle ≃ₜ ((Prod.snd : Circle × ℝ → ℝ) ⁻¹' {0}) :=
    { toFun := fun z ↦ ⟨(z, 0), rfl⟩
      invFun := fun p ↦ p.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hy⟩ ↦ Subtype.ext (Prod.ext rfl hy.symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtypeVal }
  exact not_isCellLikeSpace_circle (e.isCellLikeSpace_iff.mpr (h.2.2 0))

/-- Every closed connected proper subset `K ⊂ Circle` is cell-like (`IsCellLikeSet K`). -/
theorem isCellLikeSet_of_isConnected_isClosed_subset_circle {K : Set Circle}
    (hK_cl : IsClosed K) (hK_conn : IsConnected K) (hK_ne : K ≠ univ) :
    IsCellLikeSet K := by
  obtain ⟨a, b, hab, hba_lt, rfl⟩ :=
    TauCeti.exists_eq_circleExp_image_Icc hK_cl hK_conn.isPreconnected hK_conn.nonempty hK_ne
  have hsub_Ioc : Icc a b ⊆ Ioc (b - 2 * Real.pi) b := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hinj : InjOn Circle.exp (Icc a b) :=
    (Circle.exp_injOn_Ioc (a := b - 2 * Real.pi) (b := b) (by linarith)).mono hsub_Ioc
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc a b ≃ₜ Circle.exp '' Icc a b :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn Circle.exp (Icc a b) hinj)
      ((Circle.exp.continuous.comp continuous_subtypeVal).subtype_mk _)
  have : ContractibleSpace (Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, left_mem_Icc.mpr hab⟩
  exact isCellLikeSet_iff.mpr (e.isCellLikeSpace_iff.mp IsCellLikeSpace.of_contractibleSpace)

/-- Every closed connected proper subset `C ⊂ Γ` of a subset `Γ ⊆ X` homeomorphic to `Circle` is
cell-like (`IsCellLikeSet C`). -/
theorem isCellLikeSet_of_isConnected_isClosed_ssubset_jordanCurve {X : Type*}
    [TopologicalSpace X] {Γ C : Set X} (e : Circle ≃ₜ Γ)
    (hC_cl : IsClosed C) (hC_conn : IsConnected C) (hC_ssub : C ⊂ Γ) :
    IsCellLikeSet C := by
  let K : Set Circle := (Subtype.val ∘ e) ⁻¹' C
  have hK_cl : IsClosed K := hC_cl.preimage (continuous_subtypeVal.comp e.continuous)
  have hC_sub : C ⊆ Γ := hC_ssub.subset
  let finv : C → K := fun x ↦ ⟨e.symm ⟨x.val, hC_sub x.property⟩, by
    change (Subtype.val ∘ e) (e.symm ⟨x.val, hC_sub x.property⟩) ∈ C; simp [x.property]⟩
  let eKC : K ≃ₜ C :=
    { toFun := fun z ↦ ⟨e z.val, z.property⟩
      invFun := finv
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val)
      right_inv := fun x ↦ Subtype.ext <| by
        change ((e (e.symm ⟨x.val, hC_sub x.property⟩) : Γ) : X) = x.val; rw [e.apply_symm_apply]
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtypeVal.comp (e.continuous.comp continuous_subtypeVal)) _
      continuous_invFun := Continuous.subtype_mk
        (e.symm.continuous.comp (Continuous.subtype_mk continuous_subtypeVal _)) _ }
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC_conn
  have hK_conn : IsConnected K :=
    isConnected_iff_connectedSpace.mpr (eKC.symm.surjective.connectedSpace eKC.symm.continuous)
  have hK_ne : K ≠ univ := fun hK_univ ↦ by
    obtain ⟨y, hyΓ, hyC⟩ := exists_of_ssubset hC_ssub
    have hzK : e.symm ⟨y, hyΓ⟩ ∈ K := hK_univ ▸ mem_univ _
    exact hyC (by simpa [K] using hzK)
  exact isCellLikeSet_iff.mpr (eKC.isCellLikeSpace_iff.mp
    (isCellLikeSet_of_isConnected_isClosed_subset_circle hK_cl hK_conn hK_ne))

/-- Every closed connected proper subset `C ⊂ Γ` of a Jordan curve `TauCeti.IsJordanCurve Γ` is
cell-like (`IsCellLikeSet C`). -/
theorem isCellLikeSet_of_isConnected_isClosed_ssubset_isJordanCurve {X : Type*}
    [TopologicalSpace X] {Γ C : Set X} (hΓ : TauCeti.IsJordanCurve Γ)
    (hC_cl : IsClosed C) (hC_conn : IsConnected C) (hC_ssub : C ⊂ Γ) :
    IsCellLikeSet C := by
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hΓ
  exact isCellLikeSet_of_isConnected_isClosed_ssubset_jordanCurve e.symm hC_cl hC_conn hC_ssub

end CellLike

end TopologicalSpace

namespace Homeomorph

/-- Every homeomorphism `e : X ≃ₜ Y` from a metrizable space is a cell-like map. -/
theorem isCellLikeMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace X] (e : X ≃ₜ Y) : TopologicalSpace.IsCellLikeMap e := by
  refine ⟨e.continuous, e.surjective, fun y ↦ ?_⟩
  have hpre : e ⁻¹' {y} = {e.symm y} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  rw [hpre, TopologicalSpace.isCellLikeSet_iff]
  have : Subsingleton ({e.symm y} : Set X) := inferInstance
  have : ContractibleSpace ({e.symm y} : Set X) := inferInstance
  have : TopologicalSpace.MetrizableSpace ({e.symm y} : Set X) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  exact TopologicalSpace.IsCellLikeSpace.of_contractibleSpace

end Homeomorph

namespace TopologicalSpace

/-- Positive non-vacuity witness for `IsCellLikeMap` on `ℝ`. -/
theorem exists_nontrivial_isCellLikeMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), IsCellLikeMap f :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, Homeomorph.refl ℝ,
    (Homeomorph.refl ℝ).isCellLikeMap⟩

/-- Negative non-tautology witness for `IsCellLikeMap` on `Circle × ℝ → ℝ`. -/
theorem exists_nontrivial_not_isCellLikeMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), ¬ IsCellLikeMap f :=
  ⟨Circle × ℝ, ℝ, inferInstance, inferInstance,
    ⟨⟨(1, 0), (1, 1), fun h ↦ zero_ne_one (congrArg Prod.snd h)⟩⟩,
    inferInstance, Prod.snd, not_isCellLikeMap_snd_circle_prod_real⟩

end TopologicalSpace
