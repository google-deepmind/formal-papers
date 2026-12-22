module

public import PaperLib.Topology.Connected.Continuum
public import Mathlib.Data.Set.Card

import Mathlib.Topology.Path
import TauCeti.Topology.Frontier

/-!
# Topological Arcs, Intrinsic Endpoints, and Embedded Arc Calculus

This module develops order-preserving affine homeomorphisms between compact real intervals `[a, b]`
and `[0, 1]`, subcontinua of compact intervals, topological arcs and arc subsets, intrinsic
Menger–Urysohn endpoints (`TopologicalSpace.endPoints`, reusing
`IsPreconnected.inter_frontier_nonempty` from `TauCeti.Topology.Frontier`), open arc interiors
(`TopologicalSpace.arcOpenInterior`), and the calculus of embedded arcs joining pairs of points
(`TopologicalSpace.IsArcBetween`: reversal, subarcs, splitting, nontrivial subcontinua,
concatenation, and first-hit extraction).

## Main declarations

- `iccOrderIsoUnitInterval`, `iccHomeomorphUnitInterval`, `unitIntervalIooHomeomorphRealIoo`:
  canonical affine order isomorphism and homeomorphism `[a, b] ≃ₜ [0, 1]` (`a < b`) and open
  interior homeomorphism `(0, 1) ≃ₜ Ioo (0 : ℝ) 1`.
- `IsContinuum.exists_eq_Icc`, `IsContinuum.exists_image_coe_eq_Icc`,
  `IsContinuum.exists_lt_and_eq_Icc`: classification of continua in `[a, b]` as closed subintervals.
- `IsTopologicalArc`, `IsArcSubset`, `endPoints`, `subEndPoints`, `arcOpenInterior`: topological
  arcs, arc subsets, intrinsic endpoints, subset endpoints, and open arc interiors.
- `notMem_endPoints_of_inter_eq_singleton`, `endPoints_unitInterval`,
  `endPoints_of_homeomorph_unitInterval`, `endPoints_Icc`, `subEndPoints_Icc`,
  `IsTopologicalArc.card_endPoints`, `IsTopologicalArc.mem_endPoints_iff_isConnected_compl`,
  `IsArcSubset.nonempty_homeomorph_Ioo`: endpoint structure and open-interior homeomorphism.
- `IsArcBetween`, `IsArcBetween.subarc`, `IsArcBetween.exists_split`,
  `IsArcSubset.of_isContinuum_of_nontrivial`, `IsArcBetween.union`,
  `IsArcBetween.exists_subarc_inter_eq_singleton`: embedded arc calculus.

## References

* Mauricio Chacón-Tirado, César Piceno, *Connectivity degrees of complements of closed sets in
  continua*, arXiv:2403.15595 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

section IntervalHomeomorphAndSubcontinua

open Set

/-- For `a < b` and `x ∈ [a, b]`, the affine rescaling `(x - a) / (b - a)` lies in `unitInterval`.
-/
lemma mem_unitInterval_sub_div {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (x - a) / (b - a) ∈ unitInterval := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩

/-- For `a < b` and `t ∈ unitInterval`, the affine point `a + t * (b - a)` lies in `[a, b]`. -/
lemma mem_Icc_add_mul_sub {a b t : ℝ} (hab : a < b) (ht : t ∈ unitInterval) :
    a + t * (b - a) ∈ Icc a b := by
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  refine ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hba), ?_⟩
  calc a + t * (b - a) ≤ a + 1 * (b - a) := by gcongr; exact ht.2
    _ = b := by ring

/-- The canonical order-preserving affine order isomorphism `[a, b] ≃o unitInterval` (`a < b`),
given by `x ↦ (x - a) / (b - a)` with inverse `t ↦ a + t * (b - a)`. -/
noncomputable def iccOrderIsoUnitInterval {a b : ℝ} (hab : a < b) :
    Icc a b ≃o unitInterval where
  toFun x := ⟨((x : ℝ) - a) / (b - a), mem_unitInterval_sub_div hab x.property⟩
  invFun t := ⟨a + (t : ℝ) * (b - a), mem_Icc_add_mul_sub hab t.property⟩
  left_inv x := by
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    ext; dsimp; field_simp [hne]; ring
  right_inv t := by
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    ext; dsimp; field_simp [hne]; ring
  map_rel_iff' {x y} := by
    have hba : 0 < b - a := sub_pos.mpr hab
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, div_le_div_iff_of_pos_right hba,
      sub_le_sub_iff_right, Subtype.coe_le_coe]

lemma iccOrderIsoUnitInterval_def {a b : ℝ} (hab : a < b) (x : Icc a b) :
    iccOrderIsoUnitInterval hab x =
        ⟨((x : ℝ) - a) / (b - a), mem_unitInterval_sub_div hab x.property⟩ :=
  rfl

@[simp, grind =]
lemma iccOrderIsoUnitInterval_apply {a b : ℝ} (hab : a < b) (x : Icc a b) :
    (iccOrderIsoUnitInterval hab x : ℝ) = ((x : ℝ) - a) / (b - a) := rfl

@[simp, grind =]
lemma iccOrderIsoUnitInterval_symm_apply {a b : ℝ} (hab : a < b) (t : unitInterval) :
    ((iccOrderIsoUnitInterval hab).symm t : ℝ) = a + (t : ℝ) * (b - a) := rfl

/-- The canonical order-preserving affine homeomorphism `[a, b] ≃ₜ unitInterval` (`a < b`), mapping
`a ↦ 0` and `b ↦ 1`. -/
noncomputable def iccHomeomorphUnitInterval {a b : ℝ} (hab : a < b) :
    Icc a b ≃ₜ unitInterval where
  toEquiv := (iccOrderIsoUnitInterval hab).toEquiv
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

lemma iccHomeomorphUnitInterval_def {a b : ℝ} (hab : a < b) :
    (iccHomeomorphUnitInterval hab).toEquiv = (iccOrderIsoUnitInterval hab).toEquiv := rfl

@[simp, grind =]
lemma iccHomeomorphUnitInterval_apply {a b : ℝ} (hab : a < b) (x : Icc a b) :
    (iccHomeomorphUnitInterval hab x : ℝ) = ((x : ℝ) - a) / (b - a) := rfl

@[simp, grind =]
lemma iccHomeomorphUnitInterval_symm_apply {a b : ℝ} (hab : a < b) (t : unitInterval) :
    ((iccHomeomorphUnitInterval hab).symm t : ℝ) = a + (t : ℝ) * (b - a) := rfl

@[simp, grind =]
lemma iccHomeomorphUnitInterval_left {a b : ℝ} (hab : a < b) :
    iccHomeomorphUnitInterval hab ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by ext; simp

@[simp, grind =]
lemma iccHomeomorphUnitInterval_right {a b : ℝ} (hab : a < b) :
    iccHomeomorphUnitInterval hab ⟨b, right_mem_Icc.mpr hab.le⟩ = 1 := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  ext; simp [div_self hne]

@[simp, grind =]
lemma iccHomeomorphUnitInterval_symm_zero {a b : ℝ} (hab : a < b) :
    (iccHomeomorphUnitInterval hab).symm 0 = ⟨a, left_mem_Icc.mpr hab.le⟩ := by ext; simp

@[simp, grind =]
lemma iccHomeomorphUnitInterval_symm_one {a b : ℝ} (hab : a < b) :
    (iccHomeomorphUnitInterval hab).symm 1 = ⟨b, right_mem_Icc.mpr hab.le⟩ := by ext; simp

/-- `iccHomeomorphUnitInterval` is strictly order-preserving. -/
lemma strictMono_iccHomeomorphUnitInterval {a b : ℝ} (hab : a < b) :
    StrictMono (iccHomeomorphUnitInterval hab) :=
  (iccOrderIsoUnitInterval hab).strictMono

/-- The inverse of `iccHomeomorphUnitInterval` is strictly order-preserving. -/
lemma strictMono_iccHomeomorphUnitInterval_symm {a b : ℝ} (hab : a < b) :
    StrictMono (iccHomeomorphUnitInterval hab).symm :=
  (iccOrderIsoUnitInterval hab).symm.strictMono

/-- Canonical homeomorphism between `Ioo (0 : unitInterval) 1` and `Ioo (0 : ℝ) 1`. -/
def unitIntervalIooHomeomorphRealIoo :
    Ioo (0 : unitInterval) 1 ≃ₜ Ioo (0 : ℝ) 1 where
  toFun x := ⟨(x.val : ℝ), x.property.1, x.property.2⟩
  invFun y := ⟨⟨y.val, y.property.1.le, y.property.2.le⟩, y.property.1, y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _

lemma unitIntervalIooHomeomorphRealIoo_def (x : Ioo (0 : unitInterval) 1) :
    unitIntervalIooHomeomorphRealIoo x = ⟨(x.val : ℝ), x.property.1, x.property.2⟩ := rfl

@[simp, grind =]
lemma unitIntervalIooHomeomorphRealIoo_apply (x : Ioo (0 : unitInterval) 1) :
    (unitIntervalIooHomeomorphRealIoo x : ℝ) = (x.val : ℝ) := rfl

@[simp, grind =]
lemma unitIntervalIooHomeomorphRealIoo_symm_apply (y : Ioo (0 : ℝ) 1) :
    (unitIntervalIooHomeomorphRealIoo.symm y : unitInterval) =
        ⟨y.val, y.property.1.le, y.property.2.le⟩ := rfl

/-- Every continuum `K` in a compact real interval `[a, b]` has the form `Icc c d` for `c ≤ d`. -/
theorem IsContinuum.exists_eq_Icc {a b : ℝ} {K : Set (Icc a b)} (hK : IsContinuum K) :
    ∃ c d : Icc a b, c ≤ d ∧ K = Icc c d := by
  let S : Set ℝ := Subtype.val '' K
  have hSne : S.Nonempty := hK.nonempty.image Subtype.val
  have hScomp : IsCompact S := hK.isCompact.image continuous_subtypeVal
  have hSconn : IsPreconnected S :=
    hK.isPreconnected.image Subtype.val continuous_subtypeVal.continuousOn
  obtain ⟨c, hcK, hc_eq⟩ := hScomp.sInf_mem hSne
  obtain ⟨d, hdK, hd_eq⟩ := hScomp.sSup_mem hSne
  have hcd : c ≤ d := by
    rw [← Subtype.coe_le_coe, hc_eq]; exact csInf_le hScomp.bddBelow ⟨d, hdK, rfl⟩
  refine ⟨c, d, hcd, Subset.antisymm (fun x hx ↦ ⟨?_, ?_⟩) (fun x hx ↦ ?_)⟩
  · rw [← Subtype.coe_le_coe, hc_eq]; exact csInf_le hScomp.bddBelow ⟨x, hx, rfl⟩
  · rw [← Subtype.coe_le_coe, hd_eq]; exact le_csSup hScomp.bddAbove ⟨x, hx, rfl⟩
  · have hxS : (x : ℝ) ∈ S :=
      hSconn.ordConnected.out (hc_eq ▸ mem_image_of_mem Subtype.val hcK)
        (hd_eq ▸ mem_image_of_mem Subtype.val hdK) (by rw [← hc_eq, ← hd_eq]; exact ⟨hx.1, hx.2⟩)
    obtain ⟨y, hyK, hyx⟩ := hxS
    rwa [Subtype.ext hyx.symm]

/-- Real-coordinate form of `IsContinuum.exists_eq_Icc`: for any continuum `K ⊆ [a, b]`, its image
in `ℝ` is `Icc c d` with `a ≤ c ≤ d ≤ b`. -/
theorem IsContinuum.exists_image_coe_eq_Icc {a b : ℝ} {K : Set (Icc a b)} (hK : IsContinuum K) :
    ∃ c d : ℝ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ Subtype.val '' K = Icc c d := by
  obtain ⟨c, d, hcd, rfl⟩ := hK.exists_eq_Icc
  exact ⟨c.val, d.val, c.property.1, hcd, d.property.2, Subset.antisymm
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    fun x hx ↦ ⟨⟨x, c.property.1.trans hx.1, hx.2.trans d.property.2⟩, hx, rfl⟩⟩

/-- Every nontrivial continuum `K` in `[a, b]` has the form `Icc c d` with `c < d`. -/
theorem IsContinuum.exists_lt_and_eq_Icc {a b : ℝ} {K : Set (Icc a b)} (hK : IsContinuum K)
    (hnt : K.Nontrivial) : ∃ c d : Icc a b, c < d ∧ K = Icc c d := by
  obtain ⟨c, d, hcd, rfl⟩ := hK.exists_eq_Icc
  refine ⟨c, d, hcd.lt_of_ne fun h_eq ↦ ?_, rfl⟩
  subst h_eq; rw [Icc_self] at hnt; exact not_nontrivial_singleton hnt

end IntervalHomeomorphAndSubcontinua

section TopologicalArcsAndEndPoints

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space `X` is a *topological arc* if it is homeomorphic to `unitInterval`. -/
def IsTopologicalArc : Prop := Nonempty (X ≃ₜ unitInterval)

variable (X) in
lemma isTopologicalArc_def : IsTopologicalArc X = Nonempty (X ≃ₜ unitInterval) := rfl

@[simp, grind =]
lemma isTopologicalArc_iff : IsTopologicalArc X ↔ Nonempty (X ≃ₜ unitInterval) := Iff.rfl

/-- A subset `A ⊆ X` is an *arc subset* if the subspace `A` is a topological arc. -/
def IsArcSubset (A : Set X) : Prop := IsTopologicalArc A

lemma isArcSubset_def (A : Set X) : IsArcSubset A = IsTopologicalArc A := rfl

@[simp, grind =]
lemma isArcSubset_iff {A : Set X} : IsArcSubset A ↔ IsTopologicalArc A := Iff.rfl

/-- `unitInterval` is a topological arc. -/
theorem isTopologicalArc_unitInterval : IsTopologicalArc unitInterval :=
  ⟨Homeomorph.refl unitInterval⟩

/-- Transport of `IsTopologicalArc` along a homeomorphism. -/
theorem IsTopologicalArc.of_homeomorph (hX : IsTopologicalArc X) (e : X ≃ₜ Y) :
    IsTopologicalArc Y :=
  let ⟨h⟩ := hX; ⟨e.symm.trans h⟩

/-- Homeomorphism invariance of `TopologicalSpace.IsTopologicalArc`. -/
theorem _root_.Homeomorph.isTopologicalArc_iff (e : X ≃ₜ Y) :
    IsTopologicalArc X ↔ IsTopologicalArc Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Every nontrivial compact real interval `[a, b]` (`a < b`) is a topological arc. -/
theorem isTopologicalArc_Icc {a b : ℝ} (hab : a < b) : IsTopologicalArc (Icc a b) :=
  ⟨iccHomeomorphUnitInterval hab⟩

/-- Every nontrivial compact real interval `[a, b]` (`a < b`) is an arc subset of `ℝ`. -/
theorem isArcSubset_Icc {a b : ℝ} (hab : a < b) : IsArcSubset (Icc a b) :=
  isTopologicalArc_Icc hab

/-- Every topological arc is compact. -/
lemma IsTopologicalArc.compactSpace (hX : IsTopologicalArc X) : CompactSpace X :=
  let ⟨h⟩ := hX; h.symm.compactSpace

/-- Every topological arc is connected. -/
lemma IsTopologicalArc.connectedSpace (hX : IsTopologicalArc X) : ConnectedSpace X :=
  let ⟨h⟩ := hX; h.symm.surjective.connectedSpace h.symm.continuous

/-- Every topological arc is Hausdorff (`T2Space`). -/
lemma IsTopologicalArc.t2Space (hX : IsTopologicalArc X) : T2Space X :=
  let ⟨h⟩ := hX; h.isEmbedding.t2Space

/-- Every topological arc is nontrivial. -/
lemma IsTopologicalArc.nontrivial (hX : IsTopologicalArc X) : Nontrivial X :=
  let ⟨h⟩ := hX; h.symm.injective.nontrivial

/-- Every topological arc has a second-countable topology. -/
lemma IsTopologicalArc.secondCountableTopology (hX : IsTopologicalArc X) :
    SecondCountableTopology X :=
  let ⟨h⟩ := hX; h.secondCountableTopology

/-- Every topological arc is metrizable. -/
lemma IsTopologicalArc.metrizableSpace (hX : IsTopologicalArc X) : MetrizableSpace X :=
  let ⟨h⟩ := hX; h.isEmbedding.metrizableSpace

/-- Every arc subset of a topological space is a continuum. -/
lemma IsArcSubset.isContinuum {A : Set X} (hA : IsArcSubset A) : IsContinuum A := by
  obtain ⟨h⟩ := hA
  have hcomp : IsCompact (range (Subtype.val ∘ h.symm : unitInterval → X)) :=
    isCompact_range (continuous_subtypeVal.comp h.symm.continuous)
  have hconn : IsConnected (range (Subtype.val ∘ h.symm : unitInterval → X)) :=
    isConnected_range (continuous_subtypeVal.comp h.symm.continuous)
  have hrng : range (Subtype.val ∘ h.symm : unitInterval → X) = A := by
    rw [range_comp, h.symm.surjective.range_eq]; simp
  exact hrng ▸ isContinuum_iff.mpr ⟨hconn.nonempty, hcomp, hconn⟩

/-- Every arc subset contains at least two distinct points. -/
lemma IsArcSubset.nontrivial {A : Set X} (hA : IsArcSubset A) : A.Nontrivial :=
  nontrivial_coe_sort.mp (IsTopologicalArc.nontrivial hA)

/-- Topological embeddings map arc subsets to arc subsets. -/
lemma IsArcSubset.image_of_isEmbedding {A : Set X} (hA : IsArcSubset A) {f : X → Y}
    (hf : Topology.IsEmbedding f) : IsArcSubset (f '' A) := by
  obtain ⟨h⟩ := hA
  have hemb : Topology.IsEmbedding (f ∘ (Subtype.val : A → X)) :=
    hf.comp Topology.IsEmbedding.subtypeVal
  have hrng : range (f ∘ (Subtype.val : A → X)) = f '' A := by rw [range_comp, Subtype.range_coe]
  exact ⟨(hemb.toHomeomorph.trans (Homeomorph.setCongr hrng)).symm.trans h⟩

variable (X) in
/-- The set of intrinsic *endpoints* of a topological space `X` (points of Menger–Urysohn order
`1`), consisting of all `x ∈ X` admitting arbitrarily small open neighborhoods with singleton
frontier. -/
def endPoints : Set X :=
  {x : X | ∀ V ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ∃ y, frontier U = {y}}

variable (X) in
lemma endPoints_def :
    endPoints X =
      {x : X | ∀ V ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ∃ y, frontier U = {y}} := rfl

@[simp, grind =]
lemma mem_endPoints_iff {x : X} :
    x ∈ endPoints X ↔
      ∀ V ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ∃ y, frontier U = {y} := Iff.rfl

/-- Transport of `TopologicalSpace.endPoints` membership along a homeomorphism. -/
lemma _root_.Homeomorph.mem_endPoints_of_mem (e : X ≃ₜ Y) {x : X} (hx : x ∈ endPoints X) :
    e x ∈ endPoints Y := by
  intro V hV
  obtain ⟨U, hUo, hxU, hUV, y, hfr⟩ := hx (e ⁻¹' V) (e.continuous.continuousAt hV)
  refine ⟨e '' U, e.isOpenMap U hUo, mem_image_of_mem e hxU, image_subset_iff.mpr hUV, e y, ?_⟩
  rw [← e.image_frontier, hfr, image_singleton]

/-- Equivalence of `TopologicalSpace.endPoints` membership across a homeomorphism. -/
lemma _root_.Homeomorph.mem_endPoints_iff (e : X ≃ₜ Y) {x : X} :
    e x ∈ endPoints Y ↔ x ∈ endPoints X :=
  ⟨fun h ↦ e.symm_apply_apply x ▸ e.symm.mem_endPoints_of_mem h, e.mem_endPoints_of_mem⟩

/-- Every homeomorphism `e : X ≃ₜ Y` maps `endPoints X` bijectively onto `endPoints Y`. -/
theorem _root_.Homeomorph.image_endPoints (e : X ≃ₜ Y) : e '' endPoints X = endPoints Y := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [mem_image, e.injective.eq_iff, exists_eq_right, e.mem_endPoints_iff]

/-- In a `T₁` space `X`, if two preconnected subsets `A₁, A₂ ⊆ X` satisfy `A₁ ∩ A₂ = {x}` and both
contain points distinct from `x`, then `x ∉ endPoints X`. -/
theorem notMem_endPoints_of_inter_eq_singleton [T1Space X] {A₁ A₂ : Set X} {x : X}
    (hA₁ : IsPreconnected A₁) (hA₂ : IsPreconnected A₂) (h_inter : A₁ ∩ A₂ = {x})
    (h₁ : (A₁ \ {x}).Nonempty) (h₂ : (A₂ \ {x}).Nonempty) : x ∉ endPoints X := by
  obtain ⟨p₁, hp₁A, hp₁x⟩ := h₁
  obtain ⟨p₂, hp₂A, hp₂x⟩ := h₂
  have hx_mem : x ∈ A₁ ∩ A₂ := h_inter.symm ▸ mem_singleton x
  have hVo : IsOpen ({p₁, p₂}ᶜ : Set X) :=
    (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hxV : x ∈ ({p₁, p₂}ᶜ : Set X) := by
    simp [mem_compl_iff, mem_insert_iff, mem_singleton_iff, Ne.symm hp₁x, Ne.symm hp₂x]
  intro hx_end
  obtain ⟨U, hUo, hxU, hUV, y, hfr⟩ := hx_end ({p₁, p₂}ᶜ) (hVo.mem_nhds hxV)
  obtain ⟨y₁, hy₁A, hy₁fr⟩ := hA₁.inter_frontier_nonempty ⟨x, hx_mem.1, hxU⟩
    ⟨p₁, hp₁A, fun hp₁U ↦ hUV hp₁U (Or.inl rfl)⟩
  obtain ⟨y₂, hy₂A, hy₂fr⟩ := hA₂.inter_frontier_nonempty ⟨x, hx_mem.2, hxU⟩
    ⟨p₂, hp₂A, fun hp₂U ↦ hUV hp₂U (Or.inr rfl)⟩
  rw [hfr, mem_singleton_iff] at hy₁fr hy₂fr
  subst hy₁fr
  have hy_eq_x : y₁ = x := by
    have : y₁ ∈ A₁ ∩ A₂ := ⟨hy₁A, hy₂fr ▸ hy₂A⟩
    rwa [h_inter, mem_singleton_iff] at this
  subst hy_eq_x
  have hx_fr : y₁ ∈ frontier U := hfr ▸ mem_singleton y₁
  rw [frontier, hUo.interior_eq] at hx_fr
  exact hx_fr.2 hxU

/-- For `0 < r` in `unitInterval`, the topological frontier of `Set.Iio r` is `{r}`. -/
lemma frontier_Iio_unitInterval {r : unitInterval} (hr0 : 0 < r) :
    frontier (Iio r) = {r} := by
  have hcl : closure (Iio r) = Iic r := by
    refine Subset.antisymm (closure_minimal Iio_subset_Iic_self isClosed_Iic) fun z hz ↦ ?_
    rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hz) with hlt | heq
    · exact subset_closure (Subtype.coe_lt_coe.mp hlt)
    · obtain rfl : z = r := Subtype.ext heq
      rw [Metric.mem_closure_iff]; intro ε hε
      have hrpos : (0 : ℝ) < (z : ℝ) := hr0
      let s_val : ℝ := max 0 ((z : ℝ) - ε / 2)
      have hs_mem : s_val ∈ unitInterval :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [unitInterval.le_one z])⟩
      refine ⟨⟨s_val, hs_mem⟩, mem_Iio.mpr (Subtype.coe_lt_coe.mp (max_lt hrpos (by linarith))), ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by
        have : s_val ≤ (z : ℝ) := max_le hrpos.le (by linarith); linarith)]
      linarith [le_max_right 0 ((z : ℝ) - ε / 2)]
  rw [frontier, isOpen_Iio.interior_eq, hcl]
  ext z
  simp only [mem_sdiff, mem_Iic, mem_Iio, not_lt, mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- `0` is an intrinsic endpoint of `unitInterval`. -/
lemma zero_mem_endPoints_unitInterval : (0 : unitInterval) ∈ endPoints unitInterval := by
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : unitInterval := ⟨min (ε / 2) (1 / 2), le_min (by positivity) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have hr0 : (0 : unitInterval) < r := lt_min (half_pos hε) (by norm_num)
  refine ⟨Iio r, isOpen_Iio, hr0, fun z hz ↦ hball ?_, r, frontier_Iio_unitInterval hr0⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
    abs_of_nonneg (unitInterval.nonneg z)]
  have hzr : (z : ℝ) < min (ε / 2) (1 / 2) := Subtype.coe_lt_coe.mpr hz
  linarith [min_le_left (ε / 2) (1 / 2)]

/-- The intrinsic endpoint set of `unitInterval` is `{0, 1}`. -/
theorem endPoints_unitInterval : endPoints unitInterval = {0, 1} := by
  refine Subset.antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have ht0 : (0 : unitInterval) < t := unitInterval.pos_iff_ne_zero.mpr hnot.1
    have ht1 : t < (1 : unitInterval) := unitInterval.lt_one_iff_ne_one.mpr hnot.2
    have hinter : Icc (0 : unitInterval) t ∩ Icc t 1 = {t} := by
      ext z
      simp only [mem_inter_iff, mem_Icc, unitInterval.nonneg', unitInterval.le_one', true_and,
        and_true, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    exact notMem_endPoints_of_inter_eq_singleton isPreconnected_Icc isPreconnected_Icc hinter
      ⟨0, ⟨unitInterval.nonneg', ht0.le⟩, ht0.ne⟩ ⟨1, ⟨ht1.le, unitInterval.le_one'⟩, ht1.ne'⟩ ht
  · rcases ht with rfl | rfl
    · exact zero_mem_endPoints_unitInterval
    · rw [← unitInterval.symmHomeomorph.image_endPoints]
      exact ⟨0, zero_mem_endPoints_unitInterval, unitInterval.symm_zero⟩

/-- Under any homeomorphism `h : unitInterval ≃ₜ X`, `endPoints X = {h 0, h 1}`. -/
theorem endPoints_of_homeomorph_unitInterval (h : unitInterval ≃ₜ X) :
    endPoints X = {h 0, h 1} := by
  rw [← h.image_endPoints, endPoints_unitInterval, image_pair]

/-- For `a < b`, the endpoints of `Icc a b` are its boundary points `a` and `b`. -/
theorem endPoints_Icc {a b : ℝ} (hab : a < b) :
    endPoints (Icc a b) = {⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩} := by
  simpa using endPoints_of_homeomorph_unitInterval (iccHomeomorphUnitInterval hab).symm

/-- Every topological arc has exactly `2` intrinsic endpoints. -/
theorem IsTopologicalArc.card_endPoints (hX : IsTopologicalArc X) :
    Nat.card (endPoints X) = 2 := by
  obtain ⟨h⟩ := hX
  rw [endPoints_of_homeomorph_unitInterval h.symm, Nat.card_coe_set_eq,
    Set.ncard_pair (h.symm.injective.ne zero_ne_one)]

/-- The intrinsic endpoint set of a topological arc is finite. -/
lemma IsTopologicalArc.endPoints_finite (hX : IsTopologicalArc X) : (endPoints X).Finite := by
  obtain ⟨h⟩ := hX
  rw [endPoints_of_homeomorph_unitInterval h.symm]
  exact (finite_singleton _).insert _

/-- For `a < b`, `Icc a b` has exactly `2` intrinsic endpoints. -/
theorem card_endPoints_Icc {a b : ℝ} (hab : a < b) : Nat.card (endPoints (Icc a b)) = 2 :=
  (isTopologicalArc_Icc hab).card_endPoints

/-- On any topological arc `X`, `x ∈ endPoints X` if and only if `{x}ᶜ` is connected. -/
theorem IsTopologicalArc.mem_endPoints_iff_isConnected_compl (hX : IsTopologicalArc X) (x : X) :
    x ∈ endPoints X ↔ IsConnected ({x}ᶜ : Set X) := by
  obtain ⟨h⟩ := hX
  have hcompl : h '' ({x}ᶜ : Set X) = ({h x}ᶜ : Set unitInterval) := by
    rw [image_compl_eq h.bijective, image_singleton]
  have hconn_iff : IsConnected ({x}ᶜ : Set X) ↔ IsConnected ({h x}ᶜ : Set unitInterval) := by
    refine ⟨fun hc ↦ hcompl ▸ hc.image h h.continuous.continuousOn, fun hc ↦ ?_⟩
    have hpre : h.symm '' ({h x}ᶜ : Set unitInterval) = ({x}ᶜ : Set X) := by
      rw [image_compl_eq h.symm.bijective, image_singleton, h.symm_apply_apply]
    exact hpre ▸ hc.image h.symm h.symm.continuous.continuousOn
  rw [← h.mem_endPoints_iff, hconn_iff, endPoints_unitInterval]
  constructor
  · rintro (ht0 | ht1)
    · rw [ht0]
      have heq : ({0}ᶜ : Set unitInterval) = Ioc 0 1 := by
        ext z; simp only [mem_compl_iff, mem_singleton_iff, mem_Ioc, unitInterval.le_one', and_true]
        exact ⟨unitInterval.pos_iff_ne_zero.mpr, ne_of_gt⟩
      exact heq ▸ isConnected_Ioc zero_lt_one
    · rw [mem_singleton_iff.mp ht1]
      have heq : ({1}ᶜ : Set unitInterval) = Ico 0 1 := by
        ext z; simp only [mem_compl_iff, mem_singleton_iff, mem_Ico, unitInterval.nonneg', true_and]
        exact ⟨unitInterval.lt_one_iff_ne_one.mpr, ne_of_lt⟩
      exact heq ▸ isConnected_Ico zero_lt_one
  · intro hc
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have ht_cut : (univ : Set unitInterval).IsCutPoint (h x) :=
      (Set.isCutPoint_univ_unitInterval_iff (h x)).mpr
        ⟨unitInterval.pos_iff_ne_zero.mpr hnot.1, unitInterval.lt_one_iff_ne_one.mpr hnot.2⟩
    have hdiff : (univ : Set unitInterval) \ {h x} = {h x}ᶜ :=
      sdiff_eq_compl_inter.trans (inter_univ _)
    exact (Set.isCutPoint_iff.mp ht_cut).2.2 (hdiff ▸ hc.isPreconnected)

/-- The intrinsic endpoints of a subset `A ⊆ X` viewed in the ambient space `X`. -/
def subEndPoints (A : Set X) : Set X := Subtype.val '' endPoints A

lemma subEndPoints_def (A : Set X) : subEndPoints A = Subtype.val '' endPoints A := rfl

@[simp, grind =]
lemma mem_subEndPoints_iff {A : Set X} {x : X} :
    x ∈ subEndPoints A ↔ ∃ a : A, a ∈ endPoints A ∧ (a : X) = x := Iff.rfl

/-- For `a < b` in `ℝ`, `subEndPoints (Icc a b) = {a, b}`. -/
theorem subEndPoints_Icc {a b : ℝ} (hab : a < b) : subEndPoints (Icc a b) = {a, b} := by
  rw [subEndPoints, endPoints_Icc hab, image_pair]

/-- The open arc interior `A \ subEndPoints A` of a subset `A ⊆ X`. -/
def arcOpenInterior (A : Set X) : Set X := A \ subEndPoints A

lemma arcOpenInterior_def (A : Set X) : arcOpenInterior A = A \ subEndPoints A := rfl

@[simp, grind =]
lemma mem_arcOpenInterior_iff {A : Set X} {x : X} :
    x ∈ arcOpenInterior A ↔ x ∈ A ∧ x ∉ subEndPoints A := Iff.rfl

/-- The subset endpoint set `subEndPoints A` of any arc subset `A` is finite. -/
lemma IsArcSubset.subEndPoints_finite {A : Set X} (hA : IsArcSubset A) : (subEndPoints A).Finite :=
  (IsTopologicalArc.endPoints_finite hA).image Subtype.val

/-- Every intrinsic endpoint of a subset `A ⊆ X` belongs to `A`. -/
lemma subEndPoints_subset {A : Set X} : subEndPoints A ⊆ A := by
    rintro _ ⟨x, _, rfl⟩; exact x.property

/-- For every arc subset `A ⊆ X`, `arcOpenInterior A` is homeomorphic to `Ioo (0 : ℝ) 1`. -/
theorem IsArcSubset.nonempty_homeomorph_Ioo {A : Set X} (hA : IsArcSubset A) :
    Nonempty (arcOpenInterior A ≃ₜ Ioo (0 : ℝ) 1) := by
  obtain ⟨h⟩ := hA
  have hend : endPoints A = {h.symm 0, h.symm 1} := endPoints_of_homeomorph_unitInterval h.symm
  let g : Ioo (0 : unitInterval) 1 → X := fun t ↦ (h.symm t.val : X)
  have hg : Topology.IsEmbedding g :=
    Topology.IsEmbedding.subtypeVal.comp
      (h.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hrng : range g = arcOpenInterior A := by
    ext x
    simp only [g, mem_range, arcOpenInterior, mem_sdiff, subEndPoints, hend, image_pair,
      mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(h.symm t.val).property, fun h0 ↦ t.property.1.ne' (h.symm.injective (Subtype.ext h0)),
        fun h1 ↦ t.property.2.ne (h.symm.injective (Subtype.ext h1))⟩
    · rintro ⟨hxA, hx0, hx1⟩
      refine ⟨⟨h ⟨x, hxA⟩, ?_, ?_⟩, by simp⟩
      · refine unitInterval.pos_iff_ne_zero.mpr fun h0 ↦ hx0 ?_
        have := congrArg (fun u ↦ (h.symm u : X)) h0; simpa using this
      · refine unitInterval.lt_one_iff_ne_one.mpr fun h1 ↦ hx1 ?_
        have := congrArg (fun u ↦ (h.symm u : X)) h1; simpa using this
  exact ⟨(hg.toHomeomorph.trans (Homeomorph.setCongr hrng)).symm.trans
    unitIntervalIooHomeomorphRealIoo⟩

end TopologicalArcsAndEndPoints

section ArcBetween

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `A ⊆ X` is an *arc between* `x` and `y` if there exists a topological embedding
`f : unitInterval → X` with `range f = A`, `f 0 = x`, and `f 1 = y`. -/
def IsArcBetween (A : Set X) (x y : X) : Prop :=
  ∃ f : unitInterval → X, Topology.IsEmbedding f ∧ range f = A ∧ f 0 = x ∧ f 1 = y

lemma isArcBetween_def (A : Set X) (x y : X) :
    IsArcBetween A x y =
      (∃ f : unitInterval → X, Topology.IsEmbedding f ∧ range f = A ∧ f 0 = x ∧ f 1 = y) := rfl

@[simp, grind =]
lemma isArcBetween_iff {A : Set X} {x y : X} :
    IsArcBetween A x y ↔
      ∃ f : unitInterval → X, Topology.IsEmbedding f ∧ range f = A ∧ f 0 = x ∧ f 1 = y := Iff.rfl

/-- The endpoints `x` and `y` of an arc between `x` and `y` are distinct. -/
lemma IsArcBetween.ne {A : Set X} {x y : X} (h : IsArcBetween A x y) : x ≠ y := by
  obtain ⟨f, hf, _, rfl, rfl⟩ := h; exact hf.injective.ne zero_ne_one

/-- The first endpoint `x` of an arc `A` between `x` and `y` lies in `A`. -/
lemma IsArcBetween.fst_mem {A : Set X} {x y : X} (h : IsArcBetween A x y) : x ∈ A := by
  obtain ⟨f, _, rfl, rfl, _⟩ := h; exact mem_range_self 0

/-- The second endpoint `y` of an arc `A` between `x` and `y` lies in `A`. -/
lemma IsArcBetween.snd_mem {A : Set X} {x y : X} (h : IsArcBetween A x y) : y ∈ A := by
  obtain ⟨f, _, rfl, _, rfl⟩ := h; exact mem_range_self 1

/-- Reversing the parameterization of an arc between `x` and `y` yields an arc between `y` and `x`.
-/
theorem IsArcBetween.symm {A : Set X} {x y : X} (h : IsArcBetween A x y) : IsArcBetween A y x := by
  obtain ⟨f, hf, hrng, h0, h1⟩ := h
  refine ⟨f ∘ unitInterval.symmHomeomorph, hf.comp unitInterval.symmHomeomorph.isEmbedding, ?_,
    by simp [h1], by simp [h0]⟩
  rw [range_comp, unitInterval.symmHomeomorph.surjective.range_eq, image_univ, hrng]

/-- Every arc between `x` and `y` is an arc subset. -/
theorem IsArcBetween.isArcSubset {A : Set X} {x y : X} (h : IsArcBetween A x y) : IsArcSubset A :=
  let ⟨_, hf, hrng, _, _⟩ := h; ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hrng)).symm⟩

/-- Every arc between `x` and `y` is a continuum. -/
lemma IsArcBetween.isContinuum {A : Set X} {x y : X} (h : IsArcBetween A x y) : IsContinuum A :=
  h.isArcSubset.isContinuum

/-- A topological embedding `g : X → Y` maps an arc `A` between `x` and `y` to an arc `g '' A`
between `g x` and `g y`. -/
lemma IsArcBetween.image_of_isEmbedding {A : Set X} {x y : X} (h : IsArcBetween A x y)
    {g : X → Y} (hg : Topology.IsEmbedding g) : IsArcBetween (g '' A) (g x) (g y) := by
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := h
  exact ⟨g ∘ f, hg.comp hf, range_comp g f, rfl, rfl⟩

/-- The intrinsic subset endpoints of an arc `A` between `x` and `y` are `{x, y}`. -/
theorem IsArcBetween.subEndPoints_eq {A : Set X} {x y : X} (h : IsArcBetween A x y) :
    subEndPoints A = {x, y} := by
  obtain ⟨f, hf, hrng, rfl, rfl⟩ := h
  let e : unitInterval ≃ₜ A := hf.toHomeomorph.trans (Homeomorph.setCongr hrng)
  have he0 : (e 0 : X) = f 0 := rfl
  have he1 : (e 1 : X) = f 1 := rfl
  rw [subEndPoints, endPoints_of_homeomorph_unitInterval e, image_pair, he0, he1]

/-- Every arc subset `A ⊆ X` is an arc between its two distinct intrinsic subset endpoints. -/
theorem IsArcSubset.exists_isArcBetween {A : Set X} (hA : IsArcSubset A) :
    ∃ x y : X, x ≠ y ∧ IsArcBetween A x y ∧ subEndPoints A = {x, y} := by
  obtain ⟨h⟩ := hA
  let f : unitInterval → X := Subtype.val ∘ h.symm
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp h.symm.isEmbedding
  have hrng : range f = A := by rw [range_comp, h.symm.surjective.range_eq]; simp
  have hab : IsArcBetween A (f 0) (f 1) := ⟨f, hf, hrng, rfl, rfl⟩
  exact ⟨f 0, f 1, hab.ne, hab, hab.subEndPoints_eq⟩

/-- For any embedding `f : unitInterval → X` and `s < t`, `f '' Icc s t` is an arc between `f s`
and `f t`. -/
theorem IsArcBetween.subarc {f : unitInterval → X} (hf : Topology.IsEmbedding f)
    {s t : unitInterval} (hst : s < t) : IsArcBetween (f '' Icc s t) (f s) (f t) := by
  have hst_real : (s : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mpr hst
  let φ : unitInterval → unitInterval := fun u ↦
    ⟨((iccHomeomorphUnitInterval hst_real).symm u : ℝ),
      s.property.1.trans ((iccHomeomorphUnitInterval hst_real).symm u).property.1,
      ((iccHomeomorphUnitInterval hst_real).symm u).property.2.trans t.property.2⟩
  have hφ_cont : Continuous φ := Continuous.subtype_mk
    (continuous_subtypeVal.comp (iccHomeomorphUnitInterval hst_real).symm.continuous) _
  have hφ_inj : Function.Injective φ := fun u v huv ↦
    (iccHomeomorphUnitInterval hst_real).symm.injective
      (Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) huv))
  have hφ_emb : Topology.IsEmbedding φ := (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding
  have hφ_rng : range φ = Icc s t := by
    ext z; simp only [φ, mem_range, mem_Icc]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨((iccHomeomorphUnitInterval hst_real).symm u).property.1,
        ((iccHomeomorphUnitInterval hst_real).symm u).property.2⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨iccHomeomorphUnitInterval hst_real ⟨z.val, hz1, hz2⟩, by ext; simp⟩⟩
  refine ⟨f ∘ φ, hf.comp hφ_emb, by rw [range_comp, hφ_rng], ?_, ?_⟩
  · simp only [Function.comp_apply]; congr 1; ext; simp [φ]
  · simp only [Function.comp_apply]; congr 1; ext; simp [φ]

/-- Any interior point `z ∈ A \ {x, y}` of an arc `A` between `x` and `y` splits `A` into two
subarcs `A₁, A₂` between `x, z` and `z, y` meeting exclusively at `{z}`. -/
theorem IsArcBetween.exists_split {A : Set X} {x y z : X} (h : IsArcBetween A x y)
    (hzA : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ A₁ A₂ : Set X,
      IsArcBetween A₁ x z ∧ IsArcBetween A₂ z y ∧ A₁ ∪ A₂ = A ∧ A₁ ∩ A₂ = {z} := by
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := h
  obtain ⟨t, rfl⟩ := hzA
  have ht0 : (0 : unitInterval) < t := unitInterval.pos_iff_ne_zero.mpr fun h0 ↦ hzx (h0 ▸ rfl)
  have ht1 : t < (1 : unitInterval) := unitInterval.lt_one_iff_ne_one.mpr fun h1 ↦ hzy (h1 ▸ rfl)
  refine ⟨f '' Icc 0 t, f '' Icc t 1, IsArcBetween.subarc hf ht0, IsArcBetween.subarc hf ht1, ?_,
    ?_⟩
  · have huniv : Icc (0 : unitInterval) t ∪ Icc t 1 = univ := by
      ext u
      simp only [mem_union, mem_Icc, unitInterval.nonneg', unitInterval.le_one', true_and,
        and_true, mem_univ, iff_true]
      exact le_total u t
    rw [← image_union, huniv, image_univ]
  · rw [← image_inter hf.injective]
    have hinter : Icc (0 : unitInterval) t ∩ Icc t 1 = {t} := by
      ext u
      simp only [mem_inter_iff, mem_Icc, unitInterval.nonneg', unitInterval.le_one', true_and,
        and_true, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [hinter, image_singleton]

/-- Every nontrivial continuum `K` contained in an arc subset `A` is the image `f '' Icc c d`
(`c < d`) under a topological embedding `f : unitInterval → X` with `range f = A`. -/
lemma IsArcSubset.exists_embedding_Icc_of_isContinuum_of_nontrivial {A K : Set X}
    (hA : IsArcSubset A) (hKA : K ⊆ A) (hK : IsContinuum K) (hnt : K.Nontrivial) :
    ∃ (f : unitInterval → X) (c d : unitInterval),
      Topology.IsEmbedding f ∧ range f = A ∧ c < d ∧ K = f '' Icc c d := by
  obtain ⟨h⟩ := hA
  let f : unitInterval → X := Subtype.val ∘ h.symm
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp h.symm.isEmbedding
  have hrng : range f = A := by rw [range_comp, h.symm.surjective.range_eq]; simp
  let J : Set unitInterval := f ⁻¹' K
  have hJ_img : f '' J = K := image_preimage_eq_of_subset (hrng ▸ hKA)
  have hJ_homeo : J ≃ₜ K := (hf.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, hJ_img]))
  have hJ_cont : IsContinuum J := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
    have hcomp : IsCompact J := isCompact_iff_compactSpace.mpr hJ_homeo.symm.compactSpace
    have hconn : IsConnected J := isConnected_iff_connectedSpace.mpr
      (hJ_homeo.symm.surjective.connectedSpace hJ_homeo.symm.continuous)
    exact isContinuum_iff.mpr ⟨hconn.nonempty, hcomp, hconn⟩
  have hJ_nt : J.Nontrivial := by
    obtain ⟨p, hpK, q, hqK, hpq⟩ := hnt
    obtain ⟨s, rfl⟩ := hrng ▸ hKA hpK
    obtain ⟨t, rfl⟩ := hrng ▸ hKA hqK
    exact ⟨s, hpK, t, hqK, fun hst ↦ hpq (hst ▸ rfl)⟩
  obtain ⟨c, d, hcd, hJ_eq⟩ := hJ_cont.exists_lt_and_eq_Icc hJ_nt
  exact ⟨f, c, d, hf, hrng, hcd, by rw [← hJ_img, hJ_eq]⟩

/-- Every nontrivial continuum `K` contained in an arc subset `A` is itself an arc subset. -/
theorem IsArcSubset.of_isContinuum_of_nontrivial {A K : Set X}
    (hA : IsArcSubset A) (hKA : K ⊆ A) (hK : IsContinuum K) (hnt : K.Nontrivial) :
    IsArcSubset K := by
  obtain ⟨f, c, d, hf, _, hcd, rfl⟩ :=
    hA.exists_embedding_Icc_of_isContinuum_of_nontrivial hKA hK hnt
  exact (IsArcBetween.subarc hf hcd).isArcSubset

/-- For any nontrivial continuum `K` contained in an arc subset `A`, `subEndPoints A ∩ K ⊆
subEndPoints K`. -/
theorem IsArcSubset.subEndPoints_inter_subset {A K : Set X}
    (hA : IsArcSubset A) (hKA : K ⊆ A) (hK : IsContinuum K) (hnt : K.Nontrivial) :
    subEndPoints A ∩ K ⊆ subEndPoints K := by
  obtain ⟨f, c, d, hf, hrng, hcd, hK_eq⟩ :=
    hA.exists_embedding_Icc_of_isContinuum_of_nontrivial hKA hK hnt
  have harc : IsArcBetween K (f c) (f d) := hK_eq ▸ IsArcBetween.subarc hf hcd
  have hA_end : subEndPoints A = {f 0, f 1} := IsArcBetween.subEndPoints_eq ⟨f, hf, hrng, rfl, rfl⟩
  rw [hA_end, harc.subEndPoints_eq]
  rintro _ ⟨hv_end, hvK⟩
  have hvJ : ∀ u : unitInterval, f u ∈ K → u ∈ Icc c d := fun u hu ↦ by
    rw [hK_eq, mem_image] at hu; obtain ⟨w, hw, hwu⟩ := hu; exact hf.injective hwu ▸ hw
  rcases hv_end with rfl | rfl
  · exact Or.inl (le_antisymm (hvJ 0 hvK).1 unitInterval.nonneg' ▸ rfl)
  · exact Or.inr (le_antisymm unitInterval.le_one' (hvJ 1 hvK).2 ▸ rfl)

/-- In a Hausdorff space, concatenating an arc `A₁` between `x` and `y` with an arc `A₂` between
`y` and `z` meeting `A₁` exclusively at `{y}` produces an arc `A₁ ∪ A₂` between `x` and `z`. -/
theorem IsArcBetween.union [T2Space X] {A₁ A₂ : Set X} {x y z : X}
    (h₁ : IsArcBetween A₁ x y) (h₂ : IsArcBetween A₂ y z) (h_inter : A₁ ∩ A₂ = {y}) :
    IsArcBetween (A₁ ∪ A₂) x z := by
  obtain ⟨f₁, hf₁, rfl, h₁0, h₁1⟩ := h₁
  obtain ⟨f₂, hf₂, rfl, h₂0, h₂1⟩ := h₂
  let γ₁ : Path x y := ⟨⟨f₁, hf₁.continuous⟩, h₁0, h₁1⟩
  let γ₂ : Path y z := ⟨⟨f₂, hf₂.continuous⟩, h₂0, h₂1⟩
  let γ : Path x z := γ₁.trans γ₂
  have hinj : Function.Injective γ := by
    intro s t hst
    have hst' : (γ₁.trans γ₂) s = (γ₁.trans γ₂) t := hst
    rw [Path.trans_apply, Path.trans_apply] at hst'
    split_ifs at hst' with hs ht ht <;> dsimp [γ₁, γ₂] at hst'
    · have h2 : (⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs⟩⟩ :
          unitInterval) =
          ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩ :=
        hf₁.injective hst'
      exact Subtype.ext (by have := congrArg Subtype.val h2; dsimp at this; linarith)
    · have hy_mem : f₁ ⟨2 * (s : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs⟩⟩ ∈
          range f₁ ∩ range f₂ := ⟨mem_range_self _, hst' ▸ mem_range_self _⟩
      rw [h_inter, mem_singleton_iff] at hy_mem
      have ht_eq : f₂ ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩ = f₂ 0 := by
        rw [← hst', hy_mem, h₂0]
      have ht_half := congrArg Subtype.val (hf₂.injective ht_eq)
      dsimp at ht_half; linarith [not_le.mp ht]
    · have hy_mem : f₂ ⟨2 * (s : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.property.2⟩⟩ ∈
          range f₁ ∩ range f₂ := ⟨hst' ▸ mem_range_self _, mem_range_self _⟩
      rw [h_inter, mem_singleton_iff] at hy_mem
      have hs_eq : f₂ ⟨2 * (s : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.property.2⟩⟩ = f₂ 0 := by
        rw [hy_mem, h₂0]
      have hs_half := congrArg Subtype.val (hf₂.injective hs_eq)
      dsimp at hs_half; linarith [not_le.mp hs]
    · have h2 : (⟨2 * (s : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.property.2⟩⟩ : unitInterval) =
          ⟨2 * (t : ℝ) - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩ :=
        hf₂.injective hst'
      exact Subtype.ext (by have := congrArg Subtype.val h2; dsimp at this; linarith)
  exact ⟨γ, (γ.continuous.isClosedEmbedding hinj).isEmbedding, Path.trans_range γ₁ γ₂, γ.source,
    γ.target⟩

/-- First-hit subarc extraction: if `A` is an arc between `x` and `y`, `K ⊆ X` is closed, `x ∉ K`,
and `y ∈ K`, there exist `z ∈ A ∩ K` and a subarc `B ⊆ A` between `x` and `z` with `B ∩ K = {z}`.
-/
theorem IsArcBetween.exists_subarc_inter_eq_singleton {A K : Set X} {x y : X}
    (h : IsArcBetween A x y) (hK : IsClosed K) (hxK : x ∉ K) (hyK : y ∈ K) :
    ∃ z ∈ A ∩ K, ∃ B ⊆ A, IsArcBetween B x z ∧ B ∩ K = {z} := by
  obtain ⟨f, hf, rfl, rfl, h1⟩ := h
  let S : Set ℝ := Subtype.val '' (f ⁻¹' K)
  have hSne : S.Nonempty := ⟨(1 : ℝ), ⟨1, by simpa [h1] using hyK, rfl⟩⟩
  have hScomp : IsCompact S :=
    ((hK.preimage hf.continuous).isCompact).image continuous_subtypeVal
  obtain ⟨t₀, ht₀K, ht₀_eq⟩ := hScomp.sInf_mem hSne
  have ht₀_pos : (0 : unitInterval) < t₀ :=
    unitInterval.pos_iff_ne_zero.mpr fun h0 ↦ hxK (h0 ▸ ht₀K)
  refine ⟨f t₀, ⟨mem_range_self t₀, ht₀K⟩, f '' Icc 0 t₀, image_subset_range f _,
    IsArcBetween.subarc hf ht₀_pos, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨s, hs, rfl⟩, hsK⟩
    have ht₀_le : t₀ ≤ s := by
      rw [← Subtype.coe_le_coe, ht₀_eq]; exact csInf_le hScomp.bddBelow ⟨s, hsK, rfl⟩
    rw [mem_singleton_iff, le_antisymm hs.2 ht₀_le]
  · rintro _ rfl
    exact ⟨⟨t₀, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩, ht₀K⟩

/-- Positive non-vacuity witness for `IsTopologicalArc` on a `[Nontrivial]` space. -/
theorem exists_nontrivial_isTopologicalArc :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), IsTopologicalArc X :=
  ⟨unitInterval, inferInstance, inferInstance, isTopologicalArc_unitInterval⟩

/-- Negative non-tautology witness for `IsTopologicalArc` on `ℝ`. -/
theorem exists_nontrivial_not_isTopologicalArc :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), ¬ IsTopologicalArc X := by
  refine ⟨ℝ, inferInstance, inferInstance, fun h ↦ ?_⟩
  have : CompactSpace ℝ := h.compactSpace
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set ℝ)).bddAbove
  linarith [hM (mem_univ (M + 1))]

/-- Positive witness for `IsArcSubset` in `ℝ`. -/
theorem exists_isArcSubset_real : ∃ A : Set ℝ, IsArcSubset A :=
  ⟨Icc 0 1, isArcSubset_Icc zero_lt_one⟩

/-- Negative witness for `IsArcSubset` on a nontrivial subset of `ℝ`. -/
theorem exists_not_isArcSubset_real : ∃ (A : Set ℝ) (_ : A.Nontrivial), ¬ IsArcSubset A :=
  ⟨{0, 1}, ⟨0, Or.inl rfl, 1, Or.inr rfl, zero_ne_one⟩,
    fun h ↦ not_isContinuum_pair_zero_one_real h.isContinuum⟩

/-- Positive witness for `IsArcBetween` with distinct endpoints in `ℝ`. -/
theorem exists_ne_and_isArcBetween_real :
    ∃ (A : Set ℝ) (x y : ℝ) (_ : x ≠ y), IsArcBetween A x y := by
  obtain ⟨x, y, hne, harc, _⟩ := (isArcSubset_Icc zero_lt_one).exists_isArcBetween
  exact ⟨Icc 0 1, x, y, hne, harc⟩

/-- Negative witness for `IsArcBetween` with distinct points in `ℝ`. -/
theorem exists_ne_and_not_isArcBetween_real :
    ∃ (A : Set ℝ) (x y : ℝ) (_ : x ≠ y), ¬ IsArcBetween A x y := by
  obtain ⟨A, _, hnot⟩ := exists_not_isArcSubset_real
  exact ⟨A, 0, 1, zero_ne_one, fun h ↦ hnot h.isArcSubset⟩

end ArcBetween

end TopologicalSpace
