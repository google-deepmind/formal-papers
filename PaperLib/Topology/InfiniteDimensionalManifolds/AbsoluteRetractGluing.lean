module

public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import PaperLib.Topology.Metrizable.PartialCylinder
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

import PaperLib.Topology.BorsukUlam.WindingDegree
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology

/-!
# Borsuk Gluing, Joins, Mapping Cylinders, and Geometric Polyhedra as Absolute Retracts

This module develops gluing and permanence theorems for metrizable absolute retracts
($\mathrm{AR}(\mathfrak{M})$) and metrizable absolute neighborhood retracts
($\mathrm{ANR}(\mathfrak{M})$) under standard Lean axioms: Borsuk's closed-union and `ClosedGluing`
theorems, $\mathrm{AR}(\mathfrak{M})$ permanence of `MetrizableJoin`, bounded-Lipschitz join
retractions onto `MetrizableCylinder` and `PartialMetrizableCylinder`, $\mathrm{ANR}(\mathfrak{M})$
and $\mathrm{AR}(\mathfrak{M})$ theorems for locally finite `Geometry.SimplicialComplex` polyhedra,
and concrete interval, cylinder, segment, and `Circle` sharpness witnesses.

## Main declarations

- `TopologicalSpace.isAbsoluteRetractForMetrizable_of_isClosed_union`,
  `TopologicalSpace.ClosedGluing.isAbsoluteRetractForMetrizable`,
  `TopologicalSpace.ClosedGluing.isAbsoluteNeighborhoodRetractForMetrizable`
- `TopologicalSpace.MetrizableJoin.isAbsoluteRetractForMetrizable`,
  `TopologicalSpace.MetrizableCylinder.exists_retraction_join`,
  `TopologicalSpace.MetrizableCylinder.isAbsoluteRetractForMetrizable`,
  `TopologicalSpace.PartialMetrizableCylinder.isAbsoluteRetractForMetrizable`
- `Geometry.SimplicialComplex.isAbsoluteNeighborhoodRetractForMetrizable_space`,
  `Geometry.SimplicialComplex.isAbsoluteRetractForMetrizable_space`,
  `TopologicalSpace.not_isAbsoluteRetractForMetrizable_circle`

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
universe u v w

namespace TopologicalSpace

/-! ### 1. Borsuk's Closed-Union and Closed-Gluing AR Theorems -/

private lemma continuous_pasting_of_isClosed {W Y : Type*} [TopologicalSpace W]
    [TopologicalSpace Y] {C₁ C₂ : Set W} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hcov : C₁ ∪ C₂ = Set.univ) (g₁ : C(C₁, Y)) (g₂ : C(C₂, Y))
    (h_agree : ∀ w (h₁ : w ∈ C₁) (h₂ : w ∈ C₂), g₁ ⟨w, h₁⟩ = g₂ ⟨w, h₂⟩) :
    ∃ g : C(W, Y),
      (∀ w (hw : w ∈ C₁), g w = g₁ ⟨w, hw⟩) ∧ (∀ w (hw : w ∈ C₂), g w = g₂ ⟨w, hw⟩) := by
  classical
  have hcov_mem (w : W) : w ∈ C₁ ∨ w ∈ C₂ := by rw [← mem_union, hcov]; trivial
  let g_fun : W → Y := fun w ↦
    if hw₁ : w ∈ C₁ then g₁ ⟨w, hw₁⟩ else g₂ ⟨w, (hcov_mem w).resolve_left hw₁⟩
  have hg₁ : ∀ w (hw : w ∈ C₁), g_fun w = g₁ ⟨w, hw⟩ := fun _ hw ↦ dite_eq_left hw
  have hg₂ : ∀ w (hw : w ∈ C₂), g_fun w = g₂ ⟨w, hw⟩ := fun w hw₂ ↦
    if hw₁ : w ∈ C₁ then (dite_eq_left hw₁).trans (h_agree w hw₁ hw₂) else dite_eq_right hw₁
  have hc₁ : ContinuousOn g_fun C₁ :=
    continuousOn_iff_continuous_domRestrict.mpr (g₁.continuous.congr fun ⟨w, hw⟩ ↦ (hg₁ w hw).symm)
  have hc₂ : ContinuousOn g_fun C₂ :=
    continuousOn_iff_continuous_domRestrict.mpr (g₂.continuous.congr fun ⟨w, hw⟩ ↦ (hg₂ w hw).symm)
  exact ⟨⟨g_fun, continuousOn_univ.mp (hcov ▸ hc₁.union_of_isClosed hc₂ hC₁ hC₂)⟩, hg₁, hg₂⟩

private lemma exists_global_extension_of_closed_cover {M : Type u} [TopologicalSpace M]
    {M₁ M₂ : Set M} (h₁ : IsAbsoluteRetractForMetrizable ↥M₁)
    (h₂ : IsAbsoluteRetractForMetrizable ↥M₂) (h₁₂ : IsAbsoluteRetractForMetrizable ↥(M₁ ∩ M₂))
    {Z : Type v} [TopologicalSpace Z] [MetrizableSpace Z] {A : Set Z} (hA : IsClosed A)
    {Z₁ Z₂ : Set Z} (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hZcov : Z₁ ∪ Z₂ = Set.univ)
    (f : C(A, M)) (hf₁ : ∀ x : A, x.val ∈ Z₁ → f x ∈ M₁) (hf₂ : ∀ x : A, x.val ∈ Z₂ → f x ∈ M₂) :
    ∃ F : C(Z, M), F.restrict A = f := by
  let Z₀ : Set Z := Z₁ ∩ Z₂; have hZ₀_cl : IsClosed Z₀ := hZ₁.inter hZ₂
  obtain ⟨F₀, hF₀⟩ := h₁₂.exists_extension (hA.preimage continuous_subtypeVal)
    ⟨fun x : (Subtype.val : ↥Z₀ → Z) ⁻¹' A ↦
      ⟨f ⟨x.val.val, x.property⟩, hf₁ ⟨x.val.val, x.property⟩ x.val.property.1, hf₂ ⟨x.val.val,
          x.property⟩ x.val.property.2⟩,
      (f.continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).subtype_mk _⟩
  have h_sub3 {S T : Set Z} (U : Set Z) : Continuous fun
      c : (fun k : (Subtype.val : ↥S →
          Z) ⁻¹' T ↦ k.val.val) ⁻¹' U ↦ (⟨c.val.val.val, c.property⟩ : U) :=
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have h_branch (Zi : Set Z) (Mi : Set M) (hMi : IsAbsoluteRetractForMetrizable ↥Mi)
      (hfZi : ∀ x : A, x.val ∈ Zi → f x ∈ Mi) (hsubMi : ∀ y : ↥(M₁ ∩ M₂), y.val ∈ Mi) :
      ∃ Fi : C(↥Zi, ↥Mi), (∀ (z : ↥Zi) (hzA : z.val ∈ A), (Fi z : M) = f ⟨z.val, hzA⟩) ∧
        (∀ (z : ↥Zi) (hz₀ : z.val ∈ Z₀), (Fi z : M) = (F₀ ⟨z.val, hz₀⟩).val) := by
    obtain ⟨gi, hgi_A, hgi_0⟩ := continuous_pasting_of_isClosed
      (hA.preimage (continuous_subtypeVal.comp continuous_subtypeVal))
      (hZ₀_cl.preimage (continuous_subtypeVal.comp continuous_subtypeVal))
      (Set.eq_univ_of_forall fun k : (Subtype.val : ↥Zi → Z) ⁻¹' (A ∪ Z₀) ↦ k.property)
      ⟨fun c ↦ ⟨f ⟨c.val.val.val, c.property⟩, hfZi ⟨c.val.val.val, c.property⟩ c.val.val.property⟩,
        (f.continuous.comp (h_sub3 A)).subtype_mk _⟩
      ⟨fun c ↦ ⟨(F₀ ⟨c.val.val.val, c.property⟩).val, hsubMi (F₀ ⟨c.val.val.val, c.property⟩)⟩,
        ((continuous_subtypeVal.comp F₀.continuous).comp (h_sub3 Z₀)).subtype_mk _⟩
      fun k hkA hk0 ↦ Subtype.ext (congrArg Subtype.val congr($(hF₀) ⟨⟨k.val.val, hk0⟩, hkA⟩)).symm
    obtain ⟨Fi, hFi⟩ := hMi.exists_extension ((hA.union hZ₀_cl).preimage continuous_subtypeVal) gi
    exact ⟨Fi, fun z hzA ↦ (congrArg Subtype.val congr($(hFi) ⟨z, Or.inl hzA⟩)).trans
        (congrArg Subtype.val (hgi_A ⟨z, Or.inl hzA⟩ hzA)),
      fun z hz₀ ↦ (congrArg Subtype.val congr($(hFi) ⟨z, Or.inr hz₀⟩)).trans
        (congrArg Subtype.val (hgi_0 ⟨z, Or.inr hz₀⟩ hz₀))⟩
  obtain ⟨F₁, hF₁_A, hF₁_0⟩ := h_branch Z₁ M₁ h₁ hf₁ fun y ↦ y.property.1
  obtain ⟨F₂, hF₂_A, hF₂_0⟩ := h_branch Z₂ M₂ h₂ hf₂ fun y ↦ y.property.2
  obtain ⟨F, hF_1, hF_2⟩ := continuous_pasting_of_isClosed hZ₁ hZ₂ hZcov
    (ContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩ F₁)
    (ContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩ F₂)
    fun z hz₁ hz₂ ↦ (hF₁_0 ⟨z, hz₁⟩ ⟨hz₁, hz₂⟩).trans (hF₂_0 ⟨z, hz₂⟩ ⟨hz₁, hz₂⟩).symm
  exact ⟨F, ContinuousMap.ext fun x ↦
    (show x.val ∈ Z₁ ∨ x.val ∈ Z₂ by rw [← mem_union, hZcov]; trivial).elim
      (fun hx₁ ↦ (hF_1 x.val hx₁).trans (hF₁_A ⟨x.val, hx₁⟩ x.property))
      (fun hx₂ ↦ (hF_2 x.val hx₂).trans (hF₂_A ⟨x.val, hx₂⟩ x.property))⟩

/-- **Borsuk's closed-union theorem for absolute retracts**: if a metrizable space $M$ is covered
by closed subsets $M_1, M_2$ with $M_1, M_2, M_1 \cap M_2 \in \mathrm{AR}(\mathfrak{M})$, then
$M \in \mathrm{AR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable_of_isClosed_union {M : Type u}
    [TopologicalSpace M] [MetrizableSpace M] {M₁ M₂ : Set M}
    (hM₁_closed : IsClosed M₁) (hM₂_closed : IsClosed M₂) (hcov : M₁ ∪ M₂ = Set.univ)
    (h₁ : IsAbsoluteRetractForMetrizable ↥M₁) (h₂ : IsAbsoluteRetractForMetrizable ↥M₂)
    (h₁₂ : IsAbsoluteRetractForMetrizable ↥(M₁ ∩ M₂)) : IsAbsoluteRetractForMetrizable M := by
  have hcov_mem (m : M) : m ∈ M₁ ∨ m ∈ M₂ := by rw [← mem_union, hcov]; trivial
  refine isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA f ↦ ?_
  let : MetricSpace Z := metrizableSpaceMetric Z
  let A₁ : Set Z := Subtype.val '' (f ⁻¹' M₁); let A₂ : Set Z := Subtype.val '' (f ⁻¹' M₂)
  have hA₁_cl : IsClosed A₁ := hA.isClosedMap_subtypeVal _ (hM₁_closed.preimage f.continuous)
  have hA₂_cl : IsClosed A₂ := hA.isClosedMap_subtypeVal _ (hM₂_closed.preimage f.continuous)
  have h_one {Mi : Set M} (hMi : IsAbsoluteRetractForMetrizable ↥Mi) (hfMi : ∀ x : A, f x ∈ Mi) :
      ∃ F : C(Z, M), F.restrict A = f := by
    obtain ⟨Fi, hFi⟩ := hMi.exists_extension hA ⟨fun x ↦ ⟨f x, hfMi x⟩, f.continuous.subtype_mk _⟩
    exact ⟨ContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩ Fi,
      ContinuousMap.ext fun x ↦ congrArg Subtype.val congr($(hFi) x)⟩
  rcases A₁.eq_empty_or_nonempty with hA₁0 | hA₁_ne
  · exact h_one h₂ fun x ↦ (hcov_mem (f x)).resolve_left fun hx₁ ↦ hA₁0.subset ⟨x, hx₁, rfl⟩
  · rcases A₂.eq_empty_or_nonempty with hA₂0 | hA₂_ne
    · exact h_one h₁ fun x ↦ (hcov_mem (f x)).resolve_right fun hx₂ ↦ hA₂0.subset ⟨x, hx₂, rfl⟩
    · have h_mem {S T : Set M} (x : A) (hS_cl : IsClosed (Subtype.val '' (f ⁻¹' S)))
          (hS_ne : (Subtype.val '' (f ⁻¹' S)).Nonempty) (hor : f x ∈ S ∨ f x ∈ T)
          (hle : infDist x.val (Subtype.val '' (f ⁻¹' S)) ≤
              infDist x.val (Subtype.val '' (f ⁻¹' T))) :
          f x ∈ S := by
        by_cases hxS : f x ∈ S; · exact hxS
        rw [infDist_zero_of_mem (s := Subtype.val '' (f ⁻¹' T)) ⟨x, hor.resolve_left hxS, rfl⟩]
          at hle
        obtain ⟨x', hx'S, hxeq⟩ :=
          (hS_cl.mem_iff_infDist_zero hS_ne).mpr (le_antisymm hle infDist_nonneg)
        exact (Subtype.ext hxeq : x' = x) ▸ hx'S
      exact exists_global_extension_of_closed_cover h₁ h₂ h₁₂ hA
        (isClosed_le (continuous_infDist_pt (s := A₁)) (continuous_infDist_pt (s := A₂)))
        (isClosed_le (continuous_infDist_pt (s := A₂)) (continuous_infDist_pt (s := A₁)))
        (Set.eq_univ_of_forall fun z ↦ le_total (infDist z A₁) (infDist z A₂)) f
        (fun x hx ↦ h_mem x hA₁_cl hA₁_ne (hcov_mem (f x)) hx)
        (fun x hx ↦ h_mem x hA₂_cl hA₂_ne (hcov_mem (f x)).symm hx)

namespace ClosedGluing

section Gluing
variable {L : Type u} {M₁ : Type v} {M₂ : Type w} [TopologicalSpace L] [TopologicalSpace M₁]
  [TopologicalSpace M₂] {i₁ : L → M₁} {i₂ : L → M₂}

/-- **Borsuk's closed-adjunction theorem for absolute retracts**: gluing $M_1, M_2 \in
\mathrm{AR}(\mathfrak{M})$ along closed embeddings of $L \in \mathrm{AR}(\mathfrak{M})$ yields an
absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable (hi₁ : Topology.IsClosedEmbedding i₁)
    (hi₂ : Topology.IsClosedEmbedding i₂) (hL : IsAbsoluteRetractForMetrizable L)
    (hM₁ : IsAbsoluteRetractForMetrizable M₁) (hM₂ : IsAbsoluteRetractForMetrizable M₂) :
    IsAbsoluteRetractForMetrizable (ClosedGluing i₁ i₂) := by
  have : MetrizableSpace M₁ := hM₁.metrizableSpace; have : MetrizableSpace M₂ := hM₂.metrizableSpace
  have := ClosedGluing.metrizableSpace hi₁ hi₂
  have hinl := isClosedEmbedding_inl (i₁ := i₁) (i₂ := i₂) hi₁ hi₂
  have hinr := isClosedEmbedding_inr (i₁ := i₁) (i₂ := i₂) hi₁ hi₂
  exact isAbsoluteRetractForMetrizable_of_isClosed_union hinl.isClosed_range hinr.isClosed_range
    range_inl_union_range_inr (hM₁.of_homeomorph hinl.isEmbedding.toHomeomorph)
    (hM₂.of_homeomorph hinr.isEmbedding.toHomeomorph)
    ((hL.of_homeomorph (hinl.comp hi₁).isEmbedding.toHomeomorph).of_homeomorph
      (Homeomorph.setCongr (range_inl_inter_range_inr hi₁.injective hi₂.injective).symm))

/-- **Borsuk's closed-adjunction theorem for absolute neighborhood retracts**: gluing
$M_1, M_2 \in \mathrm{ANR}(\mathfrak{M})$ along closed embeddings of
$L \in \mathrm{ANR}(\mathfrak{M})$ yields an absolute neighborhood retract for metrizable spaces. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable (hi₁ : Topology.IsClosedEmbedding i₁)
    (hi₂ : Topology.IsClosedEmbedding i₂) (hL : IsAbsoluteNeighborhoodRetractForMetrizable L)
    (hM₁ : IsAbsoluteNeighborhoodRetractForMetrizable M₁)
    (hM₂ : IsAbsoluteNeighborhoodRetractForMetrizable M₂) :
    IsAbsoluteNeighborhoodRetractForMetrizable (ClosedGluing i₁ i₂) := by
  have : MetrizableSpace M₁ := hM₁.metrizableSpace; have : MetrizableSpace M₂ := hM₂.metrizableSpace
  have := ClosedGluing.metrizableSpace hi₁ hi₂
  have hinl := isClosedEmbedding_inl (i₁ := i₁) (i₂ := i₂) hi₁ hi₂
  have hinr := isClosedEmbedding_inr (i₁ := i₁) (i₂ := i₂) hi₁ hi₂
  exact isAbsoluteNeighborhoodRetractForMetrizable_of_isClosed_union hinl.isClosed_range
    hinr.isClosed_range range_inl_union_range_inr (hM₁.of_homeomorph hinl.isEmbedding.toHomeomorph)
    (hM₂.of_homeomorph hinr.isEmbedding.toHomeomorph)
    ((hL.of_homeomorph (hinl.comp hi₁).isEmbedding.toHomeomorph).of_homeomorph
      (Homeomorph.setCongr (range_inl_inter_range_inr hi₁.injective hi₂.injective).symm))

end Gluing
end ClosedGluing

/-! ### 2. Metrizable Joins, Mapping Cylinders, and Partial Mapping Cylinders as ARs -/

namespace MetrizableJoin
private lemma leftProj_eq_of_coord_ne_neg_one {M : Type u} {N : Type v}
    {p : MetrizableJoin M N} (hp : p.coord ≠ -1) (m₀ m₁ : M) : p.leftProj m₀ = p.leftProj m₁ := by
  cases p <;> simp at hp ⊢

private lemma rightProj_eq_of_coord_ne_one {M : Type u} {N : Type v}
    {p : MetrizableJoin M N} (hp : p.coord ≠ 1) (n₀ n₁ : N) : p.rightProj n₀ = p.rightProj n₁ := by
  cases p <;> simp at hp ⊢

private lemma tendsto_open_ext {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {U : Set Z} (hU : IsOpen U) (f : C(↥U, Y)) {u : ℕ → Z} {z : Z} (hz : z ∈ U)
    (huz : Tendsto u atTop (𝓝 z)) (F : Z → Y) (hF : ∀ w (hw : w ∈ U), F w = f ⟨w, hw⟩) :
    Tendsto (fun k ↦ F (u k)) atTop (𝓝 (f ⟨z, hz⟩)) := by
  classical
  have hev : ∀ᶠ k in atTop, u k ∈ U := huz.eventually (hU.mem_nhds hz)
  let v : ℕ → ↥U := fun k ↦ if hk : u k ∈ U then ⟨u k, hk⟩ else ⟨z, hz⟩
  have hv : Tendsto v atTop (𝓝 ⟨z, hz⟩) :=
    tendsto_subtype_rng.mpr (huz.congr' (hev.mono fun k hk ↦ by simp [v, hk]))
  exact ((f.continuous.tendsto ⟨z, hz⟩).comp hv).congr'
    (hev.mono fun k hk ↦ by simp [v, hk, hF (u k) hk])

/-- The vertical coordinate `coord : M ⋆ N → ℝ` is continuous when $M$ and $N$ are metrizable. -/
theorem continuous_coord {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N] :
    Continuous (coord : MetrizableJoin M N → ℝ) :=
  SeqContinuous.continuous fun _ p hup ↦ match p with
    | left _ => by simpa [Function.comp_def] using (tendsto_left_iff_seq.mp hup).1
    | mid _ _ _ => by simpa [Function.comp_def] using (tendsto_mid_iff_seq.mp hup).1
    | right _ => by simpa [Function.comp_def] using (tendsto_right_iff_seq.mp hup).1

/-- **Metrizable join theorem for absolute retracts**: if $M, N \in \mathrm{AR}(\mathfrak{M})$,
then $M \star N \in \mathrm{AR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsAbsoluteRetractForMetrizable M)
    (hN : IsAbsoluteRetractForMetrizable N) :
    IsAbsoluteRetractForMetrizable (MetrizableJoin M N) := by
  have : MetrizableSpace M := hM.metrizableSpace; have : MetrizableSpace N := hN.metrizableSpace
  obtain ⟨m₀⟩ := hM.nonempty; obtain ⟨n₀⟩ := hN.nonempty
  refine isAbsoluteRetractForMetrizable_of_metrizableSpace_of_extensor fun Z _ _ A hA g ↦ ?_
  obtain ⟨c, hc⟩ := (isAbsoluteRetractForMetrizable_of_convex ⟨0, by norm_num⟩
    (convex_Icc (-1 : ℝ) 1)).exists_extension hA
    ⟨fun a : A ↦ ⟨(g a).coord, neg_one_le_coord (g a), coord_le_one (g a)⟩,
      (continuous_coord.comp g.continuous).subtype_mk _⟩
  have hc_A (a : A) : (c a.val : ℝ) = (g a).coord := congrArg Subtype.val congr($(hc) a)
  let U_M : Set Z := {z : Z | (c z : ℝ) ≠ -1}; let U_N : Set Z := {z : Z | (c z : ℝ) ≠ 1}
  have hU_M_open : IsOpen U_M := isOpen_ne.preimage (continuous_subtypeVal.comp c.continuous)
  have hU_N_open : IsOpen U_N := isOpen_ne.preimage (continuous_subtypeVal.comp c.continuous)
  have h_subA (U : Set Z) : Continuous fun x : (Subtype.val : ↥U →
      Z) ⁻¹' A ↦ (⟨x.val.val, x.property⟩ : A) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hg_M_cont : Continuous
      (fun x : (Subtype.val : ↥U_M → Z) ⁻¹' A ↦ (g ⟨x.val.val, x.property⟩).leftProj m₀) :=
    SeqContinuous.continuous fun u x hux ↦ by
      have hg_tend :=
          (g.continuous.tendsto ⟨x.val.val, x.property⟩).comp (((h_subA U_M).tendsto x).comp hux)
      have hne_0 : (g ⟨x.val.val, x.property⟩).coord ≠ -1 :=
          hc_A ⟨x.val.val, x.property⟩ ▸ x.val.property
      cases hga : g ⟨x.val.val, x.property⟩ with
      | left m => rw [hga] at hg_tend; simp only [leftProj_left]
                  exact (tendsto_left_iff_seq.mp hg_tend).2.congr fun k ↦
                    leftProj_eq_of_coord_ne_neg_one (hc_A ⟨(u k).val.val, (u k).property⟩ ▸
                        (u k).val.property) m m₀
      | mid m _ _ => rw [hga] at hg_tend; simp only [leftProj_mid]
                     exact (tendsto_mid_iff_seq.mp hg_tend).2.1.congr fun k ↦
                       leftProj_eq_of_coord_ne_neg_one (hc_A ⟨(u k).val.val, (u k).property⟩ ▸
                           (u k).val.property) m m₀
      | right _ => rw [hga] at hne_0; simp at hne_0
  have hg_N_cont : Continuous
      (fun x : (Subtype.val : ↥U_N → Z) ⁻¹' A ↦ (g ⟨x.val.val, x.property⟩).rightProj n₀) :=
    SeqContinuous.continuous fun u x hux ↦ by
      have hg_tend :=
          (g.continuous.tendsto ⟨x.val.val, x.property⟩).comp (((h_subA U_N).tendsto x).comp hux)
      have hne_0 : (g ⟨x.val.val, x.property⟩).coord ≠ 1 :=
          hc_A ⟨x.val.val, x.property⟩ ▸ x.val.property
      cases hga : g ⟨x.val.val, x.property⟩ with
      | left _ => rw [hga] at hne_0; simp at hne_0
      | mid _ _ n => rw [hga] at hg_tend; simp only [rightProj_mid]
                     exact (tendsto_mid_iff_seq.mp hg_tend).2.2.congr fun k ↦
                       rightProj_eq_of_coord_ne_one (hc_A ⟨(u k).val.val, (u k).property⟩ ▸
                           (u k).val.property) n n₀
      | right n => rw [hga] at hg_tend; simp only [rightProj_right]
                   exact (tendsto_right_iff_seq.mp hg_tend).2.congr fun k ↦
                     rightProj_eq_of_coord_ne_one (hc_A ⟨(u k).val.val, (u k).property⟩ ▸
                         (u k).val.property) n n₀
  obtain ⟨mExt, hmExt⟩ := hM.exists_extension (hA.preimage continuous_subtypeVal)
    ⟨fun x ↦ (g ⟨x.val.val, x.property⟩).leftProj m₀, hg_M_cont⟩
  obtain ⟨nExt, hnExt⟩ := hN.exists_extension (hA.preimage continuous_subtypeVal)
    ⟨fun x ↦ (g ⟨x.val.val, x.property⟩).rightProj n₀, hg_N_cont⟩
  let G_fun : Z → MetrizableJoin M N := fun z ↦
    if hc1 : (c z : ℝ) = 1 then left (mExt ⟨z, show (c z : ℝ) ≠ -1 by linarith⟩)
    else if hcm1 : (c z : ℝ) = -1 then right (nExt ⟨z, show (c z : ℝ) ≠ 1 by linarith⟩)
    else mid (mExt ⟨z, hcm1⟩) ⟨(c z : ℝ), lt_of_le_of_ne (c z).property.1 (Ne.symm hcm1),
      lt_of_le_of_ne (c z).property.2 hc1⟩ (nExt ⟨z, hc1⟩)
  have hG_coord (z : Z) : (G_fun z).coord = (c z : ℝ) := by
    dsimp only [G_fun]; split_ifs with hc1 hcm1 <;> simp [*]
  have hG_left (z : Z) (hz : z ∈ U_M) (m₁ : M) : (G_fun z).leftProj m₁ = mExt ⟨z, hz⟩ := by
    dsimp only [G_fun]; split_ifs with hc1 hcm1 <;> first | exact (hz hcm1).elim | simp
  have hG_right (z : Z) (hz : z ∈ U_N) (n₁ : N) : (G_fun z).rightProj n₁ = nExt ⟨z, hz⟩ := by
    dsimp only [G_fun]; split_ifs with hc1 hcm1 <;> first | exact (hz hc1).elim | simp
  have hG_cont : Continuous G_fun := SeqContinuous.continuous fun u z huz ↦ by
    have hc_tend : Tendsto (fun k ↦ (G_fun (u k)).coord) atTop (𝓝 (c z : ℝ)) :=
      (((continuous_subtypeVal.comp c.continuous).tendsto z).comp huz).congr fun k ↦
        (hG_coord (u k)).symm
    by_cases hc1 : (c z : ℝ) = 1
    · have hzM : z ∈ U_M := show (c z : ℝ) ≠ -1 by linarith
      rw [show G_fun z = left (mExt ⟨z, hzM⟩) from dite_eq_left hc1]
      exact tendsto_left_iff_seq.mpr ⟨hc1 ▸ hc_tend,
        tendsto_open_ext hU_M_open mExt hzM huz _ fun w hw ↦ hG_left w hw _⟩
    · by_cases hcm1 : (c z : ℝ) = -1
      · have hzN : z ∈ U_N := show (c z : ℝ) ≠ 1 by linarith
        rw [show G_fun z = right (nExt ⟨z, hzN⟩) by
          dsimp only [G_fun]; rw [dite_eq_right hc1, dite_eq_left hcm1]]
        exact tendsto_right_iff_seq.mpr ⟨hcm1 ▸ hc_tend,
          tendsto_open_ext hU_N_open nExt hzN huz _ fun w hw ↦ hG_right w hw _⟩
      · rw [show G_fun z = mid (mExt ⟨z, hcm1⟩)
          ⟨(c z : ℝ), lt_of_le_of_ne (c z).property.1 (Ne.symm hcm1), lt_of_le_of_ne
              (c z).property.2 hc1⟩
          (nExt ⟨z, hc1⟩) by dsimp only [G_fun]; rw [dite_eq_right hc1, dite_eq_right hcm1]]
        exact tendsto_mid_iff_seq.mpr ⟨hc_tend,
          tendsto_open_ext hU_M_open mExt hcm1 huz _ (fun w hw ↦ hG_left w hw _),
          tendsto_open_ext hU_N_open nExt hc1 huz _ (fun w hw ↦ hG_right w hw _)⟩
  refine ⟨⟨G_fun, hG_cont⟩, ContinuousMap.ext fun a ↦ ?_⟩
  change G_fun a.val = g a; have hc_eq := hc_A a; dsimp only [G_fun]
  cases hga : g a with
  | left m =>
    have hc1 : (c a.val : ℝ) = 1 := by rw [hc_eq, hga, coord_left]
    rw [dite_eq_left hc1]; exact congrArg left
      (by simpa [hga] using congr($(hmExt) ⟨⟨a.val, show
          (c a.val : ℝ) ≠ -1 by linarith⟩, a.property⟩))
  | mid m s n =>
    have hc_val : (c a.val : ℝ) = s.val := by rw [hc_eq, hga, coord_mid]
    have hc1 : (c a.val : ℝ) ≠ 1 := hc_val ▸ ne_of_lt s.property.2
    have hcm1 : (c a.val : ℝ) ≠ -1 := hc_val ▸ ne_of_gt s.property.1
    rw [dite_eq_right hc1, dite_eq_right hcm1]
    exact mid_inj.mpr ⟨by simpa [hga] using congr($(hmExt) ⟨⟨a.val, hcm1⟩, a.property⟩),
      Subtype.ext hc_val, by simpa [hga] using congr($(hnExt) ⟨⟨a.val, hc1⟩, a.property⟩)⟩
  | right n =>
    have hcm1 : (c a.val : ℝ) = -1 := by rw [hc_eq, hga, coord_right]
    have hc1 : (c a.val : ℝ) ≠ 1 := by linarith
    rw [dite_eq_right hc1, dite_eq_left hcm1]
    exact congrArg right (by simpa [hga] using congr($(hnExt) ⟨⟨a.val, hc1⟩, a.property⟩))
end MetrizableJoin

namespace MetrizableCylinder
private noncomputable def cylShift {M : Type u} {N : Type v} [MetricSpace N]
    (f : M → N) (m : M) (s : ℝ) (n : N) : ℝ :=
      (1 - s) * ((1 / 4 : ℝ) * Metric.unitBoundedDist n (f m))

private noncomputable def cylHeightRaw {M : Type u} {N : Type v} [MetricSpace N]
    (f : M → N) (m : M) (s : ℝ) (n : N) : ℝ := (s + 1) / 2 - cylShift f m s n

private lemma cylShift_nonneg {M : Type u} {N : Type v} [MetricSpace N]
    (f : M → N) (m : M) {s : ℝ} (hs : s ≤ 1) (n : N) : 0 ≤ cylShift f m s n :=
  mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg (by norm_num) (Metric.unitBoundedDist_nonneg n (f m)))

private lemma cylShift_le {M : Type u} {N : Type v} [MetricSpace N]
    (f : M → N) (m : M) {s : ℝ} (hs : s ≤ 1) (n : N) : cylShift f m s n ≤ (1 - s) / 4 := by
  have h2 := mul_le_mul_of_nonneg_left (show (1 / 4 : ℝ) * Metric.unitBoundedDist n (f m) ≤ 1 / 4 by
    linarith [Metric.unitBoundedDist_le_one n (f m)]) (sub_nonneg.mpr hs)
  dsimp [cylShift]; linarith

private lemma cylHeightRaw_lt_one {M : Type u} {N : Type v} [MetricSpace N]
    (f : M → N) (m : M) (s : Set.Ioo (-1 : ℝ) 1) (n : N) : cylHeightRaw f m s.val n < 1 := by
  have h0 := cylShift_nonneg f m s.property.2.le n; dsimp [cylHeightRaw]; linarith [s.property.2]

private lemma min_two_le_two_mul_min_one {d : ℝ} (hd₀ : 0 ≤ d) : min 2 d ≤ 2 * min d 1 := by
  rcases le_total d 1 with hd | hd
  · rw [min_eq_right (hd.trans (by norm_num)), min_eq_left hd]; linarith
  · rw [min_eq_right hd]; linarith [min_le_left 2 d]

/-- **Mapping-cylinder join retraction theorem**: for metrizable $M$, $N \in
\mathrm{AR}(\mathfrak{M})$, and $f : C(M, N)$, there exists $r : C(M \star N, M_f)$ with
$r(j_f(x)) = x$ for all $x \in M_f$. -/
theorem exists_retraction_join {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] (hN : IsAbsoluteRetractForMetrizable N)
    (f : C(M, N)) : ∃ r : C(MetrizableJoin M N, MetrizableCylinder f),
      ∀ x : MetrizableCylinder f, r x.toJoin = x := by
  have : MetrizableSpace N := hN.metrizableSpace; let : MetricSpace N := metrizableSpaceMetric N
  obtain ⟨rN, hrN⟩ := hN.2 (BoundedLipschitzFree N) (boundedLipschitzEmbedding (Y := N))
    isClosedEmbedding_boundedLipschitzEmbedding
  let Φ : N → BoundedLipschitzFree N := boundedLipschitzEmbedding (Y := N)
  have hΦ_cont : Continuous Φ := isClosedEmbedding_boundedLipschitzEmbedding.continuous
  let wSeg : N → N → ℝ → BoundedLipschitzFree N := fun n₁ n₂ t ↦ (1 - t) • Φ n₁ + t • Φ n₂
  let γ : N → N → ℝ → N := fun n₁ n₂ t ↦ rN (wSeg n₁ n₂ t)
  have hγ_one (n₁ n₂ : N) : γ n₁ n₂ 1 = n₂ := by simp [γ, wSeg, Φ, hrN]
  have hγ_cont : Continuous (fun p : N × N × ℝ ↦ γ p.1 p.2.1 p.2.2) :=
    rN.continuous.comp (((continuous_const.sub (continuous_snd.comp continuous_snd)).smul
      (hΦ_cont.comp continuous_fst)).add ((continuous_snd.comp continuous_snd).smul
      (hΦ_cont.comp (continuous_fst.comp continuous_snd))))
  let r_fun : MetrizableJoin M N → MetrizableCylinder f := fun p ↦ match p with
    | .left m => mkTop m | .right n => mkBase n
    | .mid m s n =>
      if hu : 0 < cylHeightRaw f m s.val n then
        mkCyl m ⟨cylHeightRaw f m s.val n, hu, (cylHeightRaw_lt_one f m s n).le⟩
      else mkBase (γ n (f m) (((s.val + 1) / 2) / cylShift f m s.val n))
  have hr_height_mid (m : M) (s : Set.Ioo (-1 : ℝ) 1) (n : N) :
      ((r_fun (MetrizableJoin.mid m s n)).height : ℝ) = max 0 (cylHeightRaw f m s.val n) := by
    dsimp only [r_fun]; by_cases hu : 0 < cylHeightRaw f m s.val n
    · rw [dite_eq_left hu, height_mkCyl, max_eq_right hu.le]
    · rw [dite_eq_right hu, height_mkBase, Set.Icc.coe_zero, max_eq_left (not_lt.mp hu)]
  have hr_height_upper (p : MetrizableJoin M N) : ((r_fun p).height : ℝ) ≤ (p.coord + 1) / 2 :=
    match p with
    | .left _ | .right _ => by simp [r_fun]
    | .mid m s n => by
      rw [hr_height_mid, MetrizableJoin.coord_mid]; refine max_le (by linarith [s.property.1]) ?_
      dsimp [cylHeightRaw]; linarith [cylShift_nonneg f m s.property.2.le n]
  have hr_height_lower (p : MetrizableJoin M N) :
      (p.coord + 1) / 2 - (1 - p.coord) / 4 ≤ ((r_fun p).height : ℝ) := match p with
    | .left _ => by simp [r_fun]
    | .right _ => by simp [r_fun]; norm_num
    | .mid m s n => by
      rw [hr_height_mid, MetrizableJoin.coord_mid]
      exact le_trans (by dsimp [cylHeightRaw]; linarith [cylShift_le f m s.property.2.le n])
        (le_max_right 0 _)
  have hr_leftProj_of_height_pos (p : MetrizableJoin M N) (m₀ : M)
      (hpos : 0 < ((r_fun p).height : ℝ)) : (r_fun p).toJoin.leftProj m₀ = p.leftProj m₀ :=
    match p with
    | .left _ => by simp [r_fun]
    | .right _ => by simp [r_fun] at hpos
    | .mid m s n => by
      dsimp only [r_fun] at hpos ⊢; by_cases hu : 0 < cylHeightRaw f m s.val n
      · rw [dite_eq_left hu, leftProj_mkCyl, MetrizableJoin.leftProj_mid]
      · rw [dite_eq_right hu] at hpos; simp at hpos
  have hr_proj_mid (m : M) (s : Set.Ioo (-1 : ℝ) 1) (n : N) (hδ : 0 < cylShift f m s.val n) :
      proj f (r_fun (MetrizableJoin.mid m s n)) =
        γ n (f m) (min 1 (((s.val + 1) / 2) / cylShift f m s.val n)) := by
    dsimp only [r_fun]; by_cases hu : 0 < cylHeightRaw f m s.val n
    · rw [dite_eq_left hu, proj_mkCyl, min_eq_left ((one_le_div hδ).mpr <| by
        dsimp [cylHeightRaw] at hu; linarith), hγ_one]
    · rw [dite_eq_right hu, proj_mkBase, min_eq_right ((div_le_one hδ).mpr <| by
        dsimp [cylHeightRaw] at hu; linarith)]
  let wBase : N → MetrizableJoin M N → BoundedLipschitzFree N := fun n₀ q ↦ match q with
    | .left _ => Φ n₀ | .right n => Φ n
    | .mid m s n => if 0 < cylHeightRaw f m s.val n then Φ (f m)
      else wSeg n (f m) (((s.val + 1) / 2) / cylShift f m s.val n)
  have hwBase_rN (n₀ : N) (q : MetrizableJoin M N) (hq : q.coord < 1) :
      proj f (r_fun q) = rN (wBase n₀ q) := match q with
    | .left _ => by rw [MetrizableJoin.coord_left] at hq; exact (lt_irrefl (1 : ℝ) hq).elim
    | .right _ => by simp [r_fun, wBase, Φ, hrN]
    | .mid m s n => by
      dsimp only [r_fun, wBase]; by_cases hu : 0 < cylHeightRaw f m s.val n
      · rw [dite_eq_left hu, ite_eq_left hu, proj_mkCyl, hrN]
      · rw [dite_eq_right hu, ite_eq_right hu, proj_mkBase]
  have hwBase_dist (n₀ : N) (q : MetrizableJoin M N) (hq : q.coord < -1 / 2) :
      dist (wBase n₀ q) (Φ (q.rightProj n₀)) ≤ 4 * (q.coord + 1) := match q with
    | .left _ => by rw [MetrizableJoin.coord_left] at hq; linarith
    | .right _ => by simp [wBase]
    | .mid m s n => by
      rw [MetrizableJoin.coord_mid] at hq ⊢; rw [MetrizableJoin.rightProj_mid]; dsimp only [wBase]
      have hs1_pos : 0 < s.val + 1 := by linarith [s.property.1]
      let b : ℝ := Metric.unitBoundedDist n (f m)
      have hb_nonneg : 0 ≤ b := Metric.unitBoundedDist_nonneg n (f m)
      have hδ_ge : (1 / 4 : ℝ) * b ≤ cylShift f m s.val n := by dsimp [cylShift]; nlinarith
      by_cases hu : 0 < cylHeightRaw f m s.val n
      · rw [ite_eq_left hu, dist_boundedLipschitzEmbedding, dist_comm]
        have hδ_lt : cylShift f m s.val n < (s.val + 1) / 2 := by
            dsimp [cylHeightRaw] at hu; linarith
        have hb_lt_one : b < 1 := by linarith
        have hd_eq : dist n (f m) = b := by
          have hb_def : b = min (dist n (f m)) 1 := Metric.unitBoundedDist_def n (f m)
          rcases le_total (dist n (f m)) 1 with hd | hd
          · rw [hb_def, min_eq_left hd]
          · rw [hb_def, min_eq_right hd] at hb_lt_one; linarith
        rw [hd_eq]; linarith [min_le_right 2 b]
      · rw [ite_eq_right hu]
        have hδ_le : (s.val + 1) / 2 ≤ cylShift f m s.val n := by
            dsimp [cylHeightRaw] at hu; linarith
        have hδ_pos : 0 < cylShift f m s.val n := by linarith
        have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg fun hb0 ↦ by
          dsimp [cylShift, b] at hδ_pos hb0; rw [← hb0, mul_zero, mul_zero] at hδ_pos
          exact lt_irrefl 0 hδ_pos
        let t : ℝ := ((s.val + 1) / 2) / cylShift f m s.val n
        have hw_sub : wSeg n (f m) t - Φ n = t • (Φ (f m) - Φ n) := by
          dsimp [wSeg]; rw [sub_smul, one_smul, smul_sub]; abel
        change dist (wSeg n (f m) t) (Φ n) ≤ 4 * (s.val + 1)
        rw [dist_eq_norm, hw_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by linarith) hδ_pos), ← dist_eq_norm,
          dist_boundedLipschitzEmbedding, dist_comm]
        calc t * min 2 (dist n (f m)) ≤ (2 * (s.val + 1) / b) * (2 * b) :=
            mul_le_mul (by dsimp [t]; rw [div_le_div_iff₀ hδ_pos hb_pos]; nlinarith)
              (by rw [show b = min (dist n (f m)) 1 from Metric.unitBoundedDist_def n (f m)]
                  exact min_two_le_two_mul_min_one dist_nonneg)
              (le_min (by norm_num) dist_nonneg) (div_nonneg (by linarith) hb_pos.le)
          _ = 4 * (s.val + 1) := by field_simp; ring
  have hex_mid (q : MetrizableJoin M N) (hq : q.coord ∈ Set.Ioo (-1 : ℝ) 1) :
      ∃ m' s' n', q = MetrizableJoin.mid m' s' n' := by
    cases q with
    | left _ => rw [MetrizableJoin.coord_left] at hq; exact (hq.2.ne rfl).elim
    | right _ => rw [MetrizableJoin.coord_right] at hq; exact (hq.1.ne rfl).elim
    | mid m' s' n' => exact ⟨m', s', n', rfl⟩
  have hr_cont : Continuous r_fun := SeqContinuous.continuous fun u p hup ↦ match p with
    | .left m => by
      obtain ⟨hcoord, hleft⟩ := MetrizableJoin.tendsto_left_iff_seq.mp hup
      have h_low : Tendsto (fun k ↦ ((u k).coord + 1) / 2 - (1 - (u k).coord) / 4) atTop (𝓝 1) := by
        have h := ((hcoord.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hcoord).div_const 4); norm_num at h; exact h
      have h_up : Tendsto (fun k ↦ ((u k).coord + 1) / 2) atTop (𝓝 1) := by
        have h := (hcoord.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
        norm_num at h; exact h
      have hht := tendsto_of_tendsto_of_tendsto_of_le_of_le h_low h_up
        (fun k ↦ hr_height_lower (u k)) (fun k ↦ hr_height_upper (u k))
      exact tendsto_mkTop_iff_seq.mpr ⟨hht, hleft.congr'
        ((hht.eventually (Ioi_mem_nhds zero_lt_one)).mono fun k hk ↦
          (hr_leftProj_of_height_pos (u k) m hk).symm)⟩
    | .right n₀ => by
      obtain ⟨hcoord, hright⟩ := MetrizableJoin.tendsto_right_iff_seq.mp hup
      have h_up : Tendsto (fun k ↦ ((u k).coord + 1) / 2) atTop (𝓝 0) := by
        have h := (hcoord.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
        norm_num at h; exact h
      have hht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_up
        (fun k ↦ (r_fun (u k)).height.property.1) (fun k ↦ hr_height_upper (u k))
      have hw_tend : Tendsto (fun k ↦ wBase n₀ (u k)) atTop (𝓝 (Φ n₀)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        have hΦ_tend : Tendsto (fun k ↦ dist (Φ ((u k).rightProj n₀)) (Φ n₀)) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp ((hΦ_cont.tendsto n₀).comp hright)
        have h4_tend : Tendsto (fun k ↦ 4 * ((u k).coord + 1)) atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := (4 : ℝ))).mul
            (hcoord.add (tendsto_const_nhds (x := (1 : ℝ)))); norm_num at h; exact h
        refine ((hcoord.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2))).and
          ((h4_tend.eventually (Iio_mem_nhds (half_pos hε))).and
            (hΦ_tend.eventually (Iio_mem_nhds (half_pos hε))))).mono fun k ⟨hk1, hk2, hk3⟩ ↦ ?_
        linarith [hwBase_dist n₀ (u k) hk1,
          dist_triangle (wBase n₀ (u k)) (Φ ((u k).rightProj n₀)) (Φ n₀),
          mem_Iio.mp hk2, mem_Iio.mp hk3]
      have hrN_tend : Tendsto (fun k ↦ rN (wBase n₀ (u k))) atTop (𝓝 n₀) := by
        have h := (rN.continuous.tendsto (Φ n₀)).comp hw_tend; rwa [hrN n₀] at h
      exact tendsto_mkBase_iff_seq.mpr ⟨hht, hrN_tend.congr'
        ((hcoord.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))).mono fun k hk ↦
          (hwBase_rN n₀ (u k) hk).symm)⟩
    | .mid m s n => by
      obtain ⟨hcoord, hleft, hright⟩ := MetrizableJoin.tendsto_mid_iff_seq.mp hup
      have hfm := (f.continuous.tendsto m).comp hleft
      have hbdist : Tendsto
          (fun k ↦ Metric.unitBoundedDist ((u k).rightProj n) (f ((u k).leftProj m)))
          atTop (𝓝 (Metric.unitBoundedDist n (f m))) := by
        simp only [Metric.unitBoundedDist_def]
        exact (hright.dist hfm).min (tendsto_const_nhds (x := (1 : ℝ)))
      have hδ_tend : Tendsto (fun k ↦ cylShift f ((u k).leftProj m) (u k).coord
          ((u k).rightProj n)) atTop (𝓝 (cylShift f m s.val n)) :=
        (tendsto_const_nhds.sub hcoord).mul (tendsto_const_nhds.mul hbdist)
      have hu_tend : Tendsto (fun k ↦ cylHeightRaw f ((u k).leftProj m) (u k).coord
          ((u k).rightProj n)) atTop (𝓝 (cylHeightRaw f m s.val n)) :=
        ((hcoord.add tendsto_const_nhds).div_const 2).sub hδ_tend
      have hev_mid := hcoord.eventually (isOpen_Ioo.mem_nhds s.property)
      have hht_mid : Tendsto (fun k ↦ ((r_fun (u k)).height : ℝ))
          atTop (𝓝 (max 0 (cylHeightRaw f m s.val n))) :=
        (tendsto_const_nhds.max hu_tend).congr' (hev_mid.mono fun k hk ↦ by
          obtain ⟨m', s', n', huk⟩ := hex_mid (u k) hk; dsimp only; rw [huk]
          simp only [MetrizableJoin.coord_mid, MetrizableJoin.leftProj_mid,
            MetrizableJoin.rightProj_mid]
          exact (hr_height_mid m' s' n').symm)
      dsimp only [r_fun]; by_cases hu₀ : 0 < cylHeightRaw f m s.val n
      · rw [dite_eq_left hu₀]
        have hht : Tendsto (fun k ↦ ((r_fun (u k)).height : ℝ))
            atTop (𝓝 (cylHeightRaw f m s.val n)) := max_eq_right hu₀.le ▸ hht_mid
        exact (tendsto_mkCyl_iff_seq (cylHeightRaw_lt_one f m s n)).mpr ⟨hht,
          hleft.congr' ((hht.eventually (Ioi_mem_nhds hu₀)).mono fun k hk ↦
            (hr_leftProj_of_height_pos (u k) m hk).symm)⟩
      · rw [dite_eq_right hu₀]
        have hht : Tendsto (fun k ↦ ((r_fun (u k)).height : ℝ)) atTop (𝓝 0) :=
          max_eq_left (not_lt.mp hu₀) ▸ hht_mid
        have hδ₀_pos : 0 < cylShift f m s.val n := by
            dsimp [cylHeightRaw] at hu₀; linarith [s.property.1]
        have ht_tend : Tendsto (fun k ↦ min 1 ((((u k).coord + 1) / 2) /
              cylShift f ((u k).leftProj m) (u k).coord ((u k).rightProj n)))
            atTop (𝓝 (((s.val + 1) / 2) / cylShift f m s.val n)) := by
          rw [← min_eq_right ((div_le_one hδ₀_pos).mpr <| by dsimp [cylHeightRaw] at hu₀; linarith)]
          exact tendsto_const_nhds.min
            (((hcoord.add tendsto_const_nhds).div_const 2).div hδ_tend hδ₀_pos.ne')
        refine tendsto_mkBase_iff_seq.mpr ⟨hht,
          ((hγ_cont.tendsto (n, f m, ((s.val + 1) / 2) / cylShift f m s.val n)).comp
            (hright.prodMk_nhds (hfm.prodMk_nhds ht_tend))).congr'
            ((hev_mid.and (hδ_tend.eventually (Ioi_mem_nhds hδ₀_pos))).mono
              fun k ⟨hk_m, hk_δ⟩ ↦ ?_)⟩
        obtain ⟨m', s', n', huk⟩ := hex_mid (u k) hk_m
        change γ ((u k).rightProj n) (f ((u k).leftProj m)) (min 1 ((((u k).coord + 1) / 2) /
          cylShift f ((u k).leftProj m) (u k).coord ((u k).rightProj n))) = proj f (r_fun (u k))
        rw [huk] at hk_δ ⊢
        simp only [MetrizableJoin.coord_mid, MetrizableJoin.leftProj_mid,
          MetrizableJoin.rightProj_mid] at hk_δ ⊢
        exact (hr_proj_mid m' s' n' hk_δ).symm
  refine ⟨⟨r_fun, hr_cont⟩, fun x ↦ ?_⟩
  change r_fun x.toJoin = x
  induction x using ind with
  | base n => rw [toJoin_mkBase]
  | cyl m s =>
    by_cases hs1 : s.val = 1
    · rw [mkCyl_of_eq_one m hs1, toJoin_mkTop]
    · rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne s.property.2 hs1)]; dsimp only [r_fun]
      have hu_eq : cylHeightRaw f m (2 * s.val - 1) (f m) = s.val := by
        dsimp [cylHeightRaw, cylShift]; rw [Metric.unitBoundedDist_self]; ring
      rw [dite_eq_left (by linarith [s.property.1, hu_eq] : 0 < cylHeightRaw f m (2 * s.val -
          1) (f m))]
      exact mkCyl_inj.mpr ⟨rfl, Subtype.ext hu_eq⟩

/-- For metrizable $M$ and $N \in \mathrm{AR}(\mathfrak{M})$, `metrizableCylinderSet f` is a
subset retract of `MetrizableJoin M N`. -/
theorem isSubsetRetract_metrizableCylinderSet {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] (hN : IsAbsoluteRetractForMetrizable N)
    (f : C(M, N)) : IsSubsetRetract (metrizableCylinderSet f) := by
  obtain ⟨r, hr⟩ := exists_retraction_join hN f
  let i : C(MetrizableCylinder f, MetrizableJoin M N) := ⟨toJoin, isEmbedding_toJoin.continuous⟩
  have hrange : Set.range i = metrizableCylinderSet f :=
    Set.ext fun p ↦ ⟨by rintro ⟨x, rfl⟩; exact x.toJoin_mem, fun hp ↦ ⟨⟨p, hp⟩, toJoin_def ⟨p, hp⟩⟩⟩
  exact hrange ▸ isSubsetRetract_range_of_comp_eq_id (ContinuousMap.ext hr)

/-- For metrizable $M$ and $N \in \mathrm{AR}(\mathfrak{M})$, `MetrizableCylinder f` is a
topological retract of `MetrizableJoin M N`. -/
theorem isRetract_join {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] (hN : IsAbsoluteRetractForMetrizable N) (f : C(M, N)) :
    IsRetract (MetrizableCylinder f) (MetrizableJoin M N) := by
  obtain ⟨r, hr⟩ := exists_retraction_join hN f
  exact ⟨⟨toJoin, isEmbedding_toJoin.continuous⟩, r, ContinuousMap.ext hr⟩

/-- **Mapping-cylinder theorem for absolute retracts**: if $M, N \in \mathrm{AR}(\mathfrak{M})$
and $f : C(M, N)$, then `MetrizableCylinder f` belongs to $\mathrm{AR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsAbsoluteRetractForMetrizable M)
    (hN : IsAbsoluteRetractForMetrizable N) (f : C(M, N)) :
    IsAbsoluteRetractForMetrizable (MetrizableCylinder f) := by
  have : MetrizableSpace M := hM.metrizableSpace
  exact (MetrizableJoin.isAbsoluteRetractForMetrizable hM hN).of_retract (isRetract_join hN f)

end MetrizableCylinder

namespace PartialMetrizableCylinder

/-- **Partial mapping-cylinder theorem for absolute retracts**: if $M, N \in
\mathrm{AR}(\mathfrak{M})$, $L \subseteq M$ is closed with $L \in \mathrm{AR}(\mathfrak{M})$, and
$f : C(L, N)$, then `PartialMetrizableCylinder L f` belongs to $\mathrm{AR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {L : Set M} (hL_closed : IsClosed L)
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N)
    (hL : IsAbsoluteRetractForMetrizable ↥L) (f : C(L, N)) :
    IsAbsoluteRetractForMetrizable (PartialMetrizableCylinder L f) := by
  have : MetrizableSpace M := hM.metrizableSpace; have : MetrizableSpace N := hN.metrizableSpace
  exact (ClosedGluing.isAbsoluteRetractForMetrizable hL_closed.isClosedEmbedding_subtypeVal
    MetrizableCylinder.isClosedEmbedding_mkTop hL hM
    (MetrizableCylinder.isAbsoluteRetractForMetrizable hL hN f)).of_homeomorph
    (closedGluingHomeomorph hL_closed f)

end PartialMetrizableCylinder

/-! ### 3. Concrete Gluing, Join, Cylinder, and Circle Sharpness Witnesses -/

/-- Gluing two compact unit intervals $[0, 1]$ at a single endpoint yields an $\mathrm{AR}$. -/
theorem isAbsoluteRetractForMetrizable_closedGluing_unitIntervals :
    IsAbsoluteRetractForMetrizable (ClosedGluing
      (fun _ : Unit ↦ (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1))
      (fun _ : Unit ↦ (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1))) := by
  have hi (y : Set.Icc (0 : ℝ) 1) : Topology.IsClosedEmbedding (fun _ : Unit ↦ y) :=
    .of_continuous_injective_isClosedMap continuous_const (fun _ _ _ ↦ Subsingleton.elim _ _)
      fun s _ ↦ (s.toFinite.image _).isCompact.isClosed
  exact ClosedGluing.isAbsoluteRetractForMetrizable (hi _) (hi _)
    ((isAbsoluteRetractForMetrizable_of_convex ⟨(0 : ℝ), mem_singleton 0⟩
      (convex_singleton (0 : ℝ))).of_homeomorph
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, mem_singleton 0⟩
        left_inv := fun x ↦ Subtype.ext (mem_singleton_iff.mp x.property).symm, right_inv :=
            fun _ ↦ rfl
        continuous_toFun := continuous_const, continuous_invFun := continuous_const })
    isAbsoluteRetractForMetrizable_unitInterval isAbsoluteRetractForMetrizable_unitInterval

/-- Positive join witness: $[0, 1] \star [0, 1]$ is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_join_unitInterval :
    IsAbsoluteRetractForMetrizable (MetrizableJoin (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) :=
  MetrizableJoin.isAbsoluteRetractForMetrizable
    isAbsoluteRetractForMetrizable_unitInterval isAbsoluteRetractForMetrizable_unitInterval

/-- Positive noncompact cylinder witness: `MetrizableCylinder realDoubleMap` is an $\mathrm{AR}$. -/
theorem isAbsoluteRetractForMetrizable_cylinder_realDoubleMap :
    IsAbsoluteRetractForMetrizable (MetrizableCylinder realDoubleMap) :=
  MetrizableCylinder.isAbsoluteRetractForMetrizable
    (isAbsoluteRetractForMetrizable_of_normedSpace ℝ)
    (isAbsoluteRetractForMetrizable_of_normedSpace ℝ) realDoubleMap

/-- Positive partial-cylinder witness over $\{0\} \subseteq \mathbb{R}$. -/
theorem isAbsoluteRetractForMetrizable_partialCylinder_singleton_zero :
    IsAbsoluteRetractForMetrizable (PartialMetrizableCylinder ({(0 : ℝ)} : Set ℝ)
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥({(0 : ℝ)} : Set ℝ), ℝ))) :=
  PartialMetrizableCylinder.isAbsoluteRetractForMetrizable isClosed_singleton
    (isAbsoluteRetractForMetrizable_of_normedSpace ℝ)
    (isAbsoluteRetractForMetrizable_of_normedSpace ℝ)
    (isAbsoluteRetractForMetrizable_of_convex ⟨0, mem_singleton 0⟩ (convex_singleton 0))
    ⟨Subtype.val, continuous_subtypeVal⟩

/-- Closed upper semicircle $\{z \in S^1 \mid \mathrm{Im}(z) \ge 0\}$ of `Circle`. -/
def circleUpperSemicircle : Set Circle := {z : Circle | 0 ≤ (z : ℂ).im}

/-- Unapplied definitional characterization of `circleUpperSemicircle`. -/
theorem circleUpperSemicircle_def : circleUpperSemicircle = {z : Circle | 0 ≤ (z : ℂ).im} := by rfl

/-- Membership characterization for `circleUpperSemicircle`. -/
@[simp, grind =] theorem mem_circleUpperSemicircle_iff {z : Circle} :
    z ∈ circleUpperSemicircle ↔ 0 ≤ (z : ℂ).im := by rfl

/-- Closed lower semicircle $\{z \in S^1 \mid \mathrm{Im}(z) \le 0\}$ of `Circle`. -/
def circleLowerSemicircle : Set Circle := {z : Circle | (z : ℂ).im ≤ 0}

/-- Unapplied definitional characterization of `circleLowerSemicircle`. -/
theorem circleLowerSemicircle_def : circleLowerSemicircle = {z : Circle | (z : ℂ).im ≤ 0} := by rfl

/-- Membership characterization for `circleLowerSemicircle`. -/
@[simp, grind =] theorem mem_circleLowerSemicircle_iff {z : Circle} :
    z ∈ circleLowerSemicircle ↔ (z : ℂ).im ≤ 0 := by rfl

/-- `circleUpperSemicircle` is closed in `Circle`. -/
theorem isClosed_circleUpperSemicircle : IsClosed circleUpperSemicircle :=
  isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtypeVal)

/-- `circleLowerSemicircle` is closed in `Circle`. -/
theorem isClosed_circleLowerSemicircle : IsClosed circleLowerSemicircle :=
  isClosed_le (Complex.continuous_im.comp continuous_subtypeVal) continuous_const

/-- `circleUpperSemicircle` and `circleLowerSemicircle` cover `Circle`. -/
theorem circleUpperSemicircle_union_circleLowerSemicircle :
    circleUpperSemicircle ∪ circleLowerSemicircle = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ le_total 0 (z : ℂ).im

private lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z; rwa [Complex.normSq_apply, ← sq, ← sq] at h

/-- Homeomorphism between `circleUpperSemicircle` and $[-1, 1]$ via real-part projection. -/
noncomputable def circleUpperSemicircleHomeomorphIcc :
    ↥circleUpperSemicircle ≃ₜ Set.Icc (-1 : ℝ) 1 := by
  have hre_mem (z : Circle) : (z : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [circle_re_sq_add_im_sq z, sq_nonneg (z : ℂ).im],
      by nlinarith [circle_re_sq_add_im_sq z, sq_nonneg (z : ℂ).im]⟩
  let toCircleUpper : Set.Icc (-1 : ℝ) 1 → ↥circleUpperSemicircle := fun x ↦
    ⟨⟨⟨x.val, Real.sqrt (1 - x.val ^ 2)⟩, mem_sphere_zero_iff_norm.mpr <| by
        have hx2 : x.val ^ 2 ≤ 1 := by nlinarith [x.property.1, x.property.2]
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt (by linarith)]
        ring_nf; exact Real.sqrt_one⟩, Real.sqrt_nonneg _⟩
  have hcont : Continuous toCircleUpper :=
    (((Complex.continuous_ofReal.comp continuous_subtypeVal).add
      ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((continuous_const (y := (1 : ℝ))).sub (continuous_subtypeVal.pow 2)))).mul
          (continuous_const (y := Complex.I)))).congr
      fun x ↦ Complex.ext (by simp) (by simp)).subtype_mk _ |>.subtype_mk _
  exact (hcont.homeoOfEquivCompactToT2
    (f := { toFun := toCircleUpper, invFun := fun z ↦ ⟨(z.val : ℂ).re, hre_mem z.val⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun z ↦ Subtype.ext <| Circle.ext <| Complex.ext rfl <| by
              dsimp [toCircleUpper]; rw [show 1 - (z.val : ℂ).re ^ 2 = (z.val : ℂ).im ^ 2 by
                linarith [circle_re_sq_add_im_sq z.val], Real.sqrt_sq z.property] })).symm

/-- Homeomorphism between `circleLowerSemicircle` and $[-1, 1]$ via conjugation. -/
noncomputable def circleLowerSemicircleHomeomorphIcc :
    ↥circleLowerSemicircle ≃ₜ Set.Icc (-1 : ℝ) 1 := by
  have h1 (z : ↥circleLowerSemicircle) : z.val⁻¹ ∈ circleUpperSemicircle := by
    rw [mem_circleUpperSemicircle_iff, Circle.coe_inv_eq_conj, Complex.conj_im]
    exact neg_nonneg.mpr z.property
  have h2 (z : ↥circleUpperSemicircle) : z.val⁻¹ ∈ circleLowerSemicircle := by
    rw [mem_circleLowerSemicircle_iff, Circle.coe_inv_eq_conj, Complex.conj_im]
    exact neg_nonpos.mpr z.property
  exact ({ toFun := fun z ↦ ⟨z.val⁻¹, h1 z⟩, invFun := fun z ↦ ⟨z.val⁻¹, h2 z⟩
           left_inv := fun z ↦ Subtype.ext (inv_inv z.val)
           right_inv := fun z ↦ Subtype.ext (inv_inv z.val)
           continuous_toFun := (continuous_inv.comp continuous_subtypeVal).subtype_mk h1
           continuous_invFun := (continuous_inv.comp continuous_subtypeVal).subtype_mk h2 } :
    ↥circleLowerSemicircle ≃ₜ ↥circleUpperSemicircle).trans circleUpperSemicircleHomeomorphIcc

/-- `circleUpperSemicircle` is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_circleUpperSemicircle :
    IsAbsoluteRetractForMetrizable ↥circleUpperSemicircle :=
  (isAbsoluteRetractForMetrizable_of_convex ⟨0, by norm_num⟩ (convex_Icc (-1) 1)).of_homeomorph
    circleUpperSemicircleHomeomorphIcc.symm

/-- `circleLowerSemicircle` is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_circleLowerSemicircle :
    IsAbsoluteRetractForMetrizable ↥circleLowerSemicircle :=
  (isAbsoluteRetractForMetrizable_of_convex ⟨0, by norm_num⟩ (convex_Icc (-1) 1)).of_homeomorph
    circleLowerSemicircleHomeomorphIcc.symm

/-- The equator `circleUpperSemicircle ∩ circleLowerSemicircle` is homeomorphic to `Bool`. -/
noncomputable def circleSemicircleInterHomeomorphBool :
    ↥(circleUpperSemicircle ∩ circleLowerSemicircle) ≃ₜ Bool := by
  let toInter : Bool → ↥(circleUpperSemicircle ∩ circleLowerSemicircle) := fun b ↦
    if b then ⟨1, by simp, by simp⟩ else ⟨-1, by simp, by simp⟩
  have h_eq (z : ↥(circleUpperSemicircle ∩ circleLowerSemicircle)) : z.val = 1 ∨ z.val = -1 := by
    have him : (z.val : ℂ).im = 0 := le_antisymm z.property.2 z.property.1
    have hre_sq : (z.val : ℂ).re ^ 2 = 1 := by
      linarith [circle_re_sq_add_im_sq z.val, show (z.val : ℂ).im ^ 2 = 0 by rw [him]; ring]
    exact (sq_eq_one_iff.mp hre_sq).imp (fun h ↦ Circle.ext (Complex.ext h him))
      fun h ↦ Circle.ext (Complex.ext h (by simp [him]))
  exact (continuous_of_discreteTopology.homeoOfEquivCompactToT2 (f :=
    { toFun := toInter, invFun := fun z ↦ decide (0 ≤ (z.val : ℂ).re)
      left_inv := fun b ↦ by cases b <;> simp [toInter]
      right_inv := fun z ↦ by
        rcases h_eq z with hz | hz <;> · apply Subtype.ext; dsimp [toInter]; rw [hz]; norm_num
    })).symm

/-- Sharpness: `circleUpperSemicircle ∩ circleLowerSemicircle` is not an $\mathrm{AR}$. -/
theorem not_isAbsoluteRetractForMetrizable_circleSemicircle_inter :
    ¬ IsAbsoluteRetractForMetrizable ↥(circleUpperSemicircle ∩ circleLowerSemicircle) :=
  fun h ↦ not_isAbsoluteRetractForMetrizable_bool
    (h.of_homeomorph circleSemicircleInterHomeomorphBool)

/-- The unit circle `Circle` is not contractible. -/
theorem not_contractibleSpace_circle : ¬ ContractibleSpace Circle := by
  intro _; obtain ⟨z₀, ⟨H, hH0, hH1⟩⟩ := id_nullhomotopic Circle
  have h0 (w : Circle) : H (0, w) = w := hH0 w; have h1 (w : Circle) : H (1, w) = z₀ := hH1 w
  let z : unitInterval → ℝ → ℂ := fun t s ↦ (H (unitInterval.symm t, Circle.exp s) : ℂ)
  refine no_continuous_family_const_to_halfPeriod_neg z
    (continuous_subtypeVal.comp (H.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (Circle.exp.continuous.comp continuous_snd))))
    (fun _ _ ↦ Circle.norm_coe _) (fun t ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
  · exact congrArg (Subtype.val : Circle → ℂ) (congrArg (fun w ↦ H (unitInterval.symm t, w))
      (Circle.ext <| by rw [Circle.coe_exp, Circle.exp_zero, Circle.coe_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]))
  · exact congrArg (Subtype.val : Circle → ℂ) (by
      change H (unitInterval.symm 0, Circle.exp s) = H (unitInterval.symm 0, Circle.exp 0)
      rw [unitInterval.symm_zero, h1, h1])
  · change (H (unitInterval.symm 1, Circle.exp (s + Real.pi)) : ℂ) =
        -(H (unitInterval.symm 1, Circle.exp s) : ℂ)
    rw [unitInterval.symm_one, h0, h0, Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi,
      Complex.exp_pi_mul_I, mul_neg_one]

/-- Sharpness counterexample: `Circle` is a closed union of two $\mathrm{AR}$s, yet not one. -/
theorem not_isAbsoluteRetractForMetrizable_circle : ¬ IsAbsoluteRetractForMetrizable Circle :=
  fun h ↦ not_contractibleSpace_circle h.contractibleSpace
end TopologicalSpace

/-! ### 4. Locally Finite Geometric Polyhedra as ANRs and ARs -/

namespace Geometry.SimplicialComplex
open TopologicalSpace
section Polyhedra
variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MetrizableSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Locally finite geometric polyhedron ANR theorem**: if the closed simplices of `K` are
locally finite on `↥K.space`, then `↥K.space` belongs to $\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_space (K : Geometry.SimplicialComplex ℝ E)
    (hlf : LocallyFinite
      (fun s : K.faces ↦ (Subtype.val : ↥K.space → E) ⁻¹' convexHull ℝ (s.val : Set E))) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥K.space := by
  classical
  rw [isAbsoluteNeighborhoodRetractForMetrizable_iff_forall_exists_isOpen]; intro x
  obtain ⟨t, ht_nhds, hfin⟩ := hlf x
  obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ := mem_nhds_iff.mp ht_nhds
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hV₀_open
  let P : Set E := ⋃ s ∈ hfin.toFinset, convexHull ℝ (s.val : Set E)
  have hP_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥P :=
    isAbsoluteNeighborhoodRetractForMetrizable_biUnion_of_isClosed_convex hfin.toFinset
      (fun s _ ↦ (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed)
      (fun s _ ↦ convex_convexHull ℝ (s.val : Set E))
  have hPK : P ⊆ K.space := fun z hz ↦ by
    obtain ⟨s, -, hzs⟩ := mem_iUnion₂.mp hz; exact K.convexHull_subset_space s.property hzs
  have hV₀_P (v : ↥K.space) (hv : v ∈ V₀) : v.val ∈ P := by
    obtain ⟨s, hs, hvs⟩ := K.mem_space_iff.mp v.property
    exact mem_iUnion₂.mpr ⟨⟨s, hs⟩, hfin.mem_toFinset.mpr ⟨v, hvs, hV₀_sub hv⟩, hvs⟩
  let W : Set ↥P := (Subtype.val : ↥P → E) ⁻¹' O
  have hw_mem (w : ↥W) : (⟨w.val.val, hPK w.val.property⟩ : ↥K.space) ∈ V₀ := hO_eq ▸ w.property
  have hv_mem (v : ↥V₀) : (⟨v.val.val, hV₀_P v.val v.property⟩ : ↥P) ∈ W :=
    (hO_eq ▸ v.property : v.val ∈ Subtype.val ⁻¹' O)
  exact ⟨V₀, hV₀_open, hxV₀,
    ((hO_open.preimage continuous_subtypeVal).isAbsoluteNeighborhoodRetractForMetrizable
      hP_anr).of_homeomorph
      { toFun := fun w ↦ ⟨⟨w.val.val, hPK w.val.property⟩, hw_mem w⟩
        invFun := fun v ↦ ⟨⟨v.val.val, hV₀_P v.val v.property⟩, hv_mem v⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
          fun w : ↥W ↦ hPK w.val.property).subtype_mk hw_mem
        continuous_invFun := ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
          fun v : ↥V₀ ↦ hV₀_P v.val v.property).subtype_mk hv_mem }⟩

/-- **Locally finite contractible geometric polyhedron AR theorem**: if the closed simplices of
`K` are locally finite on `↥K.space` and `↥K.space` is contractible, then `↥K.space` belongs to
$\mathrm{AR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable_space (K : Geometry.SimplicialComplex ℝ E)
    [ContractibleSpace ↥K.space]
    (hlf : LocallyFinite
      (fun s : K.faces ↦ (Subtype.val : ↥K.space → E) ⁻¹' convexHull ℝ (s.val : Set E))) :
    IsAbsoluteRetractForMetrizable ↥K.space :=
  (isAbsoluteNeighborhoodRetractForMetrizable_space K
    hlf).isAbsoluteRetractForMetrizable_of_contractibleSpace

/-- Every finite-faced geometric simplicial complex in `E` has polyhedron in
$\mathrm{ANR}(\mathfrak{M})$. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_space_of_finite
    (K : Geometry.SimplicialComplex ℝ E) (hfin : K.faces.Finite) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥K.space :=
  have : Finite K.faces := hfin.to_subtype
  isAbsoluteNeighborhoodRetractForMetrizable_space K (locallyFinite_of_finite _)

/-- Every contractible finite-faced geometric simplicial complex in `E` has polyhedron in
$\mathrm{AR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable_space_of_finite (K : Geometry.SimplicialComplex ℝ E)
    [ContractibleSpace ↥K.space] (hfin : K.faces.Finite) :
    IsAbsoluteRetractForMetrizable ↥K.space :=
  have : Finite K.faces := hfin.to_subtype
  isAbsoluteRetractForMetrizable_space K (locallyFinite_of_finite _)
end Polyhedra
private lemma affineIndependent_pair_zero_one :
    AffineIndependent ℝ ((↑) : (({(0 : ℝ), 1} : Finset ℝ) : Set ℝ) → ℝ) := by
  let g : (({(0 : ℝ), 1} : Finset ℝ) : Set ℝ) → Fin 2 := fun x ↦ if x.val = 0 then 0 else 1
  have hg (x : (({(0 : ℝ), 1} : Finset ℝ) : Set ℝ)) : ![(0 : ℝ), 1] (g x) = x.val := by
    rcases Finset.mem_insert.mp x.property with hx0 | hx1
    · simp [g, hx0]
    · simp [g, Finset.mem_singleton.mp hx1, one_ne_zero]
  exact (funext hg : (![(0 : ℝ), 1] ∘ g) = ((↑) : _ → ℝ)) ▸
    (affineIndependent_of_ne ℝ (zero_ne_one' ℝ)).comp_embedding ⟨g, fun x y hxy ↦
      Subtype.ext ((hg x).symm.trans ((congrArg ![(0 : ℝ), 1] hxy).trans (hg y)))⟩

/-- Concrete 1-dimensional geometric simplicial complex in $\mathbb{R}$ spanned by $\{0, 1\}$. -/
noncomputable def unitSegment : Geometry.SimplicialComplex ℝ ℝ :=
  Geometry.SimplicialComplex.ofErase (({(0 : ℝ), 1} : Finset ℝ).powerset : Set (Finset ℝ))
    (fun _ hs ↦ affineIndependent_pair_zero_one.mono
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hs)))
    (fun _ _ hts hs ↦ Finset.mem_powerset.mpr (hts.trans (Finset.mem_powerset.mp hs)))
    (fun _ hs _ ht ↦ (affineIndependent_pair_zero_one.convexHull_inter
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hs))
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp ht))).symm.subset)

/-- Unapplied definitional characterization of `Geometry.SimplicialComplex.unitSegment`. -/
theorem unitSegment_def :
    unitSegment.faces = (({(0 : ℝ), 1} : Finset ℝ).powerset : Set (Finset ℝ)) \ {∅} := by
  simp [unitSegment]

/-- The underlying polyhedron of `unitSegment` is the closed unit interval $[0, 1]$. -/
theorem space_unitSegment : unitSegment.space = Set.Icc (0 : ℝ) 1 := by
  have hconv01 : convexHull ℝ (({(0 : ℝ), 1} : Finset ℝ) : Set ℝ) = Set.Icc 0 1 := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (hconv01 ▸ unitSegment.convexHull_subset_space
    (by rw [unitSegment_def]; exact ⟨Finset.mem_powerset.mpr Subset.rfl, by simp⟩))
  obtain ⟨s, hs, hxs⟩ := unitSegment.mem_space_iff.mp hx; rw [unitSegment_def] at hs
  exact hconv01 ▸ convexHull_mono (Finset.coe_subset.mpr (Finset.mem_powerset.mp hs.1)) hxs

/-- Concrete polyhedron AR witness: `↥unitSegment.space` belongs to $\mathrm{AR}(\mathfrak{M})$. -/
theorem isAbsoluteRetractForMetrizable_space_unitSegment :
    IsAbsoluteRetractForMetrizable ↥unitSegment.space := by
  have : ContractibleSpace ↥unitSegment.space :=
    Convex.contractibleSpace (space_unitSegment ▸ convex_Icc 0 1)
      (space_unitSegment ▸ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  exact isAbsoluteRetractForMetrizable_space_of_finite unitSegment
    (unitSegment_def ▸ (({(0 : ℝ), 1} : Finset ℝ).powerset.finite_toSet).sdiff)

end Geometry.SimplicialComplex
