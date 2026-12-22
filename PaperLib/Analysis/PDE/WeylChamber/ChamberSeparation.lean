module

public import PaperLib.Analysis.PDE.WeylChamber.RootSystem

/-!
# Weyl Chamber Separation, Facet Stabilizers, and Sign Characters

Establishes word-length and inversion-set combinatorics `|N(g)| = ℓ(g)` for finite Euclidean
reflection groups, strict chamber separation `⟪g x, y⟫ < ⟪x, y⟫` and `‖x - y‖ < ‖g x - y‖` on
`weylChamber R x₀`, the strict fundamental-domain and wall-complement decomposition of `E`,
stabilizer generation on `closure (weylChamber R x₀)` and `weylFacetInterior R x₀ α`, and the
universal boundary sign characters `weylSignTriv` and `weylSignDet`.

## Main declarations

* `WeylChamber.weylFacet`, `WeylChamber.weylFacetInterior`,
  `WeylChamber.weylFacetInterior_subset_weylFacet`, `WeylChamber.weylFacetInterior_nonempty`.
* `WeylChamber.weylInversionSet`, `WeylChamber.weylWordLength`,
  `WeylChamber.natCard_weylInversionSet_eq_weylWordLength`.
* `WeylChamber.sub_apply_mem_span_nnreal_weylSimpleRoots`,
  `WeylChamber.inner_apply_lt_of_mem_weylChamber`,
  `WeylChamber.norm_sub_lt_norm_apply_sub_of_mem_weylChamber`,
  `WeylChamber.disjoint_image_weylChamber`, `WeylChamber.iUnion_image_closure_weylChamber`,
  `WeylChamber.compl_weylWallUnion_eq_iUnion_image_weylChamber`.
* `WeylChamber.stabilizer_eq_closure_simpleReflections`,
  `WeylChamber.mem_weylGroup_fix_eq_iff_of_mem_weylFacetInterior`.
* `WeylChamber.weylSignTriv`, `WeylChamber.weylSignDet`, and planar witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Krzysztof Stempak, *Genuinely sharp estimates for heat kernels on some planar cones being Weyl
  chambers*, arXiv:2401.03957 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section
namespace WeylChamber

open Filter Module Set Submodule TopologicalSpace
open scoped InnerProductSpace NNReal RealInnerProductSpace Topology

section FacetsAndCones
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem mem_span_nnreal_iff_exists_sum {S : Set E} (hS : S.Finite) {v : E} :
    v ∈ Submodule.span ℝ≥0 S ↔
      ∃ c : E → ℝ, (∀ γ ∈ S, 0 ≤ c γ) ∧ v = ∑ γ ∈ hS.toFinset, c γ • γ := by
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc, hv⟩ ↦ hv ▸ Submodule.sum_mem _ fun γ hγ ↦ ?_⟩
  · have hlhs : v ∈ Submodule.span ℝ≥0 (hS.toFinset : Set E) := by rwa [hS.coe_toFinset]
    rcases Submodule.mem_span_finset.mp hlhs with ⟨f, _, rfl⟩
    exact ⟨fun γ ↦ (f γ : ℝ), fun γ _ ↦ (f γ).val_nonneg,
      Finset.sum_congr rfl fun _ _ ↦ (NNReal.smul_def _ _).symm⟩
  · have hγS := hS.mem_toFinset.mp hγ
    have hsmul : c γ • γ = (⟨c γ, hc γ hγS⟩ : ℝ≥0) • γ := (NNReal.smul_def ⟨c γ, hc γ hγS⟩ γ).symm
    rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span hγS)

private theorem nonneg_smul_mem_span_nnreal {S : Set E} {c : ℝ} (hc : 0 ≤ c) {x : E}
    (hx : x ∈ Submodule.span ℝ≥0 S) : c • x ∈ Submodule.span ℝ≥0 S := by
  have hsmul : c • x = (⟨c, hc⟩ : ℝ≥0) • x := (NNReal.smul_def ⟨c, hc⟩ x).symm
  rw [hsmul]; exact Submodule.smul_mem _ _ hx

private theorem inner_nonneg_of_mem_span_nnreal {S : Set E} {y : E}
    (hy : ∀ γ ∈ S, 0 ≤ ⟪γ, y⟫_ℝ) {v : E} (hv : v ∈ Submodule.span ℝ≥0 S) : 0 ≤ ⟪v, y⟫_ℝ := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hy x hx
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left]; exact add_nonneg ih₁ ih₂
  | smul r _ _ ih => rw [NNReal.smul_def, real_inner_smul_left]; exact mul_nonneg r.val_nonneg ih

private theorem eq_zero_of_mem_span_nnreal_of_inner_eq_zero {S : Set E} (hS : S.Finite) {y : E}
    (hy : ∀ γ ∈ S, 0 < ⟪γ, y⟫_ℝ) {v : E} (hv : v ∈ Submodule.span ℝ≥0 S)
    (h0 : ⟪v, y⟫_ℝ = 0) : v = 0 := by
  rcases (mem_span_nnreal_iff_exists_sum hS).mp hv with ⟨c, hc, rfl⟩; rw [sum_inner] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun γ hγ ↦ by
    rw [real_inner_smul_left]
    exact mul_nonneg (hc γ (hS.mem_toFinset.mp hγ)) (hy γ (hS.mem_toFinset.mp hγ)).le).mp h0
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hγ0 := hall γ hγ; rw [real_inner_smul_left, mul_eq_zero] at hγ0
  simp [hγ0.resolve_right (hy γ (hS.mem_toFinset.mp hγ)).ne']

private theorem inner_pos_of_mem_span_nnreal_of_ne_zero {S : Set E} (hS : S.Finite) {y : E}
    (hy : ∀ γ ∈ S, 0 < ⟪γ, y⟫_ℝ) {v : E} (hv : v ∈ Submodule.span ℝ≥0 S) (hv0 : v ≠ 0) :
    0 < ⟪v, y⟫_ℝ :=
  (inner_nonneg_of_mem_span_nnreal (fun γ hγ ↦ (hy γ hγ).le) hv).lt_of_ne' fun h0 ↦
    hv0 (eq_zero_of_mem_span_nnreal_of_inner_eq_zero hS hy hv h0)

/-- The facet `ℱ_α = closure (weylChamber R x₀) ∩ weylWall α`. -/
def weylFacet (R : Set E) (x₀ α : E) : Set E :=
  closure (weylChamber R x₀) ∩ (weylWall α : Set E)

theorem weylFacet_def (R : Set E) (x₀ α : E) :
    weylFacet R x₀ α = closure (weylChamber R x₀) ∩ (weylWall α : Set E) := rfl

@[simp, grind =] theorem mem_weylFacet_iff {R : Set E} {x₀ α x : E} :
    x ∈ weylFacet R x₀ α ↔ x ∈ closure (weylChamber R x₀) ∧ ⟪x, α⟫_ℝ = 0 := by simp [weylFacet_def]

/-- The relative interior `ℱ_α^∘ = {x ∈ H_α | ∀ β ∈ Σ \ {α}, 0 < ⟪x, β⟫}` of `weylFacet R x₀ α`. -/
def weylFacetInterior (R : Set E) (x₀ α : E) : Set E :=
  {x ∈ (weylWall α : Set E) | ∀ β ∈ weylSimpleRoots R x₀, β ≠ α → 0 < ⟪x, β⟫_ℝ}

theorem weylFacetInterior_def (R : Set E) (x₀ α : E) : weylFacetInterior R x₀ α =
    {x ∈ (weylWall α : Set E) | ∀ β ∈ weylSimpleRoots R x₀, β ≠ α → 0 < ⟪x, β⟫_ℝ} := rfl

@[simp, grind =] theorem mem_weylFacetInterior_iff {R : Set E} {x₀ α x : E} :
    x ∈ weylFacetInterior R x₀ α ↔
      ⟪x, α⟫_ℝ = 0 ∧ ∀ β ∈ weylSimpleRoots R x₀, β ≠ α → 0 < ⟪x, β⟫_ℝ := by
  simp [weylFacetInterior_def]

/-- Every point of `weylFacetInterior R x₀ α` belongs to `weylFacet R x₀ α`. -/
theorem weylFacetInterior_subset_weylFacet {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) (α : E) :
    weylFacetInterior R x₀ α ⊆ weylFacet R x₀ α := fun x hx ↦ by
  rw [mem_weylFacetInterior_iff] at hx
  rw [mem_weylFacet_iff, mem_closure_weylChamber_iff_weylSimpleRoots hR hx₀]
  exact ⟨fun β hβ ↦ (eq_or_ne β α).elim (fun h ↦ h ▸ hx.1.ge) fun h ↦ (hx.2 β hβ h).le, hx.1⟩

/-- For every simple root `α ∈ weylSimpleRoots R x₀`, `weylFacetInterior R x₀ α` is nonempty. -/
theorem weylFacetInterior_nonempty {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) {α : E} (hα : α ∈ weylSimpleRoots R x₀) :
    (weylFacetInterior R x₀ α).Nonempty := by
  have hnorm_sq := (sq_pos_of_pos (norm_pos_iff.mpr (hR.ne_zero (weylSimpleRoots_subset hα)))).ne'
  refine ⟨x₀ - (⟪x₀, α⟫_ℝ / ‖α‖ ^ 2) • α, ?_⟩; rw [mem_weylFacetInterior_iff]
  refine ⟨by rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm_sq, sub_self], fun β hβ hβα ↦ ?_⟩
  rw [inner_sub_left, real_inner_smul_left]
  have hx₀α : 0 < ⟪x₀, α⟫_ℝ := by rw [real_inner_comm]; exact hα.1.2
  have hx₀β : 0 < ⟪x₀, β⟫_ℝ := by rw [real_inner_comm]; exact hβ.1.2
  have hle := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx₀α.le (sq_nonneg ‖α‖))
    (inner_nonpos_of_mem_weylSimpleRoots hR hx₀ hα hβ hβα.symm)
  linarith
end FacetsAndCones

section ChamberSeparation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inversion set `N(g) = {β ∈ posRoots R x₀ | -g β ∈ posRoots R x₀}`. -/
def weylInversionSet (R : Set E) (x₀ : E) (g : E ≃ₗᵢ[ℝ] E) : Set E :=
  {β ∈ posRoots R x₀ | -g β ∈ posRoots R x₀}

theorem weylInversionSet_def (R : Set E) (x₀ : E) (g : E ≃ₗᵢ[ℝ] E) :
    weylInversionSet R x₀ g = {β ∈ posRoots R x₀ | -g β ∈ posRoots R x₀} := rfl

@[simp, grind =] theorem mem_weylInversionSet_iff {R : Set E} {x₀ : E} {g : E ≃ₗᵢ[ℝ] E} {β : E} :
    β ∈ weylInversionSet R x₀ g ↔ β ∈ posRoots R x₀ ∧ -g β ∈ posRoots R x₀ := Iff.rfl

@[simp] theorem weylInversionSet_one (R : Set E) (x₀ : E) :
    weylInversionSet R x₀ (1 : E ≃ₗᵢ[ℝ] E) = ∅ := by
  ext β; simp only [mem_weylInversionSet_iff, LinearIsometryEquiv.coe_one, id_eq,
    Set.mem_empty_iff_false, iff_false, not_and]; exact fun h ↦ neg_notMem_posRoots h

private theorem finite_weylInversionSet {R : Set E} (hR : R.Finite) (x₀ : E) (g : E ≃ₗᵢ[ℝ] E) :
    (weylInversionSet R x₀ g).Finite := (finite_posRoots hR x₀).subset fun _ h ↦ h.1

private theorem weylInversionSet_mul_weylReflection {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    (g : E ≃ₗᵢ[ℝ] E) {α : E} (hα : α ∈ weylSimpleRoots R x₀) :
    (g α ∈ posRoots R x₀ →
      weylInversionSet R x₀ (g * weylReflection α) =
        insert α (weylReflection α '' weylInversionSet R x₀ g) ∧
      α ∉ weylReflection α '' weylInversionSet R x₀ g) ∧
    (-g α ∈ posRoots R x₀ →
      weylInversionSet R x₀ (g * weylReflection α) =
        weylReflection α '' (weylInversionSet R x₀ g \ {α}) ∧
      α ∈ weylInversionSet R x₀ g) := by
  have hbij := bijOn_posRoots_diff_of_mem_weylSimpleRoots hR hx₀ hα
  have hmem_iff : ∀ β ∈ posRoots R x₀ \ {α},
      β ∈ weylInversionSet R x₀ (g * weylReflection α) ↔
        weylReflection α β ∈ weylInversionSet R x₀ g \ {α} := fun β hβ ↦ by
    have hsβ := hbij.mapsTo hβ; have hmul : (g * weylReflection α) β = g (weylReflection α β) := rfl
    simp only [mem_weylInversionSet_iff, Set.mem_sdiff, Set.mem_singleton_iff, hmul]
    exact ⟨fun ⟨_, hneg⟩ ↦ ⟨⟨hsβ.1, hneg⟩, hsβ.2⟩, fun ⟨⟨_, hneg⟩, _⟩ ↦ ⟨hβ.1, hneg⟩⟩
  have hα_neg : α ∈ weylInversionSet R x₀ (g * weylReflection α) ↔ g α ∈ posRoots R x₀ := by
    have hmul : (g * weylReflection α) α = -g α := by
      change g (weylReflection α α) = -g α; rw [weylReflection_apply_self, map_neg]
    simp only [mem_weylInversionSet_iff, hmul, neg_neg, hα.1, true_and]
  refine ⟨fun hgα ↦ ⟨?_, fun ⟨γ, hγ, heq⟩ ↦ ?_⟩, fun hneg_gα ↦ ⟨?_, ⟨hα.1, hneg_gα⟩⟩⟩
  · ext β; rcases eq_or_ne β α with rfl | hβα
    · simp [hα_neg.mpr hgα]
    · refine ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
      · have hsβ := (hmem_iff β ⟨hβ.1, hβα⟩).mp hβ
        exact Set.mem_insert_of_mem α ⟨weylReflection α β, hsβ.1, weylReflection_weylReflection α β⟩
      · rcases Set.mem_insert_iff.mp hβ with rfl | ⟨γ, hγ, hγ_eq⟩
        · exact absurd rfl hβα
        · have hγα : γ ≠ α := fun heq ↦ neg_notMem_posRoots hgα (heq ▸ hγ.2)
          subst hγ_eq; exact (hmem_iff (weylReflection α γ) (hbij.mapsTo ⟨hγ.1, hγα⟩)).mpr
            (by rw [weylReflection_weylReflection]; exact ⟨hγ, hγα⟩)
  · have hγα : γ = -α := calc
      γ = weylReflection α (weylReflection α γ) := (weylReflection_weylReflection α γ).symm
      _ = weylReflection α α := by rw [heq]
      _ = -α := weylReflection_apply_self
    exact neg_notMem_posRoots hα.1 (hγα ▸ hγ.1)
  · ext β; refine ⟨fun hβ ↦ ?_, fun ⟨γ, ⟨hγ, hγα⟩, hβeq⟩ ↦ ?_⟩
    · rcases eq_or_ne β α with rfl | hβα
      · exact absurd (hα_neg.mp hβ) (by simpa using neg_notMem_posRoots hneg_gα)
      · exact ⟨weylReflection α β, (hmem_iff β ⟨hβ.1, hβα⟩).mp hβ,
          weylReflection_weylReflection α β⟩
    · subst hβeq; exact (hmem_iff (weylReflection α γ) (hbij.mapsTo ⟨hγ.1, hγα⟩)).mpr
        (by rw [weylReflection_weylReflection]; exact ⟨hγ, hγα⟩)

/-- The word length `ℓ(g)` of `g ∈ weylGroup R` relative to
`weylReflection '' weylSimpleRoots R x₀`. -/
def weylWordLength (R : Set E) (x₀ : E) (g : weylGroup R) : ℕ :=
  sInf {k : ℕ | ∃ l : List E, (∀ α ∈ l, α ∈ weylSimpleRoots R x₀) ∧ l.length = k ∧
    (l.map weylReflection).prod = g.val}

theorem weylWordLength_def (R : Set E) (x₀ : E) (g : weylGroup R) :
    weylWordLength R x₀ g = sInf {k : ℕ | ∃ l : List E,
      (∀ α ∈ l, α ∈ weylSimpleRoots R x₀) ∧ l.length = k ∧
        (l.map weylReflection).prod = g.val} := rfl

private theorem exists_simple_word_of_mem_weylGroup {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) (g : weylGroup R) :
    ∃ l : List E, (∀ α ∈ l, α ∈ weylSimpleRoots R x₀) ∧ (l.map weylReflection).prod = g.val := by
  have hg : g.val ∈ Subgroup.closure (weylReflection '' weylSimpleRoots R x₀) := by
    rw [closure_weylSimpleRoots_eq_weylGroup hR hx₀]; exact g.property
  suffices h : ∀ f : E ≃ₗᵢ[ℝ] E, f ∈ Subgroup.closure (weylReflection '' weylSimpleRoots R x₀) →
      ∃ l : List E, (∀ α ∈ l, α ∈ weylSimpleRoots R x₀) ∧ (l.map weylReflection).prod = f from
    h g.val hg
  intro f hf; induction hf using Subgroup.closure_induction with
  | mem _ hf => rcases hf with ⟨α, hα, rfl⟩; exact ⟨[α], by simpa using hα, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨l₁, hl₁, hp₁⟩; rcases ih₂ with ⟨l₂, hl₂, hp₂⟩
    exact ⟨l₁ ++ l₂, fun α hα ↦ (List.mem_append.mp hα).elim (hl₁ α) (hl₂ α),
      by simp [List.prod_append, hp₁, hp₂]⟩
  | inv _ _ ih =>
    rcases ih with ⟨l, hl, hprod⟩; refine ⟨l.reverse, fun α hα ↦ hl α (List.mem_reverse.mp hα), ?_⟩
    have hinv : ∀ m : List E,
        (m.reverse.map weylReflection).prod * (m.map weylReflection).prod = 1 := fun m ↦ by
      induction m with
      | nil => simp
      | cons a t iht =>
        simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, List.map_nil, List.prod_nil, mul_one]
        calc (t.reverse.map weylReflection).prod * weylReflection a *
              (weylReflection a * (t.map weylReflection).prod)
              = (t.reverse.map weylReflection).prod *
                  (weylReflection a * weylReflection a) * (t.map weylReflection).prod := by
                simp only [mul_assoc]
          _ = 1 := by rw [weylReflection_self, mul_one, iht]
    have hmul1 := hinv l; rw [hprod] at hmul1; exact eq_inv_of_mul_eq_one_left hmul1

private theorem exists_min_simple_word {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) (g : weylGroup R) :
    ∃ l : List E, (∀ α ∈ l, α ∈ weylSimpleRoots R x₀) ∧
      l.length = weylWordLength R x₀ g ∧ (l.map weylReflection).prod = g.val := by
  rcases exists_simple_word_of_mem_weylGroup hR hx₀ g with ⟨l, hl, hprod⟩
  let S : Set ℕ := {k : ℕ | ∃ l : List E,
    (∀ α ∈ l, α ∈ weylSimpleRoots R x₀) ∧ l.length = k ∧ (l.map weylReflection).prod = g.val}
  exact Nat.sInf_mem (⟨l.length, l, hl, rfl, hprod⟩ : S.Nonempty)

private theorem weylWordLength_le_length {R : Set E} {x₀ : E} {g : weylGroup R}
    {l : List E} (hl : ∀ α ∈ l, α ∈ weylSimpleRoots R x₀)
    (hprod : (l.map weylReflection).prod = g.val) : weylWordLength R x₀ g ≤ l.length :=
  Nat.sInf_le ⟨l, hl, rfl, hprod⟩

@[simp] theorem weylWordLength_one (R : Set E) (x₀ : E) :
    weylWordLength R x₀ (1 : weylGroup R) = 0 :=
  Nat.eq_zero_of_le_zero (weylWordLength_le_length (l := []) (by simp) (by simp))

private theorem list_prod_mem_weylGroup {R : Set E} {x₀ : E} {l : List E}
    (hl : ∀ α ∈ l, α ∈ weylSimpleRoots R x₀) : (l.map weylReflection).prod ∈ weylGroup R :=
  (weylGroup R).list_prod_mem fun _ hf ↦ by
    rcases List.mem_map.mp hf with ⟨α, hα, rfl⟩
    exact weylReflection_mem_weylGroup (weylSimpleRoots_subset (hl α hα))

private theorem exists_shorter_word_of_neg {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) {l₀ : List E} {α : E} {g : E ≃ₗᵢ[ℝ] E}
    (hl₀ : ∀ β ∈ l₀, β ∈ weylSimpleRoots R x₀) (hα : α ∈ weylSimpleRoots R x₀)
    (hg_eq : g = (l₀.map weylReflection).prod * weylReflection α)
    (hneg : -((l₀.map weylReflection).prod α) ∈ posRoots R x₀) :
    ∃ lshort : List E, (∀ γ ∈ lshort, γ ∈ weylSimpleRoots R x₀) ∧
      (lshort.map weylReflection).prod = g ∧ lshort.length < l₀.length + 1 := by
  let β : ℕ → E := fun j ↦ ((l₀.drop j).map weylReflection).prod α
  have hβ_last : β l₀.length = α := by
    simp only [β, List.drop_length, List.map_nil, List.prod_nil, LinearIsometryEquiv.coe_one, id_eq]
  have hβ_zero : β 0 = (l₀.map weylReflection).prod α := by simp [β]
  have hex_i : ∃ i < l₀.length, -β i ∈ posRoots R x₀ ∧ β (i + 1) ∈ posRoots R x₀ := by
    by_contra! hall
    have hneg_all : ∀ j ≤ l₀.length, -β j ∈ posRoots R x₀ := fun j hj ↦ by
      induction j with
      | zero => exact hβ_zero ▸ hneg
      | succ j ih_j =>
        have hj_lt : j < l₀.length := by omega
        have hdrop_mem : ∀ γ ∈ l₀.drop (j + 1), γ ∈ weylSimpleRoots R x₀ :=
          fun γ hγ ↦ hl₀ γ (List.mem_of_mem_drop hγ)
        have hβR := mapsTo_rootSystem_of_mem_weylGroup hR
          (list_prod_mem_weylGroup hdrop_mem) (weylSimpleRoots_subset hα)
        exact (mem_posRoots_or_neg_mem_posRoots hR hx₀ hβR).resolve_left
          (hall j hj_lt (ih_j (by omega)))
    exact neg_notMem_posRoots hα.1 (hβ_last ▸ hneg_all l₀.length le_rfl)
  obtain ⟨i, hi_lt, hbi_neg, hbi1_pos⟩ := hex_i
  have hstep_i : β i = weylReflection (l₀[i]) (β (i + 1)) := by
    have hdrop := List.drop_eq_getElem_cons hi_lt
    simp only [β, hdrop, List.map_cons, List.prod_cons]; rfl
  have hbi1_eq : β (i + 1) = l₀[i] := by
    by_contra hne
    have hpos_i := (mapsTo_posRoots_diff_of_mem_weylSimpleRoots hR hx₀
      (hl₀ _ (List.getElem_mem hi_lt)) ⟨hbi1_pos, hne⟩).1
    rw [← hstep_i] at hpos_i; exact neg_notMem_posRoots hpos_i hbi_neg
  let u : E ≃ₗᵢ[ℝ] E := ((l₀.drop (i + 1)).map weylReflection).prod
  have hconj : weylReflection (l₀[i]) * u * weylReflection α = u := by
    rw [← hbi1_eq]; change weylReflection (u α) * u * weylReflection α = u
    rw [weylReflection_apply_linearIsometryEquiv]
    calc (u * weylReflection α * u⁻¹) * u * weylReflection α
          = u * weylReflection α * (u⁻¹ * u) * weylReflection α := by simp only [mul_assoc]
      _ = u := by simp [mul_assoc]
  refine ⟨l₀.take i ++ l₀.drop (i + 1), fun γ hγ ↦ (List.mem_append.mp hγ).elim
    (fun h ↦ hl₀ γ (List.mem_of_mem_take h)) (fun h ↦ hl₀ γ (List.mem_of_mem_drop h)), ?_, by
      simp only [List.length_append, List.length_take, List.length_drop]; omega⟩
  have hl0_split : l₀ = l₀.take i ++ l₀[i] :: l₀.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi_lt, List.take_append_drop]
  calc ((l₀.take i ++ l₀.drop (i + 1)).map weylReflection).prod
        = ((l₀.take i).map weylReflection).prod * u := by
          simp [u, List.map_append, List.prod_append]
    _ = ((l₀.take i).map weylReflection).prod *
          (weylReflection (l₀[i]) * u * weylReflection α) := by rw [hconj]
    _ = (((l₀.take i ++ l₀[i] :: l₀.drop (i + 1)).map weylReflection).prod) *
          weylReflection α := by
          simp only [u, List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_assoc]
    _ = g := by rw [← hl0_split, hg_eq]

private theorem exists_simple_step_down {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {g : weylGroup R} (hg : 0 < weylWordLength R x₀ g) :
    ∃ α ∈ weylSimpleRoots R x₀, ∃ g' : weylGroup R,
      g.val = g'.val * weylReflection α ∧ weylWordLength R x₀ g' + 1 = weylWordLength R x₀ g ∧
        g'.val α ∈ posRoots R x₀ := by
  obtain ⟨l, hl, hlen, hprod⟩ := exists_min_simple_word hR hx₀ g
  have hl_ne : l ≠ [] := fun hnil ↦ by subst hnil; simp at hlen; omega
  let l₀ := l.dropLast; let α := l.getLast hl_ne
  have hl_eq : l₀ ++ [α] = l := List.dropLast_append_getLast hl_ne
  have hα : α ∈ weylSimpleRoots R x₀ := hl α (List.getLast_mem hl_ne)
  have hl₀ : ∀ β ∈ l₀, β ∈ weylSimpleRoots R x₀ :=
    fun β hβ ↦ hl β (hl_eq ▸ List.mem_append_left [α] hβ)
  have hl₀_len : l₀.length = weylWordLength R x₀ g - 1 := by
    have := congr_arg List.length hl_eq
    simp only [List.length_append, List.length_singleton] at this; omega
  let g' : weylGroup R := ⟨(l₀.map weylReflection).prod, list_prod_mem_weylGroup hl₀⟩
  have hg_eq : g.val = g'.val * weylReflection α := by
    rw [← hprod, ← hl_eq, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton]
  have hg'_pos : g'.val α ∈ posRoots R x₀ := by
    by_contra hnot
    have hneg := (mem_posRoots_or_neg_mem_posRoots hR hx₀
      (mapsTo_rootSystem_of_mem_weylGroup hR g'.property
          (weylSimpleRoots_subset hα))).resolve_left hnot
    obtain ⟨lshort, hlshort, hlshort_prod, hlshort_len⟩ :=
      exists_shorter_word_of_neg hR hx₀ hl₀ hα hg_eq hneg
    have := weylWordLength_le_length hlshort hlshort_prod; omega
  have hlen_g' : weylWordLength R x₀ g' = weylWordLength R x₀ g - 1 := by
    refine le_antisymm (weylWordLength_le_length hl₀ rfl |>.trans hl₀_len.le) ?_
    by_contra! hlt; obtain ⟨m, hm, hmlen, hmprod⟩ := exists_min_simple_word hR hx₀ g'
    have hm_all : ∀ β ∈ m ++ [α], β ∈ weylSimpleRoots R x₀ := fun β hβ ↦
      (List.mem_append.mp hβ).elim (hm β) fun h ↦ (List.mem_singleton.mp h) ▸ hα
    have hm_prod : ((m ++ [α]).map weylReflection).prod = g.val := by
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, hmprod, hg_eq]
    have := weylWordLength_le_length hm_all hm_prod
    have hm_len : (m ++ [α]).length < weylWordLength R x₀ g := by
      simp only [List.length_append, List.length_singleton]; omega
    omega
  exact ⟨α, hα, g', hg_eq, by omega, hg'_pos⟩

/-- Induction on `weylWordLength R x₀` along simple-reflection steps `w = w' * s_α` with
`w'.1 α ∈ posRoots R x₀`. -/
private theorem weylGroup_word_induction {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {P : weylGroup R → Prop} (hone : P 1)
    (hstep : ∀ (w w' : weylGroup R) (α : E), α ∈ weylSimpleRoots R x₀ →
      w.val = w'.val * weylReflection α → w'.val α ∈ posRoots R x₀ →
      weylWordLength R x₀ w' + 1 = weylWordLength R x₀ w → P w' → P w)
    (g : weylGroup R) : P g := by
  suffices h : ∀ k : ℕ, ∀ w : weylGroup R, weylWordLength R x₀ w = k → P w from
    h (weylWordLength R x₀ g) g rfl
  intro k; induction k with
  | zero =>
    intro w hw; obtain ⟨l, _, hlen, hprod⟩ := exists_min_simple_word hR hx₀ w
    rw [hw] at hlen; have hlnil := List.length_eq_zero_iff.mp hlen; subst hlnil
    have hw1 : w = 1 := Subtype.ext (by simpa using hprod.symm); exact hw1 ▸ hone
  | succ k ih =>
    intro w hw; obtain ⟨α, hα, w', hw_eq, hw'_len, hw'α⟩ :=
      exists_simple_step_down hR hx₀ (by omega : 0 < weylWordLength R x₀ w)
    exact hstep w w' α hα hw_eq hw'α hw'_len (ih w' (by omega))

/-- Cardinality of the inversion set equals the word length `|(N(g))| = ℓ(g)`. -/
theorem ncard_weylInversionSet_eq_weylWordLength {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) (g : weylGroup R) :
    (weylInversionSet R x₀ g.val).ncard = weylWordLength R x₀ g := by
  refine weylGroup_word_induction hR hx₀
    (P := fun w ↦ (weylInversionSet R x₀ w.val).ncard = weylWordLength R x₀ w) (by simp)
    (fun w w' α hα hw_eq hw'α hw'_len ih ↦ ?_) g
  obtain ⟨hinv, hnot⟩ := (weylInversionSet_mul_weylReflection hR hx₀ w'.val hα).1 hw'α
  rw [hw_eq, hinv, Set.ncard_insert_of_notMem hnot
    ((finite_weylInversionSet hR.finite x₀ w'.val).image (weylReflection α)),
    Set.ncard_image_of_injective _ (weylReflection α).injective, ih, hw'_len]

/-- Word length step formula: `ℓ(g * s_α) = ℓ(g) + 1` when `g α ∈ R₊`, and
`ℓ(g * s_α) = ℓ(g) - 1` when `-g α ∈ R₊`. -/
theorem weylWordLength_mul_weylReflection {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    (g : weylGroup R) {α : E} (hα : α ∈ weylSimpleRoots R x₀) :
    (g.val α ∈ posRoots R x₀ → weylWordLength R x₀
        (g * ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩) =
      weylWordLength R x₀ g + 1) ∧
    (-g.val α ∈ posRoots R x₀ → weylWordLength R x₀
        (g * ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩) =
      weylWordLength R x₀ g - 1) := by
  have hfin := finite_weylInversionSet hR.finite x₀ g.val
  have hlen1 := ncard_weylInversionSet_eq_weylWordLength hR hx₀
    (g * ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩)
  have hlen2 := ncard_weylInversionSet_eq_weylWordLength hR hx₀ g
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨hinv, hnot⟩ := (weylInversionSet_mul_weylReflection hR hx₀ g.val hα).1 hpos
    rw [← hlen1, ← hlen2]
    change (weylInversionSet R x₀ (g.val * weylReflection α)).ncard =
      (weylInversionSet R x₀ g.val).ncard + 1
    rw [hinv, Set.ncard_insert_of_notMem hnot (hfin.image (weylReflection α)),
      Set.ncard_image_of_injective _ (weylReflection α).injective]
  · obtain ⟨hinv, hmem⟩ := (weylInversionSet_mul_weylReflection hR hx₀ g.val hα).2 hneg
    rw [← hlen1, ← hlen2]
    change (weylInversionSet R x₀ (g.val * weylReflection α)).ncard =
      (weylInversionSet R x₀ g.val).ncard - 1
    rw [hinv, Set.ncard_image_of_injective _ (weylReflection α).injective]
    exact Set.ncard_sdiff_singleton_of_mem hmem

/-- For `x ∈ closure (weylChamber R x₀)` and `g ∈ weylGroup R`, `x - g x` lies in
`Submodule.span NNReal (weylSimpleRoots R x₀)`. -/
theorem sub_apply_mem_span_nnreal_weylSimpleRoots {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {x : E} (hx : x ∈ closure (weylChamber R x₀)) {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ weylGroup R) :
    x - g x ∈ Submodule.span NNReal (weylSimpleRoots R x₀) := by
  refine weylGroup_word_induction hR hx₀ (P := fun w ↦
    x - w.val x ∈ Submodule.span NNReal (weylSimpleRoots R x₀)) (by simp)
    (fun w w' α hα hw_eq hw'α _ ih ↦ ?_) ⟨g, hg⟩
  have hx_nonneg := (mem_closure_weylChamber_iff_weylSimpleRoots hR hx₀).mp hx α hα
  let c : ℝ := 2 * ⟪α, x⟫_ℝ / ‖α‖ ^ 2
  have hc_nonneg : 0 ≤ c := by
    rw [real_inner_comm] at hx_nonneg
    exact div_nonneg (mul_nonneg (by norm_num) hx_nonneg) (sq_nonneg _)
  have hstep_eq : x - w.val x = (x - w'.val x) + c • w'.val α := by
    rw [hw_eq]; change x - w'.val (weylReflection α x) = (x - w'.val x) + c • w'.val α
    rw [weylReflection_apply, map_sub, map_smul]; dsimp only [c]; abel
  rw [hstep_eq]; exact Submodule.add_mem _ ih
    (nonneg_smul_mem_span_nnreal hc_nonneg
      (posRoots_subset_span_nnreal_weylSimpleRoots hR hx₀ hw'α))

/-- If `x ∈ weylChamber R x₀` and `g ∈ weylGroup R` with `g ≠ 1`, then `x - g x ≠ 0`. -/
theorem sub_apply_ne_zero_of_mem_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {x : E} (hx : x ∈ weylChamber R x₀) {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ weylGroup R) (hg1 : g ≠ 1) :
    x - g x ≠ 0 := by
  have hlen_pos : 0 < weylWordLength R x₀ ⟨g, hg⟩ := by
    by_contra! hle; obtain ⟨l, _, hlen, hprod⟩ := exists_min_simple_word hR hx₀ ⟨g, hg⟩
    rw [Nat.eq_zero_of_le_zero hle] at hlen; have hlnil := List.length_eq_zero_iff.mp hlen
    subst hlnil; exact hg1 (by simpa using hprod.symm)
  obtain ⟨α, hα, w', hw_eq, _, hw'α⟩ := exists_simple_step_down hR hx₀ hlen_pos
  have hsub_mem := sub_apply_mem_span_nnreal_weylSimpleRoots hR hx₀ (subset_closure hx) w'.property
  have hx_pos := (mem_weylChamber_iff_weylSimpleRoots hR hx₀).mp hx α hα
  let c : ℝ := 2 * ⟪α, x⟫_ℝ / ‖α‖ ^ 2
  have hc_pos : 0 < c := by
    rw [real_inner_comm] at hx_pos
    exact div_pos (mul_pos (by norm_num) hx_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr (hR.ne_zero (weylSimpleRoots_subset hα))))
  have hstep_eq : x - g x = (x - w'.val x) + c • w'.val α := by
    change x - (⟨g, hg⟩ : weylGroup R).val x = (x - w'.val x) + c • w'.val α
    rw [hw_eq]; change x - w'.val (weylReflection α x) = (x - w'.val x) + c • w'.val α
    rw [weylReflection_apply, map_sub, map_smul]; dsimp only [c]; abel
  have hpair_x₀ : 0 < ⟪x - g x, x₀⟫_ℝ := by
    rw [hstep_eq, inner_add_left, real_inner_smul_left]
    have h1 := inner_nonneg_of_mem_span_nnreal
      (fun γ hγ ↦ (weylSimpleRoots_subset_posRoots hγ).2.le) hsub_mem
    have h2 : 0 < c * ⟪w'.val α, x₀⟫_ℝ := mul_pos hc_pos hw'α.2; linarith
  exact fun hzero ↦ by rw [hzero, inner_zero_left] at hpair_x₀; exact lt_irrefl 0 hpair_x₀

/-- Strict chamber separation (inner product form): `⟪g x, y⟫ < ⟪x, y⟫` for `x, y ∈ C₊`, `g ≠ 1`. -/
theorem inner_apply_lt_inner_of_mem_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {x y : E} (hx : x ∈ weylChamber R x₀) (hy : y ∈ weylChamber R x₀)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ weylGroup R) (hg1 : g ≠ 1) : ⟪g x, y⟫_ℝ < ⟪x, y⟫_ℝ := by
  have hpos := inner_pos_of_mem_span_nnreal_of_ne_zero (finite_weylSimpleRoots hR.finite x₀)
    (fun α hα ↦ by
      rw [real_inner_comm]; exact (mem_weylChamber_iff_weylSimpleRoots hR hx₀).mp hy α hα)
    (sub_apply_mem_span_nnreal_weylSimpleRoots hR hx₀ (subset_closure hx) hg)
    (sub_apply_ne_zero_of_mem_weylChamber hR hx₀ hx hg hg1)
  rw [inner_sub_left] at hpos; linarith

/-- Strict chamber separation (distance form): `‖x - y‖ < ‖g x - y‖` for `x, y ∈ C₊`, `g ≠ 1`. -/
theorem norm_sub_lt_norm_apply_sub_of_mem_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {x y : E} (hx : x ∈ weylChamber R x₀) (hy : y ∈ weylChamber R x₀)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ weylGroup R) (hg1 : g ≠ 1) : ‖x - y‖ < ‖g x - y‖ := by
  have hlt := inner_apply_lt_inner_of_mem_weylChamber hR hx₀ hx hy hg hg1
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (by rw [norm_sub_sq_real, norm_sub_sq_real, g.norm_map x]; linarith)

/-- Nonstrict chamber separation (inner product form) on `closure (weylChamber R x₀)`. -/
theorem inner_apply_le_inner_of_mem_closure_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {x y : E} (hx : x ∈ closure (weylChamber R x₀)) (hy : y ∈ closure (weylChamber R x₀))
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ weylGroup R) : ⟪g x, y⟫_ℝ ≤ ⟪x, y⟫_ℝ := by
  have hnonneg := inner_nonneg_of_mem_span_nnreal
    (fun α hα ↦ by
      rw [real_inner_comm]; exact (mem_closure_weylChamber_iff_weylSimpleRoots hR hx₀).mp hy α hα)
    (sub_apply_mem_span_nnreal_weylSimpleRoots hR hx₀ hx hg)
  rw [inner_sub_left] at hnonneg; linarith

/-- Nonstrict chamber separation (distance form) on `closure (weylChamber R x₀)`. -/
theorem norm_sub_le_norm_apply_sub_of_mem_closure_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {x y : E} (hx : x ∈ closure (weylChamber R x₀)) (hy : y ∈ closure (weylChamber R x₀))
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ weylGroup R) : ‖x - y‖ ≤ ‖g x - y‖ := by
  have hle := inner_apply_le_inner_of_mem_closure_weylChamber hR hx₀ hx hy hg
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [norm_sub_sq_real, norm_sub_sq_real, g.norm_map x]; linarith)

/-- Distinct Weyl group elements yield disjoint open chambers. -/
theorem pairwise_disjoint_weylChamber {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    Pairwise fun g h : weylGroup R ↦
      Disjoint (g.val '' weylChamber R x₀) (h.val '' weylChamber R x₀) := by
  intro g h hne; rw [Set.disjoint_left]; rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyz⟩
  have hinv : (h⁻¹ * g).val x = y := by
    change h.val.symm (g.val x) = y; rw [← hyz, h.val.symm_apply_apply]
  have hne1 : (h⁻¹ * g).val ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp (Subtype.ext h1)).symm
  have hlt := norm_sub_lt_norm_apply_sub_of_mem_weylChamber hR hx₀ hx hy (h⁻¹ * g).property hne1
  rw [hinv, sub_self, norm_zero] at hlt; exact not_lt_of_ge (norm_nonneg _) hlt

/-- Every `x : E` lies in `g.1 '' closure (weylChamber R x₀)` for some `g : weylGroup R`. -/
theorem iUnion_image_closure_weylChamber {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    (⋃ g : weylGroup R, g.val '' closure (weylChamber R x₀)) = Set.univ := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup
  let _ : Fintype ↥(weylGroup R) := Fintype.ofFinite ↥(weylGroup R)
  ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨g, _, hg_max⟩ := Finset.exists_max_image (Finset.univ : Finset (weylGroup R))
    (fun g ↦ ⟪g.val.symm x, x₀⟫_ℝ) Finset.univ_nonempty
  refine ⟨g, g.val.symm x, ?_, g.val.apply_symm_apply x⟩
  rw [mem_closure_weylChamber_iff_weylSimpleRoots hR hx₀]; intro α hα
  let sα : weylGroup R :=
    ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩
  have hle := hg_max (g * sα) (Finset.mem_univ _)
  have hsymm : (g * sα).val.symm x = weylReflection α (g.val.symm x) := by
    change (g.val * weylReflection α).symm x = weylReflection α (g.val.symm x)
    have heq : (g.val * weylReflection α).symm = weylReflection α * g.val.symm := by
      rw [← LinearIsometryEquiv.inv_def, ← LinearIsometryEquiv.inv_def, mul_inv_rev,
        weylReflection_inv]
    rw [heq]; rfl
  rw [hsymm, weylReflection_apply, inner_sub_left, real_inner_smul_left] at hle
  have hnorm_pos := sq_pos_of_pos (norm_pos_iff.mpr (hR.ne_zero (weylSimpleRoots_subset hα)))
  have hprod_nonneg : 0 ≤ (2 * ⟪α, g.val.symm x⟫_ℝ / ‖α‖ ^ 2) * ⟪α, x₀⟫_ℝ := by linarith
  have hmul_nonneg : 0 ≤ 2 * ⟪α, g.val.symm x⟫_ℝ := by
    have := mul_nonneg (nonneg_of_mul_nonneg_left hprod_nonneg hα.1.2) hnorm_pos.le
    rwa [div_mul_cancel₀ _ hnorm_pos.ne'] at this
  rw [real_inner_comm]; exact nonneg_of_mul_nonneg_right hmul_nonneg (by norm_num : (0 : ℝ) < 2)

/-- Strict fundamental domain uniqueness on `closure (weylChamber R x₀)`. -/
theorem eq_of_mem_closure_weylChamber {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) {y : E} (hy : y ∈ closure (weylChamber R x₀))
    {g : weylGroup R} (hgy : g.val y ∈ closure (weylChamber R x₀)) : g.val y = y := by
  have h1 := sub_apply_mem_span_nnreal_weylSimpleRoots hR hx₀ hy g.property
  have h2 : g.val y - y ∈ Submodule.span NNReal (weylSimpleRoots R x₀) := by
    have hsub := sub_apply_mem_span_nnreal_weylSimpleRoots hR hx₀ hgy (g⁻¹).property
    rwa [show (g⁻¹).val (g.val y) = y from g.val.symm_apply_apply y] at hsub
  have hle1 := inner_nonneg_of_mem_span_nnreal
    (fun α hα ↦ (weylSimpleRoots_subset_posRoots hα).2.le) h1
  have hle2 := inner_nonneg_of_mem_span_nnreal
    (fun α hα ↦ (weylSimpleRoots_subset_posRoots hα).2.le) h2
  have h0 : ⟪y - g.val y, x₀⟫_ℝ = 0 := by
    have hneg : ⟪g.val y - y, x₀⟫_ℝ = -⟪y - g.val y, x₀⟫_ℝ := by rw [← inner_neg_left, neg_sub]
    linarith
  exact (sub_eq_zero.mp (eq_zero_of_mem_span_nnreal_of_inner_eq_zero
    (finite_weylSimpleRoots hR.finite x₀)
    (fun α hα ↦ (weylSimpleRoots_subset_posRoots hα).2) h1 h0)).symm

/-- `(weylWallUnion R)ᶜ` is partitioned by the open Weyl chambers `g.1 '' weylChamber R x₀`. -/
theorem compl_weylWallUnion_eq_iUnion_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    (weylWallUnion R)ᶜ = ⋃ g : weylGroup R, g.val '' weylChamber R x₀ := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx_univ : x ∈ ⋃ g : weylGroup R, g.val '' closure (weylChamber R x₀) := by
      rw [iUnion_image_closure_weylChamber hR hx₀]; trivial
    rcases Set.mem_iUnion.mp hx_univ with ⟨g, y, hy_cl, rfl⟩
    refine Set.mem_iUnion.mpr ⟨g, y, fun α hα ↦ ?_, rfl⟩
    have hle : 0 ≤ ⟪y, α⟫_ℝ := by rw [closure_weylChamber_eq] at hy_cl; exact hy_cl α hα
    have hne : ⟪y, α⟫_ℝ ≠ 0 := fun h0 ↦ hx <| mem_weylWallUnion_iff.mpr
      ⟨g.val α, mapsTo_rootSystem_of_mem_weylGroup hR g.property (posRoots_subset hα),
        by rw [g.val.inner_map_map]; exact h0⟩
    exact lt_of_le_of_ne hle hne.symm
  · rcases Set.mem_iUnion.mp hx with ⟨g, y, hy, rfl⟩
    rw [Set.mem_compl_iff, mem_weylWallUnion_iff]; rintro ⟨β, hβ, hinner⟩
    have hinner_y : ⟪y, g.val.symm β⟫_ℝ = 0 := calc
      ⟪y, g.val.symm β⟫_ℝ = ⟪g.val y, g.val (g.val.symm β)⟫_ℝ := (g.val.inner_map_map _ _).symm
      _ = 0 := by rw [g.val.apply_symm_apply, hinner]
    rcases mem_posRoots_or_neg_mem_posRoots hR hx₀
        (mapsTo_rootSystem_of_mem_weylGroup hR (g⁻¹).property hβ) with hpos | hneg
    · exact (hy _ hpos).ne' hinner_y
    · have hpos_y := hy _ hneg; have hginv : (g⁻¹).val = g.val.symm := rfl
      rw [inner_neg_right, hginv, hinner_y, neg_zero] at hpos_y; exact lt_irrefl 0 hpos_y
end ChamberSeparation

section FacetStabilizerAndSign
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `x ∈ closure (weylChamber R x₀)`, `{g : weylGroup R | g.1 x = x}` is generated by the
simple reflections across walls containing `x`. -/
theorem stabilizer_eq_closure_weylReflection_of_mem_closure_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {x : E} (hx : x ∈ closure (weylChamber R x₀)) :
    {g : weylGroup R | g.val x = x} = (Subgroup.closure
      {s : weylGroup R | ∃ α ∈ weylSimpleRoots R x₀, ⟪x, α⟫_ℝ = 0 ∧ s.val = weylReflection α} :
      Set (weylGroup R)) := by
  let S : Set (weylGroup R) :=
    {s : weylGroup R | ∃ α ∈ weylSimpleRoots R x₀, ⟪x, α⟫_ℝ = 0 ∧ s.val = weylReflection α}
  refine Subset.antisymm (fun g hgx ↦ weylGroup_word_induction hR hx₀
    (P := fun g ↦ g.val x = x → g ∈ Subgroup.closure S) (fun _ ↦ (Subgroup.closure S).one_mem)
    (fun w w' α hα hw_eq hw'α _ ih hwx ↦ ?_) g hgx) (fun g hg ↦ ?_)
  · have hwα_neg : -w.val α ∈ posRoots R x₀ := by
      have hmul : w.val α = -w'.val α := by
        rw [hw_eq]; change w'.val (weylReflection α α) = -w'.val α
        rw [weylReflection_apply_self, map_neg]
      rwa [hmul, neg_neg]
    have hx_cl : ∀ γ ∈ posRoots R x₀, 0 ≤ ⟪x, γ⟫_ℝ := by rw [closure_weylChamber_eq] at hx; exact hx
    have hxα : ⟪x, α⟫_ℝ = 0 := le_antisymm (by
      have h1 := hx_cl (-w.val α) hwα_neg
      rw [inner_neg_right, ← hwx, w.val.inner_map_map] at h1; linarith) (hx_cl α hα.1)
    let sα : weylGroup R :=
      ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩
    have hsα_fix : sα.val x = x := weylReflection_eq_self_iff.mpr hxα
    have hw'_fix : w'.val x = x := calc
      w'.val x = w'.val (sα.val x) := congr_arg w'.val hsα_fix.symm
      _ = (w'.val * weylReflection α) x := rfl
      _ = x := by rw [← hw_eq, hwx]
    have hw_mul : w = w' * sα := Subtype.ext hw_eq; rw [hw_mul]
    exact (Subgroup.closure S).mul_mem (ih hw'_fix) (Subgroup.subset_closure ⟨α, hα, hxα, rfl⟩)
  · change g.val x = x; induction hg using Subgroup.closure_induction with
    | mem _ hs =>
      rcases hs with ⟨α, _, hxα, hs_eq⟩; rw [hs_eq, weylReflection_eq_self_iff]; exact hxα
    | one => rfl
    | mul f₁ f₂ _ _ ih₁ ih₂ => change f₁.val (f₂.val x) = x; rw [ih₂, ih₁]
    | inv f _ ih => change f.val.symm x = x; calc f.val.symm x = f.val.symm (f.val x) := by rw [ih]
      _ = x := f.val.symm_apply_apply x

/-- For `α ∈ weylSimpleRoots R x₀` and `x ∈ weylFacetInterior R x₀ α`, the stabilizer of `x`
in `weylGroup R` is `{1, s_α}` with `weylReflection α ≠ 1`. -/
theorem stabilizer_eq_pair_of_mem_weylFacetInterior {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {α : E} (hα : α ∈ weylSimpleRoots R x₀) {x : E} (hx : x ∈ weylFacetInterior R x₀ α) :
    {g : weylGroup R | g.val x = x} =
        {1, ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩} ∧
      weylReflection α ≠ 1 := by
  let sα : weylGroup R :=
    ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩
  have hx_int := mem_weylFacetInterior_iff.mp hx
  have hS_eq : {s : weylGroup R | ∃ β ∈ weylSimpleRoots R x₀, ⟪x, β⟫_ℝ = 0 ∧
      s.val = weylReflection β} = {sα} := by
    ext s; refine ⟨fun ⟨β, hβ, hxβ, hs_eq⟩ ↦ ?_, fun hs ↦ ?_⟩
    · have hβα : β = α := by_contra fun hne ↦ (hx_int.2 β hβ hne).ne' hxβ
      subst hβα; exact Subtype.ext hs_eq
    · rw [Set.mem_singleton_iff.mp hs]; exact ⟨α, hα, hx_int.1, rfl⟩
  have hstab := stabilizer_eq_closure_weylReflection_of_mem_closure_weylChamber hR hx₀
    (weylFacetInterior_subset_weylFacet hR hx₀ α hx).1
  rw [hS_eq] at hstab
  refine ⟨?_, weylReflection_ne_one (hR.ne_zero (weylSimpleRoots_subset hα))⟩
  rw [hstab]; ext g
  simp only [SetLike.mem_coe, Subgroup.mem_closure_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h ↦ ⟨0, h ▸ zpow_zero sα⟩) fun h ↦ ⟨1, h ▸ zpow_one sα⟩⟩
  rintro ⟨n, rfl⟩
  have hsα_sq : sα ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact Subtype.ext (weylReflection_self α)
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; rw [← two_mul, zpow_mul, hsα_sq, one_zpow]
  · right; rw [zpow_add, zpow_mul, hsα_sq, one_zpow, one_mul, zpow_one]

/-- The trivial (Neumann) boundary sign character `weylSignTriv R : weylGroup R →* ℤˣ := 1`. -/
def weylSignTriv (R : Set E) : weylGroup R →* ℤˣ := 1

theorem weylSignTriv_def (R : Set E) : weylSignTriv R = 1 := rfl

@[simp, grind =] theorem weylSignTriv_apply (R : Set E) (g : weylGroup R) :
    weylSignTriv R g = 1 := rfl

section DeterminantCharacter
variable [FiniteDimensional ℝ E]

private theorem linearMap_det_isOneOrNegOne (g : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det g.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det g.toLinearEquiv.toLinearMap = -1 := by
  have hmem : g ∈ Subgroup.closure (Set.range fun v : E ↦ Submodule.reflection (ℝ ∙ v)ᗮ) := by
    rw [LinearIsometryEquiv.reflections_generate]; trivial
  induction hmem using Subgroup.closure_induction with
  | mem _ hf =>
    rcases hf with ⟨v, rfl⟩
    change LinearMap.det (weylReflection v).toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det (weylReflection v).toLinearEquiv.toLinearMap = -1
    by_cases hv : v = 0
    · left; subst hv; rw [weylReflection_zero]
      change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1; exact LinearMap.det_id
    · right; exact det_weylReflection hv
  | one => left; change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1; exact LinearMap.det_id
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    have hmul : LinearMap.det (f₁ * f₂).toLinearEquiv.toLinearMap =
        LinearMap.det f₁.toLinearEquiv.toLinearMap * LinearMap.det f₂.toLinearEquiv.toLinearMap :=
      LinearMap.det_comp f₁.toLinearEquiv.toLinearMap f₂.toLinearEquiv.toLinearMap
    rw [hmul]; rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂ <;> simp [h₁, h₂]
  | inv f _ ih =>
    have hinv : LinearMap.det (f⁻¹).toLinearEquiv.toLinearMap *
        LinearMap.det f.toLinearEquiv.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det (f.toLinearEquiv.symm.toLinearMap.comp f.toLinearEquiv.toLinearMap) = 1
      simp
    rcases ih with h | h
    · left; rw [h, mul_one] at hinv; exact hinv
    · right; rw [h] at hinv; linarith

/-- The determinant (Dirichlet) boundary sign character `weylSignDet R : weylGroup R →* ℤˣ`. -/
def weylSignDet (R : Set E) : weylGroup R →* ℤˣ where
  toFun g := if LinearMap.det g.val.toLinearEquiv.toLinearMap = 1 then 1 else -1
  map_one' := by
    change (if LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1 then (1 : ℤˣ) else -1) = 1; simp
  map_mul' g₁ g₂ := by
    have hmul : LinearMap.det (g₁ * g₂).val.toLinearEquiv.toLinearMap =
        LinearMap.det g₁.val.toLinearEquiv.toLinearMap *
          LinearMap.det g₂.val.toLinearEquiv.toLinearMap :=
      LinearMap.det_comp g₁.val.toLinearEquiv.toLinearMap g₂.val.toLinearEquiv.toLinearMap
    rw [hmul]; rcases linearMap_det_isOneOrNegOne g₁.val with h₁ | h₁ <;>
      rcases linearMap_det_isOneOrNegOne g₂.val with h₂ | h₂ <;> simp [h₁, h₂]
    norm_num

theorem weylSignDet_def (R : Set E) (g : weylGroup R) :
    weylSignDet R g = if LinearMap.det g.val.toLinearEquiv.toLinearMap = 1 then 1 else -1 := rfl

@[simp] theorem coe_weylSignDet (R : Set E) (g : weylGroup R) :
    ((weylSignDet R g : ℤ) : ℝ) = LinearMap.det g.val.toLinearEquiv.toLinearMap := by
  rcases linearMap_det_isOneOrNegOne g.val with h | h <;> simp [weylSignDet_def, h]; norm_num

theorem weylSignDet_weylReflection {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {α : E} (hα : α ∈ R) :
    weylSignDet R ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = -1 := by
  rw [weylSignDet_def, det_weylReflection (hR.ne_zero hα), ite_eq_right]; norm_num

/-- `weylSignDet R g = (-1) ^ weylWordLength R x₀ g`. -/
theorem weylSignDet_eq_neg_one_pow_weylWordLength {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) (g : weylGroup R) :
    weylSignDet R g = (-1 : ℤˣ) ^ weylWordLength R x₀ g := by
  refine weylGroup_word_induction hR hx₀
    (P := fun w ↦ weylSignDet R w = (-1 : ℤˣ) ^ weylWordLength R x₀ w) (by simp)
    (fun w w' α hα hw_eq _ hw'_len ih ↦ ?_) g
  have hw_mul : w =
      w' * ⟨weylReflection α, weylReflection_mem_weylGroup (weylSimpleRoots_subset hα)⟩ :=
    Subtype.ext hw_eq
  rw [← hw'_len, hw_mul, map_mul, ih,
    weylSignDet_weylReflection hR (weylSimpleRoots_subset hα), pow_succ]
end DeterminantCharacter
end FacetStabilizerAndSign

section NontrivialWitnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `{e₀, -e₀}` is a finite Euclidean root
system. -/
theorem isFiniteEuclideanRootSystem_witness :
    IsFiniteEuclideanRootSystem ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hzero : e₀ 0 = 0 := congr_fun (congr_arg WithLp.ofLp h0) 0; simp [e₀] at hzero
  have hrefl_e₀ : weylReflection e₀ e₀ = -e₀ := weylReflection_apply_self
  have hrefl_neg : weylReflection e₀ (-e₀) = e₀ := by rw [map_neg, hrefl_e₀, neg_neg]
  refine ⟨(Set.finite_singleton (-e₀)).insert e₀, ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨he₀_ne.symm, fun h ↦ he₀_ne (neg_eq_zero.mp h.symm)⟩
  · ext v; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      SetLike.mem_coe, Submodule.mem_span_singleton]
    rcases Set.mem_insert_iff.mp hα with rfl | hαneg
    · exact ⟨fun ⟨hvR, _⟩ ↦ hvR, fun hv ↦ ⟨hv, hv.elim (fun h ↦ ⟨1, by simp [h]⟩)
        fun h ↦ ⟨-1, by simp [h]⟩⟩⟩
    · rw [Set.mem_singleton_iff.mp hαneg]
      refine ⟨fun ⟨hvR, _⟩ ↦ by rw [neg_neg]; exact hvR.symm, fun hv ↦ ?_⟩
      rw [neg_neg] at hv
      exact ⟨hv.symm, hv.elim (fun h ↦ ⟨1, by simp [h]⟩) fun h ↦ ⟨-1, by simp [h]⟩⟩
  · have hweyl_eq : weylReflection α = weylReflection e₀ :=
      (Set.mem_insert_iff.mp hα).elim (fun h ↦ h ▸ rfl)
        fun h ↦ by rw [Set.mem_singleton_iff.mp h, weylReflection_neg]
    rw [hweyl_eq]; ext v; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inr hrefl_e₀
      · exact Or.inl hrefl_neg
    · rintro (rfl | rfl)
      · exact ⟨-e₀, Or.inr rfl, hrefl_neg⟩
      · exact ⟨e₀, Or.inl rfl, hrefl_e₀⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `{0}` fails `IsFiniteEuclideanRootSystem`. -/
theorem not_isFiniteEuclideanRootSystem_zero :
    ¬ IsFiniteEuclideanRootSystem
      ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun hR ↦ hR.zero_notMem (Set.mem_singleton 0)

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `{e₀, 2 • e₀}` fails reducedness. -/
theorem not_isFiniteEuclideanRootSystem_nonreduced :
    ¬ IsFiniteEuclideanRootSystem ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hR; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  rcases hR.eq_or_eq_neg_of_smul_mem (Or.inl rfl : e₀ ∈ _) (Or.inr rfl : (2 : ℝ) • e₀ ∈ _) with
      h1 | h2
  · have hcoord : ((2 : ℝ) • e₀) 0 = e₀ 0 := congr_fun (congr_arg WithLp.ofLp h1) 0
    simp [e₀] at hcoord
  · have hcoord : ((2 : ℝ) • e₀) 0 = (-e₀) 0 := congr_fun (congr_arg WithLp.ofLp h2) 0
    simp [e₀] at hcoord; norm_num at hcoord

end NontrivialWitnesses

end WeylChamber
