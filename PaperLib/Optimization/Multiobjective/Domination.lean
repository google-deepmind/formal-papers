module

public import PaperLib.Optimization.Multiobjective.LocalCriticality

/-!
# Domination Property, Ideal Points, Upper Setless Order, and Robust Counterparts

This module develops Henig's domination property, existence of ideal points, the upper setless
preorder on objective sets, and the point-based minmax robust objective `robustObj` over a decision
space `U`, uncertainty space `Ξ`, criterion index type `ι`, feasible set `S : Set U`, and
uncertainty set `Uset : Set Ξ`:

- **Core predicates and robust objective**: `HasDominationProperty`, `HasIdealPoint`,
  `UpperSetlessLe` (reflexivity, transitivity, subset monotonicity), and `robustObj` with guarded
  monotonicity `robustObj_le_of_subset` and supremum characterization lemmas.
- **Henig's domination and ideal-point theorems**: finite and compact–continuous existence theorems
  (`hasIdealPoint_of_finite`, `hasDominationProperty_of_finite`, `hasIdealPoint_of_isCompact`,
  `hasDominationProperty_of_isCompact`).
- **Robust multiobjective continuity, domination, and setless bounds**: continuity of `robustObj`
  for finite or compact uncertainty sets (`continuousOn_robustObj_of_finite`,
  `continuousOn_robustObj_of_isCompact`), worst-case scenario attainment
  (`exists_eq_robustObj_of_isCompact`, `exists_eq_robustObj_of_finite`), all four finite/compact
  regimes for `HasDominationProperty` and `HasIdealPoint` of `robustObj f Uset`, and the two-sided
  optimization–pessimization upper setless bounds `upperSetlessLe_robustObj_bounds`.
- **Nontrivial `Fin 2 → ℝ` witnesses and sharpness**: positive witnesses on `[0, 1] × [0, 1]` and
  a negative/sharpness witness on `Set.Ioc (0 : ℝ) 1` failing both `HasDominationProperty` and
  `HasIdealPoint`.

## Main declarations

- `Multiobjective.HasDominationProperty`, `Multiobjective.HasIdealPoint`,
  `Multiobjective.UpperSetlessLe`, `Multiobjective.robustObj`,
  `Multiobjective.robustObj_le_of_subset`.
- `Multiobjective.hasIdealPoint_of_finite`, `Multiobjective.hasDominationProperty_of_finite`,
  `Multiobjective.hasIdealPoint_of_isCompact`, `Multiobjective.hasDominationProperty_of_isCompact`.
- `Multiobjective.continuousOn_robustObj_of_finite`,
  `Multiobjective.continuousOn_robustObj_of_isCompact`,
  `Multiobjective.exists_eq_robustObj_of_isCompact`,
  `Multiobjective.exists_eq_robustObj_of_finite`,
  `Multiobjective.hasDominationProperty_robustObj_of_isCompact_isCompact`,
  `Multiobjective.hasIdealPoint_robustObj_of_isCompact_isCompact`,
  `Multiobjective.hasDominationProperty_robustObj_of_finite_isCompact`,
  `Multiobjective.hasIdealPoint_robustObj_of_finite_isCompact`,
  `Multiobjective.hasDominationProperty_robustObj_of_isCompact_finite`,
  `Multiobjective.hasIdealPoint_robustObj_of_isCompact_finite`,
  `Multiobjective.hasDominationProperty_robustObj_of_finite_finite`,
  `Multiobjective.hasIdealPoint_robustObj_of_finite_finite`,
  `Multiobjective.upperSetlessLe_robustObj_bounds`.
- `Multiobjective.hasDominationProperty_unitSquare_witness`,
  `Multiobjective.hasIdealPoint_unitSquare_witness`,
  `Multiobjective.upperSetlessLe_unitSquare_witness`,
  `Multiobjective.not_hasDominationProperty_Ioc_witness`,
  `Multiobjective.not_hasIdealPoint_Ioc_witness`.

## References

* Fabian Chlumsky-Harttmann, Marie Schmidt, Anita Schöbel, *Approaches for Biobjective Integer
  Linear Robust Optimization*, arXiv:2311.01883 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

open Filter Topology

/-! ### Core predicates and robust objective -/

section CoreDefinitions

/-- Henig's domination property for `J : U → ι → ℝ` on `S`: every dominated objective vector
`y ∈ J '' S \ paretoFront S J` is strictly dominated by some Pareto-front vector
`y' ∈ paretoFront S J`. -/
def HasDominationProperty {U ι : Type*} (S : Set U) (J : U → ι → ℝ) : Prop :=
  ∀ y ∈ J '' S \ paretoFront S J, ∃ y' ∈ paretoFront S J, y' < y

/-- Definitional equality for `Multiobjective.HasDominationProperty`. -/
theorem hasDominationProperty_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    HasDominationProperty S J =
      (∀ y ∈ J '' S \ paretoFront S J, ∃ y' ∈ paretoFront S J, y' < y) := rfl

/-- Logical characterization of `Multiobjective.HasDominationProperty`. -/
@[simp, grind =]
theorem hasDominationProperty_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} :
    HasDominationProperty S J ↔
      ∀ y ∈ J '' S \ paretoFront S J, ∃ y' ∈ paretoFront S J, y' < y := Iff.rfl

/-- Under `HasDominationProperty S J`, every feasible objective vector `y ∈ J '' S` is weakly
dominated by some vector in `paretoFront S J`. -/
theorem HasDominationProperty.exists_le {U ι : Type*} {S : Set U} {J : U → ι → ℝ}
    (hdom : HasDominationProperty S J) {y : ι → ℝ} (hy : y ∈ J '' S) :
    ∃ y' ∈ paretoFront S J, y' ≤ y := by
  by_cases hpf : y ∈ paretoFront S J
  · exact ⟨y, hpf, le_rfl⟩
  · obtain ⟨y', hy', hlt⟩ := hdom y ⟨hy, hpf⟩
    exact ⟨y', hy', hlt.le⟩

/-- `HasDominationProperty S J` is equivalent to every feasible objective vector `y ∈ J '' S`
being weakly dominated by some vector in `paretoFront S J`. -/
theorem hasDominationProperty_iff_forall_exists_le {U ι : Type*} {S : Set U} {J : U → ι → ℝ} :
    HasDominationProperty S J ↔ ∀ y ∈ J '' S, ∃ y' ∈ paretoFront S J, y' ≤ y := by
  refine ⟨fun h _ hy ↦ h.exists_le hy, fun h y hy ↦ ?_⟩
  obtain ⟨y', hy', hle⟩ := h y hy.1
  have hne : y' ≠ y := fun heq ↦ hy.2 (heq ▸ hy')
  exact ⟨y', hy', lt_of_le_of_ne hle hne⟩

/-- The ideal-point property for `J : U → ι → α` on `S`: every criterion `i : ι` attains its
minimum on `S`. -/
def HasIdealPoint {U ι α : Type*} [Preorder α] (S : Set U) (J : U → ι → α) : Prop :=
  ∀ i : ι, ∃ u ∈ S, IsMinOn (fun x ↦ J x i) S u

/-- Definitional equality for `Multiobjective.HasIdealPoint`. -/
theorem hasIdealPoint_def {U ι α : Type*} [Preorder α] (S : Set U) (J : U → ι → α) :
    HasIdealPoint S J = (∀ i : ι, ∃ u ∈ S, IsMinOn (fun x ↦ J x i) S u) := rfl

/-- Logical characterization of `Multiobjective.HasIdealPoint`. -/
@[simp, grind =]
theorem hasIdealPoint_iff {U ι α : Type*} [Preorder α] {S : Set U} {J : U → ι → α} :
    HasIdealPoint S J ↔ ∀ i : ι, ∃ u ∈ S, IsMinOn (fun x ↦ J x i) S u := Iff.rfl

/-- Coordinate projection of `HasIdealPoint`. -/
theorem HasIdealPoint.exists_isMinOn {U ι α : Type*} [Preorder α] {S : Set U} {J : U → ι → α}
    (h : HasIdealPoint S J) (i : ι) : ∃ u ∈ S, IsMinOn (fun x ↦ J x i) S u := h i

/-- Upper setless order `Y₁ ⪯^upp Y₂` on sets of objective vectors in `ι → α`: every `y ∈ Y₂` is
weakly dominated by some `y' ∈ Y₁`. -/
def UpperSetlessLe {ι α : Type*} [LE α] (Y₁ Y₂ : Set (ι → α)) : Prop :=
  ∀ y ∈ Y₂, ∃ y' ∈ Y₁, y' ≤ y

/-- Definitional equality for `Multiobjective.UpperSetlessLe`. -/
theorem upperSetlessLe_def {ι α : Type*} [LE α] (Y₁ Y₂ : Set (ι → α)) :
    UpperSetlessLe Y₁ Y₂ = (∀ y ∈ Y₂, ∃ y' ∈ Y₁, y' ≤ y) := rfl

/-- Logical characterization of `Multiobjective.UpperSetlessLe`. -/
@[simp, grind =]
theorem upperSetlessLe_iff {ι α : Type*} [LE α] {Y₁ Y₂ : Set (ι → α)} :
    UpperSetlessLe Y₁ Y₂ ↔ ∀ y ∈ Y₂, ∃ y' ∈ Y₁, y' ≤ y := Iff.rfl

/-- Reflexivity of `UpperSetlessLe` over `[Preorder α]`. -/
theorem UpperSetlessLe.refl {ι α : Type*} [Preorder α] (Y : Set (ι → α)) :
    UpperSetlessLe Y Y :=
  fun y hy ↦ ⟨y, hy, le_rfl⟩

/-- Transitivity of `UpperSetlessLe` over `[Preorder α]`. -/
theorem UpperSetlessLe.trans {ι α : Type*} [Preorder α] {Y₁ Y₂ Y₃ : Set (ι → α)}
    (h₁₂ : UpperSetlessLe Y₁ Y₂) (h₂₃ : UpperSetlessLe Y₂ Y₃) : UpperSetlessLe Y₁ Y₃ := by
  intro y hy
  obtain ⟨y₂, hy₂, h₂⟩ := h₂₃ y hy
  obtain ⟨y₁, hy₁, h₁⟩ := h₁₂ y₂ hy₂
  exact ⟨y₁, hy₁, h₁.trans h₂⟩

/-- Antitonicity in the left argument and monotonicity in the right argument of `UpperSetlessLe`. -/
theorem UpperSetlessLe.mono {ι α : Type*} [LE α] {Y₁ Y₁' Y₂ Y₂' : Set (ι → α)}
    (h : UpperSetlessLe Y₁ Y₂) (h₁ : Y₁ ⊆ Y₁') (h₂ : Y₂' ⊆ Y₂) : UpperSetlessLe Y₁' Y₂' := by
  intro y hy
  obtain ⟨y', hy', hle⟩ := h y (h₂ hy)
  exact ⟨y', h₁ hy', hle⟩

/-- Subset inclusion `Y₂ ⊆ Y₁` implies `UpperSetlessLe Y₁ Y₂` over `[Preorder α]`. -/
theorem upperSetlessLe_of_superset {ι α : Type*} [Preorder α] {Y₁ Y₂ : Set (ι → α)}
    (h : Y₂ ⊆ Y₁) : UpperSetlessLe Y₁ Y₂ :=
  fun y hy ↦ ⟨y, h hy, le_rfl⟩

/-- Reformulation of `HasDominationProperty S J` as `UpperSetlessLe (paretoFront S J) (J '' S)`. -/
theorem hasDominationProperty_iff_upperSetlessLe {U ι : Type*} {S : Set U} {J : U → ι → ℝ} :
    HasDominationProperty S J ↔ UpperSetlessLe (paretoFront S J) (J '' S) :=
  hasDominationProperty_iff_forall_exists_le

/-- Point-based minmax robust objective `f^{Uset}(x)_i = sup_{ξ ∈ Uset} f(x, ξ)_i`. -/
noncomputable def robustObj {U Ξ ι : Type*} (f : U → Ξ → ι → ℝ) (Uset : Set Ξ)
    (x : U) (i : ι) : ℝ :=
  sSup ((fun ξ ↦ f x ξ i) '' Uset)

/-- Definitional equality for `Multiobjective.robustObj`. -/
theorem robustObj_def {U Ξ ι : Type*} (f : U → Ξ → ι → ℝ) (Uset : Set Ξ) (x : U) (i : ι) :
    robustObj f Uset x i = sSup ((fun ξ ↦ f x ξ i) '' Uset) := rfl

/-- Evaluation lemma for `Multiobjective.robustObj`. -/
@[simp, grind =]
theorem robustObj_apply {U Ξ ι : Type*} (f : U → Ξ → ι → ℝ) (Uset : Set Ξ) (x : U) (i : ι) :
    robustObj f Uset x i = sSup ((fun ξ ↦ f x ξ i) '' Uset) := rfl

/-- Upper-bound domination: if `f x · i` is bounded above on `Uset`, then
`f x ξ i ≤ robustObj f Uset x i` for every `ξ ∈ Uset`. -/
theorem le_robustObj_of_mem {U Ξ ι : Type*} {f : U → Ξ → ι → ℝ} {Uset : Set Ξ} {x : U} {i : ι}
    (hbdd : BddAbove ((fun ξ ↦ f x ξ i) '' Uset)) {ξ : Ξ} (hξ : ξ ∈ Uset) :
    f x ξ i ≤ robustObj f Uset x i :=
  le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- Guarded characterization of `robustObj f Uset x i ≤ t` for nonempty `Uset` when
`f x · i` is bounded above on `Uset`. -/
theorem robustObj_le_iff {U Ξ ι : Type*} {f : U → Ξ → ι → ℝ} {Uset : Set Ξ} {x : U} {i : ι}
    (hne : Uset.Nonempty) (hbdd : BddAbove ((fun ξ ↦ f x ξ i) '' Uset)) {t : ℝ} :
    robustObj f Uset x i ≤ t ↔ ∀ ξ ∈ Uset, f x ξ i ≤ t := by
  rw [robustObj_apply, csSup_le_iff hbdd (hne.image _)]
  simp only [Set.forall_mem_image]

/-- Guarded monotonicity of `robustObj` in the uncertainty set: if `U' ⊆ Uset`, `U'` is nonempty,
and `f x · i` is bounded above on `Uset`, then `robustObj f U' x i ≤ robustObj f Uset x i`. -/
theorem robustObj_le_of_subset {U Ξ ι : Type*} {f : U → Ξ → ι → ℝ} {U' Uset : Set Ξ}
    {x : U} {i : ι} (hsub : U' ⊆ Uset) (hU' : U'.Nonempty)
    (hbdd : BddAbove ((fun ξ ↦ f x ξ i) '' Uset)) :
    robustObj f U' x i ≤ robustObj f Uset x i :=
  csSup_le_csSup hbdd (hU'.image _) (Set.image_mono hsub)

/-- Vector-valued guarded monotonicity of `robustObj` in the uncertainty set. -/
theorem robustObj_vec_le_of_subset {U Ξ ι : Type*} {f : U → Ξ → ι → ℝ} {U' Uset : Set Ξ}
    {x : U} (hsub : U' ⊆ Uset) (hU' : U'.Nonempty)
    (hbdd : ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' Uset)) :
    robustObj f U' x ≤ robustObj f Uset x :=
  fun i ↦ robustObj_le_of_subset hsub hU' (hbdd i)

end CoreDefinitions

/-! ### Henig's domination and ideal-point theorems -/

section HenigWeierstrass

/-- Every nonempty finite feasible set `S` satisfies `HasIdealPoint S J` over `[LinearOrder α]`. -/
theorem hasIdealPoint_of_finite {U ι α : Type*} [LinearOrder α] {S : Set U} {J : U → ι → α}
    (hne : S.Nonempty) (hfin : S.Finite) : HasIdealPoint S J := by
  intro i
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image S (fun x ↦ J x i) hfin hne
  exact ⟨u, hu, fun x hx ↦ hmin x hx⟩

/-- Henig's domination property for finite feasible sets `S` and finite criterion index sets `ι`:
minimizing the unweighted sum `∑ i, J x i` over `{x ∈ S | J x ≤ y}` yields a Pareto-efficient
point dominating `y`. -/
theorem hasDominationProperty_of_finite {U ι : Type*} [Finite ι] {S : Set U} {J : U → ι → ℝ}
    (hfin : S.Finite) : HasDominationProperty S J := by
  have := Fintype.ofFinite ι
  intro y hy
  obtain ⟨⟨x₀, hx₀, rfl⟩, hnotpf⟩ := hy
  let T : Set U := {x ∈ S | J x ≤ J x₀}
  have hT_fin : T.Finite := hfin.subset fun _ hx ↦ hx.1
  have hT_ne : T.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  obtain ⟨xStar, hxStar, hmin⟩ := Set.exists_min_image T (fun x ↦ ∑ i : ι, J x i) hT_fin hT_ne
  have heff : IsEfficient S J xStar := by
    refine ⟨hxStar.1, fun u hu hlt ↦ ?_⟩
    have huT : u ∈ T := ⟨hu, hlt.le.trans hxStar.2⟩
    have hsum_le : ∑ i : ι, J xStar i ≤ ∑ i : ι, J u i := hmin u huT
    have hsum_lt : ∑ i : ι, J u i < ∑ i : ι, J xStar i := by
      have hw := weightedObj_strictMono_of_pos (w := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ one_pos) hlt
      simpa only [weightedObj_apply, one_mul] using hw
    exact not_lt_of_ge hsum_le hsum_lt
  have hpf : J xStar ∈ paretoFront S J := mem_paretoFront_iff.mpr ⟨xStar, heff, rfl⟩
  have hne : J xStar ≠ J x₀ := fun heq ↦ hnotpf (heq ▸ hpf)
  exact ⟨J xStar, hpf, lt_of_le_of_ne hxStar.2 hne⟩

/-- Weierstrass extreme-value ideal-point theorem: if `S` is nonempty and compact and every
coordinate objective `x ↦ J x i` is continuous on `S`, then `HasIdealPoint S J` holds. -/
theorem hasIdealPoint_of_isCompact {U ι : Type*} [TopologicalSpace U] {S : Set U}
    {J : U → ι → ℝ} (hne : S.Nonempty) (hcomp : IsCompact S)
    (hcont : ∀ i, ContinuousOn (fun x ↦ J x i) S) : HasIdealPoint S J :=
  fun i ↦ hcomp.exists_isMinOn hne (hcont i)

/-- Henig's domination property for compact feasible sets `S` and continuous objectives
`J : U → ι → ℝ` (`[Finite ι]`): minimizing `∑ i, z i` on the compact nonempty lower section
`(J '' S) ∩ {z | z ≤ y}` yields a Pareto-front vector strictly dominating `y`. -/
theorem hasDominationProperty_of_isCompact {U ι : Type*} [TopologicalSpace U] [Finite ι]
    {S : Set U} {J : U → ι → ℝ} (hcomp : IsCompact S) (hcont : ContinuousOn J S) :
    HasDominationProperty S J := by
  have := Fintype.ofFinite ι
  intro y hy
  obtain ⟨hyS, hnotpf⟩ := hy
  let K : Set (ι → ℝ) := (J '' S) ∩ {z : ι → ℝ | z ≤ y}
  have hclosed_le : IsClosed {z : ι → ℝ | z ≤ y} := by
    have heq : {z : ι → ℝ | z ≤ y} = ⋂ i : ι, {z : ι → ℝ | z i ≤ y i} := by
      ext z; simp [Pi.le_def]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  have hK_comp : IsCompact K := (hcomp.image_of_continuousOn hcont).inter_right hclosed_le
  have hK_ne : K.Nonempty := ⟨y, hyS, show y ≤ y from le_rfl⟩
  have hsum_cont : Continuous (fun z : ι → ℝ ↦ ∑ i : ι, z i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  obtain ⟨zStar, hzStar, hmin⟩ := hK_comp.exists_isMinOn hK_ne hsum_cont.continuousOn
  obtain ⟨⟨xStar, hxStar, rfl⟩, hzStar_le⟩ := hzStar
  have heff : IsEfficient S J xStar := by
    refine ⟨hxStar, fun u hu hlt ↦ ?_⟩
    have huK : J u ∈ K := ⟨⟨u, hu, rfl⟩, hlt.le.trans hzStar_le⟩
    have hsum_le : ∑ i : ι, J xStar i ≤ ∑ i : ι, J u i := hmin huK
    have hsum_lt : ∑ i : ι, J u i < ∑ i : ι, J xStar i := by
      have hw := weightedObj_strictMono_of_pos (w := fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ one_pos) hlt
      simpa only [weightedObj_apply, one_mul] using hw
    exact not_lt_of_ge hsum_le hsum_lt
  have hpf : J xStar ∈ paretoFront S J := mem_paretoFront_iff.mpr ⟨xStar, heff, rfl⟩
  have hne : J xStar ≠ y := fun heq ↦ hnotpf (heq ▸ hpf)
  exact ⟨J xStar, hpf, lt_of_le_of_ne hzStar_le hne⟩

end HenigWeierstrass

/-! ### Robust multiobjective continuity, domination, and setless bounds -/

section RobustMultiobjective

/-- Continuity of `robustObj f Uset` on `S` when `Uset` is finite and nonempty and
`x ↦ f x ξ` is continuous on `S` for every `ξ ∈ Uset`. -/
theorem continuousOn_robustObj_of_finite {U Ξ ι : Type*} [TopologicalSpace U]
    {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ} (hU_fin : Uset.Finite)
    (hU_ne : Uset.Nonempty) (hcont : ∀ ξ ∈ Uset, ContinuousOn (fun x ↦ f x ξ) S) :
    ContinuousOn (robustObj f Uset) S := by
  classical
  rw [continuousOn_pi]
  intro i
  have hne_fin : hU_fin.toFinset.Nonempty := by
    obtain ⟨ξ, hξ⟩ := hU_ne
    exact ⟨ξ, hU_fin.mem_toFinset.mpr hξ⟩
  have hsup_eq : (fun x ↦ robustObj f Uset x i) =
      fun x ↦ hU_fin.toFinset.sup' hne_fin (fun ξ ↦ f x ξ i) := by
    funext x
    rw [robustObj_apply]
    have hgreat : IsGreatest ((fun ξ ↦ f x ξ i) '' Uset)
        (hU_fin.toFinset.sup' hne_fin (fun ξ ↦ f x ξ i)) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨ξ₀, hξ₀, heq⟩ :=
          Finset.exists_mem_eq_sup' hne_fin (fun ξ ↦ f x ξ i)
        exact ⟨ξ₀, hU_fin.mem_toFinset.mp hξ₀, heq.symm⟩
      · rintro _ ⟨ξ, hξ, rfl⟩
        exact Finset.le_sup' (fun ξ ↦ f x ξ i) (hU_fin.mem_toFinset.mpr hξ)
    exact hgreat.csSup_eq
  rw [hsup_eq]
  refine ContinuousOn.finset_sup'_apply hne_fin fun ξ hξ ↦ ?_
  exact (continuous_apply i).comp_continuousOn (hcont ξ (hU_fin.mem_toFinset.mp hξ))

/-- Continuity of `robustObj f Uset` on `S` when `Uset` is nonempty and compact and
`(x, ξ) ↦ f x ξ` is jointly continuous on `S ×ˢ Uset`. -/
theorem continuousOn_robustObj_of_isCompact {U Ξ ι : Type*} [TopologicalSpace U]
    [TopologicalSpace Ξ] {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ}
    (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    (hcont : ContinuousOn (fun p : U × Ξ ↦ f p.1 p.2) (S ×ˢ Uset)) :
    ContinuousOn (robustObj f Uset) S := by
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  have hU_sub_comp : IsCompact (Set.univ : Set Uset) := isCompact_iff_isCompact_univ.mp hU_comp
  have hU_sub_ne : (Set.univ : Set Uset).Nonempty := by
    obtain ⟨ξ₀, hξ₀⟩ := hU_ne
    exact ⟨⟨ξ₀, hξ₀⟩, Set.mem_univ _⟩
  let gSub : S → Uset → ℝ := fun x ξ ↦ f x.val ξ.val i
  have hgSub_cont : Continuous (Function.uncurry gSub) := by
    have hmap : Continuous (fun p : S × Uset ↦ ((p.1 : U), (p.2 : Ξ))) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)
    have hmem : ∀ p : S × Uset, ((p.1 : U), (p.2 : Ξ)) ∈ S ×ˢ Uset :=
      fun p ↦ ⟨p.1.property, p.2.property⟩
    have hf_comp : Continuous (fun p : S × Uset ↦ f p.1.val p.2.val) :=
      hcont.comp_continuous hmap hmem
    exact (continuous_apply i).comp hf_comp
  rw [continuous_iff_continuousAt]
  intro x
  have hgx_cont : Continuous (gSub x) := hgSub_cont.comp (.prodMk_right x)
  obtain ⟨ξMax, hξMax, hsup_eq, hle_max⟩ :=
    hU_sub_comp.exists_sSup_image_eq_and_ge hU_sub_ne hgx_cont.continuousOn
  have h_eq_x : ∀ y : S, S.domRestrict (fun u ↦ robustObj f Uset u i) y =
      sSup (gSub y '' (Set.univ : Set Uset)) := fun y ↦ by
    simp only [Set.domRestrict_apply, robustObj_apply]
    congr 1
    ext r
    exact ⟨fun ⟨ξ, hξ, hr⟩ ↦ ⟨⟨ξ, hξ⟩, Set.mem_univ _, hr⟩,
      fun ⟨⟨ξ, hξ⟩, _, hr⟩ ↦ ⟨ξ, hξ, hr⟩⟩
  rw [ContinuousAt, Filter.tendsto_congr h_eq_x, h_eq_x x, hsup_eq, tendsto_order]
  have h_at_max := tendsto_order.mp ((hgSub_cont.comp (.prodMk_left ξMax)).tendsto x)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine (h_at_max.1 z hz).mono fun x' hx' ↦ hx'.trans_le ?_
    exact le_csSup (hU_sub_comp.bddAbove_image (hgSub_cont.comp (.prodMk_right x')).continuousOn)
      (Set.mem_image_of_mem (gSub x') hξMax)
  · have hsub_Iio :
        ({x} : Set S) ×ˢ (Set.univ : Set Uset) ⊆ Function.uncurry gSub ⁻¹' Set.Iio z := by
      rintro ⟨x', ξ'⟩ ⟨rfl, hξ'⟩; exact (hle_max ξ' hξ').trans_lt hz
    obtain ⟨uOpen, vOpen, huOpen, _, hxu, hUv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton hU_sub_comp (isOpen_Iio.preimage hgSub_cont)
        hsub_Iio
    refine Filter.eventually_of_mem (huOpen.mem_nhds (Set.singleton_subset_iff.mp hxu))
      fun x' hx' ↦ ?_
    rw [hU_sub_comp.sSup_lt_iff_of_continuous hU_sub_ne
      (show Continuous (gSub x') from hgSub_cont.comp (.prodMk_right x')).continuousOn]
    exact fun ξ' hξ' ↦ huv (Set.mk_mem_prod hx' (hUv hξ'))

/-- Attainment of `robustObj f Uset x i` on any nonempty compact uncertainty set `Uset` when
`ξ ↦ f x ξ` is continuous on `Uset`. -/
theorem exists_eq_robustObj_of_isCompact {U Ξ ι : Type*} [TopologicalSpace Ξ]
    {f : U → Ξ → ι → ℝ} {Uset : Set Ξ} (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    {x : U} (hcont : ContinuousOn (fun ξ ↦ f x ξ) Uset) (i : ι) :
    ∃ ξ ∈ Uset, f x ξ i = robustObj f Uset x i := by
  obtain ⟨ξ, hξ, hsup, -⟩ :=
    hU_comp.exists_sSup_image_eq_and_ge hU_ne ((continuous_apply i).comp_continuousOn hcont)
  exact ⟨ξ, hξ, hsup.symm⟩

/-- Attainment of `robustObj f Uset x i` on any nonempty finite uncertainty set `Uset`. -/
theorem exists_eq_robustObj_of_finite {U Ξ ι : Type*} {f : U → Ξ → ι → ℝ} {Uset : Set Ξ}
    (hU_fin : Uset.Finite) (hU_ne : Uset.Nonempty) (x : U) (i : ι) :
    ∃ ξ ∈ Uset, f x ξ i = robustObj f Uset x i := by
  obtain ⟨ξ, hξ, hmax⟩ := Set.exists_max_image Uset (fun ξ ↦ f x ξ i) hU_fin hU_ne
  have hgreat : IsGreatest ((fun ξ ↦ f x ξ i) '' Uset) (f x ξ i) :=
    ⟨⟨ξ, hξ, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact hmax η hη⟩
  exact ⟨ξ, hξ, hgreat.csSup_eq.symm⟩

/-- Domination property for `robustObj f Uset` when `S` and `Uset` are compact (`Uset` nonempty)
and `f` is jointly continuous on `S ×ˢ Uset`. -/
theorem hasDominationProperty_robustObj_of_isCompact_isCompact {U Ξ ι : Type*}
    [TopologicalSpace U] [TopologicalSpace Ξ] [Finite ι] {f : U → Ξ → ι → ℝ} {S : Set U}
    {Uset : Set Ξ} (hS_comp : IsCompact S) (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    (hcont : ContinuousOn (fun p : U × Ξ ↦ f p.1 p.2) (S ×ˢ Uset)) :
    HasDominationProperty S (robustObj f Uset) :=
  hasDominationProperty_of_isCompact hS_comp
    (continuousOn_robustObj_of_isCompact hU_ne hU_comp hcont)

/-- Ideal-point property for `robustObj f Uset` when `S` and `Uset` are nonempty and compact and
`f` is jointly continuous on `S ×ˢ Uset`. -/
theorem hasIdealPoint_robustObj_of_isCompact_isCompact {U Ξ ι : Type*}
    [TopologicalSpace U] [TopologicalSpace Ξ] {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    (hcont : ContinuousOn (fun p : U × Ξ ↦ f p.1 p.2) (S ×ˢ Uset)) :
    HasIdealPoint S (robustObj f Uset) :=
  hasIdealPoint_of_isCompact hS_ne hS_comp fun i ↦
    (continuous_apply i).comp_continuousOn
      (continuousOn_robustObj_of_isCompact hU_ne hU_comp hcont)

/-- Domination property and worst-case scenario attainment for `robustObj f Uset` when `S` is
finite, `Uset` is nonempty and compact, and `ξ ↦ f x ξ` is continuous on `Uset` for every
`x ∈ S`. -/
theorem hasDominationProperty_robustObj_of_finite_isCompact {U Ξ ι : Type*}
    [TopologicalSpace Ξ] [Finite ι] {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ}
    (hS_fin : S.Finite) (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    (hcont : ∀ x ∈ S, ContinuousOn (fun ξ ↦ f x ξ) Uset) :
    HasDominationProperty S (robustObj f Uset) ∧
      ∀ x ∈ S, ∀ i, ∃ ξ ∈ Uset, f x ξ i = robustObj f Uset x i :=
  ⟨hasDominationProperty_of_finite hS_fin,
    fun x hx i ↦ exists_eq_robustObj_of_isCompact hU_ne hU_comp (hcont x hx) i⟩

/-- Ideal-point property and worst-case scenario attainment for `robustObj f Uset` when `S` is
nonempty and finite, `Uset` is nonempty and compact, and `ξ ↦ f x ξ` is continuous on `Uset` for
every `x ∈ S`. -/
theorem hasIdealPoint_robustObj_of_finite_isCompact {U Ξ ι : Type*}
    [TopologicalSpace Ξ] {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ}
    (hS_ne : S.Nonempty) (hS_fin : S.Finite) (hU_ne : Uset.Nonempty) (hU_comp : IsCompact Uset)
    (hcont : ∀ x ∈ S, ContinuousOn (fun ξ ↦ f x ξ) Uset) :
    HasIdealPoint S (robustObj f Uset) ∧
      ∀ x ∈ S, ∀ i, ∃ ξ ∈ Uset, f x ξ i = robustObj f Uset x i :=
  ⟨hasIdealPoint_of_finite hS_ne hS_fin,
    fun x hx i ↦ exists_eq_robustObj_of_isCompact hU_ne hU_comp (hcont x hx) i⟩

/-- Domination property for `robustObj f Uset` when `S` is compact, `Uset` is finite and nonempty,
and `x ↦ f x ξ` is continuous on `S` for every `ξ ∈ Uset`. -/
theorem hasDominationProperty_robustObj_of_isCompact_finite {U Ξ ι : Type*}
    [TopologicalSpace U] [Finite ι] {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ}
    (hS_comp : IsCompact S) (hU_fin : Uset.Finite) (hU_ne : Uset.Nonempty)
    (hcont : ∀ ξ ∈ Uset, ContinuousOn (fun x ↦ f x ξ) S) :
    HasDominationProperty S (robustObj f Uset) :=
  hasDominationProperty_of_isCompact hS_comp
    (continuousOn_robustObj_of_finite hU_fin hU_ne hcont)

/-- Ideal-point property for `robustObj f Uset` when `S` is nonempty and compact, `Uset` is finite
and nonempty, and `x ↦ f x ξ` is continuous on `S` for every `ξ ∈ Uset`. -/
theorem hasIdealPoint_robustObj_of_isCompact_finite {U Ξ ι : Type*}
    [TopologicalSpace U] {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hU_fin : Uset.Finite) (hU_ne : Uset.Nonempty)
    (hcont : ∀ ξ ∈ Uset, ContinuousOn (fun x ↦ f x ξ) S) :
    HasIdealPoint S (robustObj f Uset) :=
  hasIdealPoint_of_isCompact hS_ne hS_comp fun i ↦
    (continuous_apply i).comp_continuousOn (continuousOn_robustObj_of_finite hU_fin hU_ne hcont)

/-- Domination property and worst-case scenario attainment for `robustObj f Uset` when `S` and
`Uset` are finite (`Uset` nonempty). -/
theorem hasDominationProperty_robustObj_of_finite_finite {U Ξ ι : Type*} [Finite ι]
    {f : U → Ξ → ι → ℝ} {S : Set U} {Uset : Set Ξ} (hS_fin : S.Finite) (hU_fin : Uset.Finite)
    (hU_ne : Uset.Nonempty) :
    HasDominationProperty S (robustObj f Uset) ∧
      ∀ x ∈ S, ∀ i, ∃ ξ ∈ Uset, f x ξ i = robustObj f Uset x i :=
  ⟨hasDominationProperty_of_finite hS_fin,
    fun x _ i ↦ exists_eq_robustObj_of_finite hU_fin hU_ne x i⟩

/-- Ideal-point property and worst-case scenario attainment for `robustObj f Uset` when `S` and
`Uset` are nonempty and finite. -/
theorem hasIdealPoint_robustObj_of_finite_finite {U Ξ ι : Type*} {f : U → Ξ → ι → ℝ}
    {S : Set U} {Uset : Set Ξ} (hS_ne : S.Nonempty) (hS_fin : S.Finite) (hU_fin : Uset.Finite)
    (hU_ne : Uset.Nonempty) :
    HasIdealPoint S (robustObj f Uset) ∧
      ∀ x ∈ S, ∀ i, ∃ ξ ∈ Uset, f x ξ i = robustObj f Uset x i :=
  ⟨hasIdealPoint_of_finite hS_ne hS_fin,
    fun x _ i ↦ exists_eq_robustObj_of_finite hU_fin hU_ne x i⟩

/-- Two-sided optimization–pessimization upper setless bounds: for `U' ⊆ Uset` with `U'` nonempty,
`f x · i` bounded above on `Uset` for all `x ∈ S` and `i : ι`, and both `robustObj f U'` and
`robustObj f Uset` satisfying `HasDominationProperty` on `S`, the Pareto front of
`robustObj f Uset` is sandwiched in `UpperSetlessLe` between the relaxed front
`robustObj f U' '' paretoSet S (robustObj f U')` and the pessimized image
`robustObj f Uset '' paretoSet S (robustObj f U')`. -/
theorem upperSetlessLe_robustObj_bounds {U Ξ ι : Type*} {f : U → Ξ → ι → ℝ} {S : Set U}
    {U' Uset : Set Ξ} (hsub : U' ⊆ Uset) (hU' : U'.Nonempty)
    (hbdd : ∀ x ∈ S, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' Uset))
    (hdom' : HasDominationProperty S (robustObj f U'))
    (hdom : HasDominationProperty S (robustObj f Uset)) :
    UpperSetlessLe (robustObj f U' '' paretoSet S (robustObj f U'))
        (paretoFront S (robustObj f Uset)) ∧
      UpperSetlessLe (paretoFront S (robustObj f Uset))
        (robustObj f Uset '' paretoSet S (robustObj f U')) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have hxS : x ∈ S := paretoSet_subset S (robustObj f Uset) hx
    have hle : robustObj f U' x ≤ robustObj f Uset x :=
      robustObj_vec_le_of_subset hsub hU' (hbdd x hxS)
    obtain ⟨y', hy', hy'_le⟩ := hdom'.exists_le ⟨x, hxS, rfl⟩
    exact ⟨y', hy', hy'_le.trans hle⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxS : x ∈ S := paretoSet_subset S (robustObj f U') hx
    exact hdom.exists_le ⟨x, hxS, rfl⟩

end RobustMultiobjective

/-! ### Nontrivial `Fin 2 → ℝ` witnesses and sharpness -/

section Witnesses

/-- Positive witness for `HasDominationProperty` on the unit square `[0, 1] × [0, 1]` with
objective `(x, y) ↦ ![x, y]`. -/
theorem hasDominationProperty_unitSquare_witness :
    HasDominationProperty (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · simpa using continuous_fst.continuousOn
    · simpa using continuous_snd.continuousOn
  exact hasDominationProperty_of_isCompact hcomp hcont

/-- Positive witness for `HasIdealPoint` on the unit square `[0, 1] × [0, 1]` with objective
`(x, y) ↦ ![x, y]`. -/
theorem hasIdealPoint_unitSquare_witness :
    HasIdealPoint (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
  intro i
  refine ⟨((0 : ℝ), (0 : ℝ)), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨hx0, -⟩, ⟨hy0, -⟩⟩
  fin_cases i
  · simpa using hx0
  · simpa using hy0

/-- Positive witness for `UpperSetlessLe` comparing the unit square's Pareto front `{![0, 0]}`
with its full objective image on `[0, 1] × [0, 1]`. -/
theorem upperSetlessLe_unitSquare_witness :
    UpperSetlessLe
      (paretoFront (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)))
      ((fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
  hasDominationProperty_iff_upperSetlessLe.mp hasDominationProperty_unitSquare_witness

/-- Sharpness counterexample: on the non-compact set `Set.Ioc (0 : ℝ) 1` with objective
`t ↦ ![t, t]`, `HasDominationProperty` fails (the Pareto front is empty). -/
theorem not_hasDominationProperty_Ioc_witness :
    ¬ HasDominationProperty (Set.Ioc (0 : ℝ) 1) (fun t : ℝ ↦ (![t, t] : Fin 2 → ℝ)) := by
  intro hdom
  have h1 : (![1, 1] : Fin 2 → ℝ) ∈ (fun t : ℝ ↦ (![t, t] : Fin 2 → ℝ)) '' Set.Ioc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  obtain ⟨y', hy', -⟩ := hdom.exists_le h1
  obtain ⟨u, heff, -⟩ := mem_paretoFront_iff.mp hy'
  have hu : 0 < u ∧ u ≤ 1 := heff.mem
  have hhalf_mem : u / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : (![u / 2, u / 2] : Fin 2 → ℝ) < ![u, u] :=
    Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, 0, by dsimp; linarith⟩
  exact heff.not_lt hhalf_mem hlt

/-- Sharpness counterexample: on the non-compact set `Set.Ioc (0 : ℝ) 1` with objective
`t ↦ ![t, t]`, `HasIdealPoint` fails because neither coordinate attains a minimum. -/
theorem not_hasIdealPoint_Ioc_witness :
    ¬ HasIdealPoint (Set.Ioc (0 : ℝ) 1) (fun t : ℝ ↦ (![t, t] : Fin 2 → ℝ)) := by
  intro hideal
  obtain ⟨u, hu, hmin⟩ := hideal 0
  have hhalf_mem : u / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hle : u ≤ u / 2 := by simpa using hmin hhalf_mem
  linarith [hu.1]

end Witnesses

end Multiobjective
