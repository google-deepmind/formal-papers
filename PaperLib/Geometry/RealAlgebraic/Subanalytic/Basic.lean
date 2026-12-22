module

public import PaperLib.Geometry.RealAnalytic.AnalyticSet
public import PaperLib.Geometry.RealAnalytic.SemianalyticMap
public import TauCeti.Geometry.RealAnalytic.Semianalytic.PartiallySemialgebraic

import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Subanalytic Sets and Maps on Real Normed Spaces

A subset `S` of a real normed space `E` is *subanalytic at* `x ∈ E`
(`PaperLib.Subanalytic.SubanalyticAt S x`) if near `x` it agrees with `Prod.fst '' A` for a set
`A ⊆ E × (Fin n → ℝ)` semianalytic at `(x, y)` for all `y : Fin n → ℝ` with bounded second
projection `Prod.snd '' A`. Testing every `x ∈ E` defines globally subanalytic sets
(`PaperLib.Subanalytic.IsSubanalytic S`).

## Main declarations

* `PaperLib.Subanalytic.SubanalyticAt`, `PaperLib.Subanalytic.IsSubanalytic`,
  `PaperLib.Subanalytic.isOpen_setOf_subanalyticAt`,
  `PaperLib.Subanalytic.subanalyticAt_iff_exists_bounded_isSemianalytic`: local and global
  subanalytic sets, openness of the subanalytic locus, and bounded global semianalytic witnesses
  in finite dimensions.
* `PaperLib.Subanalytic.SubanalyticAt.of_semianalyticAt`,
  `PaperLib.Subanalytic.IsSubanalytic.of_isSemianalytic`,
  `PaperLib.Subanalytic.SubanalyticAt.of_realAnalyticAt`,
  `PaperLib.Subanalytic.IsSubanalytic.of_isRealAnalyticSet`,
  `PaperLib.Subanalytic.IsSubanalytic.of_isSemialgebraic`,
  `PaperLib.Subanalytic.IsSubanalytic.of_isPartiallySemialgebraic`: hierarchy bridges.
* `PaperLib.Subanalytic.SubanalyticAt.union`, `PaperLib.Subanalytic.SubanalyticAt.inter`,
  `PaperLib.Subanalytic.IsSubanalytic.union`, `PaperLib.Subanalytic.IsSubanalytic.inter`,
  `PaperLib.LocallyFinite.isSubanalytic_iUnion`, `PaperLib.Subanalytic.SubanalyticAt.prod`,
  `PaperLib.Subanalytic.IsSubanalytic.prod`, `PaperLib.Subanalytic.SubanalyticAt.preimage`,
  `PaperLib.Subanalytic.IsSubanalytic.preimage`,
  `PaperLib.ContinuousLinearEquiv.isSubanalytic_image_iff`: positive closure calculus and
  linear-equivalence invariance.
* `PaperLib.Subanalytic.isSubanalytic_closedBall`, `PaperLib.Subanalytic.isSubanalytic_ball`,
  `PaperLib.Subanalytic.isSubanalytic_Icc`, `PaperLib.Subanalytic.isSubanalytic_Ici`,
  `PaperLib.Subanalytic.isSubanalytic_Iic`, `PaperLib.Subanalytic.isSubanalytic_Ioo`,
  `PaperLib.Subanalytic.isSubanalytic_singleton`: inner-product balls, real intervals, and
  singletons.
* `PaperLib.Subanalytic.SubanalyticAt.fst_image_of_locallyBounded`,
  `PaperLib.Subanalytic.IsSubanalytic.fst_image_of_locallyBounded`,
  `PaperLib.Subanalytic.IsSubanalytic.fst_image_of_isBounded_snd`,
  `PaperLib.Subanalytic.IsSubanalytic.snd_image_of_isBounded_fst`: locally fiber-bounded
  projection closure.
* `PaperLib.Subanalytic.IsSubanalyticOn`, `PaperLib.Subanalytic.IsSubanalyticMap`,
  `PaperLib.Subanalytic.IsSubanalyticOn.image_of_isBounded`,
  `PaperLib.Subanalytic.IsSubanalyticOn.preimage_of_isBounded_image`,
  `PaperLib.Subanalytic.IsSubanalyticOn.comp_of_isBounded_image`:
  subanalytic maps and bounded projection rules.

## References

* Louis Shuo Wang, *Introduction to Exact Penalization for Mathematical Programming with
  Equilibrium Constraints*, arXiv:2605.00387 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TauCeti

namespace PaperLib

namespace Subanalytic

/-! ### Local and global subanalytic sets, openness, and bounded witnesses -/

section BasicDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `S ⊆ E` is *subanalytic at* `x ∈ E` if near `x` it agrees with `Prod.fst '' A`
for some `n : ℕ` and `A ⊆ E × (Fin n → ℝ)` that is semianalytic at `(x, y)` for all
`y : Fin n → ℝ` and has bounded second projection `Prod.snd '' A`. -/
def SubanalyticAt (S : Set E) (x : E) : Prop :=
  ∃ (n : ℕ) (A : Set (E × (Fin n → ℝ))),
    (∀ y, SemianalyticAt A (x, y)) ∧
      Bornology.IsBounded (Prod.snd '' A) ∧ S =ᶠ[𝓝 x] Prod.fst '' A

/-- Explicit witness characterization of `SubanalyticAt`. -/
theorem subanalyticAt_def {S : Set E} {x : E} :
    SubanalyticAt S x ↔
      ∃ (n : ℕ) (A : Set (E × (Fin n → ℝ))),
        (∀ y, SemianalyticAt A (x, y)) ∧
          Bornology.IsBounded (Prod.snd '' A) ∧ S =ᶠ[𝓝 x] Prod.fst '' A :=
  Iff.rfl

/-- Local subanalyticity at `x` depends only on the set germ at `x`. -/
theorem SubanalyticAt.congr_nhds {S S' : Set E} {x : E} (hS : SubanalyticAt S x)
    (h : S =ᶠ[𝓝 x] S') : SubanalyticAt S' x := by
  obtain ⟨n, A, hA, hb, hSA⟩ := hS
  exact ⟨n, A, hA, hb, h.symm.trans hSA⟩

/-- Two subsets with the same germ at `x` are simultaneously subanalytic at `x`. -/
theorem subanalyticAt_congr_nhds {S S' : Set E} {x : E} (h : S =ᶠ[𝓝 x] S') :
    SubanalyticAt S x ↔ SubanalyticAt S' x :=
  ⟨fun hS ↦ hS.congr_nhds h, fun hS' ↦ hS'.congr_nhds h.symm⟩

/-- A subset `S ⊆ E` is *subanalytic* if it is subanalytic at every ambient point `x ∈ E`. -/
def IsSubanalytic (S : Set E) : Prop := ∀ x : E, SubanalyticAt S x

/-- Unfolding characterization of `IsSubanalytic`. -/
theorem isSubanalytic_def {S : Set E} :
    IsSubanalytic S ↔ ∀ x : E, SubanalyticAt S x := Iff.rfl

/-- Pointwise characterization of `IsSubanalytic`. -/
@[grind =]
theorem isSubanalytic_iff {S : Set E} :
    IsSubanalytic S ↔ ∀ x : E, SubanalyticAt S x := Iff.rfl

/-- Every global subanalytic set is subanalytic at each point of `E`. -/
theorem IsSubanalytic.subanalyticAt {S : Set E} (hS : IsSubanalytic S) (x : E) :
    SubanalyticAt S x := hS x

private lemma SubanalyticAt.exists_isOpen_witness {S : Set E} {x : E} (hS : SubanalyticAt S x) :
    ∃ (n : ℕ) (A : Set (E × (Fin n → ℝ))) (W : Set E),
      IsOpen W ∧ x ∈ W ∧ (∀ u ∈ W, ∀ y, SemianalyticAt A (u, y)) ∧
        Bornology.IsBounded (Prod.snd '' A) ∧ ∀ u ∈ W, (u ∈ S ↔ u ∈ Prod.fst '' A) := by
  obtain ⟨n, A, hA, hb, hSA⟩ := hS
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : Fin n → ℝ)
  set R : ℝ := max R₀ 0
  have hAR : Prod.snd '' A ⊆ Metric.closedBall (0 : Fin n → ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  let Ω : Set (E × (Fin n → ℝ)) := {p | SemianalyticAt A p}
  have hΩ_open : IsOpen Ω := isOpen_setOf_semianalyticAt
  have hsub : ({x} : Set E) ×ˢ Metric.closedBall (0 : Fin n → ℝ) (R + 1) ⊆ Ω := by
    rintro ⟨u, y⟩ ⟨hu, _⟩
    obtain rfl : u = x := hu
    exact hA y
  obtain ⟨U₀, V₀, hU₀_open, -, hxU₀, hKV₀, hUV₀⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Fin n → ℝ) (R + 1))
      hΩ_open hsub
  obtain ⟨U₁, hU₁_sub, hU₁_open, hxU₁⟩ := mem_nhds_iff.1 (eventuallyEqSet_iff.1 hSA)
  refine ⟨n, A, U₀ ∩ U₁, hU₀_open.inter hU₁_open, ⟨hxU₀ (mem_singleton x), hxU₁⟩, ?_, hb,
    fun u hu ↦ hU₁_sub hu.2⟩
  intro u hu y
  by_cases hy : y ∈ Metric.closedBall (0 : Fin n → ℝ) (R + 1)
  · exact hUV₀ ⟨hu.1, hKV₀ hy⟩
  · have hy_out : y ∈ (Metric.closedBall (0 : Fin n → ℝ) R)ᶜ := fun hyR ↦
      hy (Metric.closedBall_subset_closedBall (by linarith) hyR)
    have hW_nbhd : (univ : Set E) ×ˢ (Metric.closedBall (0 : Fin n → ℝ) R)ᶜ ∈ 𝓝 (u, y) :=
      (isOpen_univ.prod Metric.isClosed_closedBall.isOpen_compl).mem_nhds ⟨mem_univ u, hy_out⟩
    refine semianalyticAt_empty.congr ?_
    filter_upwards [hW_nbhd] with ⟨u', y'⟩ ⟨_, hy'⟩
    exact ⟨False.elim, fun hA' ↦ hy' (hAR ⟨(u', y'), hA', rfl⟩)⟩

/-- Local subanalyticity at `x ∈ E` propagates to a neighborhood of `x`. -/
theorem SubanalyticAt.eventually {S : Set E} {x : E} (hS : SubanalyticAt S x) :
    ∀ᶠ z in 𝓝 x, SubanalyticAt S z := by
  obtain ⟨n, A, W, hW_open, hxW, hAW, hb, hSW⟩ := hS.exists_isOpen_witness
  filter_upwards [hW_open.mem_nhds hxW] with z hz
  exact ⟨n, A, hAW z hz, hb, eventuallyEqSet_iff.2 <|
    by filter_upwards [hW_open.mem_nhds hz] with u hu; exact hSW u hu⟩

/-- The set of points at which `S ⊆ E` is subanalytic is open in `E`. -/
theorem isOpen_setOf_subanalyticAt {S : Set E} : IsOpen {x : E | SubanalyticAt S x} :=
  isOpen_iff_eventually.2 fun _ hx ↦ hx.eventually

/-- On a finite-dimensional real normed space `E`, `S ⊆ E` is subanalytic at `x` iff near `x`
it agrees with `Prod.fst '' A` for a bounded globally semianalytic set `A ⊆ E × (Fin n → ℝ)`. -/
theorem subanalyticAt_iff_exists_bounded_isSemianalytic [FiniteDimensional ℝ E]
    {S : Set E} {x : E} :
    SubanalyticAt S x ↔
      ∃ (n : ℕ) (A : Set (E × (Fin n → ℝ))),
        IsSemianalytic A ∧ Bornology.IsBounded A ∧ S =ᶠ[𝓝 x] Prod.fst '' A := by
  constructor
  · intro hS
    obtain ⟨n, A, W, hW_open, hxW, hAW, hb, hSW⟩ := hS.exists_isOpen_witness
    let d := Module.finrank ℝ E
    let e : E ≃L[ℝ] Fin d → ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
    have heW : e.symm ⁻¹' W ∈ 𝓝 (e x) :=
      e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hW_open.mem_nhds hxW)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.1 heW
    let δ : ℝ := ε / 2
    let B : Set E := e ⁻¹' Metric.ball (e x) δ
    let K : Set E := e ⁻¹' Metric.closedBall (e x) δ
    have hBK : B ⊆ K := fun _ hu ↦ Metric.ball_subset_closedBall hu
    have hKW : K ⊆ W := fun u hu ↦ by
      simpa using hε_sub (Metric.closedBall_subset_ball (half_lt_self hε_pos) hu)
    have hB_semi : IsSemianalytic B :=
      (isSemialgebraic_ball (e x) δ).isSemianalytic.preimage
        (e.toContinuousLinearMap.analyticOnNhd _)
    have hB_bdd : Bornology.IsBounded B := by
      have hB_eq : B = e.symm '' Metric.ball (e x) δ := by
        ext u; simp [B, mem_image, e.symm_apply_eq]
      exact hB_eq ▸ e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image Metric.isBounded_ball
    refine ⟨n, A ∩ (B ×ˢ Set.univ), isSemianalytic_iff.2 fun ⟨u, y⟩ ↦ ?_, ?_, ?_⟩
    · by_cases huW : u ∈ W
      · exact (hAW u huW y).inter ((hB_semi.prod isSemianalytic_univ).semianalyticAt (u, y))
      · have hnbhd : Kᶜ ×ˢ (Set.univ : Set (Fin n → ℝ)) ∈ 𝓝 (u, y) :=
          ((Metric.isClosed_closedBall.preimage e.continuous).isOpen_compl.prod
            isOpen_univ).mem_nhds ⟨fun hu ↦ huW (hKW hu), mem_univ y⟩
        refine semianalyticAt_empty.congr ?_
        filter_upwards [hnbhd] with ⟨u', y'⟩ ⟨hu', _⟩
        exact ⟨False.elim, fun hA' ↦ hu' (hBK hA'.2.1)⟩
    · exact (hB_bdd.prod hb).subset fun ⟨u, y⟩ h ↦ ⟨h.2.1, ⟨(u, y), h.1, rfl⟩⟩
    · refine eventuallyEqSet_iff.2 ?_
      filter_upwards [(Metric.isOpen_ball.preimage e.continuous).mem_nhds
        (Metric.mem_ball_self (half_pos hε_pos))] with u huB
      rw [hSW u (hKW (hBK huB))]
      exact ⟨fun ⟨p, hpA, hpu⟩ ↦ ⟨p, ⟨hpA, hpu ▸ huB, mem_univ p.2⟩, hpu⟩,
        fun ⟨p, hpA', hpu⟩ ↦ ⟨p, hpA'.1, hpu⟩⟩
  · rintro ⟨n, A, hA, hb, hSA⟩
    exact ⟨n, A, fun y ↦ hA.semianalyticAt (x, y),
      (ContinuousLinearMap.snd ℝ E (Fin n → ℝ)).lipschitzWith.isBounded_image hb, hSA⟩

end BasicDefinitions

/-! ### Hierarchy bridges and positive closure calculus -/

section HierarchyAndPositiveClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every subset of `E` semianalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.of_semianalyticAt {s : Set E} {x : E} (hs : SemianalyticAt s x) :
    SubanalyticAt s x := by
  refine ⟨0, Prod.fst ⁻¹' s, fun y ↦ hs.preimage analyticAt_fst, ?_, ?_⟩
  · exact Bornology.isBounded_singleton.subset fun y _ ↦ Subsingleton.elim y 0
  · refine EventuallyEqSet.of_eq ?_
    ext u
    exact ⟨fun hu ↦ ⟨(u, 0), hu, rfl⟩, fun ⟨⟨_, _⟩, hmem, heq⟩ ↦ heq ▸ hmem⟩

/-- Every global semianalytic subset of `E` is subanalytic. -/
theorem IsSubanalytic.of_isSemianalytic {s : Set E} (hs : IsSemianalytic s) :
    IsSubanalytic s := fun x ↦ SubanalyticAt.of_semianalyticAt (hs.semianalyticAt x)

/-- Every subset of `E` real-analytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.of_realAnalyticAt {s : Set E} {x : E} (hs : RealAnalyticAt s x) :
    SubanalyticAt s x := SubanalyticAt.of_semianalyticAt hs.semianalyticAt

/-- Every global real-analytic subset of `E` is subanalytic. -/
theorem IsSubanalytic.of_isRealAnalyticSet {s : Set E} (hs : IsRealAnalyticSet s) :
    IsSubanalytic s := IsSubanalytic.of_isSemianalytic hs.isSemianalytic

/-- Every semialgebraic subset of `σ → ℝ`, for finite `σ`, is subanalytic. -/
theorem IsSubanalytic.of_isSemialgebraic {σ : Type*} [Fintype σ] {s : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) : IsSubanalytic s := IsSubanalytic.of_isSemianalytic hs.isSemianalytic

/-- Every partially semialgebraic subset of `E × (ι → ℝ)`, for finite `ι`, is subanalytic. -/
theorem IsSubanalytic.of_isPartiallySemialgebraic {ι : Type*} [Fintype ι]
    {s : Set (E × (ι → ℝ))} (hs : IsPartiallySemialgebraic s) :
    IsSubanalytic s := IsSubanalytic.of_isSemianalytic hs.isSemianalytic

/-- The empty subset of `E` is subanalytic at every point. -/
@[simp]
theorem subanalyticAt_empty {x : E} : SubanalyticAt (∅ : Set E) x :=
  SubanalyticAt.of_semianalyticAt semianalyticAt_empty

/-- The whole space `E` is subanalytic at every point. -/
@[simp]
theorem subanalyticAt_univ {x : E} : SubanalyticAt (Set.univ : Set E) x :=
  SubanalyticAt.of_semianalyticAt semianalyticAt_univ

/-- The empty subset of `E` is globally subanalytic. -/
@[simp]
theorem isSubanalytic_empty : IsSubanalytic (∅ : Set E) := fun _ ↦ subanalyticAt_empty

/-- The whole space `E` is globally subanalytic. -/
@[simp]
theorem isSubanalytic_univ : IsSubanalytic (Set.univ : Set E) := fun _ ↦ subanalyticAt_univ

private def finAppendCLE (m n : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin (m + n) → ℝ) where
  toEquiv := Fin.appendEquiv m n
  map_add' x y := by ext i; cases i using Fin.addCases <;> simp
  map_smul' c x := by ext i; cases i using Fin.addCases <;> simp
  continuous_toFun := (Fin.appendHomeomorph m n).continuous
  continuous_invFun := (Fin.appendHomeomorph m n).continuous_invFun

private lemma semianalyticAt_prod_congr_cle {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : G ≃L[ℝ] H) {A : Set G} {y : H} (hA : SemianalyticAt A (e.symm y)) :
    SemianalyticAt (e '' A) y := by
  rw [e.image_eq_preimage_symm]
  exact hA.preimage (e.symm.toContinuousLinearMap.analyticAt y)

/-- The union of two sets subanalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.union {s₁ s₂ : Set E} {x : E}
    (hs₁ : SubanalyticAt s₁ x) (hs₂ : SubanalyticAt s₂ x) :
    SubanalyticAt (s₁ ∪ s₂) x := by
  obtain ⟨n₁, A₁, hA₁, hb₁, hS₁⟩ := hs₁
  obtain ⟨n₂, A₂, hA₂, hb₂, hS₂⟩ := hs₂
  let e₁ : ((E × (Fin n₁ → ℝ)) × (Fin n₂ → ℝ)) ≃L[ℝ] E × (Fin (n₁ + n₂) → ℝ) :=
    (ContinuousLinearEquiv.prodAssoc ℝ E (Fin n₁ → ℝ) (Fin n₂ → ℝ)).trans
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr (finAppendCLE n₁ n₂))
  let e₂ : ((E × (Fin n₂ → ℝ)) × (Fin n₁ → ℝ)) ≃L[ℝ] E × (Fin (n₁ + n₂) → ℝ) :=
    ((ContinuousLinearEquiv.prodAssoc ℝ E (Fin n₂ → ℝ) (Fin n₁ → ℝ)).trans
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ (Fin n₂ → ℝ) (Fin n₁ → ℝ)))).trans
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr (finAppendCLE n₁ n₂))
  let B₁ : Set (E × (Fin (n₁ + n₂) → ℝ)) := e₁ '' (A₁ ×ˢ {(0 : Fin n₂ → ℝ)})
  let B₂ : Set (E × (Fin (n₁ + n₂) → ℝ)) := e₂ '' (A₂ ×ˢ {(0 : Fin n₁ → ℝ)})
  have hzero₁ : IsSemianalytic ({(0 : Fin n₁ → ℝ)}) := (isSemialgebraic_singleton 0).isSemianalytic
  have hzero₂ : IsSemianalytic ({(0 : Fin n₂ → ℝ)}) := (isSemialgebraic_singleton 0).isSemianalytic
  refine ⟨n₁ + n₂, B₁ ∪ B₂, fun y ↦ ?_, ?_, ?_⟩
  · have h₁ : SemianalyticAt B₁ (x, y) := semianalyticAt_prod_congr_cle e₁ <|
      ((show (e₁.symm (x, y)).1.1 = x from rfl) ▸
        (hA₁ (e₁.symm (x, y)).1.2)).prod (hzero₂.semianalyticAt _)
    have h₂ : SemianalyticAt B₂ (x, y) := semianalyticAt_prod_congr_cle e₂ <|
      ((show (e₂.symm (x, y)).1.1 = x from rfl) ▸
        (hA₂ (e₂.symm (x, y)).1.2)).prod (hzero₁.semianalyticAt _)
    exact h₁.union h₂
  · rw [image_union]
    have hbB₁ : Bornology.IsBounded (Prod.snd '' B₁) := by
      refine ((finAppendCLE n₁ n₂).toContinuousLinearMap.lipschitzWith.isBounded_image
        (hb₁.prod (Bornology.isBounded_singleton (x := (0 : Fin n₂ → ℝ))))).subset ?_
      rintro y ⟨_, ⟨⟨⟨u, y₁⟩, y₂⟩, ⟨hA, hy₂⟩, rfl⟩, rfl⟩
      exact ⟨(y₁, y₂), ⟨⟨(u, y₁), hA, rfl⟩, hy₂⟩, rfl⟩
    have hbB₂ : Bornology.IsBounded (Prod.snd '' B₂) := by
      refine ((finAppendCLE n₁ n₂).toContinuousLinearMap.lipschitzWith.isBounded_image
        ((Bornology.isBounded_singleton (x := (0 : Fin n₁ → ℝ))).prod hb₂)).subset ?_
      rintro y ⟨_, ⟨⟨⟨u, y₂⟩, y₁⟩, ⟨hA, hy₁⟩, rfl⟩, rfl⟩
      exact ⟨(y₁, y₂), ⟨hy₁, ⟨(u, y₂), hA, rfl⟩⟩, rfl⟩
    exact hbB₁.union hbB₂
  · have hfst : Prod.fst '' (B₁ ∪ B₂) = Prod.fst '' A₁ ∪ Prod.fst '' A₂ := by
      rw [image_union]; congr 1
      · ext u; constructor
        · rintro ⟨_, ⟨⟨⟨u', y₁⟩, _⟩, ⟨hA, _⟩, rfl⟩, rfl⟩; exact ⟨(u', y₁), hA, rfl⟩
        · rintro ⟨⟨u', y₁⟩, hA, rfl⟩
          exact ⟨e₁ ((u', y₁), 0), ⟨((u', y₁), 0), ⟨hA, rfl⟩, rfl⟩, rfl⟩
      · ext u; constructor
        · rintro ⟨_, ⟨⟨⟨u', y₂⟩, _⟩, ⟨hA, _⟩, rfl⟩, rfl⟩; exact ⟨(u', y₂), hA, rfl⟩
        · rintro ⟨⟨u', y₂⟩, hA, rfl⟩
          exact ⟨e₂ ((u', y₂), 0), ⟨((u', y₂), 0), ⟨hA, rfl⟩, rfl⟩, rfl⟩
    rw [hfst]; exact hS₁.union hS₂

/-- The intersection of two sets subanalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.inter {s₁ s₂ : Set E} {x : E}
    (hs₁ : SubanalyticAt s₁ x) (hs₂ : SubanalyticAt s₂ x) :
    SubanalyticAt (s₁ ∩ s₂) x := by
  obtain ⟨n₁, A₁, hA₁, hb₁, hS₁⟩ := hs₁
  obtain ⟨n₂, A₂, hA₂, hb₂, hS₂⟩ := hs₂
  let app := finAppendCLE n₁ n₂
  let sndE := ContinuousLinearMap.snd ℝ E (Fin (n₁ + n₂) → ℝ)
  let L₁ : (E × (Fin (n₁ + n₂) → ℝ)) →L[ℝ] E × (Fin n₁ → ℝ) :=
    (ContinuousLinearMap.fst ℝ E (Fin (n₁ + n₂) → ℝ)).prod
      ((ContinuousLinearMap.fst ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)).comp
        (app.symm.toContinuousLinearMap.comp sndE))
  let L₂ : (E × (Fin (n₁ + n₂) → ℝ)) →L[ℝ] E × (Fin n₂ → ℝ) :=
    (ContinuousLinearMap.fst ℝ E (Fin (n₁ + n₂) → ℝ)).prod
      ((ContinuousLinearMap.snd ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)).comp
        (app.symm.toContinuousLinearMap.comp sndE))
  let B : Set (E × (Fin (n₁ + n₂) → ℝ)) := L₁ ⁻¹' A₁ ∩ L₂ ⁻¹' A₂
  refine ⟨n₁ + n₂, B, fun y ↦ ?_, ?_, ?_⟩
  · exact (SemianalyticAt.preimage (g := L₁) (hA₁ (L₁ (x, y)).2) (L₁.analyticAt (x, y))).inter
      (SemianalyticAt.preimage (g := L₂) (hA₂ (L₂ (x, y)).2) (L₂.analyticAt (x, y)))
  · refine (app.toContinuousLinearMap.lipschitzWith.isBounded_image (hb₁.prod hb₂)).subset ?_
    rintro y ⟨⟨u, y'⟩, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨app.symm y', ⟨⟨L₁ (u, y'), h₁, rfl⟩, ⟨L₂ (u, y'), h₂, rfl⟩⟩, app.apply_symm_apply y'⟩
  · have hfst : Prod.fst '' B = Prod.fst '' A₁ ∩ Prod.fst '' A₂ := by
      ext u; constructor
      · rintro ⟨⟨u', y'⟩, ⟨h₁, h₂⟩, rfl⟩; exact ⟨⟨L₁ (u', y'), h₁, rfl⟩, ⟨L₂ (u', y'), h₂, rfl⟩⟩
      · rintro ⟨⟨⟨u', y₁⟩, h₁, rfl⟩, ⟨⟨u'', y₂⟩, h₂, hu⟩⟩
        dsimp only at hu; subst hu
        exact ⟨(u'', app (y₁, y₂)), ⟨by simpa [L₁, sndE, app] using h₁,
          by simpa [L₂, sndE, app] using h₂⟩, rfl⟩
    rw [hfst]; exact hS₁.inter hS₂

/-- A finite set-indexed union of sets subanalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E} {x : E}
    (hs : ∀ i ∈ I, SubanalyticAt (s i) x) : SubanalyticAt (⋃ i ∈ I, s i) x := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (hs _ (mem_insert _ _)).union (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

/-- A finite set-indexed intersection of sets subanalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E} {x : E}
    (hs : ∀ i ∈ I, SubanalyticAt (s i) x) : SubanalyticAt (⋂ i ∈ I, s i) x := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    rw [biInter_insert]
    exact (hs _ (mem_insert _ _)).inter (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

/-- A finite indexed union of sets subanalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.iUnion {ι : Type*} [Finite ι] {s : ι → Set E} {x : E}
    (hs : ∀ i, SubanalyticAt (s i) x) : SubanalyticAt (⋃ i, s i) x := by
  simpa using SubanalyticAt.biUnion finite_univ fun i _ ↦ hs i

/-- A finite indexed intersection of sets subanalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.iInter {ι : Type*} [Finite ι] {s : ι → Set E} {x : E}
    (hs : ∀ i, SubanalyticAt (s i) x) : SubanalyticAt (⋂ i, s i) x := by
  simpa using SubanalyticAt.biInter finite_univ fun i _ ↦ hs i

namespace IsSubanalytic

variable {s s' : Set E}

/-- The union of two global subanalytic sets is subanalytic. -/
protected theorem union (hs : IsSubanalytic s) (hs' : IsSubanalytic s') :
    IsSubanalytic (s ∪ s') := fun x ↦ (hs x).union (hs' x)

/-- The intersection of two global subanalytic sets is subanalytic. -/
protected theorem inter (hs : IsSubanalytic s) (hs' : IsSubanalytic s') :
    IsSubanalytic (s ∩ s') := fun x ↦ (hs x).inter (hs' x)

/-- A finite set-indexed union of global subanalytic sets is subanalytic. -/
protected theorem biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E}
    (hs : ∀ i ∈ I, IsSubanalytic (s i)) : IsSubanalytic (⋃ i ∈ I, s i) :=
  fun x ↦ .biUnion hI fun i hi ↦ hs i hi x

/-- A finite set-indexed intersection of global subanalytic sets is subanalytic. -/
protected theorem biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E}
    (hs : ∀ i ∈ I, IsSubanalytic (s i)) : IsSubanalytic (⋂ i ∈ I, s i) :=
  fun x ↦ .biInter hI fun i hi ↦ hs i hi x

/-- A finite indexed union of global subanalytic sets is subanalytic. -/
protected theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set E}
    (hs : ∀ i, IsSubanalytic (s i)) : IsSubanalytic (⋃ i, s i) :=
  fun x ↦ .iUnion fun i ↦ hs i x

/-- A finite indexed intersection of global subanalytic sets is subanalytic. -/
protected theorem iInter {ι : Type*} [Finite ι] {s : ι → Set E}
    (hs : ∀ i, IsSubanalytic (s i)) : IsSubanalytic (⋂ i, s i) :=
  fun x ↦ .iInter fun i ↦ hs i x

end IsSubanalytic

end HierarchyAndPositiveClosure
end Subanalytic

section LocallyFiniteSubanalytic

open Subanalytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of any locally finite family of subanalytic subsets of `E` is subanalytic. -/
theorem LocallyFinite.isSubanalytic_iUnion {ι : Type*} {s : ι → Set E}
    (hfin : LocallyFinite s) (hs : ∀ i, IsSubanalytic (s i)) : IsSubanalytic (⋃ i, s i) := by
  intro x
  obtain ⟨V, hV, hI⟩ := hfin x
  refine (SubanalyticAt.biUnion hI fun i _ ↦ hs i x).congr_nhds ?_
  filter_upwards [hV] with y hy
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, _, hyi⟩ ↦ ⟨i, hyi⟩, fun ⟨i, hyi⟩ ↦ ⟨i, ⟨y, hyi, hy⟩, hyi⟩⟩

end LocallyFiniteSubanalytic

namespace Subanalytic
section HierarchyAndPositiveClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Preimage functoriality: if `h : E → F` is real-analytic at `x` and `s ⊆ F` is subanalytic at
`h x`, then `h ⁻¹' s` is subanalytic at `x`. -/
theorem SubanalyticAt.preimage {s : Set F} {h : E → F} {x : E}
    (hs : SubanalyticAt s (h x)) (hh : AnalyticAt ℝ h x) : SubanalyticAt (h ⁻¹' s) x := by
  obtain ⟨n, A, hA, hb, hSA⟩ := hs
  let B : Set (E × (Fin n → ℝ)) := (fun p : E × (Fin n → ℝ) ↦ (h p.1, p.2)) ⁻¹' A
  refine ⟨n, B, fun y ↦ ?_, ?_, ?_⟩
  · have hg : AnalyticAt ℝ (fun p : E × (Fin n → ℝ) ↦ (h p.1, p.2)) (x, y) :=
      (hh.comp analyticAt_fst).prod analyticAt_snd
    exact SemianalyticAt.preimage (g := fun p : E × (Fin n → ℝ) ↦ (h p.1, p.2)) (hA y) hg
  · refine hb.subset ?_
    rintro y ⟨⟨u, y'⟩, hmem, rfl⟩
    exact ⟨(h u, y'), hmem, rfl⟩
  · have hfst : Prod.fst '' B = h ⁻¹' (Prod.fst '' A) := by
      ext u
      constructor
      · rintro ⟨⟨u', y⟩, hmem, rfl⟩
        exact ⟨(h u', y), hmem, rfl⟩
      · rintro ⟨p, hmem, heq⟩
        exact ⟨(u, p.2), show (h u, p.2) ∈ A from heq ▸ hmem, rfl⟩
    rw [hfst]
    exact eventuallyEqSet_iff.2 (hh.continuousAt.tendsto.eventually hSA.mem_iff)

/-- Global preimage functoriality under entire real-analytic maps `h : E → F`. -/
protected theorem IsSubanalytic.preimage {s : Set F} (hs : IsSubanalytic s) {h : E → F}
    (hh : AnalyticOnNhd ℝ h Set.univ) : IsSubanalytic (h ⁻¹' s) :=
  fun x ↦ (hs (h x)).preimage (hh x (mem_univ x))

/-- Cartesian products preserve local subanalyticity. -/
theorem SubanalyticAt.prod {s₁ : Set E} {s₂ : Set F} {x₁ : E} {x₂ : F}
    (hs₁ : SubanalyticAt s₁ x₁) (hs₂ : SubanalyticAt s₂ x₂) :
    SubanalyticAt (s₁ ×ˢ s₂) (x₁, x₂) :=
  (hs₁.preimage analyticAt_fst).inter (hs₂.preimage analyticAt_snd)

/-- Cartesian products of global subanalytic sets are subanalytic. -/
protected theorem IsSubanalytic.prod {s₁ : Set E} {s₂ : Set F}
    (hs₁ : IsSubanalytic s₁) (hs₂ : IsSubanalytic s₂) : IsSubanalytic (s₁ ×ˢ s₂) :=
  fun p ↦ (hs₁ p.1).prod (hs₂ p.2)

/-- Right-coordinate slice: if `s ⊆ E × F` is subanalytic at `(x, y)`, so is `Prod.mk x ⁻¹' s`. -/
theorem SubanalyticAt.preimage_prodMk_left {s : Set (E × F)} {x : E} {y : F}
    (hs : SubanalyticAt s (x, y)) : SubanalyticAt (Prod.mk x ⁻¹' s) y :=
  hs.preimage (analyticAt_const.prod analyticAt_id)

/-- Left-coordinate slice: if `s ⊆ E × F` is subanalytic at `(x, y)`, so is `(·, y) ⁻¹' s`. -/
theorem SubanalyticAt.preimage_prodMk_right {s : Set (E × F)} {x : E} {y : F}
    (hs : SubanalyticAt s (x, y)) : SubanalyticAt ((fun x' ↦ (x', y)) ⁻¹' s) x :=
  SubanalyticAt.preimage (h := fun x' ↦ (x', y)) hs (analyticAt_id.prod analyticAt_const)

/-- Right-coordinate slices `Prod.mk x ⁻¹' s` of global subanalytic sets are subanalytic. -/
protected theorem IsSubanalytic.preimage_prodMk_left {s : Set (E × F)}
    (hs : IsSubanalytic s) (x : E) : IsSubanalytic (Prod.mk x ⁻¹' s) :=
  fun y ↦ (hs (x, y)).preimage_prodMk_left

/-- Left-coordinate slices `(·, y) ⁻¹' s` of global subanalytic sets are subanalytic. -/
protected theorem IsSubanalytic.preimage_prodMk_right {s : Set (E × F)}
    (hs : IsSubanalytic s) (y : F) : IsSubanalytic ((fun x ↦ (x, y)) ⁻¹' s) :=
  fun x ↦ (hs (x, y)).preimage_prodMk_right

/-- For nonempty `s₁ ⊆ E` and `s₂ ⊆ F`, `s₁ ×ˢ s₂` is subanalytic iff both `s₁` and `s₂` are. -/
theorem isSubanalytic_prod_iff {s₁ : Set E} {s₂ : Set F}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) :
    IsSubanalytic (s₁ ×ˢ s₂) ↔ IsSubanalytic s₁ ∧ IsSubanalytic s₂ := by
  obtain ⟨x₁, hx₁⟩ := hs₁
  obtain ⟨x₂, hx₂⟩ := hs₂
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩
  · simpa only [mk_preimage_prod_left hx₂] using h.preimage_prodMk_right x₂
  · simpa only [mk_preimage_prod_right hx₁] using h.preimage_prodMk_left x₁

end HierarchyAndPositiveClosure
end Subanalytic

section LinearPreimageSubanalytic

open Subanalytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Preimages under continuous linear maps preserve global subanalyticity. -/
theorem ContinuousLinearMap.isSubanalytic_preimage (L : E →L[ℝ] F) {s : Set F}
    (hs : IsSubanalytic s) : IsSubanalytic (L ⁻¹' s) :=
  hs.preimage (L.analyticOnNhd Set.univ)

/-- Continuous linear equivalences preserve and reflect subanalyticity under preimage. -/
theorem ContinuousLinearEquiv.isSubanalytic_preimage_iff (e : E ≃L[ℝ] F) {s : Set F} :
    IsSubanalytic (e ⁻¹' s) ↔ IsSubanalytic s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.isSubanalytic_preimage e.toContinuousLinearMap h⟩
  have heq : (e.symm ⁻¹' (e ⁻¹' s)) = s := by ext y; simp
  exact heq ▸ ContinuousLinearMap.isSubanalytic_preimage e.symm.toContinuousLinearMap h

/-- Continuous linear equivalences preserve and reflect subanalyticity under image. -/
theorem ContinuousLinearEquiv.isSubanalytic_image_iff (e : E ≃L[ℝ] F) {s : Set E} :
    IsSubanalytic (e '' s) ↔ IsSubanalytic s := by
  rw [e.image_eq_preimage_symm]
  exact ContinuousLinearEquiv.isSubanalytic_preimage_iff e.symm

end LinearPreimageSubanalytic

namespace Subanalytic
section HierarchyAndPositiveClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Inner-product balls, real intervals, and singletons -/

private lemma analyticOnNhd_inner_sub_self {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x₀ : V) :
    AnalyticOnNhd ℝ (fun x : V ↦ inner ℝ (x - x₀) (x - x₀)) Set.univ := by
  intro x _
  have hsub : AnalyticAt ℝ (fun y : V ↦ y - x₀) x := analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp₂ (h := fun p : V × V ↦ inner ℝ p.1 p.2)
    ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).analyticAt_bilinear (x - x₀, x - x₀)) hsub hsub

/-- Every open metric ball `Metric.ball x₀ r` in a real inner product space is subanalytic. -/
@[simp]
theorem isSubanalytic_ball {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x₀ : V) (r : ℝ) : IsSubanalytic (Metric.ball x₀ r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr]
    exact isSubanalytic_empty
  · have hg : AnalyticOnNhd ℝ (fun x : V ↦ r ^ 2 - inner ℝ (x - x₀) (x - x₀)) Set.univ :=
      analyticOnNhd_const.sub (analyticOnNhd_inner_sub_self x₀)
    have hset : Metric.ball x₀ r = {x : V | 0 < r ^ 2 - inner ℝ (x - x₀) (x - x₀)} := by
      ext x
      simp only [Metric.mem_ball, dist_eq_norm, mem_ofPred_eq, sub_pos,
        real_inner_self_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) hr.le]
    exact hset ▸ IsSubanalytic.of_isSemianalytic hg.isSemianalytic_setOf_pos

/-- Every closed metric ball `Metric.closedBall x₀ r` in a real inner product space is
subanalytic. -/
@[simp]
theorem isSubanalytic_closedBall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x₀ : V) (r : ℝ) : IsSubanalytic (Metric.closedBall x₀ r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.2 hr]
    exact isSubanalytic_empty
  · have hg : AnalyticOnNhd ℝ (fun x : V ↦ inner ℝ (x - x₀) (x - x₀) - r ^ 2) Set.univ :=
      (analyticOnNhd_inner_sub_self x₀).sub analyticOnNhd_const
    have hset : Metric.closedBall x₀ r =
        {x : V | 0 < inner ℝ (x - x₀) (x - x₀) - r ^ 2}ᶜ := by
      ext x
      simp only [Metric.mem_closedBall, dist_eq_norm, mem_compl_iff, mem_ofPred_eq, sub_pos,
        not_lt, real_inner_self_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) hr]
    exact hset ▸ IsSubanalytic.of_isSemianalytic hg.isSemianalytic_setOf_pos.compl

/-- Every closed right ray `Ici a ⊆ ℝ` is subanalytic. -/
@[simp]
theorem isSubanalytic_Ici {a : ℝ} : IsSubanalytic (Ici a) := by
  have hset : Ici a = {x : ℝ | 0 < a - x}ᶜ := by ext x; simp
  exact hset ▸ IsSubanalytic.of_isSemianalytic
    (analyticOnNhd_const.sub analyticOnNhd_id).isSemianalytic_setOf_pos.compl

/-- Every closed left ray `Iic a ⊆ ℝ` is subanalytic. -/
@[simp]
theorem isSubanalytic_Iic {a : ℝ} : IsSubanalytic (Iic a) := by
  have hset : Iic a = {x : ℝ | 0 < x - a}ᶜ := by ext x; simp
  exact hset ▸ IsSubanalytic.of_isSemianalytic
    (analyticOnNhd_id.sub analyticOnNhd_const).isSemianalytic_setOf_pos.compl

/-- Every closed interval `Icc a b ⊆ ℝ` is subanalytic. -/
@[simp]
theorem isSubanalytic_Icc {a b : ℝ} : IsSubanalytic (Icc a b) :=
  Ici_inter_Iic (a := a) (b := b) ▸ isSubanalytic_Ici.inter isSubanalytic_Iic

/-- Every open interval `Ioo a b ⊆ ℝ` is subanalytic. -/
@[simp]
theorem isSubanalytic_Ioo {a b : ℝ} : IsSubanalytic (Ioo a b) := by
  have hIoi : Ioi a = {x : ℝ | 0 < x - a} := by ext x; simp [sub_pos]
  have hIio : Iio b = {x : ℝ | 0 < b - x} := by ext x; simp [sub_pos]
  have hs₁ : IsSubanalytic (Ioi a) := hIoi ▸
    IsSubanalytic.of_isSemianalytic
      (analyticOnNhd_id.sub analyticOnNhd_const).isSemianalytic_setOf_pos
  have hs₂ : IsSubanalytic (Iio b) := hIio ▸
    IsSubanalytic.of_isSemianalytic
      (analyticOnNhd_const.sub analyticOnNhd_id).isSemianalytic_setOf_pos
  exact Ioi_inter_Iio (a := a) (b := b) ▸ hs₁.inter hs₂

/-- In a finite-dimensional real normed space, every singleton `{a}` is subanalytic. -/
@[simp]
theorem isSubanalytic_singleton [FiniteDimensional ℝ E] (a : E) :
    IsSubanalytic ({a} : Set E) := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] Fin d → ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hset : ({a} : Set E) = e ⁻¹' {e a} := by ext x; simp
  exact hset ▸ ContinuousLinearMap.isSubanalytic_preimage e.toContinuousLinearMap
    (IsSubanalytic.of_isSemialgebraic (isSemialgebraic_singleton (e a)))

end HierarchyAndPositiveClosure

/-! ### Locally fiber-bounded projection closure -/

section ProjectionClosure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma SubanalyticAt.fst_image_of_locallyBounded_pi {m : ℕ}
    {S : Set (E × (Fin m → ℝ))} {x : E}
    (hS : ∀ w : Fin m → ℝ, SubanalyticAt S (x, w))
    (hb : ∃ V ∈ 𝓝 x, Bornology.IsBounded (Prod.snd '' (S ∩ (V ×ˢ Set.univ)))) :
    SubanalyticAt (Prod.fst '' S) x := by
  classical
  obtain ⟨V, hV, hVb⟩ := hb
  obtain ⟨R₀, hR₀⟩ := hVb.subset_closedBall (0 : Fin m → ℝ)
  set R : ℝ := max R₀ 0
  have hSR : Prod.snd '' (S ∩ (V ×ˢ Set.univ)) ⊆ Metric.closedBall (0 : Fin m → ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hwitness (w : Fin m → ℝ) :
      ∃ (n : ℕ) (A : Set ((E × (Fin m → ℝ)) × (Fin n → ℝ)))
        (U : Set E) (ε : ℝ),
        IsOpen U ∧ x ∈ U ∧ 0 < ε ∧
          (∀ u ∈ U, ∀ w' ∈ Metric.ball w ε, ∀ z, SemianalyticAt A ((u, w'), z)) ∧
          Bornology.IsBounded (Prod.snd '' A) ∧
          (∀ u ∈ U, ∀ w' ∈ Metric.ball w ε, (u, w') ∈ S ↔ (u, w') ∈ Prod.fst '' A) := by
    obtain ⟨n, A, W, hW_open, hxW, hAW, hAb, hSW⟩ := (hS w).exists_isOpen_witness
    obtain ⟨U, Vw, hU_open, hVw_open, hxU, hwV, hUV⟩ := isOpen_prod_iff.1 hW_open x w hxW
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.1 hVw_open w hwV
    refine ⟨n, A, U, ε, hU_open, hxU, hε_pos, ?_, hAb, ?_⟩
    · exact fun u hu w' hw' z ↦ hAW (u, w') (hUV ⟨hu, hε_ball hw'⟩) z
    · exact fun u hu w' hw' ↦ hSW (u, w') (hUV ⟨hu, hε_ball hw'⟩)
  choose nw Aw Uw εw hUw_open hxUw hεw_pos hAw hAbw hSw using hwitness
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : Fin m → ℝ) R).elim_finite_subcover
    (fun w ↦ Metric.ball w (εw w / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun w _ ↦ mem_iUnion.2 ⟨w, Metric.mem_ball_self (half_pos (hεw_pos w))⟩
  let piece (w : Fin m → ℝ) : Set E :=
    {u | ∃ w' ∈ Metric.ball w (εw w / 2), (u, w') ∈ Prod.fst '' Aw w}
  have hpiece_sub : ∀ w ∈ t, SubanalyticAt (piece w) x := by
    intro w _
    let e : ((E × (Fin m → ℝ)) × (Fin (nw w) → ℝ)) ≃L[ℝ] E × (Fin (m + nw w) → ℝ) :=
      (ContinuousLinearEquiv.prodAssoc ℝ E (Fin m → ℝ) (Fin (nw w) → ℝ)).trans
        ((ContinuousLinearEquiv.refl ℝ E).prodCongr (finAppendCLE m (nw w)))
    let B : Set (Fin m → ℝ) := Metric.ball w (εw w / 2)
    let K : Set (Fin m → ℝ) := Metric.closedBall w (εw w / 2)
    let A'' : Set ((E × (Fin m → ℝ)) × (Fin (nw w) → ℝ)) :=
      Aw w ∩ ((Set.univ ×ˢ B) ×ˢ Set.univ)
    let A' : Set (E × (Fin (m + nw w) → ℝ)) := e '' A''
    have hB_semi : IsSemianalytic B := (isSemialgebraic_ball w (εw w / 2)).isSemianalytic
    refine ⟨m + nw w, A', fun z ↦ ?_, ?_, ?_⟩
    · refine semianalyticAt_prod_congr_cle e ?_
      set w' := (e.symm (x, z)).1.2
      set y' := (e.symm (x, z)).2
      have he_eq : ((x, w'), y') = e.symm (x, z) := rfl
      by_cases hw' : w' ∈ Metric.ball w (εw w)
      · have hA_at : SemianalyticAt (Aw w) (e.symm (x, z)) :=
          he_eq ▸ hAw w x (hxUw w) w' hw' y'
        exact hA_at.inter
          (((isSemianalytic_univ.prod hB_semi).prod isSemianalytic_univ).semianalyticAt _)
      · have hw'K : w' ∈ Kᶜ := fun hmem ↦
          hw' (Metric.closedBall_subset_ball (half_lt_self (hεw_pos w)) hmem)
        have hnbhd : (Set.univ ×ˢ Kᶜ) ×ˢ (Set.univ : Set (Fin (nw w) → ℝ)) ∈ 𝓝 (e.symm (x, z)) :=
          ((isOpen_univ.prod Metric.isClosed_closedBall.isOpen_compl).prod isOpen_univ).mem_nhds
            ⟨⟨mem_univ _, hw'K⟩, mem_univ _⟩
        refine semianalyticAt_empty.congr ?_
        filter_upwards [hnbhd] with p hp
        exact ⟨False.elim, fun hmem ↦ hp.1.2 (Metric.ball_subset_closedBall hmem.2.1.2)⟩
    · refine ((finAppendCLE m (nw w)).toContinuousLinearMap.lipschitzWith.isBounded_image
        ((Metric.isBounded_ball (x := w) (r := εw w / 2)).prod (hAbw w))).subset ?_
      rintro z ⟨_, ⟨⟨⟨u, w'⟩, y'⟩, ⟨hA, ⟨_, hw'⟩, _⟩, rfl⟩, rfl⟩
      exact ⟨(w', y'), ⟨hw', ⟨((u, w'), y'), hA, rfl⟩⟩, rfl⟩
    · refine EventuallyEqSet.of_eq ?_
      ext u
      constructor
      · rintro ⟨w', hw', ⟨⟨⟨u', w''⟩, y'⟩, hA, heq⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨e ((u', w''), y'), ⟨((u', w''), y'), ⟨hA, ⟨mem_univ _, hw'⟩, mem_univ _⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨⟨u', w'⟩, y'⟩, ⟨hA, ⟨_, hw'⟩, _⟩, rfl⟩, rfl⟩
        exact ⟨w', hw', ⟨((u', w'), y'), hA, rfl⟩⟩
  refine (SubanalyticAt.biUnion t.finite_toSet hpiece_sub).congr_nhds ?_
  have hU_nhds : V ∩ ⋂ w ∈ t, Uw w ∈ 𝓝 x :=
    inter_mem hV ((Filter.biInter_finset_mem t).2 fun w _ ↦ (hUw_open w).mem_nhds (hxUw w))
  filter_upwards [hU_nhds] with u ⟨huV, huU⟩
  simp only [mem_iUnion, exists_prop, piece, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw_t, w', hw'_ball, hAmem⟩
    have hw'_eps : w' ∈ Metric.ball w (εw w) :=
      Metric.ball_subset_ball (half_le_self (hεw_pos w).le) hw'_ball
    exact ⟨(u, w'), (hSw w u (mem_iInter₂.1 huU w hw_t) w' hw'_eps).2 hAmem, rfl⟩
  · rintro ⟨⟨u', w'⟩, hSmem, heq⟩
    obtain rfl : u' = u := heq
    have hw'K : w' ∈ Metric.closedBall (0 : Fin m → ℝ) R :=
      hSR ⟨(u', w'), ⟨hSmem, ⟨huV, mem_univ _⟩⟩, rfl⟩
    obtain ⟨w, hw_t, hw'_ball⟩ := mem_iUnion₂.1 (ht hw'K)
    have hw'_eps : w' ∈ Metric.ball w (εw w) :=
      Metric.ball_subset_ball (half_le_self (hεw_pos w).le) hw'_ball
    exact ⟨w, hw_t, w', hw'_ball, (hSw w u' (mem_iInter₂.1 huU w hw_t) w' hw'_eps).1 hSmem⟩

/-- **Locally fiber-bounded projection closure (pointwise).** If `[FiniteDimensional ℝ F]`,
`S ⊆ E × F` is subanalytic at `(x, w)` for every `w : F`, and `S` is fiber-bounded near `x`, then
`Prod.fst '' S` is subanalytic at `x`. -/
theorem SubanalyticAt.fst_image_of_locallyBounded [FiniteDimensional ℝ F]
    {S : Set (E × F)} {x : E} (hS : ∀ w : F, SubanalyticAt S (x, w))
    (hb : ∃ V ∈ 𝓝 x, Bornology.IsBounded (Prod.snd '' (S ∩ (V ×ˢ Set.univ)))) :
    SubanalyticAt (Prod.fst '' S) x := by
  let m := Module.finrank ℝ F
  let e : F ≃L[ℝ] Fin m → ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let Φ : (E × F) ≃L[ℝ] E × (Fin m → ℝ) := (ContinuousLinearEquiv.refl ℝ E).prodCongr e
  let S' : Set (E × (Fin m → ℝ)) := Φ '' S
  have hfst : Prod.fst '' S = Prod.fst '' S' := by
    ext u; constructor
    · rintro ⟨⟨u', w⟩, hmem, heq⟩; exact ⟨Φ (u', w), ⟨(u', w), hmem, rfl⟩, heq⟩
    · rintro ⟨_, ⟨⟨u', w⟩, hmem, rfl⟩, heq⟩; exact ⟨(u', w), hmem, heq⟩
  rw [hfst]
  refine SubanalyticAt.fst_image_of_locallyBounded_pi (S := S') ?_ ?_
  · intro w
    rw [show S' = Φ.symm ⁻¹' S from Φ.image_eq_preimage_symm S]
    exact SubanalyticAt.preimage (h := Φ.symm) (hS (e.symm w))
      (Φ.symm.toContinuousLinearMap.analyticAt (x, w))
  · obtain ⟨V, hV, hVb⟩ := hb
    refine ⟨V, hV, (e.toContinuousLinearMap.lipschitzWith.isBounded_image hVb).subset ?_⟩
    rintro w ⟨p, ⟨⟨⟨u, w₀⟩, hSmem, hp⟩, huV, _⟩, rfl⟩
    have hpu : p.1 = u := congrArg Prod.fst hp.symm
    exact ⟨w₀, ⟨(u, w₀), ⟨hSmem, hpu ▸ huV, mem_univ _⟩, rfl⟩, congrArg Prod.snd hp⟩

/-- **Locally fiber-bounded projection closure (global).** If `[FiniteDimensional ℝ F]` and
`S ⊆ E × F` is subanalytic and locally fiber-bounded over `E`, then `Prod.fst '' S` is
subanalytic. -/
protected theorem IsSubanalytic.fst_image_of_locallyBounded [FiniteDimensional ℝ F]
    {S : Set (E × F)} (hS : IsSubanalytic S)
    (hb : ∀ x : E, ∃ V ∈ 𝓝 x, Bornology.IsBounded (Prod.snd '' (S ∩ (V ×ˢ Set.univ)))) :
    IsSubanalytic (Prod.fst '' S) :=
  fun x ↦ SubanalyticAt.fst_image_of_locallyBounded (fun w ↦ hS (x, w)) (hb x)

/-- If `[FiniteDimensional ℝ F]`, `S ⊆ E × F` is subanalytic, and `Prod.snd '' S` is bounded,
then `Prod.fst '' S` is subanalytic. -/
protected theorem IsSubanalytic.fst_image_of_isBounded_snd [FiniteDimensional ℝ F]
    {S : Set (E × F)} (hS : IsSubanalytic S) (hb : Bornology.IsBounded (Prod.snd '' S)) :
    IsSubanalytic (Prod.fst '' S) :=
  hS.fst_image_of_locallyBounded fun _ ↦
    ⟨Set.univ, univ_mem, hb.subset (image_mono inter_subset_left)⟩

/-- If `[FiniteDimensional ℝ E]`, `S ⊆ E × F` is subanalytic, and `Prod.fst '' S` is bounded,
then `Prod.snd '' S` is subanalytic. -/
protected theorem IsSubanalytic.snd_image_of_isBounded_fst [FiniteDimensional ℝ E]
    {S : Set (E × F)} (hS : IsSubanalytic S) (hb : Bornology.IsBounded (Prod.fst '' S)) :
    IsSubanalytic (Prod.snd '' S) := by
  let c : (E × F) ≃L[ℝ] F × E := ContinuousLinearEquiv.prodComm ℝ E F
  have hfst : Prod.snd '' S = Prod.fst '' (c '' S) := by
    ext y; constructor
    · rintro ⟨⟨u, v⟩, h, heq⟩; exact ⟨(v, u), ⟨(u, v), h, rfl⟩, heq⟩
    · rintro ⟨_, ⟨⟨u, v⟩, h, rfl⟩, heq⟩; exact ⟨(u, v), h, heq⟩
  have hsnd : Prod.snd '' (c '' S) = Prod.fst '' S := by
    ext x; constructor
    · rintro ⟨_, ⟨⟨u, v⟩, h, rfl⟩, heq⟩; exact ⟨(u, v), h, heq⟩
    · rintro ⟨⟨u, v⟩, h, heq⟩; exact ⟨(v, u), ⟨(u, v), h, rfl⟩, heq⟩
  rw [hfst]
  exact ((ContinuousLinearEquiv.isSubanalytic_image_iff c).2 hS).fst_image_of_isBounded_snd
    (hsnd ▸ hb)

end ProjectionClosure

/-! ### Subanalytic maps -/

section SubanalyticMaps

variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map `f : E → F` is *subanalytic on* `s ⊆ E` if `s` and `s.graphOn f` are subanalytic. -/
def IsSubanalyticOn (f : E → F) (s : Set E) : Prop :=
  IsSubanalytic s ∧ IsSubanalytic (s.graphOn f)

/-- Unfolding characterization of `IsSubanalyticOn`. -/
theorem isSubanalyticOn_def {f : E → F} {s : Set E} :
    IsSubanalyticOn f s ↔ IsSubanalytic s ∧ IsSubanalytic (s.graphOn f) := Iff.rfl

/-- If `f` is subanalytic on `s`, then `s` is subanalytic. -/
theorem IsSubanalyticOn.isSubanalytic_domain {f : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) : IsSubanalytic s := hf.1

/-- If `f` is subanalytic on `s`, then `s.graphOn f` is subanalytic. -/
theorem IsSubanalyticOn.isSubanalytic_graphOn {f : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) : IsSubanalytic (s.graphOn f) := hf.2

/-- A map `f : E → F` is a *subanalytic map* if `Set.univ.graphOn f` is subanalytic. -/
def IsSubanalyticMap (f : E → F) : Prop :=
  IsSubanalytic (Set.univ.graphOn f)

/-- Unfolding characterization of `IsSubanalyticMap`. -/
theorem isSubanalyticMap_def {f : E → F} :
    IsSubanalyticMap f ↔ IsSubanalytic (Set.univ.graphOn f) := Iff.rfl

/-- Subanalyticity on `Set.univ` is equivalent to being a global subanalytic map. -/
@[simp, grind =]
theorem isSubanalyticOn_univ {f : E → F} : IsSubanalyticOn f Set.univ ↔ IsSubanalyticMap f := by
  simp [isSubanalyticOn_def, isSubanalyticMap_def]

/-- The global graph `Set.univ.graphOn f` of a subanalytic map `f` is subanalytic. -/
theorem IsSubanalyticMap.isSubanalytic_graphOn {f : E → F}
    (hf : IsSubanalyticMap f) : IsSubanalytic (Set.univ.graphOn f) := hf

/-- Every map semianalytic on `s` is subanalytic on `s`. -/
theorem IsSubanalyticOn.of_isSemianalyticOn {f : E → F} {s : Set E}
    (hf : IsSemianalyticOn f s) : IsSubanalyticOn f s :=
  ⟨IsSubanalytic.of_isSemianalytic hf.isSemianalytic_domain,
    IsSubanalytic.of_isSemianalytic hf.isSemianalytic_graphOn⟩

/-- Every global semianalytic map is a subanalytic map. -/
theorem IsSubanalyticMap.of_isSemianalyticMap {f : E → F}
    (hf : IsSemianalyticMap f) : IsSubanalyticMap f :=
  IsSubanalytic.of_isSemianalytic hf.isSemianalytic_graphOn

/-- Every map between real normed spaces is subanalytic on the empty set. -/
@[simp]
theorem isSubanalyticOn_empty (f : E → F) : IsSubanalyticOn f ∅ := by
  simp [isSubanalyticOn_def]

/-- Restricting a subanalytic map on `s` to a subanalytic subset `t ⊆ s` preserves
subanalyticity. -/
theorem IsSubanalyticOn.mono {f : E → F} {s t : Set E}
    (hf : IsSubanalyticOn f s) (ht : IsSubanalytic t) (hts : t ⊆ s) : IsSubanalyticOn f t := by
  refine ⟨ht, ?_⟩
  have hgraph : t.graphOn f = s.graphOn f ∩ (t ×ˢ Set.univ) := by
    ext ⟨x, y⟩
    simp only [mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hxt, hfy⟩ ↦ ⟨⟨hts hxt, hfy⟩, hxt⟩, fun ⟨⟨_, hfy⟩, hxt⟩ ↦ ⟨hxt, hfy⟩⟩
  exact hgraph ▸ hf.isSubanalytic_graphOn.inter (ht.prod isSubanalytic_univ)

/-- A global subanalytic map is subanalytic on every subanalytic subset `s ⊆ E`. -/
theorem IsSubanalyticMap.isSubanalyticOn {f : E → F}
    (hf : IsSubanalyticMap f) {s : Set E} (hs : IsSubanalytic s) : IsSubanalyticOn f s :=
  (isSubanalyticOn_univ.2 hf).mono hs (subset_univ s)

/-- Subanalyticity of a map on `s` depends only on its values on `s`. -/
theorem IsSubanalyticOn.congr {f g : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) (h : s.EqOn f g) : IsSubanalyticOn g s :=
  ⟨hf.isSubanalytic_domain, Set.graphOn_inj.2 h ▸ hf.isSubanalytic_graphOn⟩

/-- Two maps agreeing on `s` have the same subanalyticity on `s`. -/
theorem isSubanalyticOn_congr {f g : E → F} {s : Set E} (h : s.EqOn f g) :
    IsSubanalyticOn f s ↔ IsSubanalyticOn g s :=
  ⟨fun hf ↦ hf.congr h, fun hg ↦ hg.congr h.symm⟩

/-- Piecewise gluing of subanalytic maps over `s ∩ t` and `s \ t`. -/
theorem IsSubanalyticOn.glue {f g h : E → F} {s t : Set E}
    (hf : IsSubanalyticOn f (s ∩ t)) (hg : IsSubanalyticOn g (s \ t))
    (hft : (s ∩ t).EqOn h f) (hgt : (s \ t).EqOn h g) : IsSubanalyticOn h s := by
  have hh₁ := hf.congr hft.symm
  have hh₂ := hg.congr hgt.symm
  have hst : s = (s ∩ t) ∪ (s \ t) := (inter_union_sdiff s t).symm
  refine ⟨hst ▸ hh₁.isSubanalytic_domain.union hh₂.isSubanalytic_domain, ?_⟩
  rw [hst, Set.graphOn_union]
  exact hh₁.isSubanalytic_graphOn.union hh₂.isSubanalytic_graphOn

end SubanalyticMaps
end Subanalytic

section LocallyFiniteSubanalyticMaps

open Subanalytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Locally finite unions of domains preserve subanalyticity of a map. -/
theorem LocallyFinite.isSubanalyticOn_iUnion {ι : Type*} {s : ι → Set E}
    (hfin : LocallyFinite s) {f : E → F} (hf : ∀ i, IsSubanalyticOn f (s i)) :
    IsSubanalyticOn f (⋃ i, s i) := by
  refine ⟨LocallyFinite.isSubanalytic_iUnion hfin fun i ↦ (hf i).isSubanalytic_domain, ?_⟩
  have hgraph : (⋃ i, s i).graphOn f = ⋃ i, (s i).graphOn f := by ext ⟨x, y⟩; simp [mem_graphOn]
  have hfin_graph : LocallyFinite fun i ↦ (s i).graphOn f := fun ⟨x, _⟩ ↦ by
    obtain ⟨V, hV, hJ⟩ := hfin x
    exact ⟨V ×ˢ Set.univ, prod_mem_nhds hV univ_mem,
      hJ.subset fun i ⟨p, hp⟩ ↦ ⟨p.1, (mem_graphOn.1 hp.1).1, hp.2.1⟩⟩
  exact hgraph ▸
    LocallyFinite.isSubanalytic_iUnion hfin_graph fun i ↦ (hf i).isSubanalytic_graphOn

end LocallyFiniteSubanalyticMaps

namespace Subanalytic
section SubanalyticMaps

variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pairing two maps subanalytic on `s` gives a map `x ↦ (f x, g x)` subanalytic on `s`. -/
theorem IsSubanalyticOn.prodMk {f : E → F} {g : E → G} {s : Set E}
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g s) :
    IsSubanalyticOn (fun x ↦ (f x, g x)) s := by
  refine ⟨hf.isSubanalytic_domain, ?_⟩
  let fstE := ContinuousLinearMap.fst ℝ E (F × G)
  let sndFG := ContinuousLinearMap.snd ℝ E (F × G)
  let L : E × (F × G) →L[ℝ] (E × F) × (E × G) :=
    (fstE.prod ((ContinuousLinearMap.fst ℝ F G).comp sndFG)).prod
      (fstE.prod ((ContinuousLinearMap.snd ℝ F G).comp sndFG))
  have hgraph : s.graphOn (fun x ↦ (f x, g x)) = L ⁻¹' (s.graphOn f ×ˢ s.graphOn g) := by
    ext ⟨x, y, z⟩
    simp only [L, fstE, sndFG, mem_graphOn, mem_preimage, mem_prod, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Prod.mk.injEq]
    tauto
  exact hgraph ▸ ContinuousLinearMap.isSubanalytic_preimage L
    (hf.isSubanalytic_graphOn.prod hg.isSubanalytic_graphOn)

/-- Pairing two global subanalytic maps gives a global subanalytic map. -/
theorem IsSubanalyticMap.prodMk {f : E → F} {g : E → G}
    (hf : IsSubanalyticMap f) (hg : IsSubanalyticMap g) :
    IsSubanalyticMap (fun x ↦ (f x, g x)) :=
  isSubanalyticOn_univ.1 <| (isSubanalyticOn_univ.2 hf).prodMk (isSubanalyticOn_univ.2 hg)

/-- A map into a finite product is subanalytic on `s` iff its coordinates are (sufficiency). -/
theorem IsSubanalyticOn.pi {J : Type*} [Fintype J] {F' : J → Type*}
    [∀ j, NormedAddCommGroup (F' j)] [∀ j, NormedSpace ℝ (F' j)]
    {f : E → ∀ j, F' j} {s : Set E}
    (hs : IsSubanalytic s) (hf : ∀ j, IsSubanalyticOn (fun x ↦ f x j) s) :
    IsSubanalyticOn f s := by
  refine ⟨hs, ?_⟩
  let L (j : J) : E × (∀ i, F' i) →L[ℝ] E × F' j :=
    (ContinuousLinearMap.fst ℝ E (∀ i, F' i)).prod
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (∀ i, F' i)))
  have hgraph : s.graphOn f =
      (s ×ˢ Set.univ) ∩ ⋂ j : J, L j ⁻¹' s.graphOn (fun x ↦ f x j) := by
    ext ⟨x, y⟩
    simp only [L, mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter,
      mem_preimage, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd', funext_iff]
    exact ⟨fun ⟨hxs, hfy⟩ ↦ ⟨hxs, fun j ↦ ⟨hxs, hfy j⟩⟩,
      fun ⟨hxs, hj⟩ ↦ ⟨hxs, fun j ↦ (hj j).2⟩⟩
  exact hgraph ▸ (hs.prod isSubanalytic_univ).inter
    (IsSubanalytic.iInter fun j ↦
      ContinuousLinearMap.isSubanalytic_preimage (L j) (hf j).isSubanalytic_graphOn)

/-- A map into a finite product is a global subanalytic map if each coordinate is. -/
theorem IsSubanalyticMap.pi {J : Type*} [Fintype J] {F' : J → Type*}
    [∀ j, NormedAddCommGroup (F' j)] [∀ j, NormedSpace ℝ (F' j)]
    {f : E → ∀ j, F' j} (hf : ∀ j, IsSubanalyticMap (fun x ↦ f x j)) : IsSubanalyticMap f :=
  isSubanalyticOn_univ.1 <| .pi isSubanalytic_univ fun j ↦ isSubanalyticOn_univ.2 (hf j)

/-- Precomposing a map subanalytic on `s` with a globally real-analytic map `h : E' → E` gives
a map subanalytic on `h ⁻¹' s`. -/
theorem IsSubanalyticOn.comp_analyticOnNhd {f : E → F} {s : Set E}
    (hf : IsSubanalyticOn f s) {h : E' → E} (hh : AnalyticOnNhd ℝ h Set.univ) :
    IsSubanalyticOn (f ∘ h) (h ⁻¹' s) := by
  refine ⟨hf.isSubanalytic_domain.preimage hh, ?_⟩
  have hmap : AnalyticOnNhd ℝ (fun p : E' × F ↦ (h p.1, p.2)) Set.univ :=
    (hh.comp ((ContinuousLinearMap.fst ℝ E' F).analyticOnNhd Set.univ) (mapsTo_univ _ _)).prod
      ((ContinuousLinearMap.snd ℝ E' F).analyticOnNhd Set.univ)
  have hgraph : (h ⁻¹' s).graphOn (f ∘ h) =
      (fun p : E' × F ↦ (h p.1, p.2)) ⁻¹' s.graphOn f := by ext ⟨x, y⟩; simp [mem_graphOn]
  exact hgraph ▸ hf.isSubanalytic_graphOn.preimage hmap

/-- Precomposing a global subanalytic map with a globally real-analytic map is subanalytic. -/
theorem IsSubanalyticMap.comp_analyticOnNhd {f : E → F} {h : E' → E}
    (hf : IsSubanalyticMap f) (hh : AnalyticOnNhd ℝ h Set.univ) : IsSubanalyticMap (f ∘ h) :=
  isSubanalyticOn_univ.1 <| (isSubanalyticOn_univ.2 hf).comp_analyticOnNhd hh

end SubanalyticMaps
end Subanalytic

section AnalyticAndLinearMaps

open Subanalytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `F` is finite-dimensional, `U ⊆ E` is open, `f : E → F` is real-analytic on `U`, and
`s ⊆ E` is subanalytic with `closure s ⊆ U`, then `f` is subanalytic on `s`. -/
theorem AnalyticOnNhd.isSubanalyticOn [FiniteDimensional ℝ F]
    {f : E → F} {U s : Set E} (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hs : IsSubanalytic s) (hcl : closure s ⊆ U) : IsSubanalyticOn f s := by
  refine ⟨hs, isSubanalytic_iff.2 fun ⟨x, y⟩ ↦ ?_⟩
  let e : F ≃L[ℝ] Fin (Module.finrank ℝ F) → ℝ :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  by_cases hx : x ∈ U
  · have hUV : U ×ˢ (Set.univ : Set F) ∈ 𝓝 (x, y) := prod_mem_nhds (hU.mem_nhds hx) univ_mem
    have hdiff : AnalyticOnNhd ℝ (fun p : E × F ↦ p.2 - f p.1) (U ×ˢ Set.univ) :=
      ((ContinuousLinearMap.snd ℝ E F).analyticOnNhd (U ×ˢ Set.univ)).sub
        (hf.comp ((ContinuousLinearMap.fst ℝ E F).analyticOnNhd (U ×ˢ Set.univ)) fun _ hp ↦ hp.1)
    have hcoord (i : Fin (Module.finrank ℝ F)) :
        AnalyticOnNhd ℝ (fun p : E × F ↦ e (p.2 - f p.1) i) (U ×ˢ Set.univ) :=
      (((ContinuousLinearMap.proj i).comp
        (e : F →L[ℝ] Fin (Module.finrank ℝ F) → ℝ)).analyticOnNhd Set.univ).comp hdiff
        (mapsTo_univ _ _)
    let t : Set (E × F) := ⋂ i, {p : E × F | e (p.2 - f p.1) i = 0}
    have ht : IsAnalyticBooleanCombination (U ×ˢ Set.univ) t :=
      .iInter fun i ↦ isAnalyticBooleanCombination_setOf_eq_zero (hcoord i)
    have hgraph : s.graphOn f = (s ×ˢ Set.univ) ∩ t := by
      ext ⟨x', y'⟩
      simp only [t, mem_graphOn, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter,
        mem_ofPred_eq]
      exact and_congr_right fun _ ↦ ⟨by rintro rfl i; simp,
        fun h ↦ (sub_eq_zero.1 (e.injective (by ext i; simpa using h i))).symm⟩
    exact hgraph ▸ ((hs.prod isSubanalytic_univ).subanalyticAt (x, y)).inter
      (SubanalyticAt.of_semianalyticAt (semianalyticAt_def.2 ⟨U ×ˢ Set.univ, hUV, t, ht, rfl⟩))
  · have hW : (closure s)ᶜ ×ˢ (Set.univ : Set F) ∈ 𝓝 (x, y) :=
      prod_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hx (hcl h)) univ_mem
    refine subanalyticAt_empty.congr_nhds ?_
    filter_upwards [hW] with ⟨x', y'⟩ ⟨hx', _⟩
    simp only [mem_empty_iff_false, mem_graphOn, false_iff, not_and]
    exact fun hxs _ ↦ hx' (subset_closure hxs)

/-- Every globally real-analytic map into a finite-dimensional space is subanalytic. -/
theorem AnalyticOnNhd.isSubanalyticMap [FiniteDimensional ℝ F]
    {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) : IsSubanalyticMap f :=
  IsSubanalyticMap.of_isSemianalyticMap hf.isSemianalyticMap

/-- Every continuous linear map into a finite-dimensional space is a subanalytic map. -/
theorem ContinuousLinearMap.isSubanalyticMap [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) : IsSubanalyticMap L :=
  IsSubanalyticMap.of_isSemianalyticMap L.isSemianalyticMap

/-- Every continuous linear map into a finite-dimensional space is subanalytic on any
subanalytic domain. -/
theorem ContinuousLinearMap.isSubanalyticOn [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) {s : Set E} (hs : IsSubanalytic s) : IsSubanalyticOn L s :=
  (ContinuousLinearMap.isSubanalyticMap L).isSubanalyticOn hs

end AnalyticAndLinearMaps

namespace Subanalytic
section SubanalyticMaps
variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Every constant map into a finite-dimensional space is a subanalytic map. -/
@[simp]
theorem isSubanalyticMap_const [FiniteDimensional ℝ F] (y : F) :
    IsSubanalyticMap (fun _ : E ↦ y) :=
  IsSubanalyticMap.of_isSemianalyticMap (isSemianalyticMap_const y)

/-- Every constant map into a finite-dimensional space is subanalytic on any subanalytic set. -/
theorem IsSubanalyticOn.const [FiniteDimensional ℝ F] {s : Set E}
    (hs : IsSubanalytic s) (y : F) : IsSubanalyticOn (fun _ : E ↦ y) s :=
  (isSubanalyticMap_const y).isSubanalyticOn hs

/-- The identity map on a finite-dimensional real normed space is a subanalytic map. -/
@[simp]
theorem isSubanalyticMap_id [FiniteDimensional ℝ E] : IsSubanalyticMap (id : E → E) :=
  IsSubanalyticMap.of_isSemianalyticMap isSemianalyticMap_id

/-- Every map semialgebraic on `s` is subanalytic on `s`. -/
theorem IsSubanalyticOn.of_isSemialgebraicOn {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : (σ → ℝ) → (τ → ℝ)} {s : Set (σ → ℝ)} (hf : IsSemialgebraicOn f s) :
    IsSubanalyticOn f s := IsSubanalyticOn.of_isSemianalyticOn hf.isSemianalyticOn

/-- Every semialgebraic map between finite-dimensional coordinate spaces is subanalytic. -/
theorem IsSubanalyticMap.of_isSemialgebraicMap {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : (σ → ℝ) → (τ → ℝ)} (hf : IsSemialgebraicMap f) : IsSubanalyticMap f :=
  IsSubanalyticMap.of_isSemianalyticMap hf.isSemianalyticMap

/-- If `E` is finite-dimensional, `s ⊆ E` is bounded, and `f : E → F` is subanalytic on `s`, then
`f '' s` is subanalytic in `F`. -/
theorem IsSubanalyticOn.image_of_isBounded [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} (hf : IsSubanalyticOn f s) (hb : Bornology.IsBounded s) :
    IsSubanalytic (f '' s) := by
  let c : (E × F) ≃L[ℝ] F × E := ContinuousLinearEquiv.prodComm ℝ E F
  let Γ' : Set (F × E) := c '' s.graphOn f
  have hfst : f '' s = Prod.fst '' Γ' := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(f x, x), ⟨(x, f x), mem_graphOn.2 ⟨hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, _⟩, hmem, rfl⟩, rfl⟩
      simp only [mem_graphOn] at hmem; exact ⟨x, hmem.1, hmem.2⟩
  have hsnd : Prod.snd '' Γ' ⊆ s := by
    rintro x ⟨_, ⟨⟨_, _⟩, hmem, rfl⟩, rfl⟩; exact (mem_graphOn.1 hmem).1
  rw [hfst]
  exact ((ContinuousLinearEquiv.isSubanalytic_image_iff c).2
    hf.isSubanalytic_graphOn).fst_image_of_isBounded_snd (hb.subset hsnd)

/-- If `F` is finite-dimensional, `f : E → F` is subanalytic on `s` with bounded image `f '' s`,
and `t ⊆ F` is subanalytic, then `s ∩ f ⁻¹' t` is subanalytic in `E`. -/
theorem IsSubanalyticOn.preimage_of_isBounded_image [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} {t : Set F} (hf : IsSubanalyticOn f s) (ht : IsSubanalytic t)
    (hb : Bornology.IsBounded (f '' s)) : IsSubanalytic (s ∩ f ⁻¹' t) := by
  let Γ : Set (E × F) := s.graphOn f ∩ (Set.univ ×ˢ t)
  have hfst : s ∩ f ⁻¹' t = Prod.fst '' Γ := by
    ext x; constructor
    · rintro ⟨hx, hfx⟩; exact ⟨(x, f x), ⟨mem_graphOn.2 ⟨hx, rfl⟩, mem_univ _, hfx⟩, rfl⟩
    · rintro ⟨⟨x', y⟩, ⟨hmem, _, hy⟩, heq⟩
      dsimp only at heq; subst heq; simp only [mem_graphOn] at hmem
      exact ⟨hmem.1, by simpa [mem_preimage, hmem.2] using hy⟩
  have hsnd : Prod.snd '' Γ ⊆ f '' s := by
    rintro y ⟨⟨x, _⟩, ⟨hmem, _⟩, rfl⟩
    exact ⟨x, (mem_graphOn.1 hmem).1, (mem_graphOn.1 hmem).2⟩
  rw [hfst]
  exact (hf.isSubanalytic_graphOn.inter (isSubanalytic_univ.prod ht)).fst_image_of_isBounded_snd
    (hb.subset hsnd)

/-- If `F` is finite-dimensional, `f : E → F` is subanalytic on `s` with bounded image `f '' s`
mapping `s` into `t`, and `g : F → G` is subanalytic on `t`, then `g ∘ f` is subanalytic on `s`. -/
theorem IsSubanalyticOn.comp_of_isBounded_image [FiniteDimensional ℝ F]
    {f : E → F} {g : F → G} {s : Set E} {t : Set F}
    (hf : IsSubanalyticOn f s) (hg : IsSubanalyticOn g t)
    (hst : MapsTo f s t) (hb : Bornology.IsBounded (f '' s)) :
    IsSubanalyticOn (g ∘ f) s := by
  refine ⟨hf.isSubanalytic_domain, ?_⟩
  let L₁ : (E × G) × F →L[ℝ] E × F :=
    ((ContinuousLinearMap.fst ℝ E G).comp (ContinuousLinearMap.fst ℝ (E × G) F)).prod
      (ContinuousLinearMap.snd ℝ (E × G) F)
  let L₂ : (E × G) × F →L[ℝ] F × G :=
    (ContinuousLinearMap.snd ℝ (E × G) F).prod
      ((ContinuousLinearMap.snd ℝ E G).comp (ContinuousLinearMap.fst ℝ (E × G) F))
  let Γ : Set ((E × G) × F) := L₁ ⁻¹' s.graphOn f ∩ L₂ ⁻¹' t.graphOn g
  have hfst : s.graphOn (g ∘ f) = Prod.fst '' Γ := by
    ext ⟨x, z⟩
    simp only [Γ, L₁, L₂, mem_graphOn, mem_image, mem_inter_iff, mem_preimage,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply]
    constructor
    · rintro ⟨hx, hgfx⟩; exact ⟨((x, z), f x), ⟨⟨hx, rfl⟩, ⟨hst hx, hgfx⟩⟩, rfl⟩
    · rintro ⟨⟨⟨x', z'⟩, y⟩, ⟨⟨hx, hfx⟩, ⟨_, hgy⟩⟩, heq⟩
      dsimp only at heq hx hfx hgy; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hx, hfx.symm ▸ hgy⟩
  have hsnd : Prod.snd '' Γ ⊆ f '' s := by
    rintro y ⟨⟨⟨x, _⟩, _⟩, ⟨hmem, _⟩, rfl⟩
    simp only [L₁, mem_preimage, mem_graphOn, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at hmem
    exact ⟨x, hmem.1, hmem.2⟩
  rw [hfst]
  exact ((ContinuousLinearMap.isSubanalytic_preimage L₁ hf.isSubanalytic_graphOn).inter
    (ContinuousLinearMap.isSubanalytic_preimage L₂
      hg.isSubanalytic_graphOn)).fst_image_of_isBounded_snd (hb.subset hsnd)

end SubanalyticMaps

end Subanalytic

end PaperLib
