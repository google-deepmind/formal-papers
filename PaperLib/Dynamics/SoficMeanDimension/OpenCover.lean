module

public import PaperLib.Dynamics.SoficMeanDimension.AmenableUpperBound
public import PaperLib.Topology.Dimension.CoverAlgebra

/-!
# Open-Cover Formulation of Sofic Mean Dimension and Essential Cube Cover

This module develops Hanfeng Li's open-cover formulation of sofic mean dimension via reduced
cover order `Topology.coverMinOrder` of restricted product covers on `Dynamics.soficMapSet`,
establishes its exact coincidence `Dynamics.soficOpenCoverMeanDim_eq_soficMeanDim` with the
width-dimension definition `Dynamics.soficMeanDim` on compact spaces, proves coordinate-reindexing
invariance of approximate orbit spaces, and formalizes the essential binary cube cover theorem
$D(\mathcal{V}^m) = m$ (`Topology.coverMinOrder_finsetCoverPow_cubeBinaryCover`) for
$\mathcal{V} = \{[0, 2/3),\, (1/3, 1]\}$ on $[0, 1]^m$.

## Main declarations

- `Dynamics.finsetCoverPow`, `Dynamics.finsetCoverPowRestrict`, `Dynamics.coverMinOrderWithBot`:
  finite power open covers $\mathcal{U}^d$, restrictions to `Y ⊆ (Fin d → X)`, and extended
  reduced cover order in `WithBot ℕ∞`.
- `Dynamics.coverMinOrderWithBot_le_widimWithBot_of_lebesgue`,
  `Dynamics.widimWithBot_le_coverMinOrderWithBot_of_diam_lt`: bidirectional comparison between
  reduced cover order of restricted product covers and Gromov width dimension on compact subsets.
- `Dynamics.soficOpenCoverMeanDimWith`, `Dynamics.soficOpenCoverMeanDim`,
  `Dynamics.soficOpenCoverMeanDimWith_eq_soficMeanDimWith`,
  `Dynamics.soficOpenCoverMeanDim_eq_soficMeanDim`: metric-dependent and intrinsic open-cover sofic
  mean dimension, metric independence, and coincidence with `Dynamics.soficMeanDim`.
- `Dynamics.widimWithBot_soficMapSet_permCongr`: invariance of microspace width dimension under
  permutation conjugation of finite vertex sets.
- `Topology.cubeBinaryCover`, `Topology.coverMinOrder_finsetCoverPow_cubeBinaryCover`: essential
  open cover $\mathcal{V} = \{[0, 2/3),\, (1/3, 1]\}$ of $[0, 1]$ and exact reduced cover order
  $D(\mathcal{V}^m) = m$.

## References

* Xianqiang Li, Zhuowei Liu, *A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the
  Sofic Approximation*, arXiv:2607.21398 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal Topology

namespace Dynamics

section ProductCovers

variable {X : Type*}

/-- The finite $d$-fold product cover $\mathcal{U}^d = \{\prod_{k=0}^{d-1} U_k \mid
\forall k,\, U_k \in \mathcal{U}\}$ on `Fin d → X`. -/
noncomputable def finsetCoverPow (𝒰 : Finset (Set X)) (d : ℕ) : Finset (Set (Fin d → X)) :=
  Topology.finsetCoverInterFin fun k : Fin d ↦
    Topology.finsetCoverPreimage (fun φ : Fin d → X ↦ φ k) 𝒰

theorem finsetCoverPow_def (𝒰 : Finset (Set X)) (d : ℕ) :
    finsetCoverPow 𝒰 d = Topology.finsetCoverInterFin fun k : Fin d ↦
      Topology.finsetCoverPreimage (fun φ : Fin d → X ↦ φ k) 𝒰 := by rfl

@[simp, grind =]
theorem mem_finsetCoverPow_iff {𝒰 : Finset (Set X)} {d : ℕ} {W : Set (Fin d → X)} :
    W ∈ finsetCoverPow 𝒰 d ↔
      ∃ f : Fin d → Set X, (∀ k, f k ∈ 𝒰) ∧
        (⋂ k : Fin d, (fun φ : Fin d → X ↦ φ k) ⁻¹' f k) = W := by
  rw [finsetCoverPow_def, Topology.mem_finsetCoverInterFin_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    choose f hf hfg using fun k ↦ Topology.mem_finsetCoverPreimage_iff.mp (hg k)
    exact ⟨f, hf, Set.iInter_congr hfg⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun k ↦ (fun φ : Fin d → X ↦ φ k) ⁻¹' f k,
      fun k ↦ Topology.mem_finsetCoverPreimage_iff.mpr ⟨f k, hf k, rfl⟩, rfl⟩

theorem mem_finsetCoverPow_iff_pi {𝒰 : Finset (Set X)} {d : ℕ} {W : Set (Fin d → X)} :
    W ∈ finsetCoverPow 𝒰 d ↔
      ∃ f : Fin d → Set X, (∀ k, f k ∈ 𝒰) ∧ Set.univ.pi f = W := by
  rw [mem_finsetCoverPow_iff]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  have heq : (⋂ k : Fin d, (fun φ : Fin d → X ↦ φ k) ⁻¹' f k) = Set.univ.pi f := by
    ext φ; simp
  rw [heq]

theorem isOpen_mem_finsetCoverPow [TopologicalSpace X] {𝒰 : Finset (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) {d : ℕ} {W : Set (Fin d → X)} (hW : W ∈ finsetCoverPow 𝒰 d) :
    IsOpen W := by
  rw [finsetCoverPow_def] at hW
  refine Topology.isOpen_mem_finsetCoverInterFin (fun k _ hV ↦ ?_) hW
  exact Topology.isOpen_mem_finsetCoverPreimage (continuous_apply k) h𝒰 hV

theorem iUnion_finsetCoverPow_eq_univ {𝒰 : Finset (Set X)}
    (h𝒰 : (⋃ U ∈ 𝒰, U) = Set.univ) (d : ℕ) :
    (⋃ W ∈ finsetCoverPow 𝒰 d, W) = Set.univ := by
  rw [finsetCoverPow_def]
  exact Topology.iUnion_finsetCoverInterFin_eq_univ fun k ↦
    Topology.iUnion_finsetCoverPreimage_eq_univ h𝒰

/-- Restriction of the finite product cover `finsetCoverPow 𝒰 d` to a subset
`Y ⊆ (Fin d → X)`. -/
noncomputable def finsetCoverPowRestrict (𝒰 : Finset (Set X)) {d : ℕ} (Y : Set (Fin d → X)) :
    Finset (Set Y) :=
  Topology.finsetCoverPreimage (Subtype.val : Y → Fin d → X) (finsetCoverPow 𝒰 d)

theorem finsetCoverPowRestrict_def (𝒰 : Finset (Set X)) {d : ℕ} (Y : Set (Fin d → X)) :
    finsetCoverPowRestrict 𝒰 Y =
      Topology.finsetCoverPreimage (Subtype.val : Y → Fin d → X) (finsetCoverPow 𝒰 d) := by rfl

@[simp, grind =]
theorem mem_finsetCoverPowRestrict_iff {𝒰 : Finset (Set X)} {d : ℕ} {Y : Set (Fin d → X)}
    {V : Set Y} :
    V ∈ finsetCoverPowRestrict 𝒰 Y ↔
      ∃ f : Fin d → Set X, (∀ k, f k ∈ 𝒰) ∧
        (Subtype.val ⁻¹' ⋂ k : Fin d, (fun φ : Fin d → X ↦ φ k) ⁻¹' f k) = V := by
  rw [finsetCoverPowRestrict_def, Topology.mem_finsetCoverPreimage_iff]
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨f, hf, rfl⟩ := mem_finsetCoverPow_iff.mp hW
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, mem_finsetCoverPow_iff.mpr ⟨f, hf, rfl⟩, rfl⟩

theorem mem_finsetCoverPowRestrict_iff_pi {𝒰 : Finset (Set X)} {d : ℕ} {Y : Set (Fin d → X)}
    {V : Set Y} :
    V ∈ finsetCoverPowRestrict 𝒰 Y ↔
      ∃ f : Fin d → Set X, (∀ k, f k ∈ 𝒰) ∧ {y : Y | ∀ k : Fin d, y.val k ∈ f k} = V := by
  rw [mem_finsetCoverPowRestrict_iff]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  have heq : (Subtype.val ⁻¹' ⋂ k : Fin d, (fun φ : Fin d → X ↦ φ k) ⁻¹' f k) =
      {y : Y | ∀ k : Fin d, y.val k ∈ f k} := by
    ext y; simp
  rw [heq]

theorem isOpen_mem_finsetCoverPowRestrict [TopologicalSpace X] {𝒰 : Finset (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) {d : ℕ} {Y : Set (Fin d → X)} {V : Set Y}
    (hV : V ∈ finsetCoverPowRestrict 𝒰 Y) : IsOpen V := by
  rw [finsetCoverPowRestrict_def] at hV
  exact Topology.isOpen_mem_finsetCoverPreimage continuous_subtypeVal
    (fun _ hW ↦ isOpen_mem_finsetCoverPow h𝒰 hW) hV

theorem iUnion_finsetCoverPowRestrict_eq_univ {𝒰 : Finset (Set X)}
    (h𝒰 : (⋃ U ∈ 𝒰, U) = Set.univ) {d : ℕ} (Y : Set (Fin d → X)) :
    (⋃ V ∈ finsetCoverPowRestrict 𝒰 Y, V) = Set.univ := by
  rw [finsetCoverPowRestrict_def]
  exact Topology.iUnion_finsetCoverPreimage_eq_univ (iUnion_finsetCoverPow_eq_univ h𝒰 d)

theorem finsetCoverPreimage_inclusion_finsetCoverPowRestrict (𝒰 : Finset (Set X)) {d : ℕ}
    {Y₁ Y₂ : Set (Fin d → X)} (hsub : Y₁ ⊆ Y₂) :
    Topology.finsetCoverPreimage (Set.inclusion hsub) (finsetCoverPowRestrict 𝒰 Y₂) =
      finsetCoverPowRestrict 𝒰 Y₁ := by
  rw [finsetCoverPowRestrict_def, finsetCoverPowRestrict_def, ← Topology.finsetCoverPreimage_comp]
  rfl

end ProductCovers

section ExtendedCoverMinOrder

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Extended reduced cover order in `WithBot ℕ∞`, returning `⊥` on empty spaces and
`(Topology.coverMinOrder 𝒰 : WithBot ℕ∞)` on nonempty spaces. -/
noncomputable def coverMinOrderWithBot (𝒰 : Finset (Set Y)) : WithBot ℕ∞ :=
  let := Classical.propDecidable
  if IsEmpty Y then ⊥ else ((Topology.coverMinOrder 𝒰 : ℕ∞) : WithBot ℕ∞)

theorem coverMinOrderWithBot_def (𝒰 : Finset (Set Y)) :
    coverMinOrderWithBot 𝒰 =
      let := Classical.propDecidable
      if IsEmpty Y then ⊥ else ((Topology.coverMinOrder 𝒰 : ℕ∞) : WithBot ℕ∞) := by rfl

@[simp, grind =]
theorem coverMinOrderWithBot_of_isEmpty [IsEmpty Y] (𝒰 : Finset (Set Y)) :
    coverMinOrderWithBot 𝒰 = ⊥ := by
  classical simp [coverMinOrderWithBot_def, ‹IsEmpty Y›]

@[simp, grind =]
theorem coverMinOrderWithBot_eq_coe [Nonempty Y] (𝒰 : Finset (Set Y)) :
    coverMinOrderWithBot 𝒰 = ((Topology.coverMinOrder 𝒰 : ℕ∞) : WithBot ℕ∞) := by
  classical simp [coverMinOrderWithBot_def]

theorem coverMinOrderWithBot_mono_refinement {𝒰 𝒱 : Finset (Set Y)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    (href : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V) :
    coverMinOrderWithBot 𝒱 ≤ coverMinOrderWithBot 𝒰 := by
  rcases isEmpty_or_nonempty Y with _ | _
  · simp
  · rw [coverMinOrderWithBot_eq_coe, coverMinOrderWithBot_eq_coe, WithBot.coe_le_coe, Nat.cast_le]
    exact Topology.coverMinOrder_mono_refinement h𝒰_open h𝒰_cov href

theorem coverMinOrderWithBot_finsetCoverPreimage_le {f : Z → Y} (hf : Continuous f)
    {β : Finset (Set Y)} (hβ_open : ∀ V ∈ β, IsOpen V) (hβ_cov : (⋃ V ∈ β, V) = Set.univ) :
    coverMinOrderWithBot (Topology.finsetCoverPreimage f β) ≤ coverMinOrderWithBot β := by
  rcases isEmpty_or_nonempty Z with _ | hZ
  · simp
  · have : Nonempty Y := Nonempty.map f hZ
    rw [coverMinOrderWithBot_eq_coe, coverMinOrderWithBot_eq_coe, WithBot.coe_le_coe, Nat.cast_le]
    exact Topology.coverMinOrder_finsetCoverPreimage_le hf hβ_open hβ_cov

theorem coverMinOrderWithBot_finsetCoverPowRestrict_mono {X : Type*} [TopologicalSpace X]
    {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    {d : ℕ} {Y₁ Y₂ : Set (Fin d → X)} (hsub : Y₁ ⊆ Y₂) :
    coverMinOrderWithBot (finsetCoverPowRestrict 𝒰 Y₁) ≤
      coverMinOrderWithBot (finsetCoverPowRestrict 𝒰 Y₂) := by
  rw [← finsetCoverPreimage_inclusion_finsetCoverPowRestrict 𝒰 hsub]
  exact coverMinOrderWithBot_finsetCoverPreimage_le (continuous_inclusion hsub)
    (fun _ hV ↦ isOpen_mem_finsetCoverPowRestrict h𝒰_open hV)
    (iUnion_finsetCoverPowRestrict_eq_univ h𝒰_cov Y₂)

end ExtendedCoverMinOrder

section WidimComparison

/-- If $\varepsilon > 0$ satisfies the Lebesgue-number property for a finite open cover
$\mathcal{U}$ of a space $X$ with respect to $\rho$, then for every $d \in \mathbb{N}$
and every compact subset $Y \subseteq X^d$,
$D(\mathcal{U}^d|_Y) \le \mathrm{Widim}_\varepsilon(Y, \rho_\infty)$. -/
theorem coverMinOrderWithBot_le_widimWithBot_of_lebesgue {X : Type*} [TopologicalSpace X]
    {ρ : X → X → ℝ} {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    {ε : ℝ} (_hε : 0 < ε) (hleb : ∀ x : X, ∃ U ∈ 𝒰, ∀ y : X, ρ y x < ε → y ∈ U)
    {d : ℕ} {Y : Set (Fin d → X)} (hY : IsCompact Y) :
    coverMinOrderWithBot (finsetCoverPowRestrict 𝒰 Y) ≤
      widimWithBot (fun a b : Y ↦ prodDistInfty ρ a.val b.val) ε := by
  rcases isEmpty_or_nonempty Y with _ | _
  · simp
  · rw [coverMinOrderWithBot_eq_coe, widimWithBot_eq_coe, WithBot.coe_le_coe]
    have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : Subsingleton Y :=
        ⟨fun a b ↦ Subtype.ext (funext fun k ↦ Fin.elim0 k)⟩
      have hle0 : Topology.coverMinOrder (finsetCoverPowRestrict 𝒰 Y) ≤ 0 :=
        Topology.coverMinOrder_le_of_hasCoveringDimLE
          (hasCoveringDimLE_zero_of_subsingleton Y)
          (fun _ hV ↦ isOpen_mem_finsetCoverPowRestrict h𝒰_open hV)
          (iUnion_finsetCoverPowRestrict_eq_univ h𝒰_cov Y)
      rw [Nat.eq_zero_of_le_zero hle0, Nat.cast_zero]
      exact zero_le
    · refine le_sInf ?_
      rintro m ⟨P, tP, cP, mP, neP, f, hf, hm⟩
      let _ := tP
      let _ := cP
      let _ := mP
      rcases eq_or_ne m ⊤ with rfl | hm_top
      · exact le_top
      · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hm_top
        have hP_dim : HasCoveringDimLE P k := coveringDim_le_iff.mp hm
        have hf_compat : Topology.IsCoverCompatible f (finsetCoverPowRestrict 𝒰 Y) := by
          refine Topology.IsCoverCompatible.of_fiber_preimage hf.continuous
            (fun _ hV ↦ isOpen_mem_finsetCoverPowRestrict h𝒰_open hV) ?_
          rintro p ⟨y₀, rfl⟩
          choose U hU_mem hU_sub using fun j : Fin d ↦ hleb (y₀.val j)
          refine ⟨Subtype.val ⁻¹' ⋂ j : Fin d, (fun φ : Fin d → X ↦ φ j) ⁻¹' U j,
            mem_finsetCoverPowRestrict_iff.mpr ⟨U, hU_mem, rfl⟩, fun y hy ↦ ?_⟩
          have hdist : prodDistInfty ρ y.val y₀.val < ε := hf.lt_of_eq hy
          rw [prodDistInfty_lt_iff hd] at hdist
          simp only [Set.mem_preimage, Set.mem_iInter]
          intro j
          exact hU_sub j (y.val j) (hdist j)
        have hle_k := Topology.coverMinOrder_le_of_isCoverCompatible hP_dim hf_compat
        exact Nat.cast_le.mpr hle_k

/-- If every member of a finite open cover $\mathcal{U}$ of $X$ has $\rho$-diameter strictly less
than $\varepsilon$ with respect to a compatible metric $\rho$, then for every $d \in \mathbb{N}$
and every compact subset $Y \subseteq X^d$,
$\mathrm{Widim}_\varepsilon(Y, \rho_\infty) \le D(\mathcal{U}^d|_Y)$. -/
theorem widimWithBot_le_coverMinOrderWithBot_of_diam_lt {X : Type*} [TopologicalSpace X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    {ε : ℝ} (hε : 0 < ε) (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, ρ x y < ε)
    {d : ℕ} {Y : Set (Fin d → X)} (hY : IsCompact Y) :
    widimWithBot (fun a b : Y ↦ prodDistInfty ρ a.val b.val) ε ≤
      coverMinOrderWithBot (finsetCoverPowRestrict 𝒰 Y) := by
  rcases isEmpty_or_nonempty Y with _ | _
  · simp
  · rw [widimWithBot_eq_coe, coverMinOrderWithBot_eq_coe, WithBot.coe_le_coe]
    have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : widimWith (fun a b : Y ↦ prodDistInfty ρ a.val b.val) ε ≤ (0 : ℕ∞) := by
        rw [widimWith_def]
        exact sInf_le ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
          fun _ ↦ PUnit.unit, ⟨continuous_const, fun _ _ _ ↦ by simpa using hε⟩,
          coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton PUnit)⟩
      exact h0.trans zero_le
    · let k := Topology.coverMinOrder (finsetCoverPowRestrict 𝒰 Y)
      have hres_open : ∀ V ∈ finsetCoverPowRestrict 𝒰 Y, IsOpen V :=
        fun _ hV ↦ isOpen_mem_finsetCoverPowRestrict h𝒰_open hV
      have hres_cov : (⋃ V ∈ finsetCoverPowRestrict 𝒰 Y, V) = Set.univ :=
        iUnion_finsetCoverPowRestrict_eq_univ h𝒰_cov Y
      obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ :=
        (Topology.coverMinOrder_le_iff hres_open hres_cov (n := k)).mp le_rfl
      let eqv := 𝒱.equivFin
      let V : Fin 𝒱.card → Set Y := fun j ↦ (eqv.symm j).val
      have hVo : ∀ j, IsOpen (V j) := fun j ↦ h𝒱_open _ (eqv.symm j).property
      have hVc : (⋃ j, V j) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.mp (h𝒱_cov ▸ Set.mem_univ y)
        exact Set.mem_iUnion.mpr ⟨eqv ⟨W, hW⟩, by simpa [V] using hyW⟩
      have hVmult : ∀ y : Y, {j : Fin 𝒱.card | y ∈ V j}.ncard ≤ k + 1 := fun y ↦ by
        have hinj : Function.Injective fun j : Fin 𝒱.card ↦ (eqv.symm j).val :=
          Subtype.val_injective.comp eqv.symm.injective
        rw [← Set.ncard_image_of_injective _ hinj]
        have hsub : (fun j : Fin 𝒱.card ↦ (eqv.symm j).val) '' {j : Fin 𝒱.card | y ∈ V j} ⊆
            {W : Set Y | W ∈ 𝒱 ∧ y ∈ W} := by
          rintro W ⟨j, hj, rfl⟩
          exact ⟨(eqv.symm j).property, hj⟩
        have hfin : {W : Set Y | W ∈ 𝒱 ∧ y ∈ W}.Finite :=
          𝒱.finite_toSet.subset fun _ hW ↦ hW.1
        exact (Set.ncard_le_ncard hsub hfin).trans (coverOrder_le_iff.mp h𝒱_ord y)
      have hVmesh : ∀ j, ∀ a ∈ V j, ∀ b ∈ V j, prodDistInfty ρ a.val b.val < ε := by
        intro j a ha b hb
        obtain ⟨W, hW, hVW⟩ := h𝒱_ref (V j) (eqv.symm j).property
        obtain ⟨f, hf, hW_eq⟩ := mem_finsetCoverPowRestrict_iff.mp hW
        have haW : a ∈ W := hVW ha
        have hbW : b ∈ W := hVW hb
        rw [← hW_eq, Set.mem_preimage, Set.mem_iInter] at haW hbW
        rw [prodDistInfty_lt_iff hd]
        intro m
        exact hdiam (f m) (hf m) (a.val m) (haW m) (b.val m) (hbW m)
      have hcompatY : TopologicalSpace.IsCompatibleMetric
          (fun a b : Y ↦ prodDistInfty ρ a.val b.val) :=
        (hρ.prodDistInfty hd).comap Topology.IsEmbedding.subtypeVal
      exact (widimWith_le_nat_iff_exists_isOpen_cover hcompatY).mpr
        ⟨𝒱.card, V, hVo, hVc, hVmult, hVmesh⟩

end WidimComparison

section SoficOpenCoverMeanDim

/-- Metric-dependent open-cover sofic mean dimension
$\sup_{\mathcal{U}} \inf_{F, \delta > 0} \limsup_{i \to \infty} D(\mathcal{U}^{d_i}|_Y) / d_i$
in `WithBot ℝ≥0∞`. -/
noncomputable def soficOpenCoverMeanDimWith (G : Type*) {X : Type*} [SMul G X]
    [TopologicalSpace X] (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i)))
    (ρ : X → X → ℝ) : WithBot ℝ≥0∞ :=
  ⨆ (𝒰 : {𝒰 : Finset (Set X) // (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ}),
    ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
      Filter.limsup (fun i ↦ divNatWithBot
        (coverMinOrderWithBot (finsetCoverPowRestrict 𝒰.val (soficMapSet G ρ F δ.val (σ i))))
        (d i)) atTop

theorem soficOpenCoverMeanDimWith_def (G : Type*) {X : Type*} [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) :
    soficOpenCoverMeanDimWith G d σ ρ =
      ⨆ (𝒰 : {𝒰 : Finset (Set X) // (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ}),
        ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
          Filter.limsup (fun i ↦ divNatWithBot
            (coverMinOrderWithBot (finsetCoverPowRestrict 𝒰.val (soficMapSet G ρ F δ.val (σ i))))
            (d i)) atTop := by rfl

private lemma exists_finset_open_cover_diam_lt_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, ρ x y < ε := by
  classical
  let B : X → Set X := fun x ↦ {y : X | ρ y x < ε / 3}
  have hB_open : ∀ x : X, IsOpen (B x) := fun x ↦ by
    rw [hρ.isOpen_iff]
    intro y hy
    change ρ y x < ε / 3 at hy
    refine ⟨ε / 3 - ρ y x, sub_pos.mpr hy, fun z hz ↦ ?_⟩
    change ρ z y < ε / 3 - ρ y x at hz
    change ρ z x < ε / 3
    linarith [hρ.dist_triangle z y x]
  have hB_cov : Set.univ ⊆ ⋃ x : X, B x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by change ρ x x < ε / 3; rw [hρ.dist_self]; positivity⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover B hB_open hB_cov
  refine ⟨S.image B, ?_, ?_, ?_⟩
  · rintro U hU
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    exact hB_open x
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
    exact Set.mem_iUnion₂.mpr ⟨B x, Finset.mem_image_of_mem B hxS, hyx⟩
  · rintro U hU x hx y hy
    rcases Finset.mem_image.mp hU with ⟨z, _, rfl⟩
    have hxz : ρ x z < ε / 3 := hx
    have hyz : ρ y z < ε / 3 := hy
    have hzy : ρ z y < ε / 3 := by rwa [hρ.dist_comm]
    linarith [hρ.dist_triangle x z y]

/-- On any compact space `X` with continuous `G`-action and compatible metric `ρ`,
`Dynamics.soficOpenCoverMeanDimWith G d σ ρ = Dynamics.soficMeanDimWith G d σ ρ`. -/
theorem soficOpenCoverMeanDimWith_eq_soficMeanDimWith (G : Type*) {X : Type*} [SMul G X]
    [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i)))
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    soficOpenCoverMeanDimWith G d σ ρ = soficMeanDimWith G d σ ρ := by
  refine le_antisymm ?_ ?_
  · rw [soficOpenCoverMeanDimWith_def, soficMeanDimWith_def]
    refine iSup_le fun 𝒰 ↦ ?_
    obtain ⟨ε, hε, hleb⟩ :
        ∃ ε > 0, ∀ x : X, ∃ U ∈ 𝒰.val, ∀ y : X, ρ y x < ε → y ∈ U := by
      rcases isEmpty_or_nonempty X with _ | _
      · exact ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩
      · exact exists_lebesgue_number_finset_cover hρ 𝒰.property.1 𝒰.property.2
    refine le_trans (iInf₂_mono fun F δ ↦ Filter.limsup_le_limsup (Eventually.of_forall fun i ↦
      divNatWithBot_mono_left (coverMinOrderWithBot_le_widimWithBot_of_lebesgue
        𝒰.property.1 𝒰.property.2 hε hleb (isCompact_soficMapSet G hρ F δ.val (σ i))) (d i))) ?_
    exact le_iSup (fun e : {e : ℝ // 0 < e} ↦ ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
      Filter.limsup (fun i ↦ divNatWithBot
        (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.val
            (σ i)) ↦ prodDistInfty ρ a.val b.val) e.val)
        (d i)) atTop) ⟨ε, hε⟩
  · rw [soficMeanDimWith_def, soficOpenCoverMeanDimWith_def]
    refine iSup_le fun ε ↦ ?_
    obtain ⟨𝒰, h𝒰o, h𝒰c, hdiam⟩ := exists_finset_open_cover_diam_lt_of_compact hρ ε.property
    refine le_trans (iInf₂_mono fun F δ ↦ Filter.limsup_le_limsup (Eventually.of_forall fun i ↦
      divNatWithBot_mono_left (widimWithBot_le_coverMinOrderWithBot_of_diam_lt
        hρ h𝒰o h𝒰c ε.property hdiam (isCompact_soficMapSet G hρ F δ.val (σ i))) (d i))) ?_
    exact le_iSup (fun V : {V : Finset (Set X) // (∀ U ∈ V, IsOpen U) ∧ (⋃ U ∈ V, U) = Set.univ} ↦
      ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
        Filter.limsup (fun i ↦ divNatWithBot
          (coverMinOrderWithBot (finsetCoverPowRestrict V.val (soficMapSet G ρ F δ.val (σ i))))
          (d i)) atTop) ⟨𝒰, h𝒰o, h𝒰c⟩

/-- Metric independence of `Dynamics.soficOpenCoverMeanDimWith` on compact spaces. -/
theorem soficOpenCoverMeanDimWith_congr (G : Type*) {X : Type*} [SMul G X] [TopologicalSpace X]
    [CompactSpace X] [ContinuousConstSMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i)))
    {ρ₁ ρ₂ : X → X → ℝ} (hρ₁ : TopologicalSpace.IsCompatibleMetric ρ₁)
    (hρ₂ : TopologicalSpace.IsCompatibleMetric ρ₂) :
    soficOpenCoverMeanDimWith G d σ ρ₁ = soficOpenCoverMeanDimWith G d σ ρ₂ := by
  rw [soficOpenCoverMeanDimWith_eq_soficMeanDimWith G d σ hρ₁,
    soficOpenCoverMeanDimWith_eq_soficMeanDimWith G d σ hρ₂]
  exact soficMeanDimWith_congr hρ₁ hρ₂

/-- Intrinsic open-cover sofic mean dimension in `WithBot ℝ≥0∞`, defined using a compatible metric
when one exists and `⊥` otherwise. -/
noncomputable def soficOpenCoverMeanDim (G X : Type*) [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) : WithBot ℝ≥0∞ :=
  let := Classical.propDecidable
  if h : ∃ ρ : X → X → ℝ, TopologicalSpace.IsCompatibleMetric ρ then
    soficOpenCoverMeanDimWith G d σ h.choose
  else ⊥

theorem soficOpenCoverMeanDim_def (G X : Type*) [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    soficOpenCoverMeanDim G X d σ =
      let := Classical.propDecidable
      if h : ∃ ρ : X → X → ℝ, TopologicalSpace.IsCompatibleMetric ρ then
        soficOpenCoverMeanDimWith G d σ h.choose
      else ⊥ := by rfl

theorem soficOpenCoverMeanDim_eq_soficOpenCoverMeanDimWith (G : Type*) {X : Type*} [SMul G X]
    [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i)))
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    soficOpenCoverMeanDim G X d σ = soficOpenCoverMeanDimWith G d σ ρ := by
  classical
  rw [soficOpenCoverMeanDim_def]; split_ifs with hex
  · exact soficOpenCoverMeanDimWith_congr G d σ hex.choose_spec hρ
  · exact (hex ⟨ρ, hρ⟩).elim

/-- **Equivalence of open-cover and Gromov-width definitions of sofic mean dimension**:
on every compact topological space `X` with continuous `G`-action,
`Dynamics.soficOpenCoverMeanDim G X d σ = Dynamics.soficMeanDim G X d σ`. -/
theorem soficOpenCoverMeanDim_eq_soficMeanDim (G X : Type*) [SMul G X] [TopologicalSpace X]
    [CompactSpace X] [ContinuousConstSMul G X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    soficOpenCoverMeanDim G X d σ = soficMeanDim G X d σ := by
  classical
  rw [soficOpenCoverMeanDim_def, soficMeanDim_def]
  split_ifs with hex
  · exact soficOpenCoverMeanDimWith_eq_soficMeanDimWith G d σ hex.choose_spec
  · rfl

end SoficOpenCoverMeanDim

section PermConjugation

/-- Coordinate-reindexing invariance of `Dynamics.widimWithBot` on `Dynamics.soficMapSet` under
conjugating `σ` by a permutation `τ : Equiv.Perm (Fin d)`. -/
theorem widimWithBot_soficMapSet_permCongr (G : Type*) {X : Type*} [SMul G X]
    [TopologicalSpace X] {ρ : X → X → ℝ} (F : Finset G) (δ ε : ℝ) {d : ℕ}
    (σ : G → Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin d)) :
    widimWithBot
        (fun a b : ↥(soficMapSet G ρ F δ (fun g ↦ Equiv.permCongr τ (σ g))) ↦
          prodDistInfty ρ a.val b.val) ε =
      widimWithBot (fun a b : ↥(soficMapSet G ρ F δ σ) ↦ prodDistInfty ρ a.val b.val) ε := by
  let toFun : (Fin d → X) → (Fin d → X) := fun φ ↦ φ ∘ τ.symm
  let invFun : (Fin d → X) → (Fin d → X) := fun ψ ↦ ψ ∘ τ
  have hto_cont : Continuous toFun := continuous_pi fun k ↦ continuous_apply (τ.symm k)
  have hinv_cont : Continuous invFun := continuous_pi fun k ↦ continuous_apply (τ k)
  have hmem_to : ∀ φ ∈ soficMapSet G ρ F δ σ,
      toFun φ ∈ soficMapSet G ρ F δ (fun g ↦ Equiv.permCongr τ (σ g)) := by
    intro φ hφ s hs
    have hcomp : (toFun φ ∘ Equiv.permCongr τ (σ s)) = (φ ∘ σ s) ∘ τ.symm := by
      ext k; simp [toFun]
    have hsmul : (fun k ↦ s • toFun φ k) = (fun k ↦ s • φ k) ∘ τ.symm := rfl
    rw [hcomp, hsmul, prodDistL2_comp_perm]
    exact hφ s hs
  have hmem_inv : ∀ ψ ∈ soficMapSet G ρ F δ (fun g ↦ Equiv.permCongr τ (σ g)),
      invFun ψ ∈ soficMapSet G ρ F δ σ := by
    intro ψ hψ s hs
    have hcomp : (invFun ψ ∘ σ s) = (ψ ∘ Equiv.permCongr τ (σ s)) ∘ τ := by
      ext k; simp [invFun]
    have hsmul : (fun k ↦ s • invFun ψ k) = (fun k ↦ s • ψ k) ∘ τ := rfl
    rw [hcomp, hsmul, prodDistL2_comp_perm]
    exact hψ s hs
  let f₁ : ↥(soficMapSet G ρ F δ σ) →
      ↥(soficMapSet G ρ F δ (fun g ↦ Equiv.permCongr τ (σ g))) :=
    fun a ↦ ⟨toFun a.val, hmem_to a.val a.property⟩
  let f₂ : ↥(soficMapSet G ρ F δ (fun g ↦ Equiv.permCongr τ (σ g))) →
      ↥(soficMapSet G ρ F δ σ) :=
    fun b ↦ ⟨invFun b.val, hmem_inv b.val b.property⟩
  have hf₁_cont : Continuous f₁ := (hto_cont.comp continuous_subtypeVal).subtype_mk _
  have hf₂_cont : Continuous f₂ := (hinv_cont.comp continuous_subtypeVal).subtype_mk _
  refine le_antisymm ?_ ?_
  · refine widimWithBot_le_of_distanceIncreasing hf₂_cont fun a b ↦ ?_
    change prodDistInfty ρ a.val b.val ≤ prodDistInfty ρ (a.val ∘ τ) (b.val ∘ τ)
    rw [prodDistInfty_comp_perm]
  · refine widimWithBot_le_of_distanceIncreasing hf₁_cont fun a b ↦ ?_
    change prodDistInfty ρ a.val b.val ≤ prodDistInfty ρ (a.val ∘ τ.symm) (b.val ∘ τ.symm)
    rw [prodDistInfty_comp_perm]

end PermConjugation

end Dynamics

namespace Topology

section CubeBinaryCover

private noncomputable def unitIntervalLower : Set (Set.Icc (0 : ℝ) 1) :=
  {x : Set.Icc (0 : ℝ) 1 | x.val < 2 / 3}

private noncomputable def unitIntervalUpper : Set (Set.Icc (0 : ℝ) 1) :=
  {x : Set.Icc (0 : ℝ) 1 | 1 / 3 < x.val}

/-- The standard two-element open cover $\{[0, 2/3),\, (1/3, 1]\}$ of the unit interval $[0, 1]$. -/
noncomputable def cubeBinaryCover : Finset (Set (Set.Icc (0 : ℝ) 1)) :=
  let := Classical.decEq (Set (Set.Icc (0 : ℝ) 1))
  {{x : Set.Icc (0 : ℝ) 1 | x.val < 2 / 3}, {x : Set.Icc (0 : ℝ) 1 | 1 / 3 < x.val}}

theorem cubeBinaryCover_def :
    cubeBinaryCover =
      let := Classical.decEq (Set (Set.Icc (0 : ℝ) 1))
      {{x : Set.Icc (0 : ℝ) 1 | x.val < 2 / 3}, {x : Set.Icc (0 : ℝ) 1 | 1 / 3 < x.val}} := by rfl

@[simp, grind =]
theorem mem_cubeBinaryCover_iff {U : Set (Set.Icc (0 : ℝ) 1)} :
    U ∈ cubeBinaryCover ↔
      U = {x : Set.Icc (0 : ℝ) 1 | x.val < 2 / 3} ∨
        U = {x : Set.Icc (0 : ℝ) 1 | 1 / 3 < x.val} := by
  classical simp [cubeBinaryCover_def]

theorem isOpen_mem_cubeBinaryCover {U : Set (Set.Icc (0 : ℝ) 1)} (hU : U ∈ cubeBinaryCover) :
    IsOpen U := by
  rcases mem_cubeBinaryCover_iff.mp hU with rfl | rfl
  · exact isOpen_Iio.preimage continuous_subtypeVal
  · exact isOpen_Ioi.preimage continuous_subtypeVal

theorem iUnion_cubeBinaryCover_eq_univ : (⋃ U ∈ cubeBinaryCover, U) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases hx : x.val < 2 / 3
  · exact Set.mem_iUnion₂.mpr ⟨_, mem_cubeBinaryCover_iff.mpr (Or.inl rfl), hx⟩
  · refine Set.mem_iUnion₂.mpr ⟨_, mem_cubeBinaryCover_iff.mpr (Or.inr rfl), ?_⟩
    change (1 / 3 : ℝ) < x.val
    linarith

private noncomputable def piUnitIntervalHomeomorph (m : ℕ) :
    (Fin m → Set.Icc (0 : ℝ) 1) ≃ₜ Set.Icc (0 : Fin m → ℝ) 1 where
  toFun x := ⟨fun j ↦ (x j).val, fun j ↦ (x j).property.1, fun j ↦ (x j).property.2⟩
  invFun y j := ⟨y.val j, y.property.1 j, y.property.2 j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun j ↦ continuous_subtypeVal.comp (continuous_apply j)).subtype_mk _
  continuous_invFun :=
    continuous_pi fun j ↦ ((continuous_apply j).comp continuous_subtypeVal).subtype_mk _

private lemma dist_piUnitInterval_lt_of_mem_finsetCoverPow {m : ℕ}
    {W : Set (Fin m → Set.Icc (0 : ℝ) 1)} (hW : W ∈ Dynamics.finsetCoverPow cubeBinaryCover m)
    {x y : Fin m → Set.Icc (0 : ℝ) 1} (hx : x ∈ W) (hy : y ∈ W) :
    dist x y < 2 / 3 := by
  obtain ⟨f, hf, hW_eq⟩ := Dynamics.mem_finsetCoverPow_iff.mp hW
  rw [← hW_eq, Set.mem_iInter] at hx hy
  rw [dist_pi_lt_iff (by norm_num : (0 : ℝ) < 2 / 3)]
  intro j
  have hxj : x j ∈ f j := hx j
  have hyj : y j ∈ f j := hy j
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  rcases mem_cubeBinaryCover_iff.mp (hf j) with hU | hU
  · rw [hU] at hxj hyj
    change (x j).val < 2 / 3 at hxj
    change (y j).val < 2 / 3 at hyj
    constructor <;> linarith [(x j).property.1, (y j).property.1]
  · rw [hU] at hxj hyj
    change (1 / 3 : ℝ) < (x j).val at hxj
    change (1 / 3 : ℝ) < (y j).val at hyj
    constructor <;> linarith [(x j).property.2, (y j).property.2]

/-- **Essential cube cover theorem**: for $\mathcal{V} = \{[0, 2/3),\, (1/3, 1]\}$ on $[0, 1]$ and
every $m \in \mathbb{N}$, $D(\mathcal{V}^m) = m$. -/
theorem coverMinOrder_finsetCoverPow_cubeBinaryCover (m : ℕ) :
    coverMinOrder (Dynamics.finsetCoverPow cubeBinaryCover m) = m := by
  have hcov_open : ∀ W ∈ Dynamics.finsetCoverPow cubeBinaryCover m, IsOpen W :=
    fun _ hW ↦ Dynamics.isOpen_mem_finsetCoverPow (fun _ ↦ isOpen_mem_cubeBinaryCover) hW
  have hcov_univ : (⋃ W ∈ Dynamics.finsetCoverPow cubeBinaryCover m, W) = Set.univ :=
    Dynamics.iUnion_finsetCoverPow_eq_univ iUnion_cubeBinaryCover_eq_univ m
  have hdim_cube : HasCoveringDimLE (Fin m → Set.Icc (0 : ℝ) 1) m :=
    ((piUnitIntervalHomeomorph m).hasCoveringDimLE m).mpr (hasCoveringDimLE_unitCube_pi m)
  have hle : coverMinOrder (Dynamics.finsetCoverPow cubeBinaryCover m) ≤ m :=
    coverMinOrder_le_of_hasCoveringDimLE hdim_cube hcov_open hcov_univ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.eq_zero_of_le_zero hle
  · refine le_antisymm hle ?_
    let k := coverMinOrder (Dynamics.finsetCoverPow cubeBinaryCover m)
    obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ :=
      (coverMinOrder_le_iff hcov_open hcov_univ (n := k)).mp le_rfl
    let eqv := 𝒱.equivFin
    let V : Fin 𝒱.card → Set (Fin m → Set.Icc (0 : ℝ) 1) := fun j ↦ (eqv.symm j).val
    have hVo : ∀ j, IsOpen (V j) := fun j ↦ h𝒱_open _ (eqv.symm j).property
    have hVc : (⋃ j, V j) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (h𝒱_cov ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨eqv ⟨A, hA⟩, by simpa [V] using hxA⟩
    have hVmult : ∀ x, {j : Fin 𝒱.card | x ∈ V j}.ncard ≤ k + 1 := fun x ↦ by
      have hinj : Function.Injective fun j : Fin 𝒱.card ↦ (eqv.symm j).val :=
        Subtype.val_injective.comp eqv.symm.injective
      rw [← Set.ncard_image_of_injective _ hinj]
      have hsub : (fun j : Fin 𝒱.card ↦ (eqv.symm j).val) '' {j : Fin 𝒱.card | x ∈ V j} ⊆
          {A | A ∈ 𝒱 ∧ x ∈ A} := by
        rintro A ⟨j, hj, rfl⟩
        exact ⟨(eqv.symm j).property, hj⟩
      have hfin : {A | A ∈ 𝒱 ∧ x ∈ A}.Finite := 𝒱.finite_toSet.subset fun _ hA ↦ hA.1
      exact (Set.ncard_le_ncard hsub hfin).trans (Dynamics.coverOrder_le_iff.mp h𝒱_ord x)
    have hVmesh : ∀ j, ∀ x ∈ V j, ∀ y ∈ V j, dist x y < 2 / 3 := by
      intro j x hx y hy
      obtain ⟨W, hW, hVW⟩ := h𝒱_ref (V j) (eqv.symm j).property
      exact dist_piUnitInterval_lt_of_mem_finsetCoverPow hW (hVW hx) (hVW hy)
    have hwidim_le : Metric.widim (2 / 3) (Fin m → Set.Icc (0 : ℝ) 1) ≤ (k : ℕ∞) :=
      Metric.widim_le_nat_iff_exists_isOpen_cover.mpr ⟨𝒱.card, V, hVo, hVc, hVmult, hVmesh⟩
    have hwidim_eq : Metric.widim (2 / 3) (Fin m → Set.Icc (0 : ℝ) 1) = (m : ℕ∞) :=
      Metric.widim_pi_Icc_const (by norm_num : (0 : ℝ) < 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1) m
    rw [hwidim_eq] at hwidim_le
    exact Nat.cast_le.mp hwidim_le

/-- Nontrivial sharpness witness on $[0, 1]^2$: the trivial cover `{Set.univ}` has reduced cover
order `0`, whereas `Dynamics.finsetCoverPow cubeBinaryCover 2` attains `2`. -/
theorem coverMinOrder_univ_cube_lt_cubeBinaryCover :
    coverMinOrder ({Set.univ} : Finset (Set (Fin 2 → Set.Icc (0 : ℝ) 1))) <
      coverMinOrder (Dynamics.finsetCoverPow cubeBinaryCover 2) := by
  have h0 : coverMinOrder ({Set.univ} : Finset (Set (Fin 2 → Set.Icc (0 : ℝ) 1))) = 0 := by
    have hle : coverMinOrder ({Set.univ} : Finset (Set (Fin 2 → Set.Icc (0 : ℝ) 1))) ≤ 0 := by
      refine (coverMinOrder_le_iff
        (fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact isOpen_univ)
        (by simp)).mpr ⟨{Set.univ},
        fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact isOpen_univ,
        by simp, fun U h ↦ ⟨U, h, Subset.rfl⟩, Dynamics.coverOrder_le_of_forall _ fun x ↦ ?_⟩
      have heq : {U : Set (Fin 2 → Set.Icc (0 : ℝ) 1) |
          U ∈ ({Set.univ} : Finset (Set (Fin 2 → Set.Icc (0 : ℝ) 1))) ∧ x ∈ U} = {Set.univ} := by
        ext U
        simp only [Set.mem_ofPred_eq, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ x⟩⟩
      rw [heq]; simp
    exact Nat.eq_zero_of_le_zero hle
  rw [h0, coverMinOrder_finsetCoverPow_cubeBinaryCover]
  omega

end CubeBinaryCover

end Topology
