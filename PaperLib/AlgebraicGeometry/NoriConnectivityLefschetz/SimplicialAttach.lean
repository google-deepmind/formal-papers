/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SimplicialBand

/-!
# Simplicial Attachment Helpers for Sections and Pinched Bands

This module provides elementary simplex-path lemmas, the empty and 0-dimensional triangulation
base cases, and generic attachment theorems that glue a continuous injective image of a standard
simplex (a section piece) or of a pinched band onto an existing finite simplicial triangulation
along a boundary subcomplex using `attachCone`.

## Main declarations

* `AlgebraicGeometry.continuous_finCons`, `AlgebraicGeometry.mem_closed_of_unitInterval_path`,
  `AlgebraicGeometry.continuous_lineMap_simplex`, `AlgebraicGeometry.support_lineMap_barycenter`,
  `AlgebraicGeometry.le_of_lt_on_openInterior`: elementary continuity, path-closure, and
  barycenter-segment support lemmas on `StandardSimplex σ`.
* `AlgebraicGeometry.exists_triangulation_empty`, `AlgebraicGeometry.exists_triangulation_zero`:
  finite simplicial triangulation base cases for the empty set and subsets of `Fin 0 → ℝ`.
* `AlgebraicGeometry.exists_attach_section`, `AlgebraicGeometry.exists_attach_band`: generic
  single-cone attachment theorems gluing a continuous injective image of a standard closed simplex
  or of a pinched band onto a finite simplicial triangulation along a boundary subcomplex `Q ≤ K`.
-/

public section

noncomputable section

open Set Topology TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace AlgebraicGeometry

/-! ### Elementary topological and simplex-path helpers -/

/-- `Fin.cons` is continuous on `ℝ × (Fin n → ℝ)`. -/
theorem continuous_finCons {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  refine continuous_pi fun k ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp only [Fin.cons_zero]; exact continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_snd

/-- A continuous path `γ : [0, 1] → Y` whose open interior `(0, 1)` maps into a closed set `S`
also satisfies `γ 0 ∈ S`. -/
theorem mem_closed_of_unitInterval_path {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} (hS : IsClosed S) {γ : unitInterval → Y} (hγ : Continuous γ)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → γ s ∈ S) : γ 0 ∈ S := by
  by_contra h0
  have hnhds : γ ⁻¹' Sᶜ ∈ 𝓝 (0 : unitInterval) := (hS.isOpen_compl.preimage hγ).mem_nhds h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let lamVal : ℝ := min (δ / 2) (1 / 2)
  have hlam0 : 0 < lamVal := lt_min (half_pos hδ) (by norm_num)
  have hlam1 : lamVal < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let lam : unitInterval := ⟨lamVal, hlam0.le, hlam1.le⟩
  have hmem : lam ∈ Metric.ball (0 : unitInterval) δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |lamVal - 0| < δ
    rw [sub_zero, abs_of_pos hlam0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact hball hmem (hpos lam hlam0 hlam1)

/-- The straight line segment between two points of `StandardSimplex σ` is continuous. -/
theorem continuous_lineMap_simplex {ι : Type*} {σ : Finset ι}
    (t₁ t₂ : StandardSimplex σ) : Continuous (fun s : unitInterval ↦
      StandardSimplex.lineMap t₁ t₂ s) := by
  refine continuous_to_standardSimplex fun v ↦ ?_
  have h : (fun s : unitInterval ↦ (StandardSimplex.lineMap t₁ t₂ s).val v) =
      fun s : unitInterval ↦ (1 - (s : ℝ)) * t₁.val v + (s : ℝ) * t₂.val v := by
    ext s; simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
  rw [h]
  exact ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
    (continuous_subtypeVal.mul continuous_const)

/-- Any point with `0 < (s : ℝ)` on the segment from `t` to the barycenter of `σ` has full
support `σ`. -/
theorem support_lineMap_barycenter {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty)
    (t : StandardSimplex σ) {s : unitInterval} (hs : 0 < (s : ℝ)) :
    (StandardSimplex.lineMap t (simplexBarycenter hσ) s).val.support = σ := by
  refine Finset.Subset.antisymm (StandardSimplex.support_subset _) fun v hv ↦ ?_
  rw [Finsupp.mem_support_iff, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
  change (1 - (s : ℝ)) * t.val v + (s : ℝ) * (simplexBarycenter hσ).val v ≠ 0
  have hbpos : 0 < (simplexBarycenter hσ).val v :=
    (StandardSimplex.nonneg _ v).lt_of_ne'
      (Finsupp.mem_support_iff.mp (by rw [support_simplexBarycenter hσ]; exact hv))
  have h1nn : 0 ≤ (1 - (s : ℝ)) * t.val v :=
    mul_nonneg (sub_nonneg.mpr s.property.2) (StandardSimplex.nonneg t v)
  have h2p : 0 < (s : ℝ) * (simplexBarycenter hσ).val v := mul_pos hs hbpos
  linarith

/-- If two continuous real functions on `StandardSimplex σ` satisfy `g₀ < g₁` on the open interior,
then `g₀ ≤ g₁` everywhere on `StandardSimplex σ`. -/
theorem le_of_lt_on_openInterior {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty)
    {g₀ g₁ : StandardSimplex σ → ℝ} (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hlt : ∀ t : StandardSimplex σ, t.val.support = σ → g₀ t < g₁ t) (t : StandardSimplex σ) :
    g₀ t ≤ g₁ t := by
  let b := simplexBarycenter hσ
  let γ : unitInterval → ℝ := fun s ↦
    g₁ (StandardSimplex.lineMap t b s) - g₀ (StandardSimplex.lineMap t b s)
  have hγ : Continuous γ :=
    (hg₁.comp (continuous_lineMap_simplex t b)).sub (hg₀.comp (continuous_lineMap_simplex t b))
  have h0 : γ 0 ∈ Ici (0 : ℝ) := mem_closed_of_unitInterval_path isClosed_Ici hγ fun s hs _ ↦
    sub_nonneg.mpr (hlt _ (support_lineMap_barycenter hσ t hs)).le
  have h0' : 0 ≤ g₁ t - g₀ t := by simpa [γ, StandardSimplex.lineMap_zero] using h0
  linarith

/-! ### Empty and 0-dimensional triangulation base cases -/

/-- The empty subset of any topological space admits a finite simplicial triangulation with no
faces. -/
theorem exists_triangulation_empty {Y : Type*} [TopologicalSpace Y] :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m))
      (_ : Realization K ≃ₜ (∅ : Set Y)),
      ∀ τ ∈ K, False := by
  refine ⟨0, ⊥, ?_, fun τ hτ ↦ ?_⟩
  · have : IsEmpty (Realization (⊥ : AbstractSimplicialComplex (Fin 0))) :=
      ⟨fun x ↦ by
        obtain ⟨v, _⟩ := ((⊥ : AbstractSimplicialComplex (Fin 0)).isRelLowerSet_faces
          (support_mem _ x)).1
        exact Fin.elim0 v⟩
    have : IsEmpty (∅ : Set Y) := ⟨fun x ↦ x.property⟩
    exact {
      toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  · obtain ⟨v, _⟩ := ((⊥ : AbstractSimplicialComplex (Fin 0)).isRelLowerSet_faces hτ).1
    exact Fin.elim0 v

/-- Every subset of `Fin 0 → ℝ` together with finitely many subsets `T j` admits a finite
simplicial triangulation realizing each `T j` as a subcomplex `P j ≤ K`. -/
theorem exists_triangulation_zero {k : ℕ}
    {S : Set (Fin 0 → ℝ)} {T : Fin k → Set (Fin 0 → ℝ)} :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (Φ : Realization K ≃ₜ S)
      (P : Fin k → PreAbstractSimplicialComplex (Fin m)),
      (∀ j, P j ≤ K.toPreAbstractSimplicialComplex) ∧
      ∀ j (x : Realization K), (Φ x : Fin 0 → ℝ) ∈ T j ↔ x.val.support ∈ P j := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let K : AbstractSimplicialComplex (Fin 1) := ⊥
    have hRuniq : ∀ x : Realization K, x = vertex K 0 := fun x ↦ by
      have hsupp : x.val.support = {0} := by
        refine Finset.Subset.antisymm (fun v _ ↦ by fin_cases v; simp) ?_
        obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
        fin_cases v; exact Finset.singleton_subset_iff.mpr hv
      exact Realization.eq_vertex_of_support_eq K x hsupp
    let Φ : Realization K ≃ₜ S := {
      toFun := fun _ ↦ ⟨x₀, hx₀⟩
      invFun := fun _ ↦ vertex K 0
      left_inv := fun x ↦ (hRuniq x).symm
      right_inv := fun y ↦ Subtype.ext (Subsingleton.elim x₀ y.val)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
    let P : Fin k → PreAbstractSimplicialComplex (Fin 1) := fun j ↦
      if x₀ ∈ T j then K.toPreAbstractSimplicialComplex else ⊥
    refine ⟨1, K, Φ, P, fun j ↦ ?_, fun j x ↦ ?_⟩
    · dsimp only [P]; split_ifs
      · exact le_rfl
      · exact bot_le
    · have hxeq : (Φ x : Fin 0 → ℝ) = x₀ := Subsingleton.elim _ _
      rw [hxeq]
      dsimp only [P]
      split_ifs with hmem
      · simp [hmem, support_mem K x]
      · exact ⟨fun h ↦ (hmem h).elim, False.elim⟩
  · have hSempty : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst hSempty
    obtain ⟨m, K, Φ, hno⟩ := exists_triangulation_empty (Y := Fin 0 → ℝ)
    refine ⟨m, K, Φ, fun _ ↦ ⊥, fun _ ↦ bot_le, fun j x ↦ ?_⟩
    exact (hno _ (support_mem K x)).elim

/-! ### Generic section and pinched-band attachment theorems -/

/-- Attaches the image of a standard closed simplex `StandardSimplex σ` under a continuous
injective map `φ : StandardSimplex σ → Y` into a Hausdorff space `Y` onto an existing
triangulation `Φ : Realization K ≃ₜ A` along its boundary subcomplex `Q ≤ K`, preserving every old
open simplex and mapping every new open simplex into the open interior image
`φ '' {t : StandardSimplex σ | t.1.support = σ}`. -/
theorem exists_attach_section {m : ℕ} {ι Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : AbstractSimplicialComplex (Fin m)}
    {Q : PreAbstractSimplicialComplex (Fin m)} (hQ : Q ≤ K.toPreAbstractSimplicialComplex)
    {A : Set Y} (Φ : Realization K ≃ₜ A)
    {σ : Finset ι} (hσ : σ.Nonempty)
    (φ : StandardSimplex σ → Y) (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ)
    (hdisj : Disjoint (φ '' {t : StandardSimplex σ | t.val.support = σ}) A)
    (hbdry_sub : φ '' {t : StandardSimplex σ | t.val.support ≠ σ} ⊆ A)
    (hQ_iff : ∀ x : Realization K,
      (Φ x : Y) ∈ φ '' {t : StandardSimplex σ | t.val.support ≠ σ} ↔ x.val.support ∈ Q) :
    ∃ Φ' : Realization (attachCone K Q hQ) ≃ₜ
        ↥(A ∪ φ '' {t : StandardSimplex σ | t.val.support = σ}),
      (∀ τ ∈ K, ∀ x : Realization (attachCone K Q hQ),
        x.val.support = τ.map Fin.castSuccEmb →
        ∃ y : Realization K, y.val.support = τ ∧ (Φ' x : Y) = (Φ y : Y)) ∧
      (∀ ρ ∈ attachCone K Q hQ, Fin.last m ∈ ρ →
        ∀ x : Realization (attachCone K Q hQ), x.val.support = ρ →
          (Φ' x : Y) ∈ φ '' {t : StandardSimplex σ | t.val.support = σ}) := by
  let B : Set Y := range φ
  let Bint : Set Y := φ '' {t : StandardSimplex σ | t.val.support = σ}
  have hB_union : A ∪ B = A ∪ Bint := by
    ext z
    constructor
    · rintro (hz | ⟨t, rfl⟩)
      · exact Or.inl hz
      · by_cases ht : t.val.support = σ
        · exact Or.inr ⟨t, ht, rfl⟩
        · exact Or.inl (hbdry_sub ⟨t, ht, rfl⟩)
    · rintro (hz | ⟨t, _, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨t, rfl⟩
  have hB_diff : ∀ z ∈ B, z ∉ A → z ∈ Bint := by
    rintro z ⟨t, rfl⟩ hzA
    by_cases ht : t.val.support = σ
    · exact ⟨t, ht, rfl⟩
    · exact absurd (hbdry_sub ⟨t, ht, rfl⟩) hzA
  have hφ_emb : IsClosedEmbedding φ := hφ_cont.isClosedEmbedding hφ_inj
  have hpre (y : {y : Realization K // y.val.support ∈ Q}) :
      ∃ s : {t : StandardSimplex σ // t.val.support ≠ σ}, φ s.val = (Φ y.val : Y) := by
    obtain ⟨t, ht, hEq⟩ := (hQ_iff y.val).mpr y.property
    exact ⟨⟨t, ht⟩, hEq⟩
  choose h hh using hpre
  have hh_cont : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    rw [hφ_emb.isInducing.continuous_iff]
    have hcomp : φ ∘ (fun y : {y : Realization K // y.val.support ∈ Q} ↦ (h y).val) =
        fun y ↦ (Φ y.val : Y) := funext fun y ↦ hh y
    rw [hcomp]
    exact continuous_subtypeVal.comp (Φ.continuous.comp continuous_subtypeVal)
  have hh_inj : Function.Injective h := fun y₁ y₂ hEq ↦
    Subtype.ext (Φ.injective (Subtype.ext (by rw [← hh y₁, ← hh y₂, hEq])))
  have hh_surj : Function.Surjective h := fun s ↦ by
    have hmemA : φ s.val ∈ A := hbdry_sub ⟨s.val, s.property, rfl⟩
    let y₀ : Realization K := Φ.symm ⟨φ s.val, hmemA⟩
    have hy₀Q : y₀.val.support ∈ Q := by
      rw [← hQ_iff]
      have hval : (Φ y₀ : Y) = φ s.val := congrArg Subtype.val (Φ.apply_symm_apply ⟨φ s.val, hmemA⟩)
      rw [hval]
      exact ⟨s.val, s.property, rfl⟩
    refine ⟨⟨y₀, hy₀Q⟩, Subtype.ext (hφ_inj ?_)⟩
    rw [hh ⟨y₀, hy₀Q⟩]
    exact congrArg Subtype.val (Φ.apply_symm_apply ⟨φ s.val, hmemA⟩)
  obtain ⟨c_std, hc_cont, hc_zero, hc_one, hc_int, hc_inj, hc_surj⟩ :=
    exists_standardSimplex_coneMap hσ
  let p₀ : Y := φ (simplexBarycenter hσ)
  have hp₀B : p₀ ∈ B := ⟨simplexBarycenter hσ, rfl⟩
  have hp₀A : p₀ ∉ A := disjoint_left.mp hdisj ⟨simplexBarycenter hσ,
    support_simplexBarycenter hσ, rfl⟩
  let c : unitInterval × {y : Realization K // y.val.support ∈ Q} → Y :=
    fun p ↦ φ (c_std (p.1, h p.2))
  obtain ⟨Φ₀, hΦ₀_old, hΦ₀_new⟩ := exists_homeomorph_attachCone hQ Φ hp₀B hp₀A c
    (hφ_cont.comp (hc_cont.comp (continuous_fst.prodMk (hh_cont.comp continuous_snd))))
    (fun y ↦ by dsimp only [c]; rw [hc_zero, hh y])
    (fun y ↦ by dsimp only [c]; rw [hc_one])
    (fun lam h0 h1 y ↦ by
      have hint := hc_int lam h0 h1 (h y)
      refine ⟨⟨_, rfl⟩, ?_, fun hEq ↦ hint.2 (hφ_inj hEq)⟩
      exact disjoint_left.mp hdisj ⟨_, hint.1, rfl⟩)
    (fun lam₁ lam₂ h10 h11 h20 h21 y₁ y₂ hEq ↦ by
      obtain ⟨hlam, hs⟩ := hc_inj lam₁ lam₂ h10 h11 h20 h21 (h y₁) (h y₂) (hφ_inj hEq)
      exact ⟨hlam, hh_inj hs⟩)
    (fun z hzB hzA hzp₀ ↦ by
      obtain ⟨t, ht, rfl⟩ := hB_diff z hzB hzA
      have htb : t ≠ simplexBarycenter hσ := fun hEq ↦ hzp₀ (congrArg φ hEq)
      obtain ⟨lam, h0, h1, s, hs⟩ := hc_surj t ht htb
      obtain ⟨y, rfl⟩ := hh_surj s
      exact ⟨lam, h0, h1, y, congrArg φ hs⟩)
  refine ⟨Φ₀.trans (Homeomorph.setCongr hB_union), ?_, ?_⟩
  · intro τ hτ x hx
    obtain ⟨y, hy, hEq⟩ := hΦ₀_old τ hτ x hx
    exact ⟨y, hy, hEq⟩
  · intro ρ hρ hlast x hx
    obtain ⟨hxB, hxA⟩ := hΦ₀_new ρ hρ hlast x hx
    exact hB_diff _ hxB hxA

/-- Attaches the image of a pinched band `{(t, y) : StandardSimplex σ × ℝ | g₀ t ≤ y ∧ y ≤ g₁ t}`
under a continuous injective map `φ : StandardSimplex σ × ℝ → Y` into a Hausdorff space `Y` onto an
existing triangulation `Φ : Realization K ≃ₜ A` along its boundary subcomplex `Q ≤ K`, preserving
every old open simplex and mapping every new open simplex into the open band interior image. -/
theorem exists_attach_band {m : ℕ} {ι Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {K : AbstractSimplicialComplex (Fin m)}
    {Q : PreAbstractSimplicialComplex (Fin m)} (hQ : Q ≤ K.toPreAbstractSimplicialComplex)
    {A : Set Y} (Φ : Realization K ≃ₜ A)
    {σ : Finset ι} (hσ : σ.Nonempty)
    (g₀ g₁ : StandardSimplex σ → ℝ) (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hle : ∀ t, g₀ t ≤ g₁ t)
    (FZ : Finset (Finset ι))
    (hFZ_sub : ∀ τ ∈ FZ, τ ⊆ σ ∧ τ ≠ σ)
    (hFZ_down : ∀ τ ∈ FZ, ∀ τ', τ' ⊆ τ → τ'.Nonempty → τ' ∈ FZ)
    (hFZ_iff : ∀ t : StandardSimplex σ, g₀ t = g₁ t ↔ t.val.support ∈ FZ)
    (φ : StandardSimplex σ × ℝ → Y) (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ)
    (hdisj : Disjoint
      (φ '' {p : StandardSimplex σ × ℝ | p.1.val.support = σ ∧ g₀ p.1 < p.2 ∧ p.2 < g₁ p.1}) A)
    (hbdry_sub : φ '' {p : StandardSimplex σ × ℝ |
      (g₀ p.1 ≤ p.2 ∧ p.2 ≤ g₁ p.1) ∧
      (p.1.val.support ≠ σ ∨ p.2 = g₀ p.1 ∨ p.2 = g₁ p.1)} ⊆ A)
    (hQ_iff : ∀ x : Realization K,
      (Φ x : Y) ∈ φ '' {p : StandardSimplex σ × ℝ |
        (g₀ p.1 ≤ p.2 ∧ p.2 ≤ g₁ p.1) ∧
        (p.1.val.support ≠ σ ∨ p.2 = g₀ p.1 ∨ p.2 = g₁ p.1)} ↔ x.val.support ∈ Q) :
    ∃ Φ' : Realization (attachCone K Q hQ) ≃ₜ
        ↥(A ∪ φ '' {p : StandardSimplex σ × ℝ |
          p.1.val.support = σ ∧ g₀ p.1 < p.2 ∧ p.2 < g₁ p.1}),
      (∀ τ ∈ K, ∀ x : Realization (attachCone K Q hQ),
        x.val.support = τ.map Fin.castSuccEmb →
        ∃ y : Realization K, y.val.support = τ ∧ (Φ' x : Y) = (Φ y : Y)) ∧
      (∀ ρ ∈ attachCone K Q hQ, Fin.last m ∈ ρ →
        ∀ x : Realization (attachCone K Q hQ), x.val.support = ρ →
          (Φ' x : Y) ∈ φ '' {p : StandardSimplex σ × ℝ |
            p.1.val.support = σ ∧ g₀ p.1 < p.2 ∧ p.2 < g₁ p.1}) := by
  let B_dom : Set (StandardSimplex σ × ℝ) := {p | g₀ p.1 ≤ p.2 ∧ p.2 ≤ g₁ p.1}
  let Bdry_dom : Set (StandardSimplex σ × ℝ) :=
    {p | p ∈ B_dom ∧ (p.1.val.support ≠ σ ∨ p.2 = g₀ p.1 ∨ p.2 = g₁ p.1)}
  let Bint_dom : Set (StandardSimplex σ × ℝ) :=
    {p | p.1.val.support = σ ∧ g₀ p.1 < p.2 ∧ p.2 < g₁ p.1}
  let B : Set Y := φ '' B_dom
  let Bint : Set Y := φ '' Bint_dom
  have hB_union : A ∪ B = A ∪ Bint := by
    ext z
    constructor
    · rintro (hz | ⟨p, hp, rfl⟩)
      · exact Or.inl hz
      · by_cases hint : p ∈ Bint_dom
        · exact Or.inr ⟨p, hint, rfl⟩
        · refine Or.inl (hbdry_sub ⟨p, ⟨hp, ?_⟩, rfl⟩)
          by_contra hnot
          push Not at hnot
          exact hint ⟨hnot.1, lt_of_le_of_ne hp.1 (Ne.symm hnot.2.1),
            lt_of_le_of_ne hp.2 hnot.2.2⟩
    · rintro (hz | ⟨p, hp, rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨p, ⟨hp.2.1.le, hp.2.2.le⟩, rfl⟩
  have hB_diff : ∀ z ∈ B, z ∉ A → z ∈ Bint := by
    rintro z ⟨p, hp, rfl⟩ hzA
    by_cases hint : p ∈ Bint_dom
    · exact ⟨p, hint, rfl⟩
    · exfalso
      apply hzA
      refine hbdry_sub ⟨p, ⟨hp, ?_⟩, rfl⟩
      by_contra hnot
      push Not at hnot
      exact hint ⟨hnot.1, lt_of_le_of_ne hp.1 (Ne.symm hnot.2.1),
        lt_of_le_of_ne hp.2 hnot.2.2⟩
  have hBdom_compact : IsCompact B_dom := by
    have hclosed : IsClosed B_dom :=
      (isClosed_le (hg₀.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hg₁.comp continuous_fst))
    obtain ⟨M₀, hM₀⟩ := (isCompact_range hg₀).isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨M₁, hM₁⟩ := (isCompact_range hg₁).isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max (max M₀ M₁) 0
    have hsub : B_dom ⊆ (univ : Set (StandardSimplex σ)) ×ˢ Icc (-M) M := by
      rintro ⟨t, y⟩ ⟨h1, h2⟩
      have ha0 : |g₀ t| ≤ M₀ := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hM₀ ⟨t, rfl⟩
      have ha1 : |g₁ t| ≤ M₁ := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hM₁ ⟨t, rfl⟩
      have hM0le : M₀ ≤ M := (le_max_left M₀ M₁).trans (le_max_left _ 0)
      have hM1le : M₁ ≤ M := (le_max_right M₀ M₁).trans (le_max_left _ 0)
      refine ⟨mem_univ t, ?_, ?_⟩
      · have := (abs_le.mp ha0).1; linarith
      · have := (abs_le.mp ha1).2; linarith
    exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have : CompactSpace B_dom := isCompact_iff_compactSpace.mp hBdom_compact
  have hφ_emb : IsClosedEmbedding (fun p : B_dom ↦ φ p.val) :=
    (hφ_cont.comp continuous_subtypeVal).isClosedEmbedding fun p₁ p₂ h ↦ Subtype.ext (hφ_inj h)
  have hpre (y : {y : Realization K // y.val.support ∈ Q}) :
      ∃ p : Bdry_dom, φ p.val = (Φ y.val : Y) := by
    obtain ⟨p, hp, hEq⟩ := (hQ_iff y.val).mpr y.property
    exact ⟨⟨p, hp⟩, hEq⟩
  choose h hh using hpre
  have hh_cont : Continuous h := by
    let h' : {y : Realization K // y.val.support ∈ Q} → B_dom :=
        fun y ↦ ⟨(h y).val, (h y).property.1⟩
    have hh'_cont : Continuous h' := by
      rw [hφ_emb.isInducing.continuous_iff]
      have hcomp : (fun p : B_dom ↦ φ p.val) ∘ h' = fun y ↦ (Φ y.val : Y) := funext fun y ↦ hh y
      rw [hcomp]
      exact continuous_subtypeVal.comp (Φ.continuous.comp continuous_subtypeVal)
    exact (continuous_subtypeVal.comp hh'_cont).subtype_mk _
  have hh_inj : Function.Injective h := fun y₁ y₂ hEq ↦
    Subtype.ext (Φ.injective (Subtype.ext (by rw [← hh y₁, ← hh y₂, hEq])))
  have hh_surj : Function.Surjective h := fun p ↦ by
    have hmemA : φ p.val ∈ A := hbdry_sub ⟨p.val, p.property, rfl⟩
    let y₀ : Realization K := Φ.symm ⟨φ p.val, hmemA⟩
    have hy₀Q : y₀.val.support ∈ Q := by
      rw [← hQ_iff]
      have hval : (Φ y₀ : Y) = φ p.val := congrArg Subtype.val (Φ.apply_symm_apply ⟨φ p.val, hmemA⟩)
      rw [hval]
      exact ⟨p.val, p.property, rfl⟩
    refine ⟨⟨y₀, hy₀Q⟩, Subtype.ext (hφ_inj ?_)⟩
    rw [hh ⟨y₀, hy₀Q⟩]
    exact congrArg Subtype.val (Φ.apply_symm_apply ⟨φ p.val, hmemA⟩)
  obtain ⟨c_band, hc_cont, hc_zero, hc_one, hc_int, hc_inj, hc_surj⟩ :=
    exists_pinchedBand_coneMap hσ g₀ g₁ hg₀ hg₁ hle FZ hFZ_sub hFZ_down hFZ_iff
  let b := simplexBarycenter hσ
  let p₀_dom : StandardSimplex σ × ℝ := (b, (g₀ b + g₁ b) / 2)
  have hb_lt : g₀ b < g₁ b := by
    refine lt_of_le_of_ne (hle b) fun heq ↦ ?_
    have hmem : b.val.support ∈ FZ := (hFZ_iff b).mp heq
    rw [support_simplexBarycenter hσ] at hmem
    exact (hFZ_sub σ hmem).2 rfl
  let p₀ : Y := φ p₀_dom
  have hp₀_int : p₀_dom ∈ Bint_dom :=
    ⟨support_simplexBarycenter hσ, by dsimp only [p₀_dom]; linarith,
      by dsimp only [p₀_dom]; linarith⟩
  have hp₀B : p₀ ∈ B := ⟨p₀_dom, ⟨hp₀_int.2.1.le, hp₀_int.2.2.le⟩, rfl⟩
  have hp₀A : p₀ ∉ A := disjoint_left.mp hdisj ⟨p₀_dom, hp₀_int, rfl⟩
  let c : unitInterval × {y : Realization K // y.val.support ∈ Q} → Y :=
    fun p ↦ φ (c_band (p.1, h p.2))
  obtain ⟨Φ₀, hΦ₀_old, hΦ₀_new⟩ := exists_homeomorph_attachCone hQ Φ hp₀B hp₀A c
    (hφ_cont.comp (hc_cont.comp (continuous_fst.prodMk (hh_cont.comp continuous_snd))))
    (fun y ↦ by dsimp only [c]; rw [hc_zero, hh y])
    (fun y ↦ by dsimp only [c]; rw [hc_one])
    (fun lam h0 h1 y ↦ by
      have hint := hc_int lam h0 h1 (h y)
      refine ⟨⟨_, ⟨hint.1.2.1.le, hint.1.2.2.le⟩, rfl⟩, ?_, fun hEq ↦ hint.2 (hφ_inj hEq)⟩
      exact disjoint_left.mp hdisj ⟨_, hint.1, rfl⟩)
    (fun lam₁ lam₂ h10 h11 h20 h21 y₁ y₂ hEq ↦ by
      obtain ⟨hlam, hp⟩ := hc_inj lam₁ lam₂ h10 h11 h20 h21 (h y₁) (h y₂) (hφ_inj hEq)
      exact ⟨hlam, hh_inj hp⟩)
    (fun z hzB hzA hzp₀ ↦ by
      obtain ⟨q, hq, rfl⟩ := hB_diff z hzB hzA
      have hqp : q ≠ p₀_dom := fun hEq ↦ hzp₀ (congrArg φ hEq)
      obtain ⟨lam, h0, h1, p, hp⟩ := hc_surj q hq hqp
      obtain ⟨y, rfl⟩ := hh_surj p
      exact ⟨lam, h0, h1, y, congrArg φ hp⟩)
  refine ⟨Φ₀.trans (Homeomorph.setCongr hB_union), ?_, ?_⟩
  · intro τ hτ x hx
    obtain ⟨y, hy, hEq⟩ := hΦ₀_old τ hτ x hx
    exact ⟨y, hy, hEq⟩
  · intro ρ hρ hlast x hx
    obtain ⟨hxB, hxA⟩ := hΦ₀_new ρ hρ hlast x hx
    exact hB_diff _ hxB hxA

end AlgebraicGeometry

end
