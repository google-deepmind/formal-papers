module

public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure

import PaperLib.Dynamics.BirkhoffSum.Basic

/-!
# Bowen–Walters Topological Pressure: Lower-Pressure Calculus, Comap, and Restrictions

Extends `PaperLib.Dynamics.ThermodynamicFormalism.Pressure` to lower Bowen–Walters topological
pressure under subset inclusion, semiconjugacy, and uniform equivalence, together with uniform
pullback invariance (`topologicalPressure_image_of_comap`, `topologicalPressureInf_image_of_comap`)
and invariant-subset restriction identities (`topologicalPressure_restrict`,
`topologicalPressureInf_restrict`).

## Main declarations

- `Dynamics.topologicalPressureInf_mono_subset`,
  `Dynamics.topologicalPressureInf_image_le_of_semiconj`,
  `UniformEquiv.topologicalPressureInf_image`: subset monotonicity and semiconjugacy/conjugacy
  functoriality for `topologicalPressureInf`.
- `Dynamics.netPartitionSum_le_image_of_semiconj`,
  `Dynamics.netPressureEntourage_le_image_of_semiconj`,
  `Dynamics.netPressureInfEntourage_le_image_of_semiconj`: separated-net partition-sum and
  entourage-pressure pushforward bounds for symmetric reflexive entourages.
- `Dynamics.topologicalPressure_image_of_comap`,
  `Dynamics.topologicalPressureInf_image_of_comap`: exact pullback uniformity invariance
  `P(T, χ, φ '' F) = P(S, χ ∘ φ, F)` under `UniformSpace.comap φ u`.
- `Dynamics.topologicalPressure_restrict_subset`,
  `Dynamics.topologicalPressureInf_restrict_subset`,
  `Dynamics.topologicalPressure_restrict`, `Dynamics.topologicalPressureInf_restrict`:
  equivalence between the topological pressure of a restricted map on an invariant subset and
  subset topological pressure.
- `Dynamics.topologicalPressure_id_bool_subset_lt`,
  `Dynamics.topologicalPressure_restrict_bool_false`: strict subset-pressure separation and
  invariant-subset restriction witnesses on `Bool`.

## References

* Farhod Haydarov, Shirali Kadyrov, Mirmukhsin Makhmudov, Khudoyor Mamayusupov, *Effective
  Intrinsic Ergodicity for renewal-type potentials on S-gap shifts*, arXiv:2606.17031 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open ENNReal EReal ExpGrowth Filter Finset Function Set UniformSpace
open scoped Topology Uniformity SetRel

namespace Dynamics

section LowerPressureFunctoriality

variable {X Y : Type*}

/-- Subset monotonicity of lower Bowen–Walters topological pressure: `F₁ ⊆ F₂` implies
`P̲(T, φ, F₁) ≤ P̲(T, φ, F₂)`. -/
theorem topologicalPressureInf_mono_subset [UniformSpace X] {T : X → X} {φ : X → ℝ}
    {F₁ F₂ : Set X} (hF : F₁ ⊆ F₂) :
    topologicalPressureInf T φ F₁ ≤ topologicalPressureInf T φ F₂ := by
  rw [topologicalPressureInf_def, topologicalPressureInf_def]
  exact iSup₂_mono fun U _ ↦ by
    rw [netPressureInfEntourage_def, netPressureInfEntourage_def]
    exact expGrowthInf_monotone fun _ ↦ netPartitionSum_mono_subset hF

/-- Uniform semiconjugacy inequality for lower Bowen–Walters topological pressure: if `f : X → Y`
is uniformly continuous and semiconjugates `T` to `S`, then
`P̲(S, χ, f '' F) ≤ P̲(T, χ ∘ f, F)`. -/
theorem topologicalPressureInf_image_le_of_semiconj [UniformSpace X] [UniformSpace Y] {T : X → X}
    {S : Y → Y} {f : X → Y} (hf : Function.Semiconj f T S) (huc : UniformContinuous f)
    (χ : Y → ℝ) (F : Set X) :
    topologicalPressureInf S χ (f '' F) ≤ topologicalPressureInf T (χ ∘ f) F := by
  classical
  rw [topologicalPressureInf_def]
  refine iSup₂_le fun V hV ↦ ?_
  let U : SetRel X X := Prod.map f f ⁻¹' V
  have hpart : ∀ n : ℕ,
      netPartitionSum S χ (f '' F) V n ≤ netPartitionSum T (χ ∘ f) F U n := fun n ↦ by
    rw [netPartitionSum_def]
    refine iSup₂_le fun t ht ↦ ?_
    rcases t.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp
    obtain ⟨x₀, _, _⟩ := ht.1 hy₀
    have : Nonempty X := ⟨x₀⟩
    choose! g hg_mem hg_eq using fun y (hyt : y ∈ t) ↦ ht.1 hyt
    have hinj : Set.InjOn g t := fun y₁ hy₁ y₂ hy₂ hgy ↦ by
      rw [← hg_eq y₁ hy₁, ← hg_eq y₂ hy₂, hgy]
    let s : Finset X := t.image g
    have hs_net : IsDynNetIn T F U n (s : Set X) := by
      refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hxne ↦ ?_⟩
      · rcases mem_image.mp (by simpa [s] using hx) with ⟨y, hyt, rfl⟩
        exact hg_mem y hyt
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨y₂, hy₂, rfl⟩
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        have hfz₁ : f z ∈ (dynEntourage S V n).inv.ball y₁ := by
          change (y₁, f z) ∈ dynEntourage S V n
          rw [← hg_eq y₁ hy₁]
          change (g y₁, z) ∈ Prod.map f f ⁻¹' dynEntourage S V n
          rwa [hf.preimage_dynEntourage V n]
        have hfz₂ : f z ∈ (dynEntourage S V n).inv.ball y₂ := by
          change (y₂, f z) ∈ dynEntourage S V n
          rw [← hg_eq y₂ hy₂]
          change (g y₂, z) ∈ Prod.map f f ⁻¹' dynEntourage S V n
          rwa [hf.preimage_dynEntourage V n]
        exact Set.disjoint_left.mp (ht.2 hy₁ hy₂ fun hy ↦ hxne (congrArg g hy)) hfz₁ hfz₂
    have hsum : ∑ y ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum S χ n y)) =
        ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T (χ ∘ f) n x)) := by
      rw [Finset.sum_image fun y₁ hy₁ y₂ hy₂ hgy ↦ hinj hy₁ hy₂ hgy]
      exact Finset.sum_congr rfl fun y hyt ↦ by
        rw [hf.birkhoffSum_comp_apply χ n (g y), hg_eq y hyt]
    rw [hsum]
    exact le_netPartitionSum_of_isDynNetIn hs_net
  rw [netPressureInfEntourage_def]
  exact (expGrowthInf_monotone hpart).trans <| by
    rw [← netPressureInfEntourage_def]
    exact netPressureInfEntourage_le_topologicalPressureInf T (χ ∘ f) F (huc hV)

end LowerPressureFunctoriality

end Dynamics

namespace UniformEquiv

/-- Uniform isomorphism invariance of lower Bowen–Walters topological pressure: if `e : X ≃ᵤ Y`
conjugates `T` to `S`, then `P̲(S, χ, e '' F) = P̲(T, χ ∘ e, F)`. -/
theorem topologicalPressureInf_image {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    (e : X ≃ᵤ Y) {T : X → X} {S : Y → Y} (he : Function.Semiconj e T S) (χ : Y → ℝ)
    (F : Set X) :
    Dynamics.topologicalPressureInf S χ (e '' F) =
      Dynamics.topologicalPressureInf T (χ ∘ e) F := by
  refine le_antisymm
    (Dynamics.topologicalPressureInf_image_le_of_semiconj he e.uniformContinuous χ F) ?_
  have he_symm : Function.Semiconj e.symm S T := fun y ↦
    e.injective (by rw [e.apply_symm_apply, he (e.symm y), e.apply_symm_apply])
  have h2 := Dynamics.topologicalPressureInf_image_le_of_semiconj he_symm
    e.symm.uniformContinuous (χ ∘ e) (e '' F)
  have himg : e.symm '' (e '' F) = F := e.toEquiv.symm_image_image F
  rwa [himg, show (χ ∘ e) ∘ e.symm = χ from funext fun _ ↦ by simp] at h2

end UniformEquiv

namespace Dynamics

section ComapAndRestrict

variable {X Y : Type*}

private lemma isDynNetIn_image_of_comap [DecidableEq Y] {S : X → X} {T : Y → Y} {φ : X → Y}
    (h : Function.Semiconj φ S T) {F : Set X} {V : SetRel Y Y} [V.IsSymm] [V.IsRefl]
    {n : ℕ} {s : Finset X} (hs : IsDynNetIn S F (Prod.map φ φ ⁻¹' (V ○ V)) n (s : Set X)) :
    Set.InjOn φ (s : Set X) ∧ IsDynNetIn T (φ '' F) V n ((s.image φ : Finset Y) : Set Y) := by
  have hVV_refl : ∀ x : X, x ∈ (dynEntourage S (Prod.map φ φ ⁻¹' (V ○ V)) n).inv.ball x := by
    intro x
    change (x, x) ∈ dynEntourage S (Prod.map φ φ ⁻¹' (V ○ V)) n
    rw [mem_dynEntourage]
    intro k _
    have hmem : (φ (S^[k] x), φ (S^[k] x)) ∈ V := V.refl _
    exact SetRel.prodMk_mem_comp hmem hmem
  have hinj : Set.InjOn φ (s : Set X) := by
    intro x₁ hx₁ x₂ hx₂ hφ
    by_contra hne
    have hmem₁₂ : x₂ ∈ (dynEntourage S (Prod.map φ φ ⁻¹' (V ○ V)) n).inv.ball x₁ := by
      change (x₁, x₂) ∈ dynEntourage S (Prod.map φ φ ⁻¹' (V ○ V)) n
      rw [mem_dynEntourage]
      intro k _
      have hkx : φ (S^[k] x₁) = φ (S^[k] x₂) := by
        rw [h.iterate_right k, hφ, ← h.iterate_right k]
      have hmem : (φ (S^[k] x₁), φ (S^[k] x₂)) ∈ V := by rw [hkx]; exact V.refl _
      exact SetRel.prodMk_mem_comp hmem (V.refl _)
    exact Set.disjoint_left.mp (hs.2 hx₁ hx₂ hne) hmem₁₂ (hVV_refl x₂)
  refine ⟨hinj, fun y hy ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    exact mem_image_of_mem φ (hs.1 (Finset.mem_coe.mpr hx))
  · rintro _ hy₁ _ hy₂ hyne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨x₂, hx₂, rfl⟩
    have hxne : x₁ ≠ x₂ := fun hxx ↦ hyne (congrArg φ hxx)
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hz1' : ∀ k < n, (T^[k] (φ x₁), T^[k] z) ∈ V := mem_dynEntourage.mp hz₁
    have hz2' : ∀ k < n, (T^[k] (φ x₂), T^[k] z) ∈ V := mem_dynEntourage.mp hz₂
    have hx12 : x₂ ∈ (dynEntourage S (Prod.map φ φ ⁻¹' (V ○ V)) n).inv.ball x₁ := by
      change (x₁, x₂) ∈ dynEntourage S (Prod.map φ φ ⁻¹' (V ○ V)) n
      rw [mem_dynEntourage]
      intro k hk
      change (φ (S^[k] x₁), φ (S^[k] x₂)) ∈ V ○ V
      rw [h.iterate_right k, h.iterate_right k]
      exact SetRel.prodMk_mem_comp (hz1' k hk) (V.symm (hz2' k hk))
    exact Set.disjoint_left.mp (hs.2 (Finset.mem_coe.mpr hx₁) (Finset.mem_coe.mpr hx₂) hxne)
      hx12 (hVV_refl x₂)

/-- Separated-net partition-sum pushforward bound along a semiconjugacy `φ` for any symmetric
reflexive entourage `V`. -/
theorem netPartitionSum_le_image_of_semiconj {S : X → X} {T : Y → Y} {φ : X → Y}
    (h : Function.Semiconj φ S T) (χ : Y → ℝ) (F : Set X) (V : SetRel Y Y)
    [V.IsSymm] [V.IsRefl] (n : ℕ) :
    netPartitionSum S (χ ∘ φ) F (Prod.map φ φ ⁻¹' (V ○ V)) n ≤
      netPartitionSum T χ (φ '' F) V n := by
  classical
  rw [netPartitionSum_def]
  refine iSup₂_le fun s hs ↦ ?_
  obtain ⟨hinj, hnet⟩ := isDynNetIn_image_of_comap h hs
  have hsum : ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum S (χ ∘ φ) n x)) =
      ∑ y ∈ s.image φ, ENNReal.ofReal (Real.exp (birkhoffSum T χ n y)) := by
    rw [Finset.sum_image fun x₁ hx₁ x₂ hx₂ hφ ↦ hinj hx₁ hx₂ hφ]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [h.birkhoffSum_comp_apply χ n x]
  rw [hsum]
  exact le_netPartitionSum_of_isDynNetIn hnet

/-- Upper entourage net-pressure pushforward bound along a semiconjugacy for symmetric reflexive
entourages. -/
theorem netPressureEntourage_le_image_of_semiconj {S : X → X} {T : Y → Y} {φ : X → Y}
    (h : Function.Semiconj φ S T) (χ : Y → ℝ) (F : Set X) (V : SetRel Y Y)
    [V.IsSymm] [V.IsRefl] :
    netPressureEntourage S (χ ∘ φ) F (Prod.map φ φ ⁻¹' (V ○ V)) ≤
      netPressureEntourage T χ (φ '' F) V :=
  expGrowthSup_monotone fun n ↦ netPartitionSum_le_image_of_semiconj h χ F V n

/-- Lower entourage net-pressure pushforward bound along a semiconjugacy for symmetric reflexive
entourages. -/
theorem netPressureInfEntourage_le_image_of_semiconj {S : X → X} {T : Y → Y} {φ : X → Y}
    (h : Function.Semiconj φ S T) (χ : Y → ℝ) (F : Set X) (V : SetRel Y Y)
    [V.IsSymm] [V.IsRefl] :
    netPressureInfEntourage S (χ ∘ φ) F (Prod.map φ φ ⁻¹' (V ○ V)) ≤
      netPressureInfEntourage T χ (φ '' F) V :=
  expGrowthInf_monotone fun n ↦ netPartitionSum_le_image_of_semiconj h χ F V n

/-- Pullback-uniformity invariance of upper Bowen–Walters topological pressure: if `φ : X → Y`
semiconjugates `S` to `T` and `X` carries `UniformSpace.comap φ u`, then
`P(T, χ, φ '' F) = P(S, χ ∘ φ, F)`. -/
theorem topologicalPressure_image_of_comap (u : UniformSpace Y) {S : X → X} {T : Y → Y}
    {φ : X → Y} (h : Function.Semiconj φ S T) (χ : Y → ℝ) (F : Set X) :
    topologicalPressure T χ (φ '' F) =
      @topologicalPressure X (UniformSpace.comap φ u) S (χ ∘ φ) F := by
  let _ : UniformSpace X := UniformSpace.comap φ u
  refine le_antisymm
    (topologicalPressure_image_le_of_semiconj h uniformContinuous_comap χ F) ?_
  rw [topologicalPressure_def]
  refine iSup₂_le fun U hU ↦ ?_
  rw [uniformity_comap φ, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨W : SetRel Y Y, hW, _, hWW_V⟩ := comp_symm_mem_uniformity_sets hV
  have : W.IsRefl := ⟨fun y ↦ refl_mem_uniformity hW⟩
  exact (netPressureEntourage_antitone S (χ ∘ φ) F ((Set.preimage_mono hWW_V).trans hVU)).trans
    ((netPressureEntourage_le_image_of_semiconj h χ F W).trans
      (netPressureEntourage_le_topologicalPressure T χ (φ '' F) hW))

/-- Pullback-uniformity invariance of lower Bowen–Walters topological pressure: if `φ : X → Y`
semiconjugates `S` to `T` and `X` carries `UniformSpace.comap φ u`, then
`P̲(T, χ, φ '' F) = P̲(S, χ ∘ φ, F)`. -/
theorem topologicalPressureInf_image_of_comap (u : UniformSpace Y) {S : X → X} {T : Y → Y}
    {φ : X → Y} (h : Function.Semiconj φ S T) (χ : Y → ℝ) (F : Set X) :
    topologicalPressureInf T χ (φ '' F) =
      @topologicalPressureInf X (UniformSpace.comap φ u) S (χ ∘ φ) F := by
  let _ : UniformSpace X := UniformSpace.comap φ u
  refine le_antisymm
    (topologicalPressureInf_image_le_of_semiconj h uniformContinuous_comap χ F) ?_
  rw [topologicalPressureInf_def]
  refine iSup₂_le fun U hU ↦ ?_
  rw [uniformity_comap φ, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨W : SetRel Y Y, hW, _, hWW_V⟩ := comp_symm_mem_uniformity_sets hV
  have : W.IsRefl := ⟨fun y ↦ refl_mem_uniformity hW⟩
  exact (netPressureInfEntourage_antitone S (χ ∘ φ) F ((Set.preimage_mono hWW_V).trans hVU)).trans
    ((netPressureInfEntourage_le_image_of_semiconj h χ F W).trans
      (netPressureInfEntourage_le_topologicalPressureInf T χ (φ '' F) hW))

/-- Restriction of upper Bowen–Walters topological pressure to a subset `F ⊆ G` of an invariant
subset `G`. -/
theorem topologicalPressure_restrict_subset [UniformSpace X] {T : X → X} {F G : Set X}
    (hF : F ⊆ G) (hG : MapsTo T G G) (χ : X → ℝ) :
    topologicalPressure (hG.restrict T G G) (χ ∘ Subtype.val) (Subtype.val ⁻¹' F) =
      topologicalPressure T χ F := by
  rw [← topologicalPressure_image_of_comap _ hG.val_restrict_apply χ (Subtype.val ⁻¹' F),
    Subtype.image_preimage_coe G F, Set.inter_eq_right.mpr hF]

/-- Restriction of lower Bowen–Walters topological pressure to a subset `F ⊆ G` of an invariant
subset `G`. -/
theorem topologicalPressureInf_restrict_subset [UniformSpace X] {T : X → X} {F G : Set X}
    (hF : F ⊆ G) (hG : MapsTo T G G) (χ : X → ℝ) :
    topologicalPressureInf (hG.restrict T G G) (χ ∘ Subtype.val) (Subtype.val ⁻¹' F) =
      topologicalPressureInf T χ F := by
  rw [← topologicalPressureInf_image_of_comap _ hG.val_restrict_apply χ (Subtype.val ⁻¹' F),
    Subtype.image_preimage_coe G F, Set.inter_eq_right.mpr hF]

/-- Upper Bowen–Walters topological pressure of the restriction of `T` to an invariant subset `F`
equals `topologicalPressure T χ F`. -/
theorem topologicalPressure_restrict [UniformSpace X] {T : X → X} {F : Set X}
    (h : MapsTo T F F) (χ : X → ℝ) :
    topologicalPressure (h.restrict T F F) (χ ∘ Subtype.val) Set.univ =
      topologicalPressure T χ F := by
  rw [← topologicalPressure_restrict_subset Set.Subset.rfl h χ, Subtype.coe_preimage_self F]

/-- Lower Bowen–Walters topological pressure of the restriction of `T` to an invariant subset `F`
equals `topologicalPressureInf T χ F`. -/
theorem topologicalPressureInf_restrict [UniformSpace X] {T : X → X} {F : Set X}
    (h : MapsTo T F F) (χ : X → ℝ) :
    topologicalPressureInf (h.restrict T F F) (χ ∘ Subtype.val) Set.univ =
      topologicalPressureInf T χ F := by
  rw [← topologicalPressureInf_restrict_subset Set.Subset.rfl h χ, Subtype.coe_preimage_self F]

end ComapAndRestrict

section Witnesses

/-- On `Bool` (`⊥ : UniformSpace Bool`), restricting `id` and `b ↦ if b then 1 else 0` to
`{false}` strictly decreases Bowen–Walters topological pressure from `1` to `0`. -/
theorem topologicalPressure_id_bool_subset_lt :
    let _ : UniformSpace Bool := ⊥
    let χ : Bool → ℝ := fun b ↦ if b then 1 else 0
    topologicalPressure (id : Bool → Bool) χ {false} = 0 ∧
      topologicalPressure (id : Bool → Bool) χ Set.univ = 1 ∧
      topologicalPressure (id : Bool → Bool) χ {false} <
        topologicalPressure (id : Bool → Bool) χ Set.univ := by
  let _ : UniformSpace Bool := ⊥
  let χ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hent_sub : coverEntropy (id : Bool → Bool) ({false} : Set Bool) = 0 :=
    coverEntropy_id_of_totallyBounded (Set.singleton_nonempty false)
      (Set.toFinite ({false} : Set Bool)).totallyBounded
  have hent_univ : coverEntropy (id : Bool → Bool) (Set.univ : Set Bool) = 0 :=
    coverEntropy_id_of_totallyBounded Set.univ_nonempty (Set.toFinite Set.univ).totallyBounded
  have hb_sub : BddAbove (χ '' ({false} : Set Bool)) := (Set.toFinite _).bddAbove
  have hb_univ : BddAbove (χ '' (Set.univ : Set Bool)) := (Set.toFinite _).bddAbove
  have hsup_sub : sSup (χ '' ({false} : Set Bool)) = 0 := by
    rw [Set.image_singleton, csSup_singleton]; simp [χ]
  have hsup_univ : sSup (χ '' (Set.univ : Set Bool)) = 1 :=
    le_antisymm
      (csSup_le (Set.univ_nonempty.image χ) (by rintro _ ⟨b, _, rfl⟩; cases b <;> simp [χ]))
      (le_csSup hb_univ ⟨true, Set.mem_univ true, rfl⟩)
  have hsub : topologicalPressure (id : Bool → Bool) χ {false} = 0 := by
    rw [topologicalPressure_id_eq_sSup (Set.singleton_nonempty false) hent_sub hb_sub, hsup_sub,
      EReal.coe_zero]
  have huniv : topologicalPressure (id : Bool → Bool) χ Set.univ = 1 := by
    rw [topologicalPressure_id_eq_sSup Set.univ_nonempty hent_univ hb_univ, hsup_univ,
      EReal.coe_one]
  exact ⟨hsub, huniv, hsub.symm ▸ huniv.symm ▸ zero_lt_one⟩

/-- Concrete subsystem-restriction identity on `Bool` (`⊥ : UniformSpace Bool`): restricting `id`
and `b ↦ if b then 1 else 0` to `{false}` yields pressure `0`. -/
theorem topologicalPressure_restrict_bool_false :
    let _ : UniformSpace Bool := ⊥
    let χ : Bool → ℝ := fun b ↦ if b then 1 else 0
    topologicalPressure ((mapsTo_id ({false} : Set Bool)).restrict id _ _)
        (χ ∘ Subtype.val) Set.univ = 0 := by
  let u : UniformSpace Bool := ⊥
  let χ : Bool → ℝ := fun b ↦ if b then 1 else 0
  exact (@topologicalPressure_restrict Bool u id {false} (mapsTo_id {false}) χ).trans
    topologicalPressure_id_bool_subset_lt.1

end Witnesses

end Dynamics
