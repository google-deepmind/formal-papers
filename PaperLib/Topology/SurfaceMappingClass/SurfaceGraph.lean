module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceGraphCore

import Mathlib.Analysis.Real.Cardinality

/-!
# Annulus Crossing for Embedded Surface Graphs and Face-in-Disk Theorem

Completes the cellular embedded graph construction on any compact Hausdorff 2-manifold:

- `TopologicalSpace.countable_localMinValues`, `TopologicalSpace.countable_localMaxValues`:
  a real-valued function on a second-countable space takes at most countably many local extremum
  values.
- `TopologicalSpace.exists_jordanCurve_avoiding_surfaceGraph`: Thomassen–brick-wall annulus
  crossing theorem for an `EmbeddedSurfaceGraph` in any planar chart `φ : ℂ → S`, producing a
  Jordan curve `Γ ⊆ openAnnulus 1 3` enclosing `closedBall 0 1` whose image meets `G.carrier` in
  finitely many points.
- `TopologicalSpace.exists_embeddedSurfaceGraph_faces_in_disks`: inductive construction of a finite
  embedded surface graph whose complementary faces each have closure inside a single planar chart
  disk `φ i '' ball 0 3`.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Local-Extrema Avoidance, Open-Annulus Decomposition, and Annulus Crossing -/

section AnnulusCrossingGraph

private lemma isOpen_openAnnulus {r₁ r₂ : ℝ} : IsOpen (openAnnulus r₁ r₂) := by
  have heq : openAnnulus r₁ r₂ = {z : ℂ | r₁ < ‖z‖} ∩ {z : ℂ | ‖z‖ < r₂} := by
    ext z; exact mem_openAnnulus_iff
  rw [heq]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

private lemma openAnnulus_subset_closedAnnulus {r₁ r₂ : ℝ} :
    openAnnulus r₁ r₂ ⊆ closedAnnulus r₁ r₂ := fun _ hz ↦ by
  have h := mem_openAnnulus_iff.mp hz
  exact mem_closedAnnulus_iff.mpr ⟨h.1.le, h.2.le⟩

private lemma isCompact_closedAnnulus {r₁ r₂ : ℝ} : IsCompact (closedAnnulus r₁ r₂) := by
  have hcl : IsClosed (closedAnnulus r₁ r₂) := by
    have heq : closedAnnulus r₁ r₂ =
        {z : ℂ | r₁ ≤ ‖z‖} ∩ {z : ℂ | ‖z‖ ≤ r₂} := by
      ext z; exact mem_closedAnnulus_iff
    rw [heq]
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset hcl fun z hz ↦
    mem_closedBall_zero_iff.mpr (mem_closedAnnulus_iff.mp hz).2

/-- A real-valued function on a second-countable space takes at most countably many local minimum
values. -/
theorem countable_localMinValues {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (f : X → ℝ) :
    {r : ℝ | ∃ x : X, f x = r ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, f x ≤ f y}.Countable := by
  classical
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  let S : Set ℝ := {r : ℝ | ∃ x : X, f x = r ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, f x ≤ f y}
  have hex : ∀ r : S, ∃ b ∈ B, ∃ x ∈ b, f x = r.val ∧ ∀ y ∈ b, f x ≤ f y := by
    rintro ⟨r, x, rfl, U, hU, hmin⟩
    obtain ⟨b, hbB, hxb, hbU⟩ := hB_basis.mem_nhds_iff.mp hU
    exact ⟨b, hbB, x, hxb, rfl, fun y hy ↦ hmin y (hbU hy)⟩
  let bOf : S → B := fun r ↦ ⟨(hex r).choose, (hex r).choose_spec.1⟩
  have hbOf_inj : Function.Injective bOf := by
    intro r₁ r₂ h
    have heq : (hex r₁).choose = (hex r₂).choose := congrArg Subtype.val h
    obtain ⟨x₁, hx₁b, hx₁r, hmin₁⟩ := (hex r₁).choose_spec.2
    obtain ⟨x₂, hx₂b, hx₂r, hmin₂⟩ := (hex r₂).choose_spec.2
    have h12 : f x₁ ≤ f x₂ := hmin₁ x₂ (heq ▸ hx₂b)
    have h21 : f x₂ ≤ f x₁ := hmin₂ x₁ (heq.symm ▸ hx₁b)
    exact Subtype.ext (by linarith)
  let _ : Countable B := hB_cnt.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable hbOf_inj)

/-- A real-valued function on a second-countable space takes at most countably many local maximum
values. -/
theorem countable_localMaxValues {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (f : X → ℝ) :
    {r : ℝ | ∃ x : X, f x = r ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, f y ≤ f x}.Countable := by
  have h := countable_localMinValues (fun x : X ↦ -f x)
  have heq : {r : ℝ | ∃ x : X, f x = r ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, f y ≤ f x} =
      Neg.neg ''
        {r : ℝ | ∃ x : X, -f x = r ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, -f x ≤ -f y} := by
    ext r
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨x, rfl, U, hU, hmax⟩
      exact ⟨-f x, ⟨x, rfl, U, hU, fun y hy ↦ neg_le_neg (hmax y hy)⟩, neg_neg _⟩
    · rintro ⟨_, ⟨x, rfl, U, hU, hmin⟩, rfl⟩
      exact ⟨x, (neg_neg _).symm, U, hU, fun y hy ↦ le_of_neg_le_neg (hmin y hy)⟩
  rw [heq]
  exact h.image _

private lemma exists_mem_Ioo_not_mem_of_countable {a b : ℝ} (hab : a < b) {s : Set ℝ}
    (hs : s.Countable) : ∃ r ∈ Ioo a b, r ∉ s := by
  by_contra h
  push Not at h
  have hcnt : (Ioo a b).Countable := hs.mono h
  have hle : Cardinal.mk (Ioo a b) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [Cardinal.mk_Ioo_real hab] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

private lemma exists_subinterval_disjoint_finite {a b : ℝ} (hab : a < b) {F : Set ℝ}
    (hF : F.Finite) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ Disjoint (Ioo a' b') F := by
  classical
  have hFin : (F ∩ Ioo a b).Finite := hF.inter_of_left (Ioo a b)
  let G : Finset ℝ := hFin.toFinset
  by_cases hne : G.Nonempty
  · let m : ℝ := G.min' hne
    have hm_mem : m ∈ F ∩ Ioo a b := hFin.mem_toFinset.mp (G.min'_mem hne)
    refine ⟨a, m, le_rfl, hm_mem.2.1, hm_mem.2.2.le, disjoint_left.mpr fun x hx hxF ↦ ?_⟩
    have hxG : x ∈ G := hFin.mem_toFinset.mpr ⟨hxF, hx.1, hx.2.trans hm_mem.2.2⟩
    exact not_lt_of_ge (G.min'_le x hxG) hx.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨a, b, le_rfl, hab, le_rfl, disjoint_left.mpr fun x hx hxF ↦ ?_⟩
    have hxG : x ∈ G := hFin.mem_toFinset.mpr ⟨hxF, hx⟩
    rw [hne] at hxG
    exact Finset.notMem_empty x hxG

private def openLeftEnd (O : Set I) (t : I) : ℝ :=
  sInf {s : ℝ | s ≤ (t : ℝ) ∧
    ∀ u : I, s < (u : ℝ) → (u : ℝ) ≤ (t : ℝ) → u ∈ O}

private def openRightEnd (O : Set I) (t : I) : ℝ :=
  sSup {s : ℝ | (t : ℝ) ≤ s ∧
    ∀ u : I, (t : ℝ) ≤ (u : ℝ) → (u : ℝ) < s → u ∈ O}

private lemma openEnds_props {O : Set I} (hO : IsOpen O) (h0 : (0 : I) ∉ O) (h1 : (1 : I) ∉ O)
    {t : I} (ht : t ∈ O) :
    0 ≤ openLeftEnd O t ∧ openLeftEnd O t < (t : ℝ) ∧ (t : ℝ) < openRightEnd O t ∧
    openRightEnd O t ≤ 1 ∧
    (∀ u : I, openLeftEnd O t < (u : ℝ) → (u : ℝ) < openRightEnd O t → u ∈ O) ∧
    (∀ h : openLeftEnd O t ∈ Icc (0 : ℝ) 1, (⟨openLeftEnd O t, h⟩ : I) ∉ O) ∧
    (∀ h : openRightEnd O t ∈ Icc (0 : ℝ) 1, (⟨openRightEnd O t, h⟩ : I) ∉ O) := by
  set SL : Set ℝ :=
    {s : ℝ | s ≤ (t : ℝ) ∧ ∀ u : I, s < (u : ℝ) → (u : ℝ) ≤ (t : ℝ) → u ∈ O}
  set SR : Set ℝ :=
    {s : ℝ | (t : ℝ) ≤ s ∧ ∀ u : I, (t : ℝ) ≤ (u : ℝ) → (u : ℝ) < s → u ∈ O}
  have ht0 : (0 : ℝ) < (t : ℝ) :=
    lt_of_le_of_ne t.property.1 (Ne.symm fun h ↦ h0 ((Subtype.ext h.symm : (0 : I) = t) ▸ ht))
  have ht1 : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.property.2 (fun h ↦ h1 ((Subtype.ext h : t = 1) ▸ ht))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t ht
  have hSL_ne : SL.Nonempty := ⟨(t : ℝ), le_rfl, fun _ hu1 hu2 ↦ by linarith⟩
  have hSR_ne : SR.Nonempty := ⟨(t : ℝ), le_rfl, fun _ hu1 hu2 ↦ by linarith⟩
  have hSL_bdd : BddBelow SL := ⟨0, fun s hs ↦ by
    by_contra hlt; push Not at hlt; exact h0 (hs.2 0 hlt t.property.1)⟩
  have hSR_bdd : BddAbove SR := ⟨1, fun s hs ↦ by
    by_contra hgt; push Not at hgt; exact h1 (hs.2 1 t.property.2 hgt)⟩
  have hL_ge0 : 0 ≤ sInf SL := le_csInf hSL_ne fun s hs ↦ by
    by_contra hlt; push Not at hlt; exact h0 (hs.2 0 hlt t.property.1)
  have hR_le1 : sSup SR ≤ 1 := csSup_le hSR_ne fun s hs ↦ by
    by_contra hgt; push Not at hgt; exact h1 (hs.2 1 t.property.2 hgt)
  have hL_lt : sInf SL < (t : ℝ) := by
    have hmem : (t : ℝ) - min ε (t : ℝ) ∈ SL := by
      refine ⟨by linarith [lt_min hε ht0], fun u hu1 hu2 ↦ hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left ε (t : ℝ)]
    have hle := csInf_le hSL_bdd hmem
    linarith [lt_min hε ht0]
  have hR_gt : (t : ℝ) < sSup SR := by
    have hmem : (t : ℝ) + min ε (1 - (t : ℝ)) ∈ SR := by
      refine ⟨by linarith [lt_min hε (sub_pos.mpr ht1)], fun u hu1 hu2 ↦ hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left ε (1 - (t : ℝ))]
    have hge := le_csSup hSR_bdd hmem
    linarith [lt_min hε (sub_pos.mpr ht1)]
  have hIoo : ∀ u : I, sInf SL < (u : ℝ) → (u : ℝ) < sSup SR → u ∈ O := by
    intro u hu1 hu2
    rcases le_or_gt (u : ℝ) (t : ℝ) with hut | htu
    · obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt hSL_ne hu1
      exact hs.2 u hsu hut
    · obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup hSR_ne hu2
      exact hs.2 u htu.le hus
  have hL_not : ∀ h : sInf SL ∈ Icc (0 : ℝ) 1, (⟨sInf SL, h⟩ : I) ∉ O := by
    intro h hmem
    let a : I := ⟨sInf SL, h⟩
    obtain ⟨δ, hδ, hdball⟩ := Metric.isOpen_iff.mp hO a hmem
    have hmemSL : sInf SL - δ / 2 ∈ SL := by
      refine ⟨by linarith, fun u hu1 hu2 ↦ ?_⟩
      rcases lt_or_ge (sInf SL) (u : ℝ) with hgt | hle
      · exact hIoo u hgt (lt_of_le_of_lt hu2 hR_gt)
      · refine hdball ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith
    have := csInf_le hSL_bdd hmemSL
    linarith
  have hR_not : ∀ h : sSup SR ∈ Icc (0 : ℝ) 1, (⟨sSup SR, h⟩ : I) ∉ O := by
    intro h hmem
    let b : I := ⟨sSup SR, h⟩
    obtain ⟨δ, hδ, hdball⟩ := Metric.isOpen_iff.mp hO b hmem
    have hmemSR : sSup SR + δ / 2 ∈ SR := by
      refine ⟨by linarith, fun u hu1 hu2 ↦ ?_⟩
      rcases lt_or_ge (u : ℝ) (sSup SR) with hlt | hge
      · exact hIoo u (lt_of_lt_of_le hL_lt hu1) hlt
      · refine hdball ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith
    have := le_csSup hSR_bdd hmemSR
    linarith
  exact ⟨hL_ge0, hL_lt, hR_gt, hR_le1, hIoo, hL_not, hR_not⟩

private lemma openEnds_eq_or_disjoint {O : Set I} (hO : IsOpen O) (h0 : (0 : I) ∉ O)
    (h1 : (1 : I) ∉ O) {t₁ t₂ : I} (ht₁ : t₁ ∈ O) (ht₂ : t₂ ∈ O) :
    (openLeftEnd O t₁ = openLeftEnd O t₂ ∧ openRightEnd O t₁ = openRightEnd O t₂) ∨
    openRightEnd O t₁ ≤ openLeftEnd O t₂ ∨ openRightEnd O t₂ ≤ openLeftEnd O t₁ := by
  have p₁ := openEnds_props hO h0 h1 ht₁
  have p₂ := openEnds_props hO h0 h1 ht₂
  set a₁ := openLeftEnd O t₁; set b₁ := openRightEnd O t₁
  set a₂ := openLeftEnd O t₂; set b₂ := openRightEnd O t₂
  by_cases hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁
  · exact Or.inr hdisj
  · push Not at hdisj
    left
    have ha₁_mem : a₁ ∈ Icc (0 : ℝ) 1 := ⟨p₁.1, p₁.2.1.le.trans t₁.property.2⟩
    have hb₁_mem : b₁ ∈ Icc (0 : ℝ) 1 := ⟨t₁.property.1.trans p₁.2.2.1.le, p₁.2.2.2.1⟩
    have ha₂_mem : a₂ ∈ Icc (0 : ℝ) 1 := ⟨p₂.1, p₂.2.1.le.trans t₂.property.2⟩
    have hb₂_mem : b₂ ∈ Icc (0 : ℝ) 1 := ⟨t₂.property.1.trans p₂.2.2.1.le, p₂.2.2.2.1⟩
    have ha_eq : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
      · exfalso
        exact p₂.2.2.2.2.2.1 ha₂_mem (p₁.2.2.2.2.1 ⟨a₂, ha₂_mem⟩ hlt hdisj.1)
      · exact heq
      · exfalso
        exact p₁.2.2.2.2.2.1 ha₁_mem (p₂.2.2.2.2.1 ⟨a₁, ha₁_mem⟩ hgt hdisj.2)
    have hb_eq : b₁ = b₂ := by
      rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
      · exfalso
        exact p₁.2.2.2.2.2.2 hb₁_mem (p₂.2.2.2.2.1 ⟨b₁, hb₁_mem⟩ hdisj.1 hlt)
      · exact heq
      · exfalso
        exact p₂.2.2.2.2.2.2 hb₂_mem (p₁.2.2.2.2.1 ⟨b₂, hb₂_mem⟩ hdisj.2 hgt)
    exact ⟨ha_eq, hb_eq⟩

private lemma finite_intervals_of_length_ge {P : Set (ℝ × ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hbounds : ∀ p ∈ P, 0 ≤ p.1 ∧ p.1 + δ ≤ p.2 ∧ p.2 ≤ 1)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1) : P.Finite := by
  let N : ℕ := ⌊1 / δ⌋.toNat + 1
  let f : P → Fin N := fun p ↦ ⟨⌊p.val.1 / δ⌋.toNat, by
    have hb := hbounds p.val p.property
    have hnn : 0 ≤ ⌊p.val.1 / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hb.1 hδ.le)
    have hle : ⌊p.val.1 / δ⌋ ≤ ⌊1 / δ⌋ := Int.floor_mono (div_le_div_of_nonneg_right
      (by linarith [hb.2.1, hb.2.2]) hδ.le)
    have h1nn : 0 ≤ ⌊1 / δ⌋ := Int.floor_nonneg.mpr (div_nonneg zero_le_one hδ.le)
    omega⟩
  have hf_inj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have h1 := congrArg Fin.val hpq
    dsimp [f] at h1
    have hbp := hbounds p.val p.property
    have hbq := hbounds q.val q.property
    have hnp : 0 ≤ ⌊p.val.1 / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hbp.1 hδ.le)
    have hnq : 0 ≤ ⌊q.val.1 / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hbq.1 hδ.le)
    have hfl_eq : ⌊p.val.1 / δ⌋ = ⌊q.val.1 / δ⌋ := by omega
    rcases hdisj p.val p.property q.val q.property (fun h ↦ hne (Subtype.ext h)) with hle | hle
    · have hge : p.val.1 / δ + 1 ≤ q.val.1 / δ := by
        rw [div_add_one hδ.ne']
        exact div_le_div_of_nonneg_right (by linarith [hbp.2.1]) hδ.le
      have h1lt : ⌊p.val.1 / δ⌋ + 1 ≤ ⌊q.val.1 / δ⌋ := by
        rw [← Int.floor_add_one]; exact Int.floor_mono hge
      omega
    · have hge : q.val.1 / δ + 1 ≤ p.val.1 / δ := by
        rw [div_add_one hδ.ne']
        exact div_le_div_of_nonneg_right (by linarith [hbq.2.1]) hδ.le
      have h1lt : ⌊q.val.1 / δ⌋ + 1 ≤ ⌊p.val.1 / δ⌋ := by
        rw [← Int.floor_add_one]; exact Int.floor_mono hge
      omega
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

private lemma exists_strictMono_of_infinite_fiber {α : Type*} {f : ℕ → α} {a : α}
    (hinf : (f ⁻¹' {a}).Infinite) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ n, f (idx n) = a := by
  classical
  have hstep : ∀ n : ℕ, ∃ k > n, f k = a := fun n ↦ by
    by_contra hall; push Not at hall
    have hsub : f ⁻¹' {a} ⊆ Set.Iic n := fun k hk ↦ by
      by_contra hnot
      exact hall k (Nat.lt_of_not_le hnot) hk
    exact hinf ((Set.finite_Iic n).subset hsub)
  let idx : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep prev).choose
  refine ⟨idx, strictMono_nat_of_lt_succ fun n ↦ (hstep (idx n)).choose_spec.1, fun n ↦ ?_⟩
  cases n with
  | zero => exact (hstep 0).choose_spec.2
  | succ m => exact (hstep (idx m)).choose_spec.2

private lemma exists_sep_dist_I {A₁ A₂ : Set I} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hdj : Disjoint A₁ A₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ A₁, ∀ u ∈ A₂, δ ≤ |(s : ℝ) - (u : ℝ)| := by
  by_cases h1 : A₁.Nonempty
  · by_cases h2 : A₂.Nonempty
    · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmin⟩ :=
        (hA₁.isCompact.prod hA₂.isCompact).exists_isMinOn
          (h1.prod h2) continuous_dist.continuousOn
      have hpos : 0 < dist x y := dist_pos.mpr fun heq ↦ disjoint_left.mp hdj hx (heq ▸ hy)
      refine ⟨dist x y, hpos, fun s hs u hu ↦ ?_⟩
      have := hmin (show (s, u) ∈ A₁ ×ˢ A₂ from ⟨hs, hu⟩)
      simpa [Subtype.dist_eq, Real.dist_eq] using this
    · rw [not_nonempty_iff_eq_empty] at h2
      exact ⟨1, zero_lt_one, fun _ _ _ hu ↦ (h2 ▸ hu).elim⟩
  · rw [not_nonempty_iff_eq_empty] at h1
    exact ⟨1, zero_lt_one, fun _ hs _ _ ↦ (h1 ▸ hs).elim⟩

/-- **Thomassen–brick-wall annulus crossing theorem for embedded surface graphs**:
given an `EmbeddedSurfaceGraph` `G` on a Hausdorff space `S` and an open embedding `φ : ℂ → S`,
there exists a Jordan curve `Γ ⊆ openAnnulus 1 3` enclosing `closedBall 0 1` whose image
`φ '' Γ` intersects `G.carrier` in at most finitely many points. -/
theorem exists_jordanCurve_avoiding_surfaceGraph {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : EmbeddedSurfaceGraph S) {φ : ℂ → S} (hφ : IsOpenEmbedding φ) :
    ∃ Γ : Set ℂ, IsJordanCurve Γ ∧ Γ ⊆ openAnnulus 1 3 ∧
      closedBall (0 : ℂ) 1 ⊆ jordanInside Γ ∧
      ((φ '' Γ) ∩ G.carrier).Finite := by
  classical
  -- Step 1: Avoid all vertex norms by passing to a subinterval `(a₀, b₀) ⊆ (1, 3)`.
  have hV_pre_fin : (φ ⁻¹' (G.verts : Set S)).Finite :=
    G.verts.finite_toSet.preimage hφ.injective.injOn
  obtain ⟨a₀, b₀, ha₀_ge, hab₀, hb₀_le, hV_disj⟩ :=
    exists_subinterval_disjoint_finite (by norm_num : (1 : ℝ) < 3)
      (hV_pre_fin.image fun z : ℂ ↦ ‖z‖)
  -- Step 2: Avoid all local extremum values of `t ↦ ‖φ⁻¹ (G.edge e t)‖`.
  let U_e : Fin G.numEdges → Set I := fun e ↦ (G.edge e) ⁻¹' range φ
  let invMap : ∀ e : Fin G.numEdges, U_e e → ℂ := fun e t ↦ (mem_range.mp t.property).choose
  have hinv_eq : ∀ (e : Fin G.numEdges) (t : U_e e), φ (invMap e t) = G.edge e t.val :=
    fun e t ↦ (mem_range.mp t.property).choose_spec
  have hinv_cont : ∀ e : Fin G.numEdges, Continuous (invMap e) := fun e ↦ by
    rw [hφ.isInducing.continuous_iff]
    have hcomp : φ ∘ invMap e = fun t : U_e e ↦ G.edge e t.val := funext (hinv_eq e)
    rw [hcomp]
    exact (G.edge e).continuous.comp continuous_subtypeVal
  let ρ_e : ∀ e : Fin G.numEdges, U_e e → ℝ := fun e t ↦ ‖invMap e t‖
  let Bad : Set ℝ := ⋃ e : Fin G.numEdges,
    {r : ℝ | ∃ t : U_e e, ρ_e e t = r ∧
      ∃ W ∈ 𝓝 t, ∀ s ∈ W, ρ_e e t ≤ ρ_e e s} ∪
    {r : ℝ | ∃ t : U_e e, ρ_e e t = r ∧
      ∃ W ∈ 𝓝 t, ∀ s ∈ W, ρ_e e s ≤ ρ_e e t}
  have hBad_cnt : Bad.Countable := Set.countable_iUnion fun e ↦
    (countable_localMinValues (ρ_e e)).union (countable_localMaxValues (ρ_e e))
  have hm1 : a₀ < (a₀ + b₀) / 2 := by linarith
  have hm2 : (a₀ + b₀) / 2 < b₀ := by linarith
  obtain ⟨r₁, hr₁_mem, hr₁_notBad⟩ := exists_mem_Ioo_not_mem_of_countable hm1 hBad_cnt
  obtain ⟨r₂, hr₂_mem, hr₂_notBad⟩ := exists_mem_Ioo_not_mem_of_countable hm2 hBad_cnt
  have hr₁_gt1 : 1 < r₁ := lt_of_le_of_lt ha₀_ge hr₁_mem.1
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁₂ : r₁ < r₂ := hr₁_mem.2.trans hr₂_mem.1
  have hr₂_lt3 : r₂ < 3 := hr₂_mem.2.trans_le hb₀_le
  have hV_disj_ann : Disjoint (φ '' closedAnnulus r₁ r₂) (G.verts : Set S) := by
    rw [disjoint_left]
    rintro x ⟨z, hz, rfl⟩ hxV
    have hzn := mem_closedAnnulus_iff.mp hz
    exact disjoint_left.mp hV_disj ⟨hr₁_mem.1.trans_le hzn.1, hzn.2.trans_lt hr₂_mem.2⟩
      ⟨z, hxV, rfl⟩
  -- Step 3: Decompose `O_e := (G.edge e) ⁻¹' (φ '' openAnnulus r₁ r₂)` into open intervals.
  let O_e : Fin G.numEdges → Set I := fun e ↦ (G.edge e) ⁻¹' (φ '' openAnnulus r₁ r₂)
  have hO_open : ∀ e, IsOpen (O_e e) := fun e ↦
    (hφ.isOpenMap _ isOpen_openAnnulus).preimage (G.edge e).continuous
  have hA_no01 : ∀ e : Fin G.numEdges,
      G.edge e 0 ∉ φ '' closedAnnulus r₁ r₂ ∧
      G.edge e 1 ∉ φ '' closedAnnulus r₁ r₂ := fun e ↦
    ⟨fun h ↦ disjoint_left.mp hV_disj_ann h (G.edge_endpoints e).1,
     fun h ↦ disjoint_left.mp hV_disj_ann h (G.edge_endpoints e).2⟩
  have hO_no0 : ∀ e, (0 : I) ∉ O_e e := fun e h ↦
    (hA_no01 e).1 (image_mono openAnnulus_subset_closedAnnulus h)
  have hO_no1 : ∀ e, (1 : I) ∉ O_e e := fun e h ↦
    (hA_no01 e).2 (image_mono openAnnulus_subset_closedAnnulus h)
  let K₁ : Fin G.numEdges → Set I := fun e ↦ (G.edge e) ⁻¹' (φ '' sphere (0 : ℂ) r₁)
  let K₂ : Fin G.numEdges → Set I := fun e ↦ (G.edge e) ⁻¹' (φ '' sphere (0 : ℂ) r₂)
  have hK₁_cl : ∀ e, IsClosed (K₁ e) := fun e ↦
    ((isCompact_sphere (0 : ℂ) r₁).image hφ.continuous).isClosed.preimage (G.edge e).continuous
  have hK₂_cl : ∀ e, IsClosed (K₂ e) := fun e ↦
    ((isCompact_sphere (0 : ℂ) r₂).image hφ.continuous).isClosed.preimage (G.edge e).continuous
  have hA_cl : ∀ e, IsClosed ((G.edge e) ⁻¹' (φ '' closedAnnulus r₁ r₂)) := fun e ↦
    (isCompact_closedAnnulus.image hφ.continuous).isClosed.preimage (G.edge e).continuous
  have hEnd_mem : ∀ (e : Fin G.numEdges) {t : I} (ht : t ∈ O_e e),
      ∃ (ha : openLeftEnd (O_e e) t ∈ Icc (0 : ℝ) 1)
        (hb : openRightEnd (O_e e) t ∈ Icc (0 : ℝ) 1),
        (⟨openLeftEnd (O_e e) t, ha⟩ : I) ∈ K₁ e ∪ K₂ e ∧
        (⟨openRightEnd (O_e e) t, hb⟩ : I) ∈ K₁ e ∪ K₂ e := by
    intro e t ht
    have p := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) ht
    have ha : openLeftEnd (O_e e) t ∈ Icc (0 : ℝ) 1 := ⟨p.1, p.2.1.le.trans t.property.2⟩
    have hb : openRightEnd (O_e e) t ∈ Icc (0 : ℝ) 1 := ⟨t.property.1.trans p.2.2.1.le, p.2.2.2.1⟩
    let aI : I := ⟨openLeftEnd (O_e e) t, ha⟩
    let bI : I := ⟨openRightEnd (O_e e) t, hb⟩
    have ha_in_A : aI ∈ (G.edge e) ⁻¹' (φ '' closedAnnulus r₁ r₂) := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦
          (⟨aI.val + (t.val - aI.val) / ((n : ℝ) + 1), by
            have hlt : aI.val < t.val := p.2.1
            have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hd1 : 0 < (t.val - aI.val) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
            have hd2 : (t.val - aI.val) / ((n : ℝ) + 1) ≤ t.val - aI.val :=
              div_le_self (by linarith) hn
            exact ⟨by linarith [aI.property.1], by linarith [t.property.2]⟩⟩ : I))
          Filter.atTop (𝓝 aI) := by
        rw [tendsto_subtype_rng]
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (t.val - aI.val) / ((n : ℝ) + 1))
            Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add h0
      refine (hA_cl e).mem_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦ ?_)
      have hlt : aI.val < t.val := p.2.1
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd1 : 0 < (t.val - aI.val) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
      have hd2 : (t.val - aI.val) / ((n : ℝ) + 1) ≤ t.val - aI.val :=
        div_le_self (by linarith) hn
      exact image_mono openAnnulus_subset_closedAnnulus
        (p.2.2.2.2.1 _ (by change aI.val < _; linarith) (by linarith [p.2.2.1]))
    have hb_in_A : bI ∈ (G.edge e) ⁻¹' (φ '' closedAnnulus r₁ r₂) := by
      have hseq : Filter.Tendsto (fun n : ℕ ↦
          (⟨bI.val - (bI.val - t.val) / ((n : ℝ) + 1), by
            have hlt : t.val < bI.val := p.2.2.1
            have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hd1 : 0 < (bI.val - t.val) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
            have hd2 : (bI.val - t.val) / ((n : ℝ) + 1) ≤ bI.val - t.val :=
              div_le_self (by linarith) hn
            exact ⟨by linarith [t.property.1], by linarith [bI.property.2]⟩⟩ : I))
          Filter.atTop (𝓝 bI) := by
        rw [tendsto_subtype_rng]
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (bI.val - t.val) / ((n : ℝ) + 1))
            Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub h0
      refine (hA_cl e).mem_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦ ?_)
      have hlt : t.val < bI.val := p.2.2.1
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd1 : 0 < (bI.val - t.val) / ((n : ℝ) + 1) := div_pos (by linarith) (by linarith)
      have hd2 : (bI.val - t.val) / ((n : ℝ) + 1) ≤ bI.val - t.val :=
        div_le_self (by linarith) hn
      exact image_mono openAnnulus_subset_closedAnnulus
        (p.2.2.2.2.1 _ (by linarith [p.2.1]) (by change _ < bI.val; linarith))
    have hsplit : ∀ s : I,
        s ∈ (G.edge e) ⁻¹' (φ '' closedAnnulus r₁ r₂) → s ∉ O_e e →
        s ∈ K₁ e ∪ K₂ e := by
      rintro s ⟨z, hz, hzeq⟩ hnotO
      have hzn := mem_closedAnnulus_iff.mp hz
      by_cases h1 : ‖z‖ = r₁
      · exact Or.inl ⟨z, mem_sphere_zero_iff_norm.mpr h1, hzeq⟩
      · by_cases h2 : ‖z‖ = r₂
        · exact Or.inr ⟨z, mem_sphere_zero_iff_norm.mpr h2, hzeq⟩
        · exact (hnotO ⟨z, mem_openAnnulus_iff.mpr
            ⟨lt_of_le_of_ne hzn.1 (Ne.symm h1), lt_of_le_of_ne hzn.2 h2⟩, hzeq⟩).elim
    exact ⟨ha, hb, hsplit aI ha_in_A (p.2.2.2.2.2.1 ha), hsplit bI hb_in_A (p.2.2.2.2.2.2 hb)⟩
  -- Key non-bouncing lemma: two distinct components of `O_e e` cannot share an endpoint.
  have hno_bounce : ∀ (e : Fin G.numEdges) {t₁ t₂ : I},
      t₁ ∈ O_e e → t₂ ∈ O_e e →
      openRightEnd (O_e e) t₁ ≠ openLeftEnd (O_e e) t₂ := by
    intro e t₁ t₂ ht₁ ht₂ heq
    have p₁ := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) ht₁
    have p₂ := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) ht₂
    obtain ⟨ha₂, -, ha₂K, -⟩ := hEnd_mem e ht₂
    let cI : I := ⟨openLeftEnd (O_e e) t₂, ha₂⟩
    have hc_memU : cI ∈ U_e e := by
      rcases ha₂K with ⟨z, -, hzeq⟩ | ⟨z, -, hzeq⟩ <;> exact ⟨z, hzeq⟩
    have hnbhd : {s : U_e e | (t₁ : ℝ) < (s.val : ℝ) ∧ (s.val : ℝ) < (t₂ : ℝ)} ∈
        𝓝 (⟨cI, hc_memU⟩ : U_e e) := by
      have hopen : IsOpen {s : U_e e | (t₁ : ℝ) < (s.val : ℝ) ∧ (s.val : ℝ) < (t₂ : ℝ)} :=
        (isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_subtypeVal)).inter
          (isOpen_lt (continuous_subtypeVal.comp continuous_subtypeVal) continuous_const)
      refine hopen.mem_nhds ⟨?_, p₂.2.1⟩
      change (t₁ : ℝ) < openLeftEnd (O_e e) t₂; rw [← heq]; exact p₁.2.2.1
    have hopen_in : ∀ s : U_e e, (t₁ : ℝ) < (s.val : ℝ) → (s.val : ℝ) < (t₂ : ℝ) →
        s.val ≠ cI → s.val ∈ O_e e := fun s hs1 hs2 hne ↦ by
      rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hlt | hgt
      · exact p₁.2.2.2.2.1 s.val (p₁.2.1.trans hs1) (heq.symm ▸ hlt)
      · exact p₂.2.2.2.2.1 s.val hgt (hs2.trans p₂.2.2.1)
    rcases ha₂K with ⟨z, hz, hzeq⟩ | ⟨z, hz, hzeq⟩
    · have hρc : ρ_e e ⟨cI, hc_memU⟩ = r₁ := by
        have hiz : invMap e ⟨cI, hc_memU⟩ = z :=
          hφ.injective ((hinv_eq e ⟨cI, hc_memU⟩).trans hzeq.symm)
        simpa [ρ_e, hiz] using mem_sphere_zero_iff_norm.mp hz
      refine hr₁_notBad (mem_iUnion.mpr
        ⟨e, Or.inl ⟨⟨cI, hc_memU⟩, hρc, _, hnbhd, fun s hs ↦ ?_⟩⟩)
      by_cases hsc : s.val = cI
      · have : s = ⟨cI, hc_memU⟩ := Subtype.ext hsc
        rw [this]
      · obtain ⟨w, hw, hweq⟩ := hopen_in s hs.1 hs.2 hsc
        have hiw : invMap e s = w := hφ.injective ((hinv_eq e s).trans hweq.symm)
        rw [hρc]; dsimp [ρ_e]; rw [hiw]; exact (mem_openAnnulus_iff.mp hw).1.le
    · have hρc : ρ_e e ⟨cI, hc_memU⟩ = r₂ := by
        have hiz : invMap e ⟨cI, hc_memU⟩ = z :=
          hφ.injective ((hinv_eq e ⟨cI, hc_memU⟩).trans hzeq.symm)
        simpa [ρ_e, hiz] using mem_sphere_zero_iff_norm.mp hz
      refine hr₂_notBad (mem_iUnion.mpr
        ⟨e, Or.inr ⟨⟨cI, hc_memU⟩, hρc, _, hnbhd, fun s hs ↦ ?_⟩⟩)
      by_cases hsc : s.val = cI
      · have : s = ⟨cI, hc_memU⟩ := Subtype.ext hsc
        rw [this]
      · obtain ⟨w, hw, hweq⟩ := hopen_in s hs.1 hs.2 hsc
        have hiw : invMap e s = w := hφ.injective ((hinv_eq e s).trans hweq.symm)
        rw [hρc]; dsimp [ρ_e]; rw [hiw]; exact (mem_openAnnulus_iff.mp hw).2.le
  -- Step 4: Define `B` (type-(1,1) + `sphere 0 r₁`) and `T` (type-(2,2) + `sphere 0 r₂`).
  let isSideComp (K : Fin G.numEdges → Set I) (e : Fin G.numEdges) (t : I) : Prop :=
    ∃ ht : t ∈ O_e e,
      ∃ (ha : openLeftEnd (O_e e) t ∈ Icc (0 : ℝ) 1)
        (hb : openRightEnd (O_e e) t ∈ Icc (0 : ℝ) 1),
        (⟨openLeftEnd (O_e e) t, ha⟩ : I) ∈ K e ∧
        (⟨openRightEnd (O_e e) t, hb⟩ : I) ∈ K e
  let sideSet (r : ℝ) (K : Fin G.numEdges → Set I) : Set ℂ :=
    sphere (0 : ℂ) r ∪
    {z : ℂ | z ∈ openAnnulus r₁ r₂ ∧ ∃ (e : Fin G.numEdges) (t : I),
      isSideComp K e t ∧ φ z = G.edge e t}
  -- Unified closedness proof for both `B = sideSet r₁ K₁` and `T = sideSet r₂ K₂`.
  have hSide_closed : ∀ (r r' : ℝ) (K : Fin G.numEdges → Set I) (A_far : Set ℂ),
      (r = r₁ ∧ r' = r₂ ∧ K = K₁ ∧ A_far = closedAnnulus ((r₁ + r₂) / 2) r₂) ∨
      (r = r₂ ∧ r' = r₁ ∧ K = K₂ ∧ A_far = closedAnnulus r₁ ((r₁ + r₂) / 2)) →
      IsClosed (sideSet r K) := by
    intro r r' K A_far hspec
    have hK_cl : ∀ e, IsClosed (K e) := by
      rcases hspec with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
      · exact hK₁_cl
      · exact hK₂_cl
    have hK_norm : ∀ e s, s ∈ K e → ∃ w, ‖w‖ = r ∧ φ w = G.edge e s := by
      intro e s hs
      rcases hspec with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩
      · obtain ⟨w, hw, heq⟩ := hs; exact ⟨w, mem_sphere_zero_iff_norm.mp hw, heq⟩
      · obtain ⟨w, hw, heq⟩ := hs; exact ⟨w, mem_sphere_zero_iff_norm.mp hw, heq⟩
    have hsub_ann : sideSet r K ⊆ closedAnnulus r₁ r₂ := by
      rintro z (hs | ⟨ho, -⟩)
      · rcases hspec with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩
        · rw [mem_closedAnnulus_iff, mem_sphere_zero_iff_norm.mp hs]
          exact ⟨le_rfl, hr₁₂.le⟩
        · rw [mem_closedAnnulus_iff, mem_sphere_zero_iff_norm.mp hs]
          exact ⟨hr₁₂.le, le_rfl⟩
      · exact openAnnulus_subset_closedAnnulus ho
    rw [← isSeqClosed_iff_isClosed]
    intro seq z hseq hz
    have hz_ann : z ∈ closedAnnulus r₁ r₂ :=
      isCompact_closedAnnulus.isClosed.mem_of_tendsto hz
        (Filter.Eventually.of_forall fun n ↦ hsub_ann (hseq n))
    have hzn := mem_closedAnnulus_iff.mp hz_ann
    by_cases hzr : ‖z‖ = r
    · exact Or.inl (mem_sphere_zero_iff_norm.mpr hzr)
    · have hne_ev : ∀ᶠ n in Filter.atTop, ‖seq n‖ ≠ r :=
        (hz.norm).eventually (isOpen_ne.mem_nhds hzr)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hne_ev
      have htail : ∀ n ≥ N₀, ∃ e : Fin G.numEdges, ∃ t : I,
          isSideComp K e t ∧ φ (seq n) = G.edge e t := fun n hn ↦ by
        rcases hseq n with hs | ⟨_, e, t, hSt, hfeq⟩
        · exact (hN₀ n hn (mem_sphere_zero_iff_norm.mp hs)).elim
        · exact ⟨e, t, hSt, hfeq⟩
      let eOf : ℕ → Fin G.numEdges := fun k ↦ (htail (k + N₀) (by omega)).choose
      obtain ⟨e, he_inf⟩ := Finite.exists_infinite_fiber eOf
      obtain ⟨idx, hidx_strict, hidx_e⟩ :=
        exists_strictMono_of_infinite_fiber (Set.infinite_coe_iff.mp he_inf)
      let tn : ℕ → I := fun n ↦ (htail (idx n + N₀) (by omega)).choose_spec.choose
      have htn_S : ∀ n, isSideComp K e (tn n) := fun n ↦ by
        have h := (htail (idx n + N₀) (by omega)).choose_spec.choose_spec.1
        change isSideComp K (eOf (idx n)) (tn n) at h
        rwa [hidx_e n] at h
      have htn_eq : ∀ n, φ (seq (idx n + N₀)) = G.edge e (tn n) := fun n ↦ by
        have h := (htail (idx n + N₀) (by omega)).choose_spec.choose_spec.2
        change φ (seq (idx n + N₀)) = G.edge (eOf (idx n)) (tn n) at h
        rwa [hidx_e n] at h
      obtain ⟨t, -, ψ, hψ_strict, hψ_tend⟩ := isCompact_univ.tendsto_subseq (x := tn)
        (fun _ ↦ mem_univ _)
      have hseq_sub : Filter.Tendsto (fun n ↦ seq (idx (ψ n) + N₀)) Filter.atTop (𝓝 z) :=
        hz.comp ((Filter.tendsto_add_atTop_nat N₀).comp
          (hidx_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop))
      have hφz : φ z = G.edge e t := by
        have h1 : Filter.Tendsto (fun n ↦ G.edge e (tn (ψ n))) Filter.atTop (𝓝 (φ z)) := by
          simpa only [Function.comp_def, htn_eq] using (hφ.continuous.tendsto z).comp hseq_sub
        exact tendsto_nhds_unique h1 (((G.edge e).continuous.tendsto t).comp hψ_tend)
      by_cases hzr' : ‖z‖ = r'
      · exfalso
        have hAfar_comp : IsCompact A_far := by
          rcases hspec with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
          · exact isCompact_closedAnnulus
          · exact isCompact_closedAnnulus
        let Kfar : Set I := (G.edge e) ⁻¹' (φ '' A_far)
        have hKfar_cl : IsClosed Kfar :=
          (hAfar_comp.image hφ.continuous).isClosed.preimage (G.edge e).continuous
        have hdj_far : Disjoint Kfar (K e) := by
          rw [disjoint_left]
          rintro s ⟨w₁, hw₁, h1⟩ hsK
          obtain ⟨w₂, hw₂, h2⟩ := hK_norm e s hsK
          have hw : w₁ = w₂ := hφ.injective (h1.trans h2.symm)
          subst hw
          rcases hspec with ⟨hr1, -, -, rfl⟩ | ⟨hr2, -, -, rfl⟩
          · linarith [(mem_closedAnnulus_iff.mp hw₁).1]
          · linarith [(mem_closedAnnulus_iff.mp hw₁).2]
        obtain ⟨δ, hδ, hδ_sep⟩ := exists_sep_dist_I hKfar_cl (hK_cl e) hdj_far
        have hfar_ev : ∀ᶠ n in Filter.atTop, seq (idx (ψ n) + N₀) ∈ A_far := by
          rcases hspec with ⟨-, hr'2, -, rfl⟩ | ⟨-, hr'1, -, rfl⟩
          · have hlt : (r₁ + r₂) / 2 < ‖z‖ := by linarith
            filter_upwards [(hseq_sub.norm).eventually (Ioi_mem_nhds hlt)] with n hn
            exact mem_closedAnnulus_iff.mpr ⟨hn.le,
              (mem_closedAnnulus_iff.mp (hsub_ann (hseq _))).2⟩
          · have hlt : ‖z‖ < (r₁ + r₂) / 2 := by linarith
            filter_upwards [(hseq_sub.norm).eventually (Iio_mem_nhds hlt)] with n hn
            exact mem_closedAnnulus_iff.mpr
              ⟨(mem_closedAnnulus_iff.mp (hsub_ann (hseq _))).1, hn.le⟩
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hfar_ev
        let P_far : Set (ℝ × ℝ) := {q : ℝ × ℝ | ∃ n ≥ N₁,
          q = (openLeftEnd (O_e e) (tn (ψ n)), openRightEnd (O_e e) (tn (ψ n)))}
        have hP_fin : P_far.Finite := by
          refine finite_intervals_of_length_ge hδ ?_ ?_
          · rintro q ⟨n, hn, rfl⟩
            obtain ⟨htnO, ha, -, hKa, -⟩ := htn_S (ψ n)
            have pn := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) htnO
            have hmem_far : tn (ψ n) ∈ Kfar :=
              ⟨seq (idx (ψ n) + N₀), hN₁ n hn, htn_eq (ψ n)⟩
            have hdist := hδ_sep (tn (ψ n)) hmem_far ⟨openLeftEnd (O_e e) (tn (ψ n)), ha⟩ hKa
            rw [abs_of_pos (sub_pos.mpr pn.2.1)] at hdist
            exact ⟨pn.1, by linarith [pn.2.2.1], pn.2.2.2.1⟩
          · rintro q₁ ⟨n₁, _, rfl⟩ q₂ ⟨n₂, _, rfl⟩ hne
            rcases openEnds_eq_or_disjoint (hO_open e) (hO_no0 e) (hO_no1 e)
                (htn_S (ψ n₁)).1 (htn_S (ψ n₂)).1 with ⟨h1, h2⟩ | h | h
            · exact (hne (Prod.ext h1 h2)).elim
            · exact Or.inl h
            · exact Or.inr h
        let _ : Finite P_far := hP_fin.to_subtype
        let qOf : ℕ → P_far := fun k ↦
          ⟨(openLeftEnd (O_e e) (tn (ψ (k + N₁))), openRightEnd (O_e e) (tn (ψ (k + N₁)))),
            ⟨k + N₁, by omega, rfl⟩⟩
        obtain ⟨qstar, hq_inf⟩ := Finite.exists_infinite_fiber qOf
        obtain ⟨nstar, -, hqstar_eq⟩ := qstar.property
        obtain ⟨jdx, hjdx_strict, hjdx_q⟩ :=
          exists_strictMono_of_infinite_fiber (Set.infinite_coe_iff.mp hq_inf)
        have hsub_t : Filter.Tendsto (fun n ↦ (tn (ψ (jdx n + N₁)) : ℝ))
            Filter.atTop (𝓝 (t : ℝ)) :=
          (continuous_subtypeVal.tendsto t).comp
            (hψ_tend.comp ((Filter.tendsto_add_atTop_nat N₁).comp hjdx_strict.tendsto_atTop))
        have ht_in_Icc : (t : ℝ) ∈ Icc qstar.val.1 qstar.val.2 := by
          refine isClosed_Icc.mem_of_tendsto hsub_t (Filter.Eventually.of_forall fun n ↦ ?_)
          have hqn : (openLeftEnd (O_e e) (tn (ψ (jdx n + N₁))),
              openRightEnd (O_e e) (tn (ψ (jdx n + N₁)))) = qstar.val :=
            congrArg Subtype.val (hjdx_q n)
          have pn := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) (htn_S (ψ (jdx n + N₁))).1
          rw [← hqn]; exact ⟨pn.2.1.le, pn.2.2.1.le⟩
        obtain ⟨hnO, ha, hb, hKa, hKb⟩ := htn_S (ψ nstar)
        have pnstar := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) hnO
        have ht_notO : t ∉ O_e e := fun ⟨w, hw, hweq⟩ ↦ by
          have hzw : z = w := hφ.injective (hφz.trans hweq.symm)
          subst hzw
          rcases hspec with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩
          · linarith [(mem_openAnnulus_iff.mp hw).2]
          · linarith [(mem_openAnnulus_iff.mp hw).1]
        rw [hqstar_eq] at ht_in_Icc
        have ht_end : (t : ℝ) = openLeftEnd (O_e e) (tn (ψ nstar)) ∨
            (t : ℝ) = openRightEnd (O_e e) (tn (ψ nstar)) := by
          by_contra hne; push Not at hne
          exact ht_notO (pnstar.2.2.2.2.1 t
            (lt_of_le_of_ne ht_in_Icc.1 (Ne.symm hne.1))
            (lt_of_le_of_ne ht_in_Icc.2 hne.2))
        rcases ht_end with hteq | hteq
        · have htK : t ∈ K e := by convert hKa using 1; exact Subtype.ext hteq
          obtain ⟨w, hw, hweq⟩ := hK_norm e t htK
          have hzw : z = w := hφ.injective (hφz.trans hweq.symm)
          subst hzw; exact hzr hw
        · have htK : t ∈ K e := by convert hKb using 1; exact Subtype.ext hteq
          obtain ⟨w, hw, hweq⟩ := hK_norm e t htK
          have hzw : z = w := hφ.injective (hφz.trans hweq.symm)
          subst hzw; exact hzr hw
      · have hz_open : z ∈ openAnnulus r₁ r₂ := by
          rcases hspec with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
          · exact mem_openAnnulus_iff.mpr
              ⟨lt_of_le_of_ne hzn.1 (Ne.symm hzr), lt_of_le_of_ne hzn.2 hzr'⟩
          · exact mem_openAnnulus_iff.mpr
              ⟨lt_of_le_of_ne hzn.1 (Ne.symm hzr'), lt_of_le_of_ne hzn.2 hzr⟩
        have ht_O : t ∈ O_e e := ⟨z, hz_open, hφz⟩
        have p := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) ht_O
        have hopen_int : IsOpen {s : I | openLeftEnd (O_e e) t < (s : ℝ) ∧
            (s : ℝ) < openRightEnd (O_e e) t} :=
          (isOpen_lt continuous_const continuous_subtypeVal).inter
            (isOpen_lt continuous_subtypeVal continuous_const)
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
          (hψ_tend.eventually (hopen_int.mem_nhds ⟨p.2.1, p.2.2.1⟩))
        have hN₁' : openLeftEnd (O_e e) t < (tn (ψ N₁) : ℝ) ∧
            (tn (ψ N₁) : ℝ) < openRightEnd (O_e e) t := hN₁ N₁ le_rfl
        have hn_in : tn (ψ N₁) ∈ O_e e := (htn_S (ψ N₁)).1
        have heq_ends : openLeftEnd (O_e e) t = openLeftEnd (O_e e) (tn (ψ N₁)) ∧
            openRightEnd (O_e e) t = openRightEnd (O_e e) (tn (ψ N₁)) := by
          rcases openEnds_eq_or_disjoint (hO_open e) (hO_no0 e) (hO_no1 e) ht_O hn_in with
            h | hle | hle
          · exact h
          · exfalso
            have pn := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) hn_in
            linarith [hN₁'.2, pn.2.1]
          · exfalso
            have pn := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) hn_in
            linarith [hN₁'.1, pn.2.2.1]
        obtain ⟨-, ha, hb, hKa, hKb⟩ := htn_S (ψ N₁)
        refine Or.inr ⟨hz_open, e, t,
          ⟨ht_O, heq_ends.1 ▸ ha, heq_ends.2 ▸ hb, ?_, ?_⟩, hφz⟩
        · convert hKa using 1; exact Subtype.ext heq_ends.1
        · convert hKb using 1; exact Subtype.ext heq_ends.2
  let B : Set ℂ := sideSet r₁ K₁
  let T : Set ℂ := sideSet r₂ K₂
  have hB_sub_ann : B ⊆ closedAnnulus r₁ r₂ := by
    rintro z (hs | ⟨ho, -⟩)
    · rw [mem_closedAnnulus_iff, mem_sphere_zero_iff_norm.mp hs]; exact ⟨le_rfl, hr₁₂.le⟩
    · exact openAnnulus_subset_closedAnnulus ho
  have hT_sub_ann : T ⊆ closedAnnulus r₁ r₂ := by
    rintro z (hs | ⟨ho, -⟩)
    · rw [mem_closedAnnulus_iff, mem_sphere_zero_iff_norm.mp hs]; exact ⟨hr₁₂.le, le_rfl⟩
    · exact openAnnulus_subset_closedAnnulus ho
  have hB_comp : IsCompact B := isCompact_closedAnnulus.of_isClosed_subset
    (hSide_closed r₁ r₂ K₁ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hB_sub_ann
  have hT_comp : IsCompact T := isCompact_closedAnnulus.of_isClosed_subset
    (hSide_closed r₂ r₁ K₂ _ (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) hT_sub_ann
  have hBT_disj : Disjoint B T := by
    rw [disjoint_left]
    rintro z (h1 | ⟨ho, e₁, t₁, hB₁, heq₁⟩) (h2 | ⟨ho2, e₂, t₂, hT₂, heq₂⟩)
    · linarith [mem_sphere_zero_iff_norm.mp h1, mem_sphere_zero_iff_norm.mp h2]
    · linarith [mem_sphere_zero_iff_norm.mp h1, (mem_openAnnulus_iff.mp ho2).1]
    · linarith [mem_sphere_zero_iff_norm.mp h2, (mem_openAnnulus_iff.mp ho).2]
    · have ht₁_open : t₁ ∈ Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_ne t₁.property.1 (Ne.symm fun h ↦ hO_no0 e₁ (h ▸ hB₁.1)),
         lt_of_le_of_ne t₁.property.2 fun h ↦ hO_no1 e₁ (h ▸ hB₁.1)⟩
      have he_eq : e₁ = e₂ := by
        by_contra hne
        exact G.edge_open_disjoint_edge e₁ e₂ hne t₁ ht₁_open t₂
          (heq₁.symm.trans heq₂)
      subst he_eq
      have ht_eq : t₁ = t₂ := G.edge_injective e₁ (heq₁.symm.trans heq₂)
      subst ht_eq
      obtain ⟨-, ha₁, -, hKa₁, -⟩ := hB₁
      obtain ⟨-, ha₂, -, hKa₂, -⟩ := hT₂
      obtain ⟨w₁, hw₁, h1⟩ := hKa₁
      obtain ⟨w₂, hw₂, h2⟩ := hKa₂
      have hw : w₁ = w₂ := hφ.injective (h1.trans h2.symm)
      subst hw
      linarith [mem_sphere_zero_iff_norm.mp hw₁, mem_sphere_zero_iff_norm.mp hw₂]
  -- Step 5: Collect the finitely many spanning components across all edges.
  let SpanSet : Set (Fin G.numEdges × ℝ × ℝ) :=
    {x | ∃ t ∈ O_e x.1, x.2 = (openLeftEnd (O_e x.1) t, openRightEnd (O_e x.1) t) ∧
      ∃ (ha : x.2.1 ∈ Icc (0 : ℝ) 1) (hb : x.2.2 ∈ Icc (0 : ℝ) 1),
        ((⟨x.2.1, ha⟩ : I) ∈ K₁ x.1 ∧ (⟨x.2.2, hb⟩ : I) ∈ K₂ x.1) ∨
        ((⟨x.2.1, ha⟩ : I) ∈ K₂ x.1 ∧ (⟨x.2.2, hb⟩ : I) ∈ K₁ x.1)}
  have hSpan_fin : SpanSet.Finite := by
    have hfin_e : ∀ e : Fin G.numEdges,
        ({q : ℝ × ℝ | (e, q) ∈ SpanSet}).Finite := fun e ↦ by
      have hdjK : Disjoint (K₁ e) (K₂ e) := by
        rw [disjoint_left]
        rintro s ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩
        have := hφ.injective (h1.trans h2.symm); subst this
        linarith [mem_sphere_zero_iff_norm.mp hw₁, mem_sphere_zero_iff_norm.mp hw₂]
      obtain ⟨δ, hδ, hδ_sep⟩ := exists_sep_dist_I (hK₁_cl e) (hK₂_cl e) hdjK
      refine finite_intervals_of_length_ge hδ ?_ ?_
      · rintro ⟨a, b⟩ ⟨t, htO, hqeq, ha, hb, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
        · have ha_eq : a = openLeftEnd (O_e e) t := congrArg Prod.fst hqeq
          have hb_eq : b = openRightEnd (O_e e) t := congrArg Prod.snd hqeq
          have p := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) htO
          have hd := hδ_sep ⟨a, ha⟩ h1 ⟨b, hb⟩ h2
          rw [abs_of_neg (by linarith [p.2.1, p.2.2.1])] at hd
          exact ⟨by linarith [p.1], by linarith, by linarith [p.2.2.2.1]⟩
        · have ha_eq : a = openLeftEnd (O_e e) t := congrArg Prod.fst hqeq
          have hb_eq : b = openRightEnd (O_e e) t := congrArg Prod.snd hqeq
          have p := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) htO
          have hd := hδ_sep ⟨b, hb⟩ h1 ⟨a, ha⟩ h2
          rw [abs_of_pos (by linarith [p.2.1, p.2.2.1])] at hd
          exact ⟨by linarith [p.1], by linarith, by linarith [p.2.2.2.1]⟩
      · rintro ⟨a₁, b₁⟩ ⟨t₁, ht₁, hq₁, -⟩
          ⟨a₂, b₂⟩ ⟨t₂, ht₂, hq₂, -⟩ hne
        have ha₁ := congrArg Prod.fst hq₁; have hb₁ := congrArg Prod.snd hq₁
        have ha₂ := congrArg Prod.fst hq₂; have hb₂ := congrArg Prod.snd hq₂
        dsimp at ha₁ hb₁ ha₂ hb₂
        rcases openEnds_eq_or_disjoint (hO_open e) (hO_no0 e) (hO_no1 e) ht₁ ht₂ with
          ⟨h1, h2⟩ | h | h
        · exact (hne (Prod.ext (by linarith) (by linarith))).elim
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    have hcov : SpanSet ⊆
        ⋃ e : Fin G.numEdges, (fun q ↦ (e, q)) '' {q | (e, q) ∈ SpanSet} := by
      rintro ⟨e, q⟩ h; exact mem_iUnion.mpr ⟨e, q, h, rfl⟩
    exact (Set.finite_iUnion fun e ↦ (hfin_e e).image _).subset hcov
  let spanFin : Finset (Fin G.numEdges × ℝ × ℝ) := hSpan_fin.toFinset
  let p : ℕ := spanFin.card
  let eSpan : Fin p ≃ spanFin := spanFin.equivFin.symm
  have hspan_mem : ∀ k : Fin p, (eSpan k).val ∈ SpanSet := fun k ↦
    hSpan_fin.mem_toFinset.mp (eSpan k).property
  have hspan_dir : ∀ k : Fin p, ∃ (c : C(I, I)),
      (∀ s : I, (c s : ℝ) ∈ Icc (eSpan k).val.2.1 (eSpan k).val.2.2) ∧
      (∀ s ∈ Ioo (0 : I) 1, (c s : ℝ) ∈ Ioo (eSpan k).val.2.1 (eSpan k).val.2.2) ∧
      Function.Injective c ∧
      c 0 ∈ K₁ (eSpan k).val.1 ∧ c 1 ∈ K₂ (eSpan k).val.1 := by
    intro k
    obtain ⟨t, htO, hqeq, ha, hb, hcase⟩ := hspan_mem k
    have pO := openEnds_props (hO_open (eSpan k).val.1) (hO_no0 _) (hO_no1 _) htO
    have hab : (eSpan k).val.2.1 < (eSpan k).val.2.2 := by
      have h1 := congrArg Prod.fst hqeq; have h2 := congrArg Prod.snd hqeq
      dsimp at h1 h2; rw [h1, h2]; exact pO.2.1.trans pO.2.2.1
    rcases hcase with ⟨hK1, hK2⟩ | ⟨hK2, hK1⟩
    · let c : C(I, I) :=
        ⟨fun s ↦ ⟨(1 - (s : ℝ)) * (eSpan k).val.2.1 + (s : ℝ) * (eSpan k).val.2.2,
          ⟨by nlinarith [s.property.1, s.property.2, ha.1, hb.1], by nlinarith [s.property.1,
              s.property.2, ha.2, hb.2]⟩⟩,
          ((continuous_const.sub continuous_subtypeVal).mul continuous_const |>.add
            (continuous_subtypeVal.mul continuous_const)).subtype_mk _⟩
      refine ⟨c, fun s ↦ ⟨by dsimp [c]; nlinarith [s.property.1, s.property.2],
          by dsimp [c]; nlinarith [s.property.1, s.property.2]⟩,
        fun s hs ↦
          ⟨by dsimp [c]; nlinarith [show (0 : ℝ) < s from hs.1, show (s : ℝ) < 1 from hs.2],
           by dsimp [c]; nlinarith [show (0 : ℝ) < s from hs.1, show (s : ℝ) < 1 from hs.2]⟩,
        fun s₁ s₂ h ↦ Subtype.ext (by
          have hv := congrArg Subtype.val h; dsimp [c] at hv; nlinarith),
        by convert hK1 using 1; exact Subtype.ext (by simp [c]),
        by convert hK2 using 1; exact Subtype.ext (by simp [c])⟩
    · let c : C(I, I) :=
        ⟨fun s ↦ ⟨(s : ℝ) * (eSpan k).val.2.1 + (1 - (s : ℝ)) * (eSpan k).val.2.2,
          ⟨by nlinarith [s.property.1, s.property.2, ha.1, hb.1], by nlinarith [s.property.1,
              s.property.2, ha.2, hb.2]⟩⟩,
          ((continuous_subtypeVal.mul continuous_const).add
            ((continuous_const.sub continuous_subtypeVal).mul continuous_const)).subtype_mk _⟩
      refine ⟨c, fun s ↦ ⟨by dsimp [c]; nlinarith [s.property.1, s.property.2],
          by dsimp [c]; nlinarith [s.property.1, s.property.2]⟩,
        fun s hs ↦
          ⟨by dsimp [c]; nlinarith [show (0 : ℝ) < s from hs.1, show (s : ℝ) < 1 from hs.2],
           by dsimp [c]; nlinarith [show (0 : ℝ) < s from hs.1, show (s : ℝ) < 1 from hs.2]⟩,
        fun s₁ s₂ h ↦ Subtype.ext (by
          have hv := congrArg Subtype.val h; dsimp [c] at hv; nlinarith),
        by convert hK1 using 1; exact Subtype.ext (by simp [c]),
        by convert hK2 using 1; exact Subtype.ext (by simp [c])⟩
  let cSpan : Fin p → C(I, I) := fun k ↦ (hspan_dir k).choose
  have hcSpan_Icc : ∀ k s, (cSpan k s : ℝ) ∈ Icc (eSpan k).val.2.1 (eSpan k).val.2.2 :=
    fun k ↦ (hspan_dir k).choose_spec.1
  have hcSpan_Ioo : ∀ k, ∀ s ∈ Ioo (0 : I) 1,
      (cSpan k s : ℝ) ∈ Ioo (eSpan k).val.2.1 (eSpan k).val.2.2 :=
    fun k ↦ (hspan_dir k).choose_spec.2.1
  have hcSpan_inj : ∀ k, Function.Injective (cSpan k) :=
    fun k ↦ (hspan_dir k).choose_spec.2.2.1
  have hcSpan_0 : ∀ k, cSpan k 0 ∈ K₁ (eSpan k).val.1 :=
    fun k ↦ (hspan_dir k).choose_spec.2.2.2.1
  have hcSpan_1 : ∀ k, cSpan k 1 ∈ K₂ (eSpan k).val.1 :=
    fun k ↦ (hspan_dir k).choose_spec.2.2.2.2
  have hcSpan_in_U : ∀ k s, cSpan k s ∈ U_e (eSpan k).val.1 := fun k s ↦ by
    by_cases h0 : s = 0
    · subst h0; obtain ⟨w, -, hw⟩ := hcSpan_0 k; exact ⟨w, hw⟩
    · by_cases h1 : s = 1
      · subst h1; obtain ⟨w, -, hw⟩ := hcSpan_1 k; exact ⟨w, hw⟩
      · obtain ⟨t, htO, hqeq, -⟩ := hspan_mem k
        have pO := openEnds_props (hO_open _) (hO_no0 _) (hO_no1 _) htO
        have ho := hcSpan_Ioo k s ⟨lt_of_le_of_ne s.property.1
            (Ne.symm h0), lt_of_le_of_ne s.property.2 h1⟩
        have h1' := congrArg Prod.fst hqeq; have h2' := congrArg Prod.snd hqeq
        dsimp at h1' h2'
        obtain ⟨w, -, hw⟩ := pO.2.2.2.2.1 (cSpan k s) (h1' ▸ ho.1) (h2' ▸ ho.2)
        exact ⟨w, hw⟩
  let α : Fin p → C(I, ℂ) := fun k ↦
    ⟨fun s ↦ invMap (eSpan k).val.1 ⟨cSpan k s, hcSpan_in_U k s⟩,
      (hinv_cont _).comp ((cSpan k).continuous.subtype_mk (hcSpan_in_U k))⟩
  have hα_φ : ∀ k s, φ (α k s) = G.edge (eSpan k).val.1 (cSpan k s) :=
    fun k s ↦ hinv_eq (eSpan k).val.1 ⟨cSpan k s, hcSpan_in_U k s⟩
  have hα_inj : ∀ k, Function.Injective (α k) := fun k s₁ s₂ h ↦
    hcSpan_inj k (G.edge_injective _ (by rw [← hα_φ, ← hα_φ, h]))
  have hα_0 : ∀ k, α k 0 ∈ sphere (0 : ℂ) r₁ := fun k ↦ by
    obtain ⟨w, hw, hweq⟩ := hcSpan_0 k
    have : α k 0 = w := hφ.injective ((hα_φ k 0).trans hweq.symm)
    rwa [this]
  have hα_1 : ∀ k, α k 1 ∈ sphere (0 : ℂ) r₂ := fun k ↦ by
    obtain ⟨w, hw, hweq⟩ := hcSpan_1 k
    have : α k 1 = w := hφ.injective ((hα_φ k 1).trans hweq.symm)
    rwa [this]
  have hα_open : ∀ k, ∀ s ∈ Ioo (0 : I) 1,
      α k s ∈ openAnnulus r₁ r₂ := fun k s hs ↦ by
    obtain ⟨t, htO, hqeq, -⟩ := hspan_mem k
    have pO := openEnds_props (hO_open _) (hO_no0 _) (hO_no1 _) htO
    have ho := hcSpan_Ioo k s hs
    have h1' := congrArg Prod.fst hqeq; have h2' := congrArg Prod.snd hqeq
    dsimp at h1' h2'
    obtain ⟨w, hw, hweq⟩ := pO.2.2.2.2.1 (cSpan k s) (h1' ▸ ho.1) (h2' ▸ ho.2)
    have : α k s = w := hφ.injective ((hα_φ k s).trans hweq.symm)
    rwa [this]
  have hα_disj : ∀ k l, k ≠ l → Disjoint (range (α k)) (range (α l)) := by
    intro k l hkl
    rw [disjoint_left]
    rintro z ⟨s, rfl⟩ ⟨u, hu⟩
    have hφeq : G.edge (eSpan k).val.1 (cSpan k s) = G.edge (eSpan l).val.1 (cSpan l u) := by
      rw [← hα_φ, ← hα_φ, hu]
    have hck_open : cSpan k s ∈ Ioo (0 : I) 1 := by
      have hcA : G.edge (eSpan k).val.1 (cSpan k s) ∈ φ '' closedAnnulus r₁ r₂ := by
        rw [← hα_φ]
        by_cases h0 : s = 0
        · subst h0; exact ⟨α k 0,
            mem_closedAnnulus_iff.mpr ⟨(mem_sphere_zero_iff_norm.mp (hα_0 k)).ge,
              (mem_sphere_zero_iff_norm.mp (hα_0 k)).le.trans hr₁₂.le⟩, rfl⟩
        · by_cases h1 : s = 1
          · subst h1
            have hn1 := mem_sphere_zero_iff_norm.mp (hα_1 k)
            exact ⟨α k 1,
              mem_closedAnnulus_iff.mpr ⟨hr₁₂.le.trans hn1.ge, hn1.le⟩, rfl⟩
          · exact ⟨α k s, openAnnulus_subset_closedAnnulus (hα_open k s
              ⟨lt_of_le_of_ne s.property.1 (Ne.symm h0), lt_of_le_of_ne s.property.2 h1⟩), rfl⟩
      exact ⟨lt_of_le_of_ne (cSpan k s).property.1 (Ne.symm fun h ↦ (hA_no01 _).1 (h ▸ hcA)),
        lt_of_le_of_ne (cSpan k s).property.2 fun h ↦ (hA_no01 _).2 (h ▸ hcA)⟩
    have he_eq : (eSpan k).val.1 = (eSpan l).val.1 := by
      by_contra hne
      exact G.edge_open_disjoint_edge _ _ hne (cSpan k s) hck_open (cSpan l u) hφeq
    have hc_eq : cSpan k s = cSpan l u :=
      G.edge_injective (eSpan k).val.1 (by rw [← he_eq] at hφeq; exact hφeq)
    obtain ⟨tk, htkO, hqk, -⟩ := hspan_mem k
    obtain ⟨tl, htlO, hql, -⟩ := hspan_mem l
    have htlO' : tl ∈ O_e (eSpan k).val.1 := he_eq ▸ htlO
    have hqk_ne : (eSpan k).val.2 ≠ (eSpan l).val.2 := fun h ↦
      hkl (eSpan.injective (Subtype.ext (Prod.ext he_eq h)))
    rcases openEnds_eq_or_disjoint (hO_open (eSpan k).val.1) (hO_no0 _) (hO_no1 _) htkO htlO' with
      ⟨h1, h2⟩ | hle | hle
    · apply hqk_ne
      have h1' : (eSpan k).val.2.1 = openLeftEnd (O_e (eSpan k).val.1) tk := congrArg Prod.fst hqk
      have h2' : (eSpan k).val.2.2 = openRightEnd (O_e (eSpan k).val.1) tk := congrArg Prod.snd hqk
      have h3' : (eSpan l).val.2.1 = openLeftEnd (O_e (eSpan k).val.1) tl := by
        have := congrArg Prod.fst hql; simpa [he_eq] using this
      have h4' : (eSpan l).val.2.2 = openRightEnd (O_e (eSpan k).val.1) tl := by
        have := congrArg Prod.snd hql; simpa [he_eq] using this
      exact Prod.ext (by linarith) (by linarith)
    · have hne_end := hno_bounce (eSpan k).val.1 htkO htlO'
      have hlt : openRightEnd (O_e (eSpan k).val.1) tk < openLeftEnd (O_e (eSpan k).val.1) tl :=
        lt_of_le_of_ne hle hne_end
      have hc1 := (hcSpan_Icc k s).2
      have hc2 := (hcSpan_Icc l u).1
      rw [hc_eq] at hc1
      have h1' : (eSpan k).val.2.2 = openRightEnd (O_e (eSpan k).val.1) tk := congrArg Prod.snd hqk
      have h2' : (eSpan l).val.2.1 = openLeftEnd (O_e (eSpan k).val.1) tl := by
        have := congrArg Prod.fst hql; simpa [he_eq] using this
      linarith
    · have hne_end := hno_bounce (eSpan k).val.1 htlO' htkO
      have hlt : openRightEnd (O_e (eSpan k).val.1) tl < openLeftEnd (O_e (eSpan k).val.1) tk :=
        lt_of_le_of_ne hle hne_end
      have hc1 := (hcSpan_Icc k s).1
      have hc2 := (hcSpan_Icc l u).2
      rw [hc_eq] at hc1
      have h1' : (eSpan k).val.2.1 = openLeftEnd (O_e (eSpan k).val.1) tk := congrArg Prod.fst hqk
      have h2' : (eSpan l).val.2.2 = openRightEnd (O_e (eSpan k).val.1) tl := by
        have := congrArg Prod.snd hql; simpa [he_eq] using this
      linarith
  have hα_not_side : ∀ (r : ℝ) (K : Fin G.numEdges → Set I),
      (r = r₁ ∧ K = K₁) ∨ (r = r₂ ∧ K = K₂) →
      ∀ k, ∀ s ∈ Ioo (0 : I) 1, α k s ∉ sideSet r K := by
    rintro r K hspec k s hs (hsp | ⟨_, e₂, t₂, hS₂, heq₂⟩)
    · rcases hspec with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · linarith [(mem_openAnnulus_iff.mp (hα_open k s hs)).1, mem_sphere_zero_iff_norm.mp hsp]
      · linarith [(mem_openAnnulus_iff.mp (hα_open k s hs)).2, mem_sphere_zero_iff_norm.mp hsp]
    · have hck_open : cSpan k s ∈ Ioo (0 : I) 1 := by
        have hmemO : cSpan k s ∈ O_e (eSpan k).val.1 := ⟨α k s, hα_open k s hs, hα_φ k s⟩
        exact ⟨lt_of_le_of_ne (cSpan k s).property.1 (Ne.symm fun h ↦ hO_no0 _ (h ▸ hmemO)),
          lt_of_le_of_ne (cSpan k s).property.2 fun h ↦ hO_no1 _ (h ▸ hmemO)⟩
      have he_eq : (eSpan k).val.1 = e₂ := by
        by_contra hne
        exact G.edge_open_disjoint_edge _ _ hne (cSpan k s) hck_open t₂
          ((hα_φ k s).symm.trans heq₂)
      subst he_eq
      have ht_eq : cSpan k s = t₂ := G.edge_injective _ ((hα_φ k s).symm.trans heq₂)
      subst ht_eq
      obtain ⟨tk, htkO, hqk, ha, hb, hcase⟩ := hspan_mem k
      have hmemO : cSpan k s ∈ O_e (eSpan k).val.1 := hS₂.1
      have ho := hcSpan_Ioo k s hs
      have h1' : (eSpan k).val.2.1 = openLeftEnd (O_e (eSpan k).val.1) tk := congrArg Prod.fst hqk
      have h2' : (eSpan k).val.2.2 = openRightEnd (O_e (eSpan k).val.1) tk := congrArg Prod.snd hqk
      have heq_ends : openLeftEnd (O_e (eSpan k).val.1) tk =
            openLeftEnd (O_e (eSpan k).val.1) (cSpan k s) ∧
          openRightEnd (O_e (eSpan k).val.1) tk =
              openRightEnd (O_e (eSpan k).val.1) (cSpan k s) := by
        rcases openEnds_eq_or_disjoint (hO_open _) (hO_no0 _) (hO_no1 _) htkO hmemO with
          h | hle | hle
        · exact h
        · exfalso; have pc := openEnds_props (hO_open _) (hO_no0 _) (hO_no1 _) hmemO
          linarith [ho.2, pc.2.1]
        · exfalso; have pc := openEnds_props (hO_open _) (hO_no0 _) (hO_no1 _) hmemO
          linarith [ho.1, pc.2.2.1]
      obtain ⟨-, haS, hbS, hKaS, hKbS⟩ := hS₂
      rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcase with ⟨_, hK2⟩ | ⟨hK2, _⟩
        · obtain ⟨w₁, hw₁, h1⟩ := hKbS; obtain ⟨w₂, hw₂, h2⟩ := hK2
          have hsub : (⟨openRightEnd (O_e (eSpan k).val.1) (cSpan k s), hbS⟩ : I) =
              ⟨(eSpan k).val.2.2, hb⟩ := Subtype.ext (heq_ends.2.symm.trans h2'.symm)
          rw [hsub] at h1
          have := hφ.injective (h1.trans h2.symm); subst this
          linarith [mem_sphere_zero_iff_norm.mp hw₁, mem_sphere_zero_iff_norm.mp hw₂]
        · obtain ⟨w₁, hw₁, h1⟩ := hKaS; obtain ⟨w₂, hw₂, h2⟩ := hK2
          have hsub : (⟨openLeftEnd (O_e (eSpan k).val.1) (cSpan k s), haS⟩ : I) =
              ⟨(eSpan k).val.2.1, ha⟩ := Subtype.ext (heq_ends.1.symm.trans h1'.symm)
          rw [hsub] at h1
          have := hφ.injective (h1.trans h2.symm); subst this
          linarith [mem_sphere_zero_iff_norm.mp hw₁, mem_sphere_zero_iff_norm.mp hw₂]
      · rcases hcase with ⟨hK1, _⟩ | ⟨_, hK1⟩
        · obtain ⟨w₁, hw₁, h1⟩ := hKaS; obtain ⟨w₂, hw₂, h2⟩ := hK1
          have hsub : (⟨openLeftEnd (O_e (eSpan k).val.1) (cSpan k s), haS⟩ : I) =
              ⟨(eSpan k).val.2.1, ha⟩ := Subtype.ext (heq_ends.1.symm.trans h1'.symm)
          rw [hsub] at h1
          have := hφ.injective (h1.trans h2.symm); subst this
          linarith [mem_sphere_zero_iff_norm.mp hw₁, mem_sphere_zero_iff_norm.mp hw₂]
        · obtain ⟨w₁, hw₁, h1⟩ := hKbS; obtain ⟨w₂, hw₂, h2⟩ := hK1
          have hsub : (⟨openRightEnd (O_e (eSpan k).val.1) (cSpan k s), hbS⟩ : I) =
              ⟨(eSpan k).val.2.2, hb⟩ := Subtype.ext (heq_ends.2.symm.trans h2'.symm)
          rw [hsub] at h1
          have := hφ.injective (h1.trans h2.symm); subst this
          linarith [mem_sphere_zero_iff_norm.mp hw₁, mem_sphere_zero_iff_norm.mp hw₂]
  -- Step 6: Apply `exists_jordanCurve_annulus_crossing_spanning`.
  obtain ⟨Γ, hJ, hΓ_open, hΓ_in, hΓ_disj_BT, hΓ_inter⟩ :=
    exists_jordanCurve_annulus_crossing_spanning hr₁_pos hr₁₂ hB_comp hT_comp
      subset_union_left subset_union_left hBT_disj α hα_inj hα_0 hα_1 hα_open hα_disj
      (hα_not_side r₁ K₁ (Or.inl ⟨rfl, rfl⟩))
      (hα_not_side r₂ K₂ (Or.inr ⟨rfl, rfl⟩))
  have hmem_α_of_span : ∀ {e : Fin G.numEdges} {t : I} {z : ℂ},
      t ∈ O_e e → G.edge e t = φ z →
      (e, openLeftEnd (O_e e) t, openRightEnd (O_e e) t) ∈ SpanSet →
      ∃ k : Fin p, z ∈ range (α k) := by
    intro e t z htO hteq hmemSpan
    let k : Fin p := eSpan.symm ⟨_, hSpan_fin.mem_toFinset.mpr hmemSpan⟩
    have hk_eq : (eSpan k).val = (e, openLeftEnd (O_e e) t, openRightEnd (O_e e) t) := by simp [k]
    have pO := openEnds_props (hO_open e) (hO_no0 e) (hO_no1 e) htO
    have hlt : openLeftEnd (O_e e) t < openRightEnd (O_e e) t := pO.2.1.trans pO.2.2.1
    have h0le : (cSpan k 0 : ℝ) ∈ Icc (eSpan k).val.2.1 (eSpan k).val.2.2 := hcSpan_Icc k 0
    have h1le : (cSpan k 1 : ℝ) ∈ Icc (eSpan k).val.2.1 (eSpan k).val.2.2 := hcSpan_Icc k 1
    have hc0_notO : cSpan k 0 ∉ O_e e := fun ⟨w, hw, hweq⟩ ↦ by
      have h0k : cSpan k 0 ∈ K₁ e := by
        have := hcSpan_0 k; rwa [show (eSpan k).val.1 = e from congrArg Prod.fst hk_eq] at this
      obtain ⟨w', hw', hweq'⟩ := h0k
      have := hφ.injective (hweq.trans hweq'.symm); subst this
      linarith [(mem_openAnnulus_iff.mp hw).1, mem_sphere_zero_iff_norm.mp hw']
    have hc1_notO : cSpan k 1 ∉ O_e e := fun ⟨w, hw, hweq⟩ ↦ by
      have h1k : cSpan k 1 ∈ K₂ e := by
        have := hcSpan_1 k; rwa [show (eSpan k).val.1 = e from congrArg Prod.fst hk_eq] at this
      obtain ⟨w', hw', hweq'⟩ := h1k
      have := hφ.injective (hweq.trans hweq'.symm); subst this
      linarith [(mem_openAnnulus_iff.mp hw).2, mem_sphere_zero_iff_norm.mp hw']
    have h0end : (cSpan k 0 : ℝ) = openLeftEnd (O_e e) t ∨
        (cSpan k 0 : ℝ) = openRightEnd (O_e e) t := by
      by_contra hne; push Not at hne; rw [hk_eq] at h0le
      exact hc0_notO (pO.2.2.2.2.1 (cSpan k 0)
        (lt_of_le_of_ne h0le.1 (Ne.symm hne.1)) (lt_of_le_of_ne h0le.2 hne.2))
    have h1end : (cSpan k 1 : ℝ) = openLeftEnd (O_e e) t ∨
        (cSpan k 1 : ℝ) = openRightEnd (O_e e) t := by
      by_contra hne; push Not at hne; rw [hk_eq] at h1le
      exact hc1_notO (pO.2.2.2.2.1 (cSpan k 1)
        (lt_of_le_of_ne h1le.1 (Ne.symm hne.1)) (lt_of_le_of_ne h1le.2 hne.2))
    have hne01 : cSpan k 0 ≠ cSpan k 1 := fun h ↦ by
      have := hcSpan_inj k h; have := congrArg Subtype.val this; norm_num at this
    have ht_between : (t : ℝ) ∈ Icc (min (cSpan k 0 : ℝ) (cSpan k 1 : ℝ))
        (max (cSpan k 0 : ℝ) (cSpan k 1 : ℝ)) := by
      rcases h0end with h0e | h0e <;> rcases h1end with h1e | h1e
      · exact (hne01 (Subtype.ext (h0e.trans h1e.symm))).elim
      · rw [h0e, h1e, min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨pO.2.1.le, pO.2.2.1.le⟩
      · rw [h0e, h1e, min_eq_right hlt.le, max_eq_left hlt.le]
        exact ⟨pO.2.1.le, pO.2.2.1.le⟩
      · exact (hne01 (Subtype.ext (h0e.trans h1e.symm))).elim
    have hivt : (t : ℝ) ∈ range (fun s : I ↦ (cSpan k s : ℝ)) := by
      have hconn : IsConnected (range (fun s : I ↦ (cSpan k s : ℝ))) :=
        isConnected_range (continuous_subtypeVal.comp (cSpan k).continuous)
      rcases le_total (cSpan k 0 : ℝ) (cSpan k 1 : ℝ) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at ht_between
        exact hconn.Icc_subset (mem_range_self 0) (mem_range_self 1) ht_between
      · rw [min_eq_right hle, max_eq_left hle] at ht_between
        exact hconn.Icc_subset (mem_range_self 1) (mem_range_self 0) ht_between
    obtain ⟨s, hs⟩ := hivt
    refine ⟨k, s, hφ.injective ?_⟩
    rw [hα_φ k s, show (eSpan k).val.1 = e from congrArg Prod.fst hk_eq,
      show cSpan k s = t from Subtype.ext hs, hteq]
  refine ⟨Γ, hJ, fun z hz ↦ ?_, (closedBall_subset_closedBall hr₁_gt1.le).trans hΓ_in, ?_⟩
  · have := mem_openAnnulus_iff.mp (hΓ_open hz)
    exact mem_openAnnulus_iff.mpr ⟨hr₁_gt1.trans this.1, this.2.trans hr₂_lt3⟩
  · have hsub : (φ '' Γ) ∩ G.carrier ⊆
        φ '' range (fun k : Fin p ↦ α k ⟨1 / 2, by norm_num, by norm_num⟩) := by
      rintro x ⟨⟨z, hzΓ, rfl⟩, hxG⟩
      have hz_open : z ∈ openAnnulus r₁ r₂ := hΓ_open hzΓ
      rw [EmbeddedSurfaceGraph.mem_carrier_iff] at hxG
      rcases hxG with hxV | ⟨e, t, hteq⟩
      · exact (disjoint_left.mp hV_disj_ann
          ⟨z, openAnnulus_subset_closedAnnulus hz_open, rfl⟩ hxV).elim
      · have htO : t ∈ O_e e := ⟨z, hz_open, hteq.symm⟩
        obtain ⟨ha, hb, haK, hbK⟩ := hEnd_mem e htO
        rcases haK with h1a | h2a <;> rcases hbK with h1b | h2b
        · exact (disjoint_left.mp hΓ_disj_BT hzΓ
            (Or.inl (Or.inr ⟨hz_open, e, t, ⟨htO, ha, hb, h1a, h1b⟩, hteq.symm⟩))).elim
        · obtain ⟨k, hmem_α⟩ :=
            hmem_α_of_span htO hteq ⟨t, htO, rfl, ha, hb, Or.inl ⟨h1a, h2b⟩⟩
          exact ⟨z, hΓ_inter ⟨hzΓ, mem_iUnion.mpr ⟨k, hmem_α⟩⟩, rfl⟩
        · obtain ⟨k, hmem_α⟩ :=
            hmem_α_of_span htO hteq ⟨t, htO, rfl, ha, hb, Or.inr ⟨h2a, h1b⟩⟩
          exact ⟨z, hΓ_inter ⟨hzΓ, mem_iUnion.mpr ⟨k, hmem_α⟩⟩, rfl⟩
        · exact (disjoint_left.mp hΓ_disj_BT hzΓ
            (Or.inr (Or.inr ⟨hz_open, e, t, ⟨htO, ha, hb, h2a, h2b⟩, hteq.symm⟩))).elim
    exact ((Set.finite_range _).image φ).subset hsub

end AnnulusCrossingGraph

/-! ### 2. Inductive Cellular Embedded Graph Theorem and Face-in-Disk Corollary -/

section CellularFaces

private lemma filledHull_subset_ball_of_subset_ball {C : Set ℂ} (hC : IsJordanCurve C)
    {R : ℝ} (hCR : C ⊆ ball (0 : ℂ) R) : filledHull C ⊆ ball (0 : ℂ) R := by
  have hne : C.Nonempty := by
    obtain ⟨e, heS, -, -⟩ := hC.exists_homeomorph_image_sphere
    exact ⟨e 1, heS ▸ ⟨1, by simp, rfl⟩⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hC.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
  have hR₀ : ‖z₀‖ < R := mem_ball_zero_iff.mp (hCR hz₀)
  have hC_sub : C ⊆ closedBall (0 : ℂ) ‖z₀‖ :=
    fun z hz ↦ mem_closedBall_zero_iff.mpr (hmax hz)
  have hcomp_conn : IsConnected (closedBall (0 : ℂ) ‖z₀‖)ᶜ := by
    let r' : ℝ := ‖z₀‖
    have hpre : IsPreconnected (closedBall (0 : ℂ) r')ᶜ := by
      rw [isPreconnected_iff_subset_of_disjoint_closed]
      intro U V hU hV hsub hdj
      by_contra hboth
      rw [not_or] at hboth
      obtain ⟨hU', hV'⟩ := hboth
      rw [not_subset] at hU' hV'
      obtain ⟨z, hz, hzU⟩ := hU'
      obtain ⟨w, hw, hwV⟩ := hV'
      have hzr : r' < ‖z‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hz
      have hwr : r' < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
      set M : ℝ := max ‖z‖ ‖w‖ + 1
      have hM_gt : r' < M := lt_of_lt_of_le hzr (by linarith [le_max_left ‖z‖ ‖w‖])
      have hM_pos : 0 < M := lt_of_le_of_lt (norm_nonneg z₀) hM_gt
      have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg z₀) hzr
      have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (norm_nonneg z₀) hwr
      let rayZ : Set ℂ := (fun t : ℝ ↦ ((t / ‖z‖ : ℝ) : ℂ) * z) '' Icc ‖z‖ M
      let rayW : Set ℂ := (fun t : ℝ ↦ ((t / ‖w‖ : ℝ) : ℂ) * w) '' Icc ‖w‖ M
      let sphM : Set ℂ :=
        (fun θ : ℝ ↦ (M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) '' Icc 0 (2 * π)
      have hrayZ_sub : rayZ ⊆ (closedBall (0 : ℂ) r')ᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (hz_pos.le.trans ht.1) hz_pos.le),
          div_mul_cancel₀ _ hz_pos.ne']
        linarith [ht.1]
      have hrayW_sub : rayW ⊆ (closedBall (0 : ℂ) r')ᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (hw_pos.le.trans ht.1) hw_pos.le),
          div_mul_cancel₀ _ hw_pos.ne']
        linarith [ht.1]
      have hsphM_sub : sphM ⊆ (closedBall (0 : ℂ) r')ᶜ := by
        rintro _ ⟨θ, _, rfl⟩
        rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hM_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
      have hz_ray : z ∈ rayZ :=
        ⟨‖z‖, ⟨le_rfl, by linarith [le_max_left ‖z‖ ‖w‖]⟩, by
          dsimp only; rw [div_self hz_pos.ne', Complex.ofReal_one, one_mul]⟩
      have hw_ray : w ∈ rayW :=
        ⟨‖w‖, ⟨le_rfl, by linarith [le_max_right ‖z‖ ‖w‖]⟩, by
          dsimp only; rw [div_self hw_pos.ne', Complex.ofReal_one, one_mul]⟩
      have hmem_sph : ∀ u : ℂ, ‖u‖ = M → u ∈ sphM := fun u hu ↦ by
        let θ : ℝ := if 0 ≤ Complex.arg u then Complex.arg u else Complex.arg u + 2 * π
        have hθ : θ ∈ Icc 0 (2 * π) := by
          have hlo := Complex.neg_pi_lt_arg u
          have hhi := Complex.arg_le_pi u
          dsimp only [θ]; split_ifs with h
          · exact ⟨h, by linarith [Real.pi_pos]⟩
          · exact ⟨by linarith, by linarith⟩
        refine ⟨θ, hθ, ?_⟩
        dsimp only
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
          dsimp only [θ]; split_ifs
          · rfl
          · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [hexp, ← hu, Complex.norm_mul_exp_arg_mul_I]
      have hZM : ((M / ‖z‖ : ℝ) : ℂ) * z ∈ rayZ ∩ sphM :=
        ⟨⟨M, ⟨by linarith [le_max_left ‖z‖ ‖w‖], le_rfl⟩, rfl⟩,
          hmem_sph _ (by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg hM_pos.le hz_pos.le),
              div_mul_cancel₀ _ hz_pos.ne'])⟩
      have hWM : ((M / ‖w‖ : ℝ) : ℂ) * w ∈ rayW ∩ sphM :=
        ⟨⟨M, ⟨by linarith [le_max_right ‖z‖ ‖w‖], le_rfl⟩, rfl⟩,
          hmem_sph _ (by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg hM_pos.le hw_pos.le),
              div_mul_cancel₀ _ hw_pos.ne'])⟩
      have hcont_rZ : IsPreconnected rayZ := isPreconnected_Icc.image _ (by fun_prop)
      have hcont_rW : IsPreconnected rayW := isPreconnected_Icc.image _ (by fun_prop)
      have hcont_sph : IsPreconnected sphM := isPreconnected_Icc.image _ (by fun_prop)
      have htot : IsPreconnected ((rayZ ∪ sphM) ∪ rayW) :=
        (hcont_rZ.union' ⟨_, hZM⟩ hcont_sph).union' ⟨_, Or.inr hWM.2, hWM.1⟩ hcont_rW
      have htot_compl : (rayZ ∪ sphM) ∪ rayW ⊆ (closedBall (0 : ℂ) r')ᶜ :=
        union_subset (union_subset hrayZ_sub hsphM_sub) hrayW_sub
      have htot_dj : ((rayZ ∪ sphM) ∪ rayW) ∩ (U ∩ V) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hy1 hyU hyV
        have hmem : y ∈ (closedBall (0 : ℂ) r')ᶜ ∩ (U ∩ V) :=
          ⟨htot_compl hy1, hyU, hyV⟩
        rw [hdj] at hmem
        exact hmem
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp htot U V hU hV
          (htot_compl.trans hsub) htot_dj with hsubU | hsubV
      · exact hzU (hsubU (Or.inl (Or.inl hz_ray)))
      · exact hwV (hsubV (Or.inr hw_ray))
    exact ⟨⟨((‖z₀‖ + 1 : ℝ) : ℂ), by
      rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [norm_nonneg z₀])]; linarith⟩, hpre⟩
  have hdisj : Disjoint (closedBall (0 : ℂ) ‖z₀‖)ᶜ C :=
    disjoint_left.mpr fun z hz hzC ↦ hz (hC_sub hzC)
  have hcompl_out : (closedBall (0 : ℂ) ‖z₀‖)ᶜ ⊆ jordanOutside C := by
    rcases hC.subset_jordanInside_or_jordanOutside hcomp_conn.isPreconnected hdisj with hin | hout
    · exfalso
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hC.isBounded_jordanInside
      let w : ℂ := ((max ‖z₀‖ |M| + 1 : ℝ) : ℂ)
      have hw_out : w ∈ (closedBall (0 : ℂ) ‖z₀‖)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [le_max_left ‖z₀‖ |M|, norm_nonneg z₀])]
        linarith [le_max_left ‖z₀‖ |M|]
      have hnorm := hM w (hin hw_out)
      rw [Complex.norm_real, Real.norm_of_nonneg
        (by linarith [le_max_left ‖z₀‖ |M|, norm_nonneg z₀])] at hnorm
      linarith [le_max_right ‖z₀‖ |M|, le_abs_self M]
    · exact hout
  intro z hz
  by_contra hnot
  have hnot_cb : z ∈ (closedBall (0 : ℂ) ‖z₀‖)ᶜ := fun hcb ↦
    hnot (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hcb).trans_lt hR₀))
  exact mem_jordanOutside_iff.mp (hcompl_out hnot_cb) hz

/-- **Inductive Cellular Embedded Graph Theorem (Face-in-Disk Theorem)**:
every compact Hausdorff 2-manifold `S` admits a finite planar open-embedding cover
`φ : Fin N → ℂ → S` (whose unit balls cover `S`) and a finite `EmbeddedSurfaceGraph S` `G`
such that the closure of every complementary face `connectedComponentIn G.carrierᶜ x` lies inside
a single planar chart disk `φ i '' ball 0 3`. -/
theorem exists_embeddedSurfaceGraph_faces_in_disks
    {S E : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ (N : ℕ) (φ : Fin N → ℂ → S) (G : EmbeddedSurfaceGraph S),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (⋃ i, φ i '' ball (0 : ℂ) 1 = univ) ∧
      (∀ x ∈ G.carrierᶜ, ∃ i : Fin N,
        closure (connectedComponentIn G.carrierᶜ x) ⊆ φ i '' ball (0 : ℂ) 3) := by
  classical
  obtain ⟨N, φ, hφ_open, hφ_cov⟩ := exists_finite_openEmbedding_cover_complex (S := S) hE
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ G : EmbeddedSurfaceGraph S,
        ∀ i : Fin N, i.val < m →
          ∃ Γ : Set ℂ, IsJordanCurve Γ ∧ Γ ⊆ openAnnulus 1 3 ∧
            closedBall (0 : ℂ) 1 ⊆ jordanInside Γ ∧ φ i '' Γ ⊆ G.carrier := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨EmbeddedSurfaceGraph.empty, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      intro hmN
      obtain ⟨G, hG⟩ := ih (Nat.le_of_succ_le hmN)
      let i_m : Fin N := ⟨m, hmN⟩
      obtain ⟨Γ, hJ, hΓ_open, hΓ_in, hfin⟩ :=
        exists_jordanCurve_avoiding_surfaceGraph G (hφ_open i_m)
      obtain ⟨G', hG'⟩ := exists_extend_by_jordanCurve G (hφ_open i_m) hJ hfin
      refine ⟨G', fun i hi ↦ ?_⟩
      by_cases hlt : i.val < m
      · obtain ⟨Γᵢ, hJᵢ, hoᵢ, hinᵢ, hsubᵢ⟩ := hG i hlt
        exact ⟨Γᵢ, hJᵢ, hoᵢ, hinᵢ, hsubᵢ.trans (hG' ▸ subset_union_left)⟩
      · have hi_eq : i.val = m := by omega
        have heq : i = i_m := Fin.ext hi_eq
        subst heq
        exact ⟨Γ, hJ, hΓ_open, hΓ_in, hG' ▸ subset_union_right⟩
  obtain ⟨G, hG⟩ := hind N le_rfl
  refine ⟨N, φ, G, hφ_open, hφ_cov, fun x hx ↦ ?_⟩
  have hx_cov : x ∈ ⋃ i : Fin N, φ i '' ball (0 : ℂ) 1 := hφ_cov ▸ mem_univ x
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx_cov
  obtain ⟨Γ, hJ, hΓ_open, hΓ_in, hΓ_sub⟩ := hG i i.isLt
  refine ⟨i, ?_⟩
  let U : Set S := φ i '' jordanInside Γ
  have hU_open : IsOpen U := (hφ_open i).isOpenMap _ hJ.isOpen_jordanInside
  have hK_cl : IsClosed (φ i '' filledHull Γ) :=
    (hJ.isCompact_filledHull.image (hφ_open i).continuous).isClosed
  have hclU_sub : closure U ⊆ φ i '' filledHull Γ :=
    closure_minimal (image_mono (jordanInside_subset_filledHull Γ)) hK_cl
  have hfront_sub : frontier U ⊆ G.carrier := by
    intro y ⟨hycl, hynot⟩
    rw [hU_open.interior_eq] at hynot
    obtain ⟨w, hw_fill, rfl⟩ := hclU_sub hycl
    have hw_not_in : w ∉ jordanInside Γ := fun hwin ↦ hynot ⟨w, hwin, rfl⟩
    have hw_C : w ∈ Γ := by
      by_contra hnotC
      exact hw_not_in (mem_jordanInside_iff.mpr ⟨hw_fill, hnotC⟩)
    exact hΓ_sub ⟨w, hw_C, rfl⟩
  have hcomp_sub_U : connectedComponentIn G.carrierᶜ (φ i z) ⊆ U := by
    have hconn : IsPreconnected (connectedComponentIn G.carrierᶜ (φ i z)) :=
      isPreconnected_connectedComponentIn
    have hxU : φ i z ∈ U := ⟨z, hΓ_in (ball_subset_closedBall hz), rfl⟩
    have hsub_cl := isPreconnected_iff_subset_of_disjoint_closed.mp hconn
      (closure U) Uᶜ isClosed_closure hU_open.isClosed_compl
      (fun y _ ↦ by
        by_cases hyU : y ∈ U
        · exact Or.inl (subset_closure hyU)
        · exact Or.inr hyU)
      (by
        ext y
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        intro hy_cc hycl hyU
        exact (connectedComponentIn_subset G.carrierᶜ (φ i z) hy_cc)
          (hfront_sub ⟨hycl, by rwa [hU_open.interior_eq]⟩))
    rcases hsub_cl with hle_cl | hle_compl
    · intro y hy
      by_contra hyU
      exact (connectedComponentIn_subset G.carrierᶜ (φ i z) hy)
        (hfront_sub ⟨hle_cl hy, by rwa [hU_open.interior_eq]⟩)
    · exfalso
      exact hle_compl (mem_connectedComponentIn hx) hxU
  have hfill_ball : filledHull Γ ⊆ ball (0 : ℂ) 3 :=
    filledHull_subset_ball_of_subset_ball hJ fun w hw ↦
      mem_ball_zero_iff.mpr (mem_openAnnulus_iff.mp (hΓ_open hw)).2
  exact (closure_minimal (hcomp_sub_U.trans (image_mono (jordanInside_subset_filledHull Γ)))
    hK_cl).trans (image_mono hfill_ball)

end CellularFaces

end TopologicalSpace
