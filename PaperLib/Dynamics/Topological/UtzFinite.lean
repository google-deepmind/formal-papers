module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic

/-!
# Utz–Schwartzman Finiteness Theorem for Positively Expansive Homeomorphisms

This module proves the Utz–Schwartzman finiteness theorem on compact metric spaces: every
positively expansive self-homeomorphism `f : X ≃ₜ X` of a compact metric space `X` acts on a finite
space `X` (equivalently, no infinite compact metric space admits a positively expansive
self-homeomorphism). As immediate dynamical consequences on any infinite compact metric space, every
self-homeomorphism admits distinct points in a common `ε`-local forward stable (and backward
unstable) plaque for every `ε > 0`, and every two-sided expansive self-homeomorphism admits distinct
points that are forward (and backward) asymptotically proximal in `Dynamics.stableSet` (and
`Dynamics.unstableSet`). Finally, concrete witnesses establish the sharpness of both the
invertibility and compactness hypotheses as well as non-vacuity on finite compact spaces.

## Main declarations

- `Dynamics.IsPositivelyExpansiveWith.finite`, `Dynamics.IsPositivelyExpansive.finite`: every
  positively expansive self-homeomorphism of a compact metric space has a finite phase space.
- `Dynamics.not_isPositivelyExpansive_homeomorph_of_infinite`: no self-homeomorphism of an infinite
  compact metric space is positively expansive.
- `Dynamics.exists_ne_mem_localStableSet_of_infinite`,
  `Dynamics.exists_ne_mem_localUnstableSet_of_infinite`: on an infinite compact metric space, every
  self-homeomorphism and every `ε > 0` admit distinct points `x ≠ y` with
  `y ∈ localStableSet f ε x` (respectively `y ∈ localUnstableSet f ε x`).
- `Dynamics.IsTwoSidedExpansive.exists_ne_mem_stableSet_of_infinite`,
  `Dynamics.IsTwoSidedExpansive.exists_ne_mem_unstableSet_of_infinite`: on an infinite compact
  metric space, every two-sided expansive self-homeomorphism admits distinct points `x ≠ y` with
  `y ∈ stableSet f x` (respectively `y ∈ unstableSet f x`).
- `Dynamics.isPositivelyExpansive_refl_Icc_zero_one_int`,
  `Dynamics.exists_infinite_compact_isPositivelyExpansive_not_bijective`,
  `Dynamics.isPositivelyExpansive_addRight_one_int`: sharpness and non-vacuity witnesses via the
  identity on `Set.Icc (0 : ℤ) 1`, the non-bijective one-sided shift `oneSidedShift Bool` on
  `ℕ → Bool`, and the unit translation `Homeomorph.addRight (1 : ℤ)` on `ℤ`.

## References

* S. Bautista, W. Jung, C. A. Morales, *Characterizing expansivity through $C^*$-algebras*,
  arXiv:2510.17255 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Utz–Schwartzman finiteness theorem -/

section UtzHelpers

private lemma dist_symm_iterate_le_of_dist_lt {X : Type*} [PseudoMetricSpace X] {c δ₀ η : ℝ}
    {N₀ : ℕ} {f : X ≃ₜ X}
    (hδ₀ : ∀ ⦃a b : X⦄, dist a b < δ₀ → dist (f.symm a) (f.symm b) ≤ c)
    (hN₀ : ∀ x y : X, (∀ k ≤ N₀, dist ((⇑f)^[k] x) ((⇑f)^[k] y) ≤ c) → dist x y < δ₀)
    (hη : ∀ ⦃a b : X⦄, dist a b < η → ∀ k ≤ N₀, dist ((⇑f)^[k] a) ((⇑f)^[k] b) ≤ c)
    {a b : X} (hab : dist a b < η) (m : ℕ) :
    dist ((⇑f.symm)^[m] a) ((⇑f.symm)^[m] b) ≤ c := by
  suffices hwin : ∀ m : ℕ, ∀ k ≤ N₀,
      dist ((⇑f)^[k] ((⇑f.symm)^[m] a)) ((⇑f)^[k] ((⇑f.symm)^[m] b)) ≤ c from
    hwin m 0 (Nat.zero_le N₀)
  intro m
  induction m with
  | zero => exact fun k hk ↦ hη hab k hk
  | succ m ih =>
    intro k hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    cases k with
    | zero => exact hδ₀ (hN₀ _ _ ih)
    | succ j =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        f.apply_symm_apply, f.apply_symm_apply]
      exact ih j (Nat.le_of_succ_le hk)

private lemma symm_iterate_sub_iterate_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {k M : ℕ} (hk : k ≤ M) (x : X) :
    (⇑f.symm)^[M - k] ((⇑f)^[M] x) = (⇑f)^[k] x := by
  have hli : Function.LeftInverse (⇑f.symm) (⇑f) := f.left_inv
  have hMk : (⇑f)^[M] x = (⇑f)^[M - k] ((⇑f)^[k] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  rw [hMk, hli.iterate (M - k) ((⇑f)^[k] x)]

end UtzHelpers

section UtzFiniteness

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma exists_finite_window {c : ℝ} {f : X ≃ₜ X} (hf : IsPositivelyExpansiveWith c ⇑f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ x y : X, (∀ k ≤ N, dist ((⇑f)^[k] x) ((⇑f)^[k] y) ≤ c) → dist x y < δ := by
  obtain ⟨_, hexp⟩ := isPositivelyExpansiveWith_iff.mp hf
  by_contra! hcontra
  choose xSeq ySeq hwin hge using hcontra
  obtain ⟨⟨x₀, y₀⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun N : ℕ ↦ (xSeq N, ySeq N)) (fun _ ↦ Set.mem_univ _)
  have hdist_zero : dist x₀ y₀ ≥ δ :=
    ge_of_tendsto ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hφ_tend)
      (Filter.Eventually.of_forall fun n ↦ hge (φ n))
  have hall : ∀ k : ℕ, dist ((⇑f)^[k] x₀) ((⇑f)^[k] y₀) ≤ c := fun k ↦ by
    have hcont : Continuous fun p : X × X ↦ dist ((⇑f)^[k] p.1) ((⇑f)^[k] p.2) :=
      ((f.continuous.iterate k).comp continuous_fst).dist
        ((f.continuous.iterate k).comp continuous_snd)
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_tend) ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    exact hwin (φ n) k (hn.trans (hφ_mono.id_le n))
  rw [hexp hall, dist_self] at hdist_zero
  linarith

private lemma exists_pos_forall_lt_dist_iterate_le_of_le (f : X ≃ₜ X) {c : ℝ} (hc : 0 < c)
    (N₀ : ℕ) :
    ∃ η > 0, ∀ ⦃a b : X⦄, dist a b < η → ∀ k ≤ N₀, dist ((⇑f)^[k] a) ((⇑f)^[k] b) ≤ c := by
  have huc : UniformContinuous ⇑f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hV : {q : X × X | dist q.1 q.2 ≤ c} ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨c, hc, fun {_ _} hlt ↦ le_of_lt hlt⟩
  let W : Set (X × X) :=
    ⋂ k ∈ Finset.range (N₀ + 1), Prod.map ((⇑f)^[k]) ((⇑f)^[k]) ⁻¹' {q : X × X | dist q.1 q.2 ≤ c}
  have hW : W ∈ uniformity X :=
    (Filter.biInter_finset_mem (Finset.range (N₀ + 1))).mpr fun k _ ↦
      (UniformContinuous.iterate (⇑f) k huc) hV
  obtain ⟨η, hη, hsub⟩ := Metric.mem_uniformity_dist.mp hW
  refine ⟨η, hη, fun a b hab k hk ↦ ?_⟩
  have hmem := hsub hab
  simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Prod.map_apply,
    Set.mem_ofPred_eq] at hmem
  exact hmem k (Nat.lt_succ_of_le hk)

/-- Utz–Schwartzman finiteness theorem (with explicit constant `c`): if a self-homeomorphism
`f : X ≃ₜ X` of a compact metric space `X` is positively expansive with constant `c`, then `X` is
finite. -/
theorem IsPositivelyExpansiveWith.finite {c : ℝ} {f : X ≃ₜ X}
    (hf : IsPositivelyExpansiveWith c ⇑f) : Finite X := by
  classical
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨hc, _⟩ := isPositivelyExpansiveWith_iff.mp hf
  have huc_symm : UniformContinuous ⇑f.symm :=
    CompactSpace.uniformContinuous_of_continuous f.symm.continuous
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := Metric.uniformContinuous_iff.mp huc_symm c hc
  have hδ₀ : ∀ ⦃a b : X⦄, dist a b < δ₀ → dist (f.symm a) (f.symm b) ≤ c :=
    fun _ _ hab ↦ le_of_lt (hδ₀_lt hab)
  obtain ⟨N₀, hN₀⟩ := exists_finite_window hf hδ₀_pos
  obtain ⟨η, hη_pos, hη⟩ := exists_pos_forall_lt_dist_iterate_le_of_le f hc N₀
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (η / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hη_pos)⟩)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hS_ne : S.Nonempty := by
    have hx₀ := hS (Set.mem_univ x₀)
    simp only [Set.mem_iUnion] at hx₀
    obtain ⟨z, hz, -⟩ := hx₀
    exact ⟨z, hz⟩
  have hS_card : 1 ≤ S.card := Finset.one_le_card.mpr hS_ne
  obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq X (S.card + 1)
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  have hoff : F.offDiag.Nonempty := ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨ha₀, hb₀, hab₀⟩⟩
  let δ' : ℝ := F.offDiag.inf' hoff fun p ↦ dist p.1 p.2
  have hδ'_pos : 0 < δ' :=
    (Finset.lt_inf'_iff hoff).mpr fun p hp ↦ dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
  obtain ⟨M, hM⟩ := exists_finite_window hf hδ'_pos
  have hcov : ∀ x : X, ∃ z ∈ S, (⇑f)^[M] x ∈ Metric.ball z (η / 2) := fun x ↦ by
    have hx := hS (Set.mem_univ ((⇑f)^[M] x))
    simp only [Set.mem_iUnion] at hx
    obtain ⟨z, hz, hball⟩ := hx
    exact ⟨z, hz, hball⟩
  choose center hcenter_mem hcenter_ball using hcov
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne, hp_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := S) (s := F) (f := center)
      (by omega) (fun x _ ↦ hcenter_mem x)
  have hdist_M : dist ((⇑f)^[M] p₁) ((⇑f)^[M] p₂) < η := by
    have h1 := Metric.mem_ball.mp (hcenter_ball p₁)
    have h2 := Metric.mem_ball.mp (hp_eq ▸ hcenter_ball p₂)
    calc dist ((⇑f)^[M] p₁) ((⇑f)^[M] p₂)
        ≤ dist ((⇑f)^[M] p₁) (center p₁) + dist ((⇑f)^[M] p₂) (center p₁) :=
          dist_triangle_right _ _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  have hlt : dist p₁ p₂ < δ' := hM p₁ p₂ fun k hk ↦ by
    rw [← symm_iterate_sub_iterate_apply f hk p₁, ← symm_iterate_sub_iterate_apply f hk p₂]
    exact dist_symm_iterate_le_of_dist_lt hδ₀ hN₀ hη hdist_M (M - k)
  have hle : δ' ≤ dist (p₁, p₂).1 (p₁, p₂).2 :=
    Finset.inf'_le (fun p : X × X ↦ dist p.1 p.2) (Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hp_ne⟩)
  linarith

/-- Utz–Schwartzman finiteness theorem: if a self-homeomorphism `f : X ≃ₜ X` of a compact metric
space `X` is positively expansive, then `X` is finite. -/
theorem IsPositivelyExpansive.finite {f : X ≃ₜ X} (hf : IsPositivelyExpansive ⇑f) : Finite X :=
  let ⟨_, hc⟩ := isPositivelyExpansive_iff.mp hf
  hc.finite

/-- On an infinite compact metric space, no self-homeomorphism is positively expansive. -/
theorem not_isPositivelyExpansive_homeomorph_of_infinite [Infinite X] (f : X ≃ₜ X) :
    ¬ IsPositivelyExpansive ⇑f :=
  fun hf ↦ have := hf.finite; not_finite X

end UtzFiniteness

/-! ### Local and global stable/unstable pairs on infinite compact metric spaces -/

section LocalAndGlobalStablePairs

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X]

/-- On an infinite compact metric space, for every self-homeomorphism `f : X ≃ₜ X` and every
`ε > 0`, there exist distinct points `x ≠ y` in `X` with `y ∈ localStableSet f ε x`. -/
theorem exists_ne_mem_localStableSet_of_infinite (f : X ≃ₜ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : X, x ≠ y ∧ y ∈ localStableSet f ε x := by
  by_contra! hno
  refine not_isPositivelyExpansive_homeomorph_of_infinite f
    (isPositivelyExpansive_iff.mpr ⟨ε, isPositivelyExpansiveWith_iff.mpr ⟨hε, fun x y hxy ↦ ?_⟩⟩)
  by_contra hne
  refine hno x y hne (mem_localStableSet_iff.mpr fun n ↦ ?_)
  rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
  exact hxy n

/-- On an infinite compact metric space, for every self-homeomorphism `f : X ≃ₜ X` and every
`ε > 0`, there exist distinct points `x ≠ y` in `X` with `y ∈ localUnstableSet f ε x`. -/
theorem exists_ne_mem_localUnstableSet_of_infinite (f : X ≃ₜ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : X, x ≠ y ∧ y ∈ localUnstableSet f ε x := by
  obtain ⟨x, y, hne, hy⟩ := exists_ne_mem_localStableSet_of_infinite f.symm hε
  exact ⟨x, y, hne, (localUnstableSet_eq_localStableSet_symm f ε x).symm ▸ hy⟩

/-- On an infinite compact metric space, every two-sided expansive self-homeomorphism `f : X ≃ₜ X`
admits distinct points `x ≠ y` in `X` with `y ∈ stableSet f x`. -/
theorem IsTwoSidedExpansive.exists_ne_mem_stableSet_of_infinite {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) :
    ∃ x y : X, x ≠ y ∧ y ∈ stableSet f x := by
  obtain ⟨c, hfc⟩ := isTwoSidedExpansive_iff.mp hf
  obtain ⟨hc, _⟩ := isTwoSidedExpansiveWith_iff.mp hfc
  obtain ⟨x, y, hne, hy⟩ := exists_ne_mem_localStableSet_of_infinite f hc
  exact ⟨x, y, hne, hfc.localStableSet_subset_stableSet le_rfl x hy⟩

/-- On an infinite compact metric space, every two-sided expansive self-homeomorphism `f : X ≃ₜ X`
admits distinct points `x ≠ y` in `X` with `y ∈ unstableSet f x`. -/
theorem IsTwoSidedExpansive.exists_ne_mem_unstableSet_of_infinite {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) :
    ∃ x y : X, x ≠ y ∧ y ∈ unstableSet f x := by
  obtain ⟨x, y, hne, hy⟩ :=
    (isTwoSidedExpansive_symm_iff.mpr hf).exists_ne_mem_stableSet_of_infinite
  exact ⟨x, y, hne, (unstableSet_eq_stableSet_symm f x).symm ▸ hy⟩

end LocalAndGlobalStablePairs

/-! ### Sharpness and non-vacuity witnesses -/

section SharpnessWitnesses

/-- The identity homeomorphism on the finite two-point compact metric space `Set.Icc (0 : ℤ) 1` is
positively expansive. -/
theorem isPositivelyExpansive_refl_Icc_zero_one_int :
    IsPositivelyExpansive ⇑(Homeomorph.refl (Set.Icc (0 : ℤ) 1)) := by
  refine isPositivelyExpansive_iff.mpr ⟨1 / 2, isPositivelyExpansiveWith_iff.mpr
    ⟨by norm_num, fun x y hxy ↦ Subtype.ext ?_⟩⟩
  by_contra hne
  have h0 : dist (x : ℤ) (y : ℤ) ≤ 1 / 2 := hxy 0
  linarith [Int.pairwise_one_le_dist hne]

/-- Over any nontrivial alphabet `A`, the one-sided shift `Dynamics.oneSidedShift` on `ℕ → A` is not
bijective (since distinct sequences differing only at index `0` share the same shifted image). -/
theorem not_bijective_oneSidedShift (A : Type*) [Nontrivial A] :
    ¬ Function.Bijective (oneSidedShift (A := A)) := by
  classical
  rintro ⟨hinj, -⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let x : ℕ → A := fun _ ↦ a
  let y : ℕ → A := Function.update x 0 b
  have hshift : oneSidedShift x = oneSidedShift y := by
    funext k
    simp only [oneSidedShift_apply, x, y, Function.update_of_ne (Nat.succ_ne_zero k)]
  have hxy : x = y := hinj hshift
  have h0 := congrFun hxy 0
  simp only [x, y, Function.update_self] at h0
  exact hab h0

/-- Sharpness of the invertibility hypothesis: there exists an infinite compact metric space
(`ℕ → Bool` equipped with `Dynamics.oneSidedShiftMetricSpace Bool`) carrying a continuous,
positively expansive, non-bijective self-map (`Dynamics.oneSidedShift`). -/
theorem exists_infinite_compact_isPositivelyExpansive_not_bijective :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Infinite X ∧
      ∃ f : X → X, Continuous f ∧ IsPositivelyExpansive f ∧ ¬ Function.Bijective f := by
  let _ : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
  exact ⟨ℕ → Bool, oneSidedShiftMetricSpace Bool, inferInstance, inferInstance,
    oneSidedShift (A := Bool), continuous_oneSidedShift,
    isPositivelyExpansive_oneSidedShift Bool, not_bijective_oneSidedShift Bool⟩

/-- Sharpness of the compactness hypothesis: the unit translation homeomorphism
`Homeomorph.addRight (1 : ℤ)` on the infinite metric space `ℤ` is positively expansive. -/
theorem isPositivelyExpansive_addRight_one_int :
    IsPositivelyExpansive ⇑(Homeomorph.addRight (1 : ℤ)) := by
  refine isPositivelyExpansive_iff.mpr ⟨1 / 2, isPositivelyExpansiveWith_iff.mpr
    ⟨by norm_num, fun x y hxy ↦ ?_⟩⟩
  by_contra hne
  have h0 : dist x y ≤ 1 / 2 := hxy 0
  linarith [Int.pairwise_one_le_dist hne]

end SharpnessWitnesses

end Dynamics
