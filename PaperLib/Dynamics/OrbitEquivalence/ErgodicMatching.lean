module

public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence

/-!
# Finite Borel Transversals and Ergodic Partial Matching

This module constructs canonical Borel transversals and measurable minimum selectors for finite
countably measurably generated equivalence relations, proves the constant-cardinality counting
disintegration identity for measure-preserving finite equivalence relations, and establishes the
ergodic partial matching theorem on finite measure spaces.

## Main declarations

- `Setoid.minTransversal`, `Setoid.minProj`: canonical Borel transversal and measurable selector
  for finite equivalence relations.
- `Setoid.measure_preimage_minProj_eq`, `Setoid.measure_univ_eq_mul_minTransversal`:
  constant-cardinality disintegration along `Setoid.minProj`.
- `Setoid.IsErgodic.exists_partialBorelEquiv_ae_eq`: ergodic partial matching theorem on finite
  measure spaces.
-/

public section

open Function MeasureTheory Set

namespace Setoid

/-! ### 4. Borel transversals and disintegration of finite measure-preserving relations -/

/-- Canonical minimum transversal `T_F = {x | ∀ y, F x y → f x ≤ f y}` of `F` with respect to
`f : X → ℝ`. -/
def minTransversal {X : Type*} (F : Setoid X) (f : X → ℝ) : Set X :=
  {x : X | ∀ y : X, F x y → f x ≤ f y}

/-- Unfolding definition of `Setoid.minTransversal`. -/
theorem minTransversal_def {X : Type*} (F : Setoid X) (f : X → ℝ) :
    minTransversal F f = {x : X | ∀ y : X, F x y → f x ≤ f y} := by rfl

/-- Membership characterization for `Setoid.minTransversal F f`. -/
@[simp, grind =]
theorem mem_minTransversal_iff {X : Type*} {F : Setoid X} {f : X → ℝ} {x : X} :
    x ∈ minTransversal F f ↔ ∀ y : X, F x y → f x ≤ f y := Iff.rfl

/-- For a countably measurably generated relation `F` and measurable `f : X → ℝ`,
`minTransversal F f` is measurable. -/
theorem measurableSet_minTransversal {X : Type*} [MeasurableSpace X] (F : Setoid X)
    [F.IsCountablyMeasurablyGenerated] {f : X → ℝ} (hf_meas : Measurable f) :
    MeasurableSet (minTransversal F f) := by
  obtain ⟨ψ, hψ_meas, hψ_iff⟩ :=
    IsCountablyMeasurablyGenerated.exists_measurable_generators (E := F)
  have heq : minTransversal F f = ⋂ m : ℕ, {x : X | f x ≤ f (ψ m x)} := by
    ext x
    simp only [mem_minTransversal_iff, hψ_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h m ↦ h (ψ m x) ⟨m, rfl⟩, fun h y ⟨m, hy⟩ ↦ hy ▸ h m⟩
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ measurableSet_le hf_meas (hf_meas.comp (hψ_meas m))

section FiniteTransversal

variable {X : Type*} (F : Setoid X)

/-- Every finite `F`-class meets `minTransversal F f` in a unique point when `f` is injective. -/
theorem existsUnique_mem_minTransversal (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (f : X → ℝ) (hf_inj : Injective f) (x : X) :
    ∃! t : X, t ∈ minTransversal F f ∧ F x t := by
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image (hfin x).toFinset f
    ⟨x, (hfin x).mem_toFinset.2 (F.refl x)⟩
  have hxt : F x t := (hfin x).mem_toFinset.1 ht_mem
  have htT : t ∈ minTransversal F f := fun y hty ↦
    ht_min y ((hfin x).mem_toFinset.2 (F.trans hxt hty))
  refine ⟨t, ⟨htT, hxt⟩, fun t' ⟨ht'T, hxt'⟩ ↦ ?_⟩
  have htt' : F t t' := F.trans (F.symm hxt) hxt'
  exact hf_inj (le_antisymm (ht'T t (F.symm htt')) (htT t' htt'))

/-- Canonical selector `π_F : X → X` sending `x` to the unique element of its finite `F`-class
minimizing the injective function `f : X → ℝ`. -/
noncomputable def minProj (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (f : X → ℝ) (hf_inj : Injective f) (x : X) : X :=
  (existsUnique_mem_minTransversal F hfin f hf_inj x).exists.choose

/-- `minProj F hfin f hf_inj x` belongs to `minTransversal F f` and is `F`-related to `x`. -/
theorem minProj_spec (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (f : X → ℝ) (hf_inj : Injective f) (x : X) :
    minProj F hfin f hf_inj x ∈ minTransversal F f ∧ F x (minProj F hfin f hf_inj x) :=
  (existsUnique_mem_minTransversal F hfin f hf_inj x).exists.choose_spec

/-- Every image of `minProj` lies in `minTransversal F f`. -/
theorem minProj_mem_minTransversal (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (f : X → ℝ) (hf_inj : Injective f) (x : X) :
    minProj F hfin f hf_inj x ∈ minTransversal F f :=
  (minProj_spec F hfin f hf_inj x).1

/-- Every point `x` is `F`-related to `minProj F hfin f hf_inj x`. -/
theorem rel_minProj (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (f : X → ℝ) (hf_inj : Injective f) (x : X) :
    F x (minProj F hfin f hf_inj x) :=
  (minProj_spec F hfin f hf_inj x).2

/-- Uniqueness of `minProj`: any `t ∈ minTransversal F f` with `F x t` equals
`minProj F hfin f hf_inj x`. -/
theorem eq_minProj_of_mem_minTransversal (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (f : X → ℝ) (hf_inj : Injective f) {x t : X}
    (ht : t ∈ minTransversal F f) (hxt : F x t) :
    t = minProj F hfin f hf_inj x :=
  (existsUnique_mem_minTransversal F hfin f hf_inj x).unique ⟨ht, hxt⟩
    (minProj_spec F hfin f hf_inj x)

end FiniteTransversal

section Disintegration

variable {X : Type*} [MeasurableSpace X]

/-- For a countably measurably generated finite equivalence relation `F` and an injective measurable
map `f : X → ℝ`, `minProj F hfin f hf_inj` is measurable. -/
theorem measurable_minProj (F : Setoid X) [F.IsCountablyMeasurablyGenerated]
    (hfin : ∀ x : X, {y : X | F x y}.Finite) (f : X → ℝ) (hf_meas : Measurable f)
    (hf_inj : Injective f) : Measurable (minProj F hfin f hf_inj) := by
  obtain ⟨ψ, hψ_meas, hψ_iff⟩ :=
    IsCountablyMeasurablyGenerated.exists_measurable_generators (E := F)
  have hT : MeasurableSet (minTransversal F f) := measurableSet_minTransversal F hf_meas
  intro A hA
  have hpre : minProj F hfin f hf_inj ⁻¹' A =
      ⋃ m : ℕ, ψ m ⁻¹' (A ∩ minTransversal F f) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff]; constructor
    · intro hxA
      obtain ⟨m, hm⟩ := (hψ_iff x (minProj F hfin f hf_inj x)).1 (rel_minProj F hfin f hf_inj x)
      exact ⟨m, hm ▸ hxA, hm ▸ minProj_mem_minTransversal F hfin f hf_inj x⟩
    · rintro ⟨m, hmA, hmT⟩
      rwa [← eq_minProj_of_mem_minTransversal F hfin f hf_inj hmT
        ((hψ_iff x (ψ m x)).2 ⟨m, rfl⟩)]
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (hA.inter hT).preimage (hψ_meas m)

private lemma exists_mem_finset_card_lt_eq {Y : Type*} {f : Y → ℝ} (hf_inj : Injective f) :
    ∀ {m : ℕ} (s : Finset Y), s.card = m → ∀ {j : ℕ}, j < m →
      ∃ y ∈ s, {z ∈ s | f z < f y}.card = j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, s, hcard, j, hj => by
    classical
    obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image s f (Finset.card_pos.1 (by omega))
    cases j with
    | zero =>
      refine ⟨x₀, hx₀, Finset.card_eq_zero.2 ?_⟩
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      exact fun hz ↦ hmin z hz
    | succ j' =>
      have hcard' : (s.erase x₀).card = m := by rw [Finset.card_erase_of_mem hx₀, hcard]; rfl
      obtain ⟨y, hy_erase, hy_card⟩ :=
        exists_mem_finset_card_lt_eq hf_inj (s.erase x₀) hcard' (j := j') (by omega)
      have hy_mem : y ∈ s := Finset.mem_of_mem_erase hy_erase
      have hx₀_lt : f x₀ < f y := lt_of_le_of_ne (hmin y hy_mem)
        fun heq ↦ Finset.ne_of_mem_erase hy_erase (hf_inj heq).symm
      have hfilt : {z ∈ s | f z < f y} = insert x₀ {z ∈ s.erase x₀ | f z < f y} := by
        ext z; by_cases hzx : z = x₀
        · subst hzx; simp [hx₀, hx₀_lt]
        · simp [hzx]
      exact ⟨y, hy_mem, by rw [hfilt, Finset.card_insert_of_notMem (by simp), hy_card]⟩

private lemma measurableSet_ncard_lt_eq (F : Setoid X) [F.IsCountablyMeasurablyGenerated]
    (hfin : ∀ x : X, {y : X | F x y}.Finite) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_inj : Injective f) (j : ℕ) :
    MeasurableSet {y : X | {z : X | F y z ∧ f z < f y}.ncard = j} := by
  obtain ⟨ψ, hψ_meas, hψ_iff⟩ :=
    IsCountablyMeasurablyGenerated.exists_measurable_generators (E := F)
  have hmeas_ge : ∀ k : ℕ, MeasurableSet {y : X | k ≤ {z : X | F y z ∧ f z < f y}.ncard} := by
    intro k
    have heq : {y : X | k ≤ {z : X | F y z ∧ f z < f y}.ncard} =
        ⋃ m : Fin k → ℕ, (⋂ i : Fin k, {y : X | f (ψ (m i) y) < f y}) ∩
          (⋂ i₁ : Fin k, ⋂ i₂ : Fin k,
            if i₁ = i₂ then univ else {y : X | f (ψ (m i₁) y) ≠ f (ψ (m i₂) y)}) := by
      ext y
      let S : Set X := {z : X | F y z ∧ f z < f y}
      have hS_fin : S.Finite := (hfin y).subset fun _ hz ↦ hz.1
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]; constructor
      · intro hk
        have hk' : k ≤ hS_fin.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card S hS_fin]
        have hex : ∀ i : Fin k, ∃ m : ℕ,
            ψ m y ∈ S ∧ {z ∈ hS_fin.toFinset | f z < f (ψ m y)}.card = i.val := fun i ↦ by
          obtain ⟨z, hz_mem, hz_card⟩ :=
            exists_mem_finset_card_lt_eq hf_inj hS_fin.toFinset rfl (i.isLt.trans_le hk')
          have hzS : z ∈ S := hS_fin.mem_toFinset.1 hz_mem
          obtain ⟨m, rfl⟩ := (hψ_iff y z).1 hzS.1
          exact ⟨m, hzS, hz_card⟩
        choose m hmS hm_card using hex
        refine ⟨m, fun i ↦ (hmS i).2, fun i₁ i₂ ↦ ?_⟩
        split_ifs with h12
        · exact mem_univ y
        · intro hfeq
          exact h12 (Fin.ext (by rw [← hm_card i₁, ← hm_card i₂, hfeq]))
      · rintro ⟨m, hlt, hne⟩
        let u : Fin k → X := fun i ↦ ψ (m i) y
        have hu_inj : Injective u := fun i₁ i₂ hu ↦ by
          by_contra h12
          have hne' := hne i₁ i₂
          simp only [h12, ↓reduceIte, mem_ofPred_eq] at hne'
          exact hne' (congrArg f hu)
        have hu_sub : range u ⊆ S := by
          rintro _ ⟨i, rfl⟩; exact ⟨(hψ_iff y (ψ (m i) y)).2 ⟨m i, rfl⟩, hlt i⟩
        calc k = (range u).ncard := by rw [Set.ncard_range_of_injective hu_inj, Nat.card_fin]
          _ ≤ S.ncard := Set.ncard_le_ncard hu_sub hS_fin
    rw [heq]
    refine MeasurableSet.iUnion fun m ↦
      (MeasurableSet.iInter fun i ↦
        measurableSet_lt (hf_meas.comp (hψ_meas (m i))) hf_meas).inter
      (MeasurableSet.iInter fun i₁ ↦ MeasurableSet.iInter fun i₂ ↦ ?_)
    split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_eq_fun (hf_meas.comp (hψ_meas (m i₁)))
        (hf_meas.comp (hψ_meas (m i₂)))).compl
  have hdiff : {y : X | {z : X | F y z ∧ f z < f y}.ncard = j} =
      {y : X | j ≤ {z : X | F y z ∧ f z < f y}.ncard} \
      {y : X | j + 1 ≤ {z : X | F y z ∧ f z < f y}.ncard} := by
    ext y; simp only [mem_ofPred_eq, mem_sdiff]; omega
  rw [hdiff]
  exact (hmeas_ge j).diff (hmeas_ge (j + 1))

/-- Constant-cardinality disintegration along `minProj`: if every `F`-class has constant finite
cardinality `N`, then `μ (minProj F hfin f hf_inj ⁻¹' B) = N * μ B` for every measurable
`B ⊆ minTransversal F f`. -/
theorem measure_preimage_minProj_eq {μ : Measure X}
    (F : Setoid X) [F.IsCountablyMeasurablyGenerated] (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (hmp : F.IsMeasurePreserving μ) (f : X → ℝ) (hf_meas : Measurable f) (hf_inj : Injective f)
    {N : ℕ} (hcard : ∀ x : X, {y : X | F x y}.ncard = N) {B : Set X}
    (hB : MeasurableSet B) (hB_sub : B ⊆ minTransversal F f) :
    μ (minProj F hfin f hf_inj ⁻¹' B) = N * μ B := by
  classical
  obtain ⟨ψ, hψ_meas, hψ_iff⟩ :=
    IsCountablyMeasurablyGenerated.exists_measurable_generators (E := F)
  let T : Set X := minTransversal F f
  let π : X → X := minProj F hfin f hf_inj
  have hT_meas : MeasurableSet T := measurableSet_minTransversal F hf_meas
  have hπ_meas : Measurable π := measurable_minProj F hfin f hf_meas hf_inj
  let rk : X → ℕ := fun y ↦ {z : X | F y z ∧ f z < f y}.ncard
  let Xset : ℕ → Set X := fun j ↦ {y : X | rk y = j}
  have hXset_meas : ∀ j : ℕ, MeasurableSet (Xset j) :=
    measurableSet_ncard_lt_eq F hfin hf_meas hf_inj
  have hrk_unique : ∀ {x y₁ y₂ : X}, F x y₁ → F x y₂ → rk y₁ = rk y₂ → y₁ = y₂ := by
    intro x y₁ y₂ hy₁ hy₂ hrk
    have hlt_imp : ∀ {a b : X}, F x a → F x b → f a < f b → rk a < rk b :=
      fun hxa hxb hfab ↦ Set.ncard_lt_ncard
        ⟨fun z hz ↦ ⟨F.trans (F.symm hxb) (F.trans hxa hz.1), hz.2.trans hfab⟩,
          fun hsub ↦ lt_irrefl (f _) (hsub ⟨F.trans (F.symm hxb) hxa, hfab⟩).2⟩
        ((hfin _).subset fun _ hz ↦ hz.1)
    rcases lt_trichotomy (f y₁) (f y₂) with hlt | heq | hgt
    · exact absurd hrk (hlt_imp hy₁ hy₂ hlt).ne
    · exact hf_inj heq
    · exact absurd hrk.symm (hlt_imp hy₂ hy₁ hgt).ne
  have hrk_exists : ∀ (t : X) (j : Fin N), ∃ y : X, F t y ∧ y ∈ Xset j.val := fun t j ↦ by
    have hcard_fin : (hfin t).toFinset.card = N := by
      rw [← Set.ncard_eq_toFinset_card _ (hfin t), hcard t]
    obtain ⟨y, hy_mem, hy_card⟩ :=
      exists_mem_finset_card_lt_eq hf_inj (hfin t).toFinset hcard_fin j.isLt
    have hty : F t y := (hfin t).mem_toFinset.1 hy_mem
    have hset : {z : X | F y z ∧ f z < f y} = ((hfin t).toFinset.filter fun z ↦ f z < f y) := by
      ext z; simp only [mem_ofPred_eq, Finset.coe_filter, Finite.mem_toFinset]
      exact ⟨fun hz ↦ ⟨F.trans hty hz.1, hz.2⟩, fun hz ↦ ⟨F.trans (F.symm hty) hz.1, hz.2⟩⟩
    refine ⟨y, hty, ?_⟩
    dsimp only [Xset, rk]
    rw [mem_ofPred_eq, hset, Set.ncard_coe_finset, hy_card]
  let σ : Fin N → X → X := fun j x ↦ (hrk_exists x j).choose
  have hσ_spec : ∀ (j : Fin N) (x : X), F x (σ j x) ∧ σ j x ∈ Xset j.val :=
    fun j x ↦ (hrk_exists x j).choose_spec
  let θ : Fin N → PartialBorelEquiv F := fun j ↦
    { toFun := σ j
      invFun := π
      source := T
      target := Xset j.val
      map_source' := fun x _ ↦ (hσ_spec j x).2
      map_target' := fun y _ ↦ minProj_mem_minTransversal F hfin f hf_inj y
      left_inv' := fun x hx ↦
        (eq_minProj_of_mem_minTransversal F hfin f hf_inj hx (F.symm (hσ_spec j x).1)).symm
      right_inv' := fun y hy ↦
        hrk_unique (hσ_spec j (π y)).1 (F.symm (rel_minProj F hfin f hf_inj y))
          ((hσ_spec j (π y)).2.trans hy.symm)
      measurableSet_source := hT_meas
      measurableSet_target := hXset_meas j.val
      measurable_toFun := fun A hA ↦ by
        have hpre : (fun x : T ↦ σ j x.val) ⁻¹' A =
            ⋃ m : ℕ, (fun x : T ↦ ψ m x.val) ⁻¹' (A ∩ Xset j.val) := by
          ext ⟨x, hx⟩; simp only [mem_preimage, mem_iUnion, mem_inter_iff]; constructor
          · intro hxA
            obtain ⟨m, hm⟩ := (hψ_iff x (σ j x)).1 (hσ_spec j x).1
            exact ⟨m, hm ▸ hxA, hm ▸ (hσ_spec j x).2⟩
          · rintro ⟨m, hmA, hmX⟩
            have hrel : F x (ψ m x) := (hψ_iff x (ψ m x)).2 ⟨m, rfl⟩
            rwa [← hrk_unique hrel (hσ_spec j x).1 (hmX.trans (hσ_spec j x).2.symm)]
        rw [hpre]
        exact MeasurableSet.iUnion fun m ↦
          (hA.inter (hXset_meas j.val)).preimage ((hψ_meas m).comp measurable_subtypeVal)
      measurable_invFun := hπ_meas.comp measurable_subtypeVal
      rel_toFun := fun x _ ↦ (hσ_spec j x).1 }
  have hpre_eq : π ⁻¹' B = ⋃ j ∈ (Finset.univ : Finset (Fin N)), (θ j).toPartialEquiv '' B := by
    ext y; simp only [mem_preimage, Finset.mem_univ, iUnion_true, mem_iUnion]; constructor
    · intro hyB
      have hrk_lt : rk y < N := by
        rw [← hcard y]
        exact Set.ncard_lt_ncard
          ⟨fun z hz ↦ hz.1, fun hsub ↦ lt_irrefl (f y) (hsub (F.refl y)).2⟩ (hfin y)
      let j : Fin N := ⟨rk y, hrk_lt⟩
      exact ⟨j, π y, hyB, (θ j).right_inv (rfl : rk y = j.val)⟩
    · rintro ⟨j, b, hbB, rfl⟩
      have hleft : π ((θ j).toPartialEquiv b) = b := (θ j).left_inv (hB_sub hbB)
      rwa [hleft]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)))
      (fun j : Fin N ↦ (θ j).toPartialEquiv '' B) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨b₁, _, rfl⟩ ⟨b₂, _, heq⟩
    have hrk₁ : rk (σ j₁ b₁) = j₁.val := (hσ_spec j₁ b₁).2
    have hrk₂ : rk (σ j₂ b₂) = j₂.val := (hσ_spec j₂ b₂).2
    have heq' : σ j₂ b₂ = σ j₁ b₁ := heq
    exact hne (Fin.ext (by rw [← hrk₁, ← heq', hrk₂]))
  rw [hpre_eq, measure_biUnion_finset hdisj fun j _ ↦
    (θ j).measurableSet_image_of_subset_source hB hB_sub]
  rw [Finset.sum_congr rfl fun j _ ↦ hmp (θ j) hB hB_sub]
  simp

/-- When every `F`-class of a `μ`-preserving countably measurably generated relation has constant
finite cardinality `N`, `μ Set.univ = N * μ (minTransversal F f)`. -/
theorem measure_univ_eq_mul_minTransversal {μ : Measure X}
    (F : Setoid X) [F.IsCountablyMeasurablyGenerated] (hfin : ∀ x : X, {y : X | F x y}.Finite)
    (hmp : F.IsMeasurePreserving μ) (f : X → ℝ) (hf_meas : Measurable f) (hf_inj : Injective f)
    {N : ℕ} (hcard : ∀ x : X, {y : X | F x y}.ncard = N) :
    μ univ = N * μ (minTransversal F f) := by
  have hpre : minProj F hfin f hf_inj ⁻¹' minTransversal F f = univ :=
    eq_univ_of_forall fun x ↦ minProj_mem_minTransversal F hfin f hf_inj x
  rw [← hpre]
  exact measure_preimage_minProj_eq F hfin hmp f hf_meas hf_inj hcard
    (measurableSet_minTransversal F hf_meas) Subset.rfl

end Disintegration

/-! ### 5. Ergodic partial matching theorem -/

section ErgodicMatching

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_piecewise_disjoint {S : ℕ → Set X} {g : ℕ → X → X}
    (hS_meas : ∀ k, MeasurableSet (S k))
    (hg_inter : ∀ k {U : Set X}, MeasurableSet U → MeasurableSet (S k ∩ g k ⁻¹' U))
    {f : (⋃ k, S k) → X} (hf_eq : ∀ k (x : (⋃ n, S n)), x.val ∈ S k → f x = g k x.val) :
    Measurable f := fun U hU ↦ by
  rw [← (MeasurableEmbedding.subtypeVal (MeasurableSet.iUnion hS_meas)).measurableSet_image]
  have himg : Subtype.val '' (f ⁻¹' U) = ⋃ k, S k ∩ g k ⁻¹' U := by
    ext x; constructor
    · rintro ⟨⟨x, hx⟩, hxU, rfl⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨k, hxk, by simpa [hf_eq k ⟨x, hx⟩ hxk] using hxU⟩
    · intro hx
      obtain ⟨k, hxk, hgxU⟩ := mem_iUnion.1 hx
      have hx_mem : x ∈ ⋃ n, S n := mem_iUnion.2 ⟨k, hxk⟩
      exact ⟨⟨x, hx_mem⟩, by simpa [hf_eq k ⟨x, hx_mem⟩ hxk] using hgxU, rfl⟩
  rw [himg]
  exact MeasurableSet.iUnion fun k ↦ hg_inter k hU

private noncomputable def glueDisjointPartialBorelEquiv {E : Setoid X}
    (φ : ℕ → PartialBorelEquiv E)
    (hsrc_disj : Pairwise (Disjoint on fun k ↦ (φ k).source))
    (htgt_disj : Pairwise (Disjoint on fun k ↦ (φ k).target)) :
    PartialBorelEquiv E := by
  classical
  let toF : X → X := fun x ↦ if hx : ∃ k, x ∈ (φ k).source then φ (Nat.find hx) x else x
  let invF : X → X := fun y ↦ if hy : ∃ k, y ∈ (φ k).target then (φ (Nat.find hy)).symm y else y
  have htoF_eq : ∀ k {x : X}, x ∈ (φ k).source → toF x = φ k x := fun k x hxk ↦ by
    have hex : ∃ n, x ∈ (φ n).source := ⟨k, hxk⟩
    have heq : Nat.find hex = k := by
      by_contra hne
      exact Set.disjoint_left.1 (hsrc_disj hne) (Nat.find_spec hex) hxk
    simp [toF, hex, heq]
  have hinvF_eq : ∀ k {y : X}, y ∈ (φ k).target → invF y = (φ k).symm y := fun k y hyk ↦ by
    have hex : ∃ n, y ∈ (φ n).target := ⟨k, hyk⟩
    have heq : Nat.find hex = k := by
      by_contra hne
      exact Set.disjoint_left.1 (htgt_disj hne) (Nat.find_spec hex) hyk
    simp [invF, hex, heq]
  exact
    { toFun := toF
      invFun := invF
      source := ⋃ k, (φ k).source
      target := ⋃ k, (φ k).target
      map_source' := fun x hx ↦ by
        obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
        exact htoF_eq k hxk ▸ mem_iUnion.2 ⟨k, (φ k).map_source hxk⟩
      map_target' := fun y hy ↦ by
        obtain ⟨k, hyk⟩ := mem_iUnion.1 hy
        exact hinvF_eq k hyk ▸ mem_iUnion.2 ⟨k, (φ k).map_target hyk⟩
      left_inv' := fun x hx ↦ by
        obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
        rw [htoF_eq k hxk, hinvF_eq k ((φ k).map_source hxk), (φ k).left_inv hxk]
      right_inv' := fun y hy ↦ by
        obtain ⟨k, hyk⟩ := mem_iUnion.1 hy
        rw [hinvF_eq k hyk, htoF_eq k ((φ k).map_target hyk), (φ k).right_inv hyk]
      measurableSet_source := MeasurableSet.iUnion fun k ↦ (φ k).measurableSet_source
      measurableSet_target := MeasurableSet.iUnion fun k ↦ (φ k).measurableSet_target
      measurable_toFun := measurable_piecewise_disjoint (fun k ↦ (φ k).measurableSet_source)
        (fun k _ hU ↦ (φ k).measurableSet_source_inter_preimage hU) fun k _ hxk ↦ htoF_eq k hxk
      measurable_invFun := measurable_piecewise_disjoint (fun k ↦ (φ k).measurableSet_target)
        (fun k _ hU ↦ (φ k).symm.measurableSet_source_inter_preimage hU)
        fun k _ hyk ↦ hinvF_eq k hyk
      rel_toFun := fun x hx ↦ by
        obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
        exact htoF_eq k hxk ▸ (φ k).rel_toFun x hxk }

private lemma source_glueDisjointPartialBorelEquiv {E : Setoid X} (φ : ℕ → PartialBorelEquiv E)
    (hsrc_disj : Pairwise (Disjoint on fun k ↦ (φ k).source))
    (htgt_disj : Pairwise (Disjoint on fun k ↦ (φ k).target)) :
    (glueDisjointPartialBorelEquiv φ hsrc_disj htgt_disj).source = ⋃ k, (φ k).source := rfl

private lemma target_glueDisjointPartialBorelEquiv {E : Setoid X} (φ : ℕ → PartialBorelEquiv E)
    (hsrc_disj : Pairwise (Disjoint on fun k ↦ (φ k).source))
    (htgt_disj : Pairwise (Disjoint on fun k ↦ (φ k).target)) :
    (glueDisjointPartialBorelEquiv φ hsrc_disj htgt_disj).target = ⋃ k, (φ k).target := rfl

private def ergodicMatchingStep {E : Setoid X}
    (ψ : ℕ → PartialBorelEquiv E) (A B : Set X) (k : ℕ) : Set X × Set X :=
  let remA := A \ ⋃ i : Fin k, (ergodicMatchingStep ψ A B i.val).1
  let remB := B \ ⋃ i : Fin k, (ergodicMatchingStep ψ A B i.val).2
  let Ak := remA ∩ ((ψ k).source ∩ ψ k ⁻¹' remB)
  (Ak, ψ k '' Ak)
termination_by k

/-- Ergodic partial matching theorem: on a finite measure space `(X, μ)`, if `E` is `μ`-preserving,
`μ`-ergodic, and generated by a sequence `ψ : ℕ → PartialBorelEquiv E`, then any measurable sets
`A, B` with `μ A = μ B` admit `θ : PartialBorelEquiv E` with `θ.source ⊆ A`, `θ.target ⊆ B`,
`μ (A \ θ.source) = 0`, and `μ (B \ θ.target) = 0`. -/
theorem IsErgodic.exists_partialBorelEquiv_ae_eq {μ : Measure X} [IsFiniteMeasure μ]
    {E : Setoid X} (hmp : E.IsMeasurePreserving μ) (herg : E.IsErgodic μ)
    {ψ : ℕ → PartialBorelEquiv E}
    (hψ : ∀ x y, E x y ↔ ∃ k : ℕ, x ∈ (ψ k).source ∧ ψ k x = y)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hμ : μ A = μ B) :
    ∃ θ : PartialBorelEquiv E,
      θ.source ⊆ A ∧ θ.target ⊆ B ∧ μ (A \ θ.source) = 0 ∧ μ (B \ θ.target) = 0 := by
  let Aseq : ℕ → Set X := fun k ↦ (ergodicMatchingStep ψ A B k).1
  let Bseq : ℕ → Set X := fun k ↦ (ergodicMatchingStep ψ A B k).2
  have hstep : ∀ k, Aseq k =
      (A \ ⋃ i : Fin k, Aseq i.val) ∩ ((ψ k).source ∩ ψ k ⁻¹' (B \ ⋃ i : Fin k, Bseq i.val)) ∧
      Bseq k = ψ k '' Aseq k := fun k ↦ by
    dsimp only [Aseq, Bseq]
    rw [ergodicMatchingStep]
    exact ⟨rfl, rfl⟩
  have hAB_sub : ∀ k, Aseq k ⊆ A ∧ Aseq k ⊆ (ψ k).source ∧ Bseq k ⊆ B := fun k ↦ by
    obtain ⟨hAk, hBk⟩ := hstep k
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · rw [hAk] at hx; exact hx.1.1
    · rw [hAk] at hx; exact hx.2.1
    · rw [hBk]; rintro _ ⟨x, hx, rfl⟩; rw [hAk] at hx; exact hx.2.2.1
  have hAB_meas : ∀ k, MeasurableSet (Aseq k) ∧ MeasurableSet (Bseq k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨hAn, hBn⟩ := hstep n
      have hremA : MeasurableSet (A \ ⋃ i : Fin n, Aseq i.val) :=
        hA.diff (MeasurableSet.iUnion fun i : Fin n ↦ (ih i.val i.isLt).1)
      have hremB : MeasurableSet (B \ ⋃ i : Fin n, Bseq i.val) :=
        hB.diff (MeasurableSet.iUnion fun i : Fin n ↦ (ih i.val i.isLt).2)
      have hAn_meas : MeasurableSet (Aseq n) :=
        hAn ▸ hremA.inter ((ψ n).measurableSet_source_inter_preimage hremB)
      exact ⟨hAn_meas, hBn ▸ (ψ n).measurableSet_image_of_subset_source hAn_meas (hAB_sub n).2.1⟩
  have hA_disj : Pairwise (Disjoint on Aseq) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rw [(hstep j).1] at hxj
    exact hxj.1.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, hxi⟩)
  have hB_disj : Pairwise (Disjoint on Bseq) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rw [(hstep j).2] at hyj
    obtain ⟨x, hxj, rfl⟩ := hyj
    rw [(hstep j).1] at hxj
    exact hxj.2.2.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, hyi⟩)
  let A' : Set X := ⋃ k, Aseq k
  let B' : Set X := ⋃ k, Bseq k
  have hA'_meas : MeasurableSet A' := MeasurableSet.iUnion fun k ↦ (hAB_meas k).1
  have hB'_meas : MeasurableSet B' := MeasurableSet.iUnion fun k ↦ (hAB_meas k).2
  have hA'_sub : A' ⊆ A := iUnion_subset fun k ↦ (hAB_sub k).1
  have hB'_sub : B' ⊆ B := iUnion_subset fun k ↦ (hAB_sub k).2.2
  have hμ_union : μ A' = μ B' := by
    rw [measure_iUnion hA_disj (fun k ↦ (hAB_meas k).1),
      measure_iUnion hB_disj (fun k ↦ (hAB_meas k).2)]
    congr 1; ext k
    rw [(hstep k).2, hmp.measure_image_eq (ψ k) (hAB_meas k).1 (hAB_sub k).2.1]
  let Ainf : Set X := A \ A'
  let Binf : Set X := B \ B'
  have hμ_inf : μ Ainf = μ Binf := by
    rw [measure_sdiff hA'_sub hA'_meas.nullMeasurableSet (measure_ne_top μ A'),
      measure_sdiff hB'_sub hB'_meas.nullMeasurableSet (measure_ne_top μ B'),
      hμ, hμ_union]
  let S : Set X := {y : X | ∃ x ∈ Ainf, E x y}
  have hS_eq : S = ⋃ k : ℕ, ψ k '' (Ainf ∩ (ψ k).source) := by
    ext y; simp only [S, mem_ofPred_eq, hψ, mem_iUnion, mem_image, mem_inter_iff]
    exact ⟨fun ⟨x, hx, k, hxk, hy⟩ ↦ ⟨k, x, ⟨hx, hxk⟩, hy⟩,
      fun ⟨k, x, ⟨hx, hxk⟩, hy⟩ ↦ ⟨x, hx, k, hxk, hy⟩⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iUnion fun k ↦
      (ψ k).measurableSet_image_of_subset_source
        ((hA.diff hA'_meas).inter (ψ k).measurableSet_source) inter_subset_right
  have hS_inv : E.IsInvariantSet S := fun _ _ hyz ⟨x, hx, hxy⟩ ↦ ⟨x, hx, E.trans hxy hyz⟩
  have hAinf_sub_S : Ainf ⊆ S := fun x hx ↦ ⟨x, hx, E.refl x⟩
  have hBinf_sub_compl : Binf ⊆ Sᶜ := by
    intro y hyB hyS
    rw [hS_eq, mem_iUnion] at hyS
    obtain ⟨k, x, ⟨hxAinf, hxk⟩, rfl⟩ := hyS
    have hxAk : x ∈ Aseq k := by
      rw [(hstep k).1]
      refine ⟨⟨hxAinf.1, fun hmem ↦ ?_⟩, hxk, hyB.1, fun hmem ↦ ?_⟩
      · obtain ⟨i, hxi⟩ := mem_iUnion.1 hmem
        exact hxAinf.2 (mem_iUnion.2 ⟨i.val, hxi⟩)
      · obtain ⟨i, hyi⟩ := mem_iUnion.1 hmem
        exact hyB.2 (mem_iUnion.2 ⟨i.val, hyi⟩)
    exact hxAinf.2 (mem_iUnion.2 ⟨k, hxAk⟩)
  have hAinf_zero : μ Ainf = 0 := by
    rcases herg hS_meas hS_inv with hS0 | hSc0
    · exact measure_mono_null hAinf_sub_S hS0
    · exact hμ_inf.trans (measure_mono_null hBinf_sub_compl hSc0)
  have hBinf_zero : μ Binf = 0 := hμ_inf ▸ hAinf_zero
  let φ : ℕ → PartialBorelEquiv E := fun k ↦ (ψ k).restrict (hAB_meas k).1 (hAB_sub k).2.1
  have hφ_src : ∀ k, (φ k).source = Aseq k := fun k ↦ PartialBorelEquiv.source_restrict _ _ _
  have hφ_tgt : ∀ k, (φ k).target = Bseq k := fun k ↦
    (PartialBorelEquiv.target_restrict _ _ _).trans (hstep k).2.symm
  have hsrc_disj : Pairwise (Disjoint on fun k ↦ (φ k).source) :=
    fun i j hij ↦ by simpa only [Function.onFun, hφ_src] using hA_disj hij
  have htgt_disj : Pairwise (Disjoint on fun k ↦ (φ k).target) :=
    fun i j hij ↦ by simpa only [Function.onFun, hφ_tgt] using hB_disj hij
  let θ : PartialBorelEquiv E := glueDisjointPartialBorelEquiv φ hsrc_disj htgt_disj
  have hθ_src : θ.source = A' :=
    (source_glueDisjointPartialBorelEquiv φ hsrc_disj htgt_disj).trans (iUnion_congr hφ_src)
  have hθ_tgt : θ.target = B' :=
    (target_glueDisjointPartialBorelEquiv φ hsrc_disj htgt_disj).trans (iUnion_congr hφ_tgt)
  exact ⟨θ, hθ_src ▸ hA'_sub, hθ_tgt ▸ hB'_sub,
    hθ_src ▸ hAinf_zero, hθ_tgt ▸ hBinf_zero⟩

end ErgodicMatching

end Setoid
