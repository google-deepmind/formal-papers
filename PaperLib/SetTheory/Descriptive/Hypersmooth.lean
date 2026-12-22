module

public import PaperLib.SetTheory.Descriptive.EOne

import PaperLib.MeasureTheory.Constructions.CoanalyticSet
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence

/-!
# Hypersmooth Equivalence Relations, Saturation Smoothness, and Bounded-Orbit Borel Extensions

This module develops subrelation closure of hyperfiniteness, saturation measurability and
smoothness for countable Borel equivalence relations, smoothness and $E_0$-reducibility of finite
Borel equivalence relations, the Dougherty–Jackson–Kechris theorem that every hypersmooth countable
Borel equivalence relation on a standard Borel space is hyperfinite Borel, the Marquis–Sabok
analytic bounded-orbit Borel extension lemma, and hyperfiniteness of countable group orbit
equivalence relations across equivariant Borel injections with countable complement:

1. **Subrelation closure of `Setoid.IsHyperfiniteBorel`**:
   intersection and monotonicity rules `Setoid.IsBorel.inf`, `Setoid.IsFiniteBorel.mono`,
   `Setoid.IsCountableBorel.mono`, and `Setoid.IsHyperfiniteBorel.mono`.
2. **Equivalence-relation saturations (`Setoid.saturation`)**:
   definition and basic identities for `E.saturation Z = {x | ∃ z ∈ Z, E z x}`, together with
   Borel measurability (`Setoid.IsCountableBorel.measurableSet_saturation`), subtype Borel
   reducibility (`Setoid.IsCountableBorel.borelReducible_saturation_subtype`), and smoothness
   transfer (`Setoid.IsCountableBorel.isSmooth_saturation_of_isSmooth`) on standard Borel spaces.
3. **Smoothness and $E_0$-reducibility of finite Borel equivalence relations**:
   `Setoid.IsSmooth.borelReducible_eZero`, `Setoid.IsFiniteBorel.exists_borel_isTransversal`,
   `Setoid.IsFiniteBorel.isSmooth`, and `Setoid.IsFiniteBorel.borelReducible_eZero` (building on
   `Setoid.IsFiniteBorel.isCountableBorel` from `PaperLib.SetTheory.Descriptive.Defs`).
4. **Hypersmoothness and the Dougherty–Jackson–Kechris theorem**:
   `Setoid.IsHypersmooth` (Borel reducibility to `Descriptive.eventualEqSetoid (ℕ → Bool)`),
   `Setoid.IsSmooth.isHypersmooth`, `Setoid.IsHypersmooth.of_borelReducible`,
   `Setoid.IsCountableBorel.isHyperfiniteBorel_of_isHypersmooth`, and
   `Setoid.IsCountableBorel.isHyperfiniteBorel_of_isSmooth`.
5. **Marquis–Sabok analytic bounded-orbit Borel extension**:
   `Descriptive.exists_isFiniteBorel_of_analyticSet_orbit_ncard_le` via coordinate-by-coordinate
   Lusin Borel separation on pairwise distinct orbit tuples.
6. **Countable-complement equivariant embedding closure for `MulAction.orbitRel`**:
   `MulAction.isHyperfiniteBorel_orbitRel_of_injective_equivariant_countable_compl`.
7. **Domain-authentic witnesses and hypothesis sharpness**:
   `Setoid.isHypersmooth_eZero`, `Descriptive.not_isCountableBorel_eventualEqSetoid_cantor`,
   `Descriptive.not_isHyperfiniteBorel_eventualEqSetoid_cantor`,
   `Descriptive.isHypersmooth_and_not_isHyperfiniteBorel_eventualEqSetoid_cantor`,
   `Descriptive.exists_isFiniteBorel_units_int_Icc_real`, and
   `Descriptive.isHyperfiniteBorel_orbitRel_units_int_real`.

## Main declarations

- `Setoid.IsBorel.inf`, `Setoid.IsFiniteBorel.mono`, `Setoid.IsCountableBorel.mono`,
  `Setoid.IsHyperfiniteBorel.mono`
- `Setoid.saturation`, `Setoid.IsCountableBorel.measurableSet_saturation`,
  `Setoid.IsCountableBorel.borelReducible_saturation_subtype`,
  `Setoid.IsCountableBorel.isSmooth_saturation_of_isSmooth`
- `Setoid.IsSmooth.borelReducible_eZero`, `Setoid.IsFiniteBorel.exists_borel_isTransversal`,
  `Setoid.IsFiniteBorel.isSmooth`, `Setoid.IsFiniteBorel.borelReducible_eZero`
- `Setoid.IsHypersmooth`, `Setoid.IsHypersmooth.isBorel`, `Setoid.IsHypersmooth.of_borelReducible`,
  `Setoid.IsSmooth.isHypersmooth`, `Setoid.isHypersmooth_eZero`,
  `Setoid.IsCountableBorel.isHyperfiniteBorel_of_isHypersmooth`,
  `Setoid.IsCountableBorel.isHyperfiniteBorel_of_isSmooth`
- `Descriptive.exists_isFiniteBorel_of_analyticSet_orbit_ncard_le`,
  `MulAction.isHyperfiniteBorel_orbitRel_of_injective_equivariant_countable_compl`
- `Descriptive.isHypersmooth_and_isHyperfiniteBorel_and_not_isSmooth_eZero`,
  `Descriptive.not_isCountableBorel_eventualEqSetoid_cantor`,
  `Descriptive.not_isHyperfiniteBorel_eventualEqSetoid_cantor`,
  `Descriptive.isHypersmooth_and_not_isHyperfiniteBorel_eventualEqSetoid_cantor`,
  `Descriptive.not_isHypersmooth_paritySetoid_bot`,
  `Descriptive.exists_isFiniteBorel_units_int_Icc_real`,
  `Descriptive.isHyperfiniteBorel_orbitRel_units_int_real`

## References

* Chris Karpinski, *Hyperfiniteness of boundary actions of relatively hyperbolic groups*,
  arXiv:2212.00236 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set

namespace Setoid

/-! ### 1. Subrelation closure of Borel, finite, countable, and hyperfinite equivalence relations -/

section SubrelationClosure

variable {X : Type*} [MeasurableSpace X]

/-- The infimum `E ⊓ F` of two Borel equivalence relations on `X` is Borel. -/
theorem IsBorel.inf {E F : Setoid X} (hE : E.IsBorel) (hF : F.IsBorel) : (E ⊓ F).IsBorel := by
  rw [isBorel_iff]
  have heq : {p : X × X | (E ⊓ F) p.1 p.2} =
      {p : X × X | E p.1 p.2} ∩ {p : X × X | F p.1 p.2} := rfl
  rw [heq]
  exact hE.measurableSet_setOf.inter hF.measurableSet_setOf

/-- Intersecting any Borel equivalence relation `E` on the left with a finite Borel equivalence
relation `F` yields a finite Borel equivalence relation `E ⊓ F`. -/
theorem IsFiniteBorel.inf_left {E F : Setoid X} (hE : E.IsBorel) (hF : F.IsFiniteBorel) :
    (E ⊓ F).IsFiniteBorel :=
  isFiniteBorel_iff.mpr
    ⟨hE.inf hF.isBorel, fun x ↦ (hF.finite_equivClass x).subset fun _ hy ↦ hy.2⟩

/-- Subrelation closure of `Setoid.IsFiniteBorel`: if `E ≤ F`, `E` is Borel, and `F` is finite
Borel, then `E` is finite Borel. -/
theorem IsFiniteBorel.mono {E F : Setoid X} (hle : E ≤ F) (hE : E.IsBorel)
    (hF : F.IsFiniteBorel) : E.IsFiniteBorel :=
  isFiniteBorel_iff.mpr ⟨hE, fun x ↦ (hF.finite_equivClass x).subset fun _ hy ↦ hle hy⟩

/-- Subrelation closure of `Setoid.IsCountableBorel`: if `E ≤ F`, `E` is Borel, and `F` is
countable Borel, then `E` is countable Borel. -/
theorem IsCountableBorel.mono {E F : Setoid X} (hle : E ≤ F) (hE : E.IsBorel)
    (hF : F.IsCountableBorel) : E.IsCountableBorel :=
  (isCountableBorel_iff E).mpr
    ⟨hE.measurableSet_setOf, fun x ↦ (hF.countable_equivClass x).mono fun _ hy ↦ hle hy⟩

/-- **Subrelation closure of `Setoid.IsHyperfiniteBorel`**: if `E ≤ F`, `E` is Borel, and `F` is
hyperfinite Borel, then `E` is hyperfinite Borel. -/
theorem IsHyperfiniteBorel.mono {E F : Setoid X} (hle : E ≤ F) (hE : E.IsBorel)
    (hF : F.IsHyperfiniteBorel) : E.IsHyperfiniteBorel := by
  obtain ⟨Fn, hFn⟩ := hF.exists_hasFiniteBorelExhaustion
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel (F := fun n ↦ E ⊓ Fn n)
    (fun n ↦ (hFn.isFiniteBorel n).inf_left hE)
    (fun n _ _ hxy ↦ ⟨hxy.1, hFn.mono (Nat.le_succ n) hxy.2⟩) fun x y ↦ ?_
  refine ⟨fun hxy ↦ ?_, fun ⟨_, hxy, _⟩ ↦ hxy⟩
  obtain ⟨n, hn⟩ := (hFn.rel_iff x y).mp (hle hxy)
  exact ⟨n, hxy, hn⟩

end SubrelationClosure

/-! ### 2. Equivalence-relation saturation and countable Borel saturation smoothness -/

section Saturation

variable {X : Type*}

/-- The **`E`-saturation** `E.saturation Z` of a subset `Z : Set X` under an equivalence relation
`E : Setoid X` is `{x : X | ∃ z ∈ Z, E z x}`. -/
def saturation (E : Setoid X) (Z : Set X) : Set X :=
  {x : X | ∃ z ∈ Z, E z x}

lemma saturation_def (E : Setoid X) (Z : Set X) :
    E.saturation Z = {x : X | ∃ z ∈ Z, E z x} := rfl

@[simp, grind =]
lemma mem_saturation_iff {E : Setoid X} {Z : Set X} {x : X} :
    x ∈ E.saturation Z ↔ ∃ z ∈ Z, E z x := Iff.rfl

/-- Every subset `Z : Set X` is contained in its `E`-saturation `E.saturation Z`. -/
theorem subset_saturation (E : Setoid X) (Z : Set X) : Z ⊆ E.saturation Z :=
  fun x hx ↦ ⟨x, hx, E.refl x⟩

@[simp, grind =]
lemma saturation_empty (E : Setoid X) : E.saturation ∅ = ∅ := by
  ext x; simp

@[simp, grind =]
lemma saturation_univ (E : Setoid X) : E.saturation Set.univ = Set.univ :=
  eq_univ_of_forall fun x ↦ ⟨x, mem_univ x, E.refl x⟩

/-- Monotonicity of `Setoid.saturation` with respect to subset inclusion. -/
theorem saturation_mono {E : Setoid X} {Z₁ Z₂ : Set X} (h : Z₁ ⊆ Z₂) :
    E.saturation Z₁ ⊆ E.saturation Z₂ :=
  fun _ ⟨z, hz, hzx⟩ ↦ ⟨z, h hz, hzx⟩

/-- For any `E : Setoid X` and `Z : Set X`, `E.saturation Z` is `E`-invariant. -/
theorem isInvariantSet_saturation (E : Setoid X) (Z : Set X) :
    E.IsInvariantSet (E.saturation Z) :=
  fun _ _ hxy ⟨z, hz, hzx⟩ ↦ ⟨z, hz, E.trans hzx hxy⟩

@[simp, grind =]
lemma saturation_saturation (E : Setoid X) (Z : Set X) :
    E.saturation (E.saturation Z) = E.saturation Z :=
  Subset.antisymm (fun _ ⟨_, ⟨z, hz, hzy⟩, hyx⟩ ↦ ⟨z, hz, E.trans hzy hyx⟩)
    (E.subset_saturation _)

/-- `E.saturation Z` coincides with `Quotient.mk E ⁻¹' (Quotient.mk E '' Z)`. -/
theorem saturation_eq_preimage_image_quotientMk (E : Setoid X) (Z : Set X) :
    E.saturation Z = Quotient.mk E ⁻¹' (Quotient.mk E '' Z) := by
  ext x; simp only [mem_saturation_iff, mem_preimage, mem_image, Quotient.eq]

end Saturation

section SaturationMeasurabilityAndSmoothness

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- For a countable Borel equivalence relation `E` on a standard Borel space `X`, the
`E`-saturation `E.saturation Z` of any measurable subset `Z : Set X` is measurable. -/
theorem IsCountableBorel.measurableSet_saturation {E : Setoid X} (hE : E.IsCountableBorel)
    {Z : Set X} (hZ : MeasurableSet Z) : MeasurableSet (E.saturation Z) := by
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  have heq : E.saturation Z = ⋃ n : ℕ, g n ⁻¹' Z := by
    ext x
    simp only [mem_saturation_iff, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨n, rfl⟩ := (hg_rel x z).mp (E.symm hzx)
      exact ⟨n, hz⟩
    · rintro ⟨n, hgn⟩
      exact ⟨g n x, hgn, E.symm ((hg_rel x (g n x)).mpr ⟨n, rfl⟩)⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hg_meas n) hZ

/-- For a countable Borel equivalence relation `E` on a standard Borel space `X` and a measurable
subset `Z : Set X`, the restriction of `E` to `E.saturation Z` is Borel reducible to the
restriction of `E` to `Z`. -/
theorem IsCountableBorel.borelReducible_saturation_subtype {E : Setoid X}
    (hE : E.IsCountableBorel) {Z : Set X} (hZ : MeasurableSet Z) :
    (E.comap (Subtype.val : E.saturation Z → X)).BorelReducible
      (E.comap (Subtype.val : Z → X)) := by
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  have hex : ∀ u : E.saturation Z, ∃ n : ℕ, g n u.val ∈ Z := fun u ↦ by
    obtain ⟨z, hz, hzu⟩ := mem_saturation_iff.mp u.property
    obtain ⟨n, rfl⟩ := (hg_rel u.val z).mp (E.symm hzu)
    exact ⟨n, hz⟩
  let hitSet : ℕ → Set (E.saturation Z) := fun n ↦ {u : E.saturation Z | g n u.val ∈ Z}
  have hhit_meas : ∀ n : ℕ, MeasurableSet (hitSet n) :=
    fun n ↦ ((hg_meas n).comp measurable_subtypeVal) hZ
  let firstHit : ℕ → Set (E.saturation Z) := fun n ↦ hitSet n \ ⋃ m < n, hitSet m
  have hfirst_meas : ∀ n : ℕ, MeasurableSet (firstHit n) := fun n ↦
    (hhit_meas n).diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hhit_meas m)
  let π : E.saturation Z → Z := fun u ↦
    ⟨g (@Nat.find _ (Classical.decPred _) (hex u)) u.val,
      @Nat.find_spec _ (Classical.decPred _) (hex u)⟩
  have hmem_first : ∀ (u : E.saturation Z) (n : ℕ),
      u ∈ firstHit n ↔ @Nat.find _ (Classical.decPred _) (hex u) = n := fun u n ↦ by
    simp only [firstHit, hitSet, Set.mem_sdiff, mem_ofPred_eq, mem_iUnion, not_exists]
    refine ⟨fun ⟨hun, hlt⟩ ↦ le_antisymm (@Nat.find_min' _ (Classical.decPred _) (hex u) n hun)
        (not_lt.mp fun h ↦ hlt _ h (@Nat.find_spec _ (Classical.decPred _) (hex u))),
      fun h ↦ h ▸ ⟨@Nat.find_spec _ (Classical.decPred _) (hex u),
        fun m hm ↦ @Nat.find_min _ (Classical.decPred _) (hex u) m hm⟩⟩
  have hπ_val_meas : Measurable (fun u : E.saturation Z ↦ (π u).val) := fun B hB ↦ by
    have hpre : (fun u : E.saturation Z ↦ (π u).val) ⁻¹' B =
        ⋃ n : ℕ, firstHit n ∩ ((g n ∘ Subtype.val) ⁻¹' B) := by
      ext u
      simp only [π, mem_preimage, mem_iUnion, mem_inter_iff, Function.comp_apply]
      refine ⟨fun huB ↦ ⟨_, (hmem_first u _).mpr rfl, huB⟩, ?_⟩
      rintro ⟨n, hun, hgnB⟩
      rwa [(hmem_first u n).mp hun]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (hfirst_meas n).inter (((hg_meas n).comp measurable_subtypeVal) hB)
  have hπ_meas : Measurable π := Measurable.subtype_mk hπ_val_meas
  have hπ_rel : ∀ u : E.saturation Z, E u.val (π u).val :=
    fun u ↦ (hg_rel u.val (π u).val).mpr ⟨_, rfl⟩
  refine borelReducible_iff.mpr ⟨π, hπ_meas, fun u₁ u₂ ↦ ?_⟩
  exact ⟨fun h ↦ E.trans (E.symm (hπ_rel u₁)) (E.trans h (hπ_rel u₂)),
    fun h ↦ E.trans (hπ_rel u₁) (E.trans h (E.symm (hπ_rel u₂)))⟩

/-- **Saturation smoothness theorem**: for a countable Borel equivalence relation `E` on a standard
Borel space `X` and a measurable subset `Z : Set X`, if `E` restricted to `Z` is smooth, then `E`
restricted to `E.saturation Z` is smooth. -/
theorem IsCountableBorel.isSmooth_saturation_of_isSmooth {E : Setoid X}
    (hE : E.IsCountableBorel) {Z : Set X} (hZ : MeasurableSet Z)
    (hSm : (E.comap (Subtype.val : Z → X)).IsSmooth) :
    (E.comap (Subtype.val : E.saturation Z → X)).IsSmooth :=
  (hE.borelReducible_saturation_subtype hZ).isSmooth hSm

end SaturationMeasurabilityAndSmoothness

/-! ### 3. Smoothness and `E₀`-reducibility of finite Borel equivalence relations -/

section FiniteBorelSmoothAndEZero

/-- Every smooth equivalence relation on a measurable space is Borel reducible to
`TauCeti.eZero`. -/
theorem IsSmooth.borelReducible_eZero {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (hE : E.IsSmooth) : E.BorelReducible TauCeti.eZero :=
  (isSmooth_def.mp hE).trans TauCeti.borelReducible_bot_eZero

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Every finite Borel equivalence relation on a standard Borel space admits a Borel transversal,
given by the `Descriptive.BorelLE`-minimal element of each equivalence class. -/
theorem IsFiniteBorel.exists_borel_isTransversal {E : Setoid X} (hE : E.IsFiniteBorel) :
    ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T := by
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.isCountableBorel.exists_measurable_generators_id
  let T : Set X := {x : X | ∀ y : X, E x y → Descriptive.BorelLE x y}
  have hT_eq : T = ⋂ n : ℕ, {x : X | Descriptive.BorelLE x (g n x)} := by
    ext x
    simp only [T, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n ↦ h (g n x) ((hg_rel x (g n x)).mpr ⟨n, rfl⟩), fun h y hxy ↦ ?_⟩
    obtain ⟨n, rfl⟩ := (hg_rel x y).mp hxy
    exact h n
  have hT_meas : MeasurableSet T :=
    hT_eq ▸ MeasurableSet.iInter fun n ↦ measurable_id.measurableSet_borelLE (hg_meas n)
  refine ⟨T, hT_meas, fun x ↦ ?_⟩
  obtain ⟨m, ⟨hm_rel, hm_min⟩, hm_uniq⟩ :=
    Descriptive.existsUnique_mem_forall_borelLE ⟨x, E.refl x⟩ (hE.finite_equivClass x)
  refine ⟨m, ⟨fun y hmy ↦ hm_min y (E.trans hm_rel hmy), hm_rel⟩, fun y ⟨hyT, hxy⟩ ↦ ?_⟩
  exact hm_uniq y ⟨hxy, fun z hxz ↦ hyT z (E.trans (E.symm hxy) hxz)⟩

/-- Every finite Borel equivalence relation on a standard Borel space is smooth. -/
theorem IsFiniteBorel.isSmooth {E : Setoid X} (hE : E.IsFiniteBorel) : E.IsSmooth := by
  obtain ⟨T, hT_meas, hT_trans⟩ := hE.exists_borel_isTransversal
  exact hE.isBorel.isSmooth_of_isTransversal hT_meas hT_trans

/-- Every finite Borel equivalence relation on a standard Borel space is Borel reducible to
`TauCeti.eZero`. -/
theorem IsFiniteBorel.borelReducible_eZero {E : Setoid X} (hE : E.IsFiniteBorel) :
    E.BorelReducible TauCeti.eZero :=
  hE.isSmooth.borelReducible_eZero

end FiniteBorelSmoothAndEZero

/-! ### 4. Hypersmoothness and the Dougherty–Jackson–Kechris theorem -/

section Hypersmooth

/-- An equivalence relation `E : Setoid X` on a measurable space `X` is **hypersmooth**
(`E.IsHypersmooth`) if it is Borel reducible to eventual equality
`Descriptive.eventualEqSetoid (ℕ → Bool)` on `ℕ → (ℕ → Bool)`. -/
def IsHypersmooth {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  E.BorelReducible (Descriptive.eventualEqSetoid (ℕ → Bool))

lemma isHypersmooth_def {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.IsHypersmooth = E.BorelReducible (Descriptive.eventualEqSetoid (ℕ → Bool)) := rfl

@[simp, grind =]
lemma isHypersmooth_iff {X : Type*} [MeasurableSpace X] {E : Setoid X} :
    E.IsHypersmooth ↔ E.BorelReducible (Descriptive.eventualEqSetoid (ℕ → Bool)) := Iff.rfl

/-- Every hypersmooth equivalence relation on a measurable space is Borel. -/
theorem IsHypersmooth.isBorel {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (hE : E.IsHypersmooth) : E.IsBorel :=
  (isHypersmooth_iff.mp hE).isBorel (Descriptive.isBorel_eventualEqSetoid (ℕ → Bool))

/-- Pullback of `Setoid.IsHypersmooth` along a Borel reduction. -/
theorem IsHypersmooth.of_borelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (h : E.BorelReducible F) (hF : F.IsHypersmooth) :
    E.IsHypersmooth :=
  h.trans hF

/-- Dot-notation alias on `Setoid.BorelReducible` for `Setoid.IsHypersmooth.of_borelReducible`. -/
theorem BorelReducible.isHypersmooth {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (h : E.BorelReducible F) (hF : F.IsHypersmooth) :
    E.IsHypersmooth :=
  IsHypersmooth.of_borelReducible h hF

/-- Every smooth equivalence relation on a measurable space is hypersmooth. -/
theorem IsSmooth.isHypersmooth {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (hE : E.IsSmooth) : E.IsHypersmooth := by
  refine (isSmooth_def.mp hE).trans (borelReducible_iff.mpr
    ⟨fun u _ ↦ u, Measurable.of_eval fun _ ↦ measurable_id, fun u v ↦ ?_⟩)
  rw [bot_def, Descriptive.eventualEqSetoid_iff_exists]
  exact ⟨fun h ↦ ⟨0, fun _ _ ↦ h⟩, fun ⟨N, hN⟩ ↦ hN N le_rfl⟩

/-- Eventual equality `TauCeti.eZero` on Cantor space `ℕ → Bool` is hypersmooth. -/
theorem isHypersmooth_eZero : TauCeti.eZero.IsHypersmooth :=
  (Descriptive.borelEmbeddable_eZero_eventualEqSetoid (ℕ → Bool)).borelReducible

/-- Eventual equality `Descriptive.eventualEqSetoid (ℕ → Bool)` (`E₁`) on `ℕ → (ℕ → Bool)` is
hypersmooth. -/
theorem isHypersmooth_eventualEqSetoid_cantor :
    (Descriptive.eventualEqSetoid (ℕ → Bool)).IsHypersmooth :=
  BorelReducible.refl _

private def genChainEnd {X : Type*} (g : ℕ → X → X) : List ℕ → X → X
  | [], x => x
  | i :: L, x => genChainEnd g L (g i x)

private def genChainValid {X : Type*} (g : ℕ → X → X) (H : X → X → Prop) : List ℕ → X → Prop
  | [], _ => True
  | i :: L, x => H x (g i x) ∧ genChainValid g H L (g i x)

private lemma genChainEnd_append {X : Type*} (g : ℕ → X → X) (L₁ L₂ : List ℕ) (x : X) :
    genChainEnd g (L₁ ++ L₂) x = genChainEnd g L₂ (genChainEnd g L₁ x) := by
  induction L₁ generalizing x with
  | nil => rfl
  | cons i L ih => exact ih (g i x)

private lemma genChainValid_append {X : Type*} (g : ℕ → X → X) (H : X → X → Prop)
    {L₁ L₂ : List ℕ} {x : X} (h₁ : genChainValid g H L₁ x)
    (h₂ : genChainValid g H L₂ (genChainEnd g L₁ x)) :
    genChainValid g H (L₁ ++ L₂) x := by
  induction L₁ generalizing x with
  | nil => exact h₂
  | cons i L ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private lemma measurable_genChainEnd {X : Type*} [MeasurableSpace X] {g : ℕ → X → X}
    (hg : ∀ i : ℕ, Measurable (g i)) (L : List ℕ) : Measurable (genChainEnd g L) := by
  induction L with
  | nil => exact measurable_id
  | cons i L ih => exact ih.comp (hg i)

private lemma measurableSet_genChainValid {X : Type*} [MeasurableSpace X] {g : ℕ → X → X}
    (hg : ∀ i : ℕ, Measurable (g i)) {H : X → X → Prop}
    (hH : MeasurableSet {p : X × X | H p.1 p.2}) (L : List ℕ) :
    MeasurableSet {x : X | genChainValid g H L x} := by
  induction L with
  | nil => exact MeasurableSet.univ
  | cons i L ih =>
    exact (hH.preimage (measurable_id.prodMk (hg i))).inter ((hg i) ih)

private def djkInBall {X : Type*} (g : ℕ → X → X) (k : ℕ) (z x : X) : Prop :=
  ∃ i ≤ k, g i z = x

private lemma finite_djkInBall {X : Type*} (g : ℕ → X → X) (k : ℕ) (z : X) :
    {x : X | djkInBall g k z x}.Finite := by
  refine (finite_range (fun i : Fin (k + 1) ↦ g i.val z)).subset ?_
  rintro _ ⟨i, hik, rfl⟩
  exact ⟨⟨i, Nat.lt_succ_of_le hik⟩, rfl⟩

private def djkStepRel {X : Type*} (g σ : ℕ → X → X) (n k : ℕ) (x y : X) : Prop :=
  x = y ∨ (σ n x = σ n y ∧ djkInBall g k (σ n x) x ∧ djkInBall g k (σ n y) y)

private lemma djkStepRel_symm {X : Type*} {g σ : ℕ → X → X} {n k : ℕ} {x y : X}
    (h : djkStepRel g σ n k x y) : djkStepRel g σ n k y x := by
  rcases h with rfl | ⟨hσ, hx, hy⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hσ.symm, hy, hx⟩

private def djkGenSetoid {X : Type*} (g σ : ℕ → X → X) (j k : ℕ) : Setoid X :=
  Relation.EqvGen.setoid fun x y ↦ ∃ n ≤ j, djkStepRel g σ n k x y

private lemma finite_djkGenSetoid_equivClass {X : Type*} {Eseq : ℕ → Setoid X}
    (hEseq_mono : ∀ {n₁ n₂ : ℕ} {x y : X}, n₁ ≤ n₂ → Eseq n₁ x y → Eseq n₂ x y)
    {g σ : ℕ → X → X} (hσ_rel : ∀ (n : ℕ) (x : X), Eseq n x (σ n x))
    (hσ_inv : ∀ (n : ℕ) (x y : X), Eseq n x y → σ n x = σ n y) :
    ∀ (j k : ℕ) (x : X), {y : X | djkGenSetoid g σ j k x y}.Finite := by
  have hR₀_eseq : ∀ {n k : ℕ} {x y : X}, djkStepRel g σ n k x y → Eseq n x y := by
    rintro n k x y (rfl | ⟨hσ, -, -⟩)
    · exact (Eseq n).refl x
    · exact (Eseq n).trans (hσ_rel n x) (hσ ▸ (Eseq n).symm (hσ_rel n y))
  intro j
  induction j with
  | zero =>
    intro k x
    have hR₀_eqv : Equivalence (djkStepRel g σ 0 k) :=
      { refl := fun _ ↦ Or.inl rfl
        symm := djkStepRel_symm
        trans := by
          rintro a b c (rfl | ⟨hσ₁, ha, hb⟩) hbc
          · exact hbc
          rcases hbc with rfl | ⟨hσ₂, -, hc⟩
          · exact Or.inr ⟨hσ₁, ha, hb⟩
          · exact Or.inr ⟨hσ₁.trans hσ₂, ha, hc⟩ }
    have hrel : ∀ {a b : X}, djkGenSetoid g σ 0 k a b → djkStepRel g σ 0 k a b := by
      intro a b hab
      induction hab with
      | rel _ _ huv =>
        obtain ⟨n, hn, hR⟩ := huv
        exact Nat.eq_zero_of_le_zero hn ▸ hR
      | refl u => exact hR₀_eqv.refl u
      | symm _ _ _ ih => exact hR₀_eqv.symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact hR₀_eqv.trans ih₁ ih₂
    refine ((finite_djkInBall g k (σ 0 x)).insert x).subset fun y hy ↦ ?_
    rcases hrel hy with rfl | ⟨hσ, -, hyb⟩
    · exact mem_insert x _
    · exact mem_insert_of_mem x (show djkInBall g k (σ 0 x) y from hσ.symm ▸ hyb)
  | succ j ih =>
    intro k x
    let z₀ : X := σ (j + 1) x
    let B₀ : Set X := {w : X | djkInBall g k z₀ w}
    let S : Set X :=
      {y : X | djkGenSetoid g σ j k x y} ∪ ⋃ w ∈ B₀, {y : X | djkGenSetoid g σ j k w y}
    have hS_fin : S.Finite := (ih k x).union ((finite_djkInBall g k z₀).biUnion fun w _ ↦ ih k w)
    let S' : Set X := {y : X | σ (j + 1) y = z₀ ∧ y ∈ S}
    have hstep : ∀ {u v : X}, u ∈ S' → (∃ n ≤ j + 1, djkStepRel g σ n k u v) → v ∈ S' := by
      rintro u v ⟨huσ, huS⟩ ⟨n, hn, hR⟩
      have hvσ : σ (j + 1) v = z₀ :=
        (hσ_inv (j + 1) v u ((Eseq (j + 1)).symm (hEseq_mono hn (hR₀_eseq hR)))).trans huσ
      refine ⟨hvσ, ?_⟩
      rcases Nat.of_le_succ hn with hnj | rfl
      · have huv_j : djkGenSetoid g σ j k u v := Relation.EqvGen.rel u v ⟨n, hnj, hR⟩
        rcases huS with hxu | hwu
        · exact Or.inl ((djkGenSetoid g σ j k).trans hxu huv_j)
        · obtain ⟨w, hwB, hwu⟩ := mem_iUnion₂.mp hwu
          exact Or.inr (mem_iUnion₂.mpr ⟨w, hwB, (djkGenSetoid g σ j k).trans hwu huv_j⟩)
      · rcases hR with rfl | ⟨-, -, hvb⟩
        · exact huS
        · have hvB₀ : v ∈ B₀ := show djkInBall g k z₀ v from hvσ ▸ hvb
          exact Or.inr (mem_iUnion₂.mpr ⟨v, hvB₀, (djkGenSetoid g σ j k).refl v⟩)
    have hiff : ∀ {a b : X}, djkGenSetoid g σ (j + 1) k a b → (a ∈ S' ↔ b ∈ S') := by
      intro a b hab
      induction hab with
      | rel _ _ huv =>
        exact ⟨fun ha ↦ hstep ha huv,
          fun hb ↦ hstep hb (let ⟨n, hn, hR⟩ := huv; ⟨n, hn, djkStepRel_symm hR⟩)⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ h_ih => exact h_ih.symm
      | trans _ _ _ _ _ h_ih₁ h_ih₂ => exact h_ih₁.trans h_ih₂
    exact hS_fin.subset fun y hy ↦
      ((hiff hy).mp ⟨rfl, Or.inl ((djkGenSetoid g σ j k).refl x)⟩).2

private lemma isBorel_djkGenSetoid {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} {g σ : ℕ → X → X} (hg_meas : ∀ i : ℕ, Measurable (g i))
    (hσ_meas : ∀ n : ℕ, Measurable (σ n)) (hg_rel : ∀ x y : X, E x y ↔ ∃ i : ℕ, g i x = y)
    (hR₀_E : ∀ {n k : ℕ} {x y : X}, djkStepRel g σ n k x y → E x y) (k : ℕ) :
    (djkGenSetoid g σ k k).IsBorel := by
  let H : X → X → Prop := fun x y ↦ ∃ n ≤ k, djkStepRel g σ n k x y
  have hball_meas : ∀ (n : ℕ) {φ : X × X → X}, Measurable φ →
      MeasurableSet {p : X × X | djkInBall g k (σ n (φ p)) (φ p)} := fun n {φ} hφ ↦ by
    have heq : {p : X × X | djkInBall g k (σ n (φ p)) (φ p)} =
        ⋃ i : Fin (k + 1), {p : X × X | g i.val (σ n (φ p)) = φ p} := by
      ext p; simp only [djkInBall, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨i, hi, hgi⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hgi⟩,
        fun ⟨i, hgi⟩ ↦ ⟨i.val, Nat.le_of_lt_succ i.isLt, hgi⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      ((hg_meas i.val).comp ((hσ_meas n).comp hφ)).measurableSet_eq_of_standardBorel hφ
  have hR₀_meas : ∀ n : ℕ, MeasurableSet {p : X × X | djkStepRel g σ n k p.1 p.2} := fun n ↦
    (measurable_fst.measurableSet_eq_of_standardBorel measurable_snd).union
      ((((hσ_meas n).comp measurable_fst).measurableSet_eq_of_standardBorel
          ((hσ_meas n).comp measurable_snd)).inter
        ((hball_meas n measurable_fst).inter (hball_meas n measurable_snd)))
  have hH_meas : MeasurableSet {p : X × X | H p.1 p.2} := by
    have heq : {p : X × X | H p.1 p.2} =
        ⋃ n : Fin (k + 1), {p : X × X | djkStepRel g σ n.val k p.1 p.2} := by
      ext p; simp only [H, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨n, hn, hR⟩ ↦ ⟨⟨n, Nat.lt_succ_of_le hn⟩, hR⟩,
        fun ⟨n, hR⟩ ↦ ⟨n.val, Nat.le_of_lt_succ n.isLt, hR⟩⟩
    exact heq ▸ MeasurableSet.iUnion fun n ↦ hR₀_meas n.val
  have hFk_chain : ∀ x y : X,
      djkGenSetoid g σ k k x y ↔ ∃ L : List ℕ, genChainValid g H L x ∧ genChainEnd g L x = y := by
    intro x y; constructor
    · intro hxy
      have hstep : ∀ {u v : X}, H u v →
          ∃ L : List ℕ, genChainValid g H L u ∧ genChainEnd g L u = v := by
        rintro u v ⟨n, hn, hR⟩
        obtain ⟨i, rfl⟩ := (hg_rel u v).mp (hR₀_E hR)
        exact ⟨[i], ⟨⟨n, hn, hR⟩, trivial⟩, rfl⟩
      have hboth : (∃ L : List ℕ, genChainValid g H L x ∧ genChainEnd g L x = y) ∧
          (∃ L : List ℕ, genChainValid g H L y ∧ genChainEnd g L y = x) := by
        induction hxy with
        | rel _ _ huv =>
          exact ⟨hstep huv, hstep (let ⟨n, hn, hR⟩ := huv; ⟨n, hn, djkStepRel_symm hR⟩)⟩
        | refl _ => exact ⟨⟨[], trivial, rfl⟩, ⟨[], trivial, rfl⟩⟩
        | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
        | trans _ _ _ _ _ ih₁ ih₂ =>
          refine ⟨?_, ?_⟩
          · obtain ⟨L₁, hV₁, hE₁⟩ := ih₁.1; obtain ⟨L₂, hV₂, hE₂⟩ := ih₂.1
            exact ⟨L₁ ++ L₂, genChainValid_append g H hV₁ (hE₁.symm ▸ hV₂),
              (genChainEnd_append g L₁ L₂ _).trans (hE₁.symm ▸ hE₂)⟩
          · obtain ⟨L₁, hV₁, hE₁⟩ := ih₂.2; obtain ⟨L₂, hV₂, hE₂⟩ := ih₁.2
            exact ⟨L₁ ++ L₂, genChainValid_append g H hV₁ (hE₁.symm ▸ hV₂),
              (genChainEnd_append g L₁ L₂ _).trans (hE₁.symm ▸ hE₂)⟩
      exact hboth.1
    · rintro ⟨L, hV, rfl⟩
      induction L generalizing x with
      | nil => exact (djkGenSetoid g σ k k).refl x
      | cons i L ih =>
        exact (djkGenSetoid g σ k k).trans (Relation.EqvGen.rel x (g i x) hV.1) (ih (g i x) hV.2)
  rw [isBorel_iff]
  have hgraph : {p : X × X | djkGenSetoid g σ k k p.1 p.2} =
      ⋃ L : List ℕ, ({p : X × X | genChainValid g H L p.1} ∩
        {p : X × X | genChainEnd g L p.1 = p.2}) := by
    ext ⟨x, y⟩; simp only [mem_ofPred_eq, hFk_chain x y, mem_iUnion, mem_inter_iff]
  rw [hgraph]
  exact MeasurableSet.iUnion fun L ↦
    ((measurableSet_genChainValid hg_meas hH_meas L).preimage measurable_fst).inter
      (((measurable_genChainEnd hg_meas L).comp measurable_fst).measurableSet_eq_of_standardBorel
        measurable_snd)

/-- **Dougherty–Jackson–Kechris hypersmoothness theorem**: every hypersmooth countable Borel
equivalence relation on a standard Borel space is hyperfinite Borel. -/
theorem IsCountableBorel.isHyperfiniteBorel_of_isHypersmooth {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) (hHyp : E.IsHypersmooth) :
    E.IsHyperfiniteBorel := by
  obtain ⟨f, hf_meas, hf_rel⟩ := borelReducible_iff.mp (isHypersmooth_iff.mp hHyp)
  have hf_ex : ∀ x y : X, E x y ↔ ∃ n : ℕ, ∀ m ≥ n, f x m = f y m :=
    fun x y ↦ (hf_rel x y).trans Descriptive.eventualEqSetoid_iff_exists
  let tailCode : ℕ → X → (ℕ → Bool) := fun n x r ↦
    f x (n + (Nat.unpair r).1) (Nat.unpair r).2
  have htail_meas : ∀ n : ℕ, Measurable (tailCode n) := fun n ↦
    Measurable.of_eval fun r ↦ (measurable_pi_apply (Nat.unpair r).2).comp
      ((measurable_pi_apply (n + (Nat.unpair r).1)).comp hf_meas)
  let Eseq : ℕ → Setoid X := fun n ↦ (⊥ : Setoid (ℕ → Bool)).comap (tailCode n)
  have hEseq_iff : ∀ (n : ℕ) (x y : X), Eseq n x y ↔ ∀ m ≥ n, f x m = f y m := fun n x y ↦ by
    change tailCode n x = tailCode n y ↔ ∀ m ≥ n, f x m = f y m
    refine ⟨fun h m hm ↦ funext fun b ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
    · have hr := congr_fun h (Nat.pair (m - n) b)
      dsimp only [tailCode] at hr
      rwa [Nat.unpair_pair, Nat.add_sub_of_le hm] at hr
    · dsimp only [tailCode]; rw [h (n + (Nat.unpair r).1) (Nat.le_add_right _ _)]
  have hEseq_mono : ∀ {n₁ n₂ : ℕ} {x y : X}, n₁ ≤ n₂ → Eseq n₁ x y → Eseq n₂ x y :=
    fun {n₁ n₂ x y} hle hxy ↦
      (hEseq_iff n₂ x y).mpr fun m hm ↦ (hEseq_iff n₁ x y).mp hxy m (hle.trans hm)
  have hEseq_le : ∀ n : ℕ, Eseq n ≤ E :=
    fun n x y hxy ↦ (hf_ex x y).mpr ⟨n, (hEseq_iff n x y).mp hxy⟩
  have hEseq_smooth : ∀ n : ℕ, (Eseq n).IsSmooth :=
    fun n ↦ isSmooth_iff.mpr ⟨tailCode n, htail_meas n, fun _ _ ↦ Iff.rfl⟩
  choose σ hσ_meas hσ_rel hσ_inv using fun n : ℕ ↦ (hEseq_smooth n).exists_borel_selector
    (IsCountableBorel.mono (hEseq_le n) (hEseq_smooth n).isBorel hE)
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  have hR₀_E : ∀ {n k : ℕ} {x y : X}, djkStepRel g σ n k x y → E x y := by
    rintro n k x y (rfl | ⟨hσ, -, -⟩)
    · exact E.refl x
    · exact hEseq_le n ((Eseq n).trans (hσ_rel n x) (hσ ▸ (Eseq n).symm (hσ_rel n y)))
  let Fk : ℕ → Setoid X := fun k ↦ djkGenSetoid g σ k k
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel (F := Fk)
    (fun k ↦ isFiniteBorel_iff.mpr
      ⟨isBorel_djkGenSetoid hg_meas hσ_meas hg_rel @hR₀_E k,
        finite_djkGenSetoid_equivClass (Eseq := Eseq) @hEseq_mono hσ_rel hσ_inv k k⟩) ?_ ?_
  · intro k x y hxy
    induction hxy with
    | rel u v huv =>
      obtain ⟨n, hn, hR⟩ := huv
      refine Relation.EqvGen.rel u v ⟨n, Nat.le_succ_of_le hn, ?_⟩
      rcases hR with rfl | ⟨hσ, ⟨i₁, hi₁, hg₁⟩, ⟨i₂, hi₂, hg₂⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hσ, ⟨i₁, Nat.le_succ_of_le hi₁, hg₁⟩, ⟨i₂, Nat.le_succ_of_le hi₂, hg₂⟩⟩
    | refl u => exact (Fk (k + 1)).refl u
    | symm _ _ _ ih => exact (Fk (k + 1)).symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (Fk (k + 1)).trans ih₁ ih₂
  · intro x y; constructor
    · intro hxy
      obtain ⟨n, hn⟩ := (hf_ex x y).mp hxy
      have hσ_eq : σ n x = σ n y := hσ_inv n x y ((hEseq_iff n x y).mpr hn)
      obtain ⟨i₁, hi₁⟩ := (hg_rel (σ n x) x).mp (E.symm (hEseq_le n (hσ_rel n x)))
      obtain ⟨i₂, hi₂⟩ := (hg_rel (σ n y) y).mp (E.symm (hEseq_le n (hσ_rel n y)))
      refine ⟨max n (max i₁ i₂), Relation.EqvGen.rel x y ⟨n, le_max_left _ _, Or.inr ⟨hσ_eq,
        ⟨i₁, (le_max_left i₁ i₂).trans (le_max_right n _), hi₁⟩,
        ⟨i₂, (le_max_right i₁ i₂).trans (le_max_right n _), hi₂⟩⟩⟩⟩
    · rintro ⟨k, hk⟩
      induction hk with
      | rel _ _ huv => obtain ⟨_, _, hR⟩ := huv; exact hR₀_E hR
      | refl u => exact E.refl u
      | symm _ _ _ ih => exact E.symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact E.trans ih₁ ih₂

/-- Every smooth countable Borel equivalence relation on a standard Borel space is hyperfinite
Borel. -/
theorem IsCountableBorel.isHyperfiniteBorel_of_isSmooth {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) (hS : E.IsSmooth) :
    E.IsHyperfiniteBorel :=
  hE.isHyperfiniteBorel_of_isHypersmooth hS.isHypersmooth

end Hypersmooth

end Setoid

/-! ### 5. Marquis–Sabok analytic bounded-orbit Borel extension -/

namespace Descriptive

section MarquisSabokBoundedOrbit

private lemma pairwise_smul_disjoint_of_orbit_ncard_le {G X : Type*} [Group G] [MulAction G X]
    {A : Set X} {K : ℕ}
    (hbound : ∀ x ∈ A, (A ∩ MulAction.orbit G x).Finite ∧ (A ∩ MulAction.orbit G x).ncard ≤ K)
    (v : Fin (K + 1) → G) :
    {x : X | Pairwise fun i j : Fin (K + 1) ↦ v i • x ≠ v j • x} ∩
      (⋂ i : Fin (K + 1), (fun x : X ↦ v i • x) ⁻¹' A) = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨hpw, hmem⟩ ↦ ?_
  have hi_mem : ∀ i : Fin (K + 1), v i • x ∈ A := fun i ↦ mem_iInter.mp hmem i
  let x₀ : X := v 0 • x
  have hx₀A : x₀ ∈ A := hi_mem 0
  have hinj : Function.Injective (fun i : Fin (K + 1) ↦ v i • x) := by
    intro i j hij
    by_contra hne
    exact hpw hne hij
  have hsub : Set.range (fun i : Fin (K + 1) ↦ v i • x) ⊆ A ∩ MulAction.orbit G x₀ := by
    rintro _ ⟨i, rfl⟩
    refine ⟨hi_mem i, ⟨v i * (v 0)⁻¹, ?_⟩⟩
    dsimp only [x₀]
    rw [mul_smul, inv_smul_smul]
  have hcard_range : (Set.range (fun i : Fin (K + 1) ↦ v i • x)).ncard = K + 1 := by
    rw [ncard_range_of_injective hinj, Nat.card_fin]
  have hle : K + 1 ≤ K :=
    hcard_range ▸ (ncard_le_ncard hsub (hbound x₀ hx₀A).1).trans (hbound x₀ hx₀A).2
  omega

private lemma exists_measurable_separators_on_pairwise_locus {G X : Type*} [Group G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {A : Set X} (hA : AnalyticSet A) {K : ℕ}
    (hbound : ∀ x ∈ A, (A ∩ MulAction.orbit G x).Finite ∧ (A ∩ MulAction.orbit G x).ncard ≤ K)
    (v : Fin (K + 1) → G) :
    ∃ C : Fin (K + 1) → Set X,
      (∀ i : Fin (K + 1), MeasurableSet (C i)) ∧
      (∀ i : Fin (K + 1), (fun x : X ↦ v i • x) ⁻¹' A ⊆ C i) ∧
      {x : X | Pairwise fun i j : Fin (K + 1) ↦ v i • x ≠ v j • x} ∩
        (⋂ i : Fin (K + 1), C i) = ∅ := by
  let Ov : Set X := {x : X | Pairwise fun i j : Fin (K + 1) ↦ v i • x ≠ v j • x}
  have hOv_open : IsOpen Ov := by
    have heq : Ov = ⋂ (i : Fin (K + 1)) (j : Fin (K + 1)) (_ : i ≠ j),
        {x : X | v i • x = v j • x}ᶜ := by
      ext x
      simp only [Ov, Pairwise, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦
        (isClosed_eq (continuous_const_smul (v i)) (continuous_const_smul (v j))).isOpen_compl
  have hOv_ana : AnalyticSet Ov := hOv_open.measurableSet.analyticSet
  let Ai : Fin (K + 1) → Set X := fun i ↦ (fun x : X ↦ v i • x) ⁻¹' A
  have hAi_ana : ∀ i : Fin (K + 1), AnalyticSet (Ai i) :=
    fun i ↦ hA.preimage (continuous_const_smul (v i))
  have hstage : ∀ m : ℕ, m ≤ K + 1 → ∃ C : Fin (K + 1) → Set X,
      (∀ i : Fin (K + 1), i.val < m → MeasurableSet (C i) ∧ Ai i ⊆ C i) ∧
      (∀ i : Fin (K + 1), m ≤ i.val → C i = Ai i) ∧
      Ov ∩ (⋂ i : Fin (K + 1), C i) = ∅ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Ai, fun i hi ↦ (Nat.not_lt_zero i.val hi).elim, fun _ _ ↦ rfl,
        pairwise_smul_disjoint_of_orbit_ncard_le hbound v⟩
    | succ m ih =>
      intro hm_succ
      have hm_lt : m < K + 1 := hm_succ
      obtain ⟨C, hC_lt, hC_ge, hC_disj⟩ := ih (Nat.le_of_succ_le hm_succ)
      let i₀ : Fin (K + 1) := ⟨m, hm_lt⟩
      let Q : Set X := ⋂ o : Option (Fin (K + 1)),
        Option.elim o Ov fun j ↦ if j = i₀ then Set.univ else C j
      have hQ_ana : AnalyticSet Q := AnalyticSet.iInter fun o ↦ by
        cases o with
        | none => exact hOv_ana
        | some j =>
          dsimp only [Option.elim]
          by_cases hj : j = i₀
          · simp [hj, isClosed_univ.analyticSet]
          · simp only [hj, ↓reduceIte]
            rcases lt_or_ge j.val m with hjlt | hjge
            · exact (hC_lt j hjlt).1.analyticSet
            · rw [hC_ge j hjge]; exact hAi_ana j
      have hPQ_disj : Disjoint (Ai i₀) Q := by
        rw [Set.disjoint_left]
        intro x hxA hxQ
        have hmem_all : x ∈ Ov ∩ ⋂ j : Fin (K + 1), C j := by
          refine ⟨mem_iInter.mp hxQ none, mem_iInter.mpr fun j ↦ ?_⟩
          by_cases hj : j = i₀
          · subst hj; rwa [hC_ge i₀ le_rfl]
          · simpa [hj] using mem_iInter.mp hxQ (some j)
        rw [hC_disj] at hmem_all; exact notMem_empty x hmem_all
      obtain ⟨D, hD_meas, hAi_D, hQD⟩ :=
        areBorelSeparated_iff.mp (areBorelSeparated_of_analyticSet (hAi_ana i₀) hQ_ana hPQ_disj)
      let C' : Fin (K + 1) → Set X := fun j ↦ if j = i₀ then D else C j
      refine ⟨C', ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i₀
        · subst hji; simpa [C'] using And.intro hD_meas hAi_D
        · have hj_lt_m : j.val < m := by
            have hne : j.val ≠ m := fun h ↦ hji (Fin.ext h)
            omega
          simpa [C', hji] using hC_lt j hj_lt_m
      · intro j hj
        have hji : j ≠ i₀ := fun h ↦ by have : j.val = m := congrArg Fin.val h; omega
        simp [C', hji, hC_ge j (Nat.le_of_succ_le hj)]
      · refine eq_empty_of_forall_notMem fun x ⟨hxOv, hxC'⟩ ↦ ?_
        have hxD : x ∈ D := by simpa [C'] using mem_iInter.mp hxC' i₀
        have hxQ : x ∈ Q := mem_iInter.mpr fun o ↦ by
          cases o with
          | none => exact hxOv
          | some j =>
            dsimp only [Option.elim]
            by_cases hj : j = i₀
            · simp [hj]
            · simpa [C', hj] using mem_iInter.mp hxC' j
        have hxQD : x ∈ Q ∩ D := ⟨hxQ, hxD⟩
        rw [hQD] at hxQD; exact notMem_empty x hxQD
  obtain ⟨C, hC_lt, _, hC_disj⟩ := hstage (K + 1) le_rfl
  exact ⟨C, fun i ↦ (hC_lt i i.isLt).1, fun i ↦ (hC_lt i i.isLt).2, hC_disj⟩

/-- **Marquis–Sabok analytic bounded-orbit Borel extension lemma**: for a continuous action of a
countable group `G` on a Polish Borel space `X`, any analytic subset `A : Set X` intersecting every
orbit of its points in at most `K` points is contained in a Borel subset `B : Set X` intersecting
every `G`-orbit in at most `K` points, inducing a finite Borel equivalence relation `F'` extending
orbit equivalence on `A`. -/
theorem exists_isFiniteBorel_of_analyticSet_orbit_ncard_le {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {A : Set X} (hA : AnalyticSet A) {K : ℕ}
    (hbound : ∀ x ∈ A, (A ∩ MulAction.orbit G x).Finite ∧ (A ∩ MulAction.orbit G x).ncard ≤ K) :
    ∃ (B : Set X) (F' : Setoid X),
      MeasurableSet B ∧
      A ⊆ B ∧
      (∀ x : X, (B ∩ MulAction.orbit G x).Finite ∧ (B ∩ MulAction.orbit G x).ncard ≤ K) ∧
      F'.IsFiniteBorel ∧
      (∀ x y : X, F' x y ↔ x = y ∨ (x ∈ B ∧ y ∈ B ∧ MulAction.orbitRel G X x y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, MulAction.orbitRel G X x y → F' x y) := by
  choose C hC_meas hAC hC_disj using
    exists_measurable_separators_on_pairwise_locus hA hbound
  let B : Set X := ⋂ (v : Fin (K + 1) → G) (i : Fin (K + 1)),
    (fun y : X ↦ (v i)⁻¹ • y) ⁻¹' (C v i)
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun i ↦
      (continuous_const_smul (v i)⁻¹).measurable (hC_meas v i)
  have hAB : A ⊆ B := fun y hy ↦ mem_iInter.mpr fun v ↦ mem_iInter.mpr fun i ↦ by
    apply hAC v i
    change v i • ((v i)⁻¹ • y) ∈ A
    rwa [smul_inv_smul]
  have hB_bound : ∀ x : X,
      (B ∩ MulAction.orbit G x).Finite ∧ (B ∩ MulAction.orbit G x).ncard ≤ K := by
    intro x
    rw [← encard_le_coe_iff_finite_ncard_le]
    by_contra hgt
    have hge : ((K + 1 : ℕ) : ℕ∞) ≤ (B ∩ MulAction.orbit G x).encard :=
      Order.add_one_le_of_lt (not_le.mp hgt)
    obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq hge
    have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
    have htoFin_card : ht_fin.toFinset.card = K + 1 := by
      rw [← ENat.natCast_inj, ← ht_fin.encard_eq_coe_toFinset_card, ht_card]
    let e : Fin (K + 1) ≃ ht_fin.toFinset := (Finset.equivFinOfCardEq htoFin_card).symm
    have he_mem : ∀ i : Fin (K + 1), (e i : X) ∈ B ∩ MulAction.orbit G x :=
      fun i ↦ ht_sub (ht_fin.mem_toFinset.mp (e i).property)
    choose v hv using fun i : Fin (K + 1) ↦ MulAction.mem_orbit_iff.mp (he_mem i).2
    have hxOv : x ∈ {z : X | Pairwise fun i j : Fin (K + 1) ↦ v i • z ≠ v j • z} := by
      intro i j hij heq
      rw [hv i, hv j] at heq
      exact hij (e.injective (Subtype.ext heq))
    have hxC : x ∈ ⋂ i : Fin (K + 1), C v i := mem_iInter.mpr fun i ↦ by
      have hvB : v i • x ∈ B := (hv i).symm ▸ (he_mem i).1
      have hpre := mem_iInter.mp (mem_iInter.mp hvB v) i
      change (v i)⁻¹ • (v i • x) ∈ C v i at hpre
      rwa [inv_smul_smul] at hpre
    have hx_emp : x ∈ {z : X | Pairwise fun i j : Fin (K + 1) ↦ v i • z ≠ v j • z} ∩
        (⋂ i : Fin (K + 1), C v i) := ⟨hxOv, hxC⟩
    rw [hC_disj v] at hx_emp
    exact notMem_empty x hx_emp
  let F' : Setoid X :=
    { r := fun x y ↦ x = y ∨ (x ∈ B ∧ y ∈ B ∧ MulAction.orbitRel G X x y)
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := by
            rintro x y (rfl | ⟨hx, hy, horb⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hx, (MulAction.orbitRel G X).symm horb⟩
          trans := by
            rintro x y z (rfl | ⟨hx, hy, h₁⟩) h₂
            · exact h₂
            rcases h₂ with rfl | ⟨_, hz, h₂⟩
            · exact Or.inr ⟨hx, hy, h₁⟩
            · exact Or.inr ⟨hx, hz, (MulAction.orbitRel G X).trans h₁ h₂⟩ } }
  have horb_meas : MeasurableSet {p : X × X | MulAction.orbitRel G X p.1 p.2} := by
    have heq : {p : X × X | MulAction.orbitRel G X p.1 p.2} =
        ⋃ g : G, {p : X × X | g • p.2 = p.1} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, mem_iUnion]
    rw [heq]
    exact MeasurableSet.iUnion fun g ↦
      (isClosed_eq ((continuous_const_smul g).comp continuous_snd) continuous_fst).measurableSet
  have hF'_borel : F'.IsBorel := by
    rw [Setoid.isBorel_iff]
    exact isClosed_diagonal.measurableSet.union
      ((hB_meas.preimage measurable_fst).inter
        ((hB_meas.preimage measurable_snd).inter horb_meas))
  have hF'_fin : F'.IsFiniteBorel := by
    refine Setoid.isFiniteBorel_iff.mpr ⟨hF'_borel, fun x ↦ ?_⟩
    refine ((hB_bound x).1.insert x).subset ?_
    rintro y (rfl | ⟨_, hyB, hxy⟩)
    · exact mem_insert x _
    · have hy_orb : y ∈ MulAction.orbit G x :=
        MulAction.orbitRel_apply.mp ((MulAction.orbitRel G X).symm hxy)
      exact mem_insert_of_mem x ⟨hyB, hy_orb⟩
  exact ⟨B, F', hB_meas, hAB, hB_bound, hF'_fin, fun _ _ ↦ Iff.rfl,
    fun _ hx _ hy horb ↦ Or.inr ⟨hAB hx, hAB hy, horb⟩⟩

end MarquisSabokBoundedOrbit

end Descriptive

/-! ### 6. Countable-complement equivariant embedding closure for `MulAction.orbitRel` -/

namespace MulAction

/-- **Countable-complement equivariant embedding closure for `MulAction.orbitRel`**: if a countable
group `G` acts measurably on standard Borel spaces `X` and `Y`, `ι : X → Y` is an injective
`G`-equivariant measurable map whose range has countable complement in `Y`, and
`MulAction.orbitRel G X` is hyperfinite Borel, then `MulAction.orbitRel G Y` is hyperfinite
Borel. -/
theorem isHyperfiniteBorel_orbitRel_of_injective_equivariant_countable_compl
    {G X Y : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MulAction G X]
    [MulAction G Y] [MeasurableConstSMul G Y]
    {ι : X → Y} (hι_meas : Measurable ι) (hι_inj : Function.Injective ι)
    (hι_equiv : ∀ (g : G) (x : X), ι (g • x) = g • ι x)
    (hcompl_cnt : (Set.range ι)ᶜ.Countable)
    (hX_hyp : (MulAction.orbitRel G X).IsHyperfiniteBorel) :
    (MulAction.orbitRel G Y).IsHyperfiniteBorel := by
  let R : Set Y := Set.range ι
  have hR_meas : MeasurableSet R := MeasurableSet.of_compl hcompl_cnt.measurableSet
  have hR_inv : ∀ ⦃y₁ y₂ : Y⦄, MulAction.orbitRel G Y y₁ y₂ → (y₁ ∈ R ↔ y₂ ∈ R) := by
    rintro y₁ y₂ hy₁y₂
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hy₁y₂)
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨g⁻¹ • x, by rw [hι_equiv, hx, inv_smul_smul]⟩,
      fun ⟨x, hx⟩ ↦ ⟨g • x, (hι_equiv g x).trans (congrArg (g • ·) hx)⟩⟩
  let e : X ≃ R := Equiv.ofInjective ι hι_inj
  have he_symm_meas : Measurable e.symm := fun S hS ↦ by
    have himg_meas : MeasurableSet (ι '' S) :=
      hι_inj.isBoundedToOne_one.measurableSet_image hι_meas hS
    have hpre : e.symm ⁻¹' S = (Subtype.val : R → Y) ⁻¹' (ι '' S) := by
      ext r
      obtain ⟨x, rfl⟩ : ∃ x : X, e x = r := e.surjective r
      have hval : (e x : Y) = ι x := rfl
      simp only [Equiv.symm_apply_apply, mem_preimage]
      rw [hval, hι_inj.mem_set_image]
    exact hpre ▸ measurable_subtypeVal himg_meas
  let em : X ≃ᵐ R :=
    { toEquiv := e
      measurable_toFun := Measurable.subtype_mk hι_meas
      measurable_invFun := he_symm_meas }
  have hred : ∀ x₁ x₂ : X, MulAction.orbitRel G X x₁ x₂ ↔
      ((MulAction.orbitRel G Y).comap (Subtype.val : R → Y)) (em x₁) (em x₂) := by
    intro x₁ x₂
    change MulAction.orbitRel G X x₁ x₂ ↔ MulAction.orbitRel G Y (ι x₁) (ι x₂)
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine exists_congr fun g ↦ ?_
    rw [← hι_equiv g x₂, hι_inj.eq_iff]
  have hR_hyp : ((MulAction.orbitRel G Y).comap (Subtype.val : R → Y)).IsHyperfiniteBorel :=
    (Setoid.isHyperfiniteBorel_iff_of_measurableEquiv em hred).mp hX_hyp
  have hRc_sb : StandardBorelSpace (Rᶜ : Set Y) := hR_meas.compl.standardBorel
  have hRc_cnt_type : Countable (Rᶜ : Set Y) := hcompl_cnt.to_subtype
  have hEY_cnt : (MulAction.orbitRel G Y).IsCountableBorel := inferInstance
  have hRc_cnt_borel :
      ((MulAction.orbitRel G Y).comap (Subtype.val : (Rᶜ : Set Y) → Y)).IsCountableBorel :=
    hEY_cnt.subtype Rᶜ
  have hRc_quot_cnt :
      Countable (Quotient ((MulAction.orbitRel G Y).comap (Subtype.val : (Rᶜ : Set Y) → Y))) :=
    Quotient.countable
  have hRc_sm : ((MulAction.orbitRel G Y).comap (Subtype.val : (Rᶜ : Set Y) → Y)).IsSmooth :=
    Setoid.isSmooth_of_countable_quotient
      fun z ↦ hRc_cnt_borel.isBorel.measurableSet_equivClass z
  have hRc_hyp :
      ((MulAction.orbitRel G Y).comap (Subtype.val : (Rᶜ : Set Y) → Y)).IsHyperfiniteBorel :=
    hRc_cnt_borel.isHyperfiniteBorel_of_isSmooth hRc_sm
  exact Setoid.IsHyperfiniteBorel.of_compl_cover hR_meas hR_inv hR_hyp hRc_hyp

end MulAction

/-! ### 7. Domain-authentic witnesses and hypothesis sharpness -/

namespace Descriptive

section Witnesses

/-- `TauCeti.eZero` on `ℕ → Bool` is both hypersmooth and hyperfinite Borel, yet not smooth. -/
theorem isHypersmooth_and_isHyperfiniteBorel_and_not_isSmooth_eZero :
    TauCeti.eZero.IsHypersmooth ∧ TauCeti.eZero.IsHyperfiniteBorel ∧ ¬ TauCeti.eZero.IsSmooth :=
  ⟨Setoid.isHypersmooth_eZero, Setoid.isHyperfiniteBorel_eZero, TauCeti.not_isSmooth_eZero⟩

/-- Eventual equality `Descriptive.eventualEqSetoid (ℕ → Bool)` (`E₁`) on `ℕ → (ℕ → Bool)` is not
countable Borel. -/
theorem not_isCountableBorel_eventualEqSetoid_cantor :
    ¬ (eventualEqSetoid (ℕ → Bool)).IsCountableBorel := by
  intro h
  let x₀ : ℕ → (ℕ → Bool) := fun _ _ ↦ false
  let ι : (ℕ → Bool) → (ℕ → (ℕ → Bool)) := fun u n ↦ if n = 0 then u else fun _ ↦ false
  have hι_inj : Function.Injective ι := fun u₁ u₂ hu ↦ by simpa [ι] using congr_fun hu 0
  have hsub : Set.range ι ⊆ {y : ℕ → (ℕ → Bool) | eventualEqSetoid (ℕ → Bool) x₀ y} := by
    rintro _ ⟨u, rfl⟩
    rw [mem_ofPred_eq, eventualEqSetoid_iff_exists]
    exact ⟨1, fun n hn ↦ by simp [ι, x₀, show n ≠ 0 by omega]⟩
  have hcnt_rng : (Set.range ι).Countable := (h.countable_equivClass x₀).mono hsub
  have hcnt_univ : (Set.univ : Set (ℕ → Bool)).Countable := by
    simpa [Set.preimage_range] using hcnt_rng.preimage hι_inj
  have : Countable (ℕ → Bool) := countable_univ_iff.mp hcnt_univ
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he fun k ↦ !(e k k)
  exact Bool.not_ne_self (e n n) (congr_fun hn n).symm

/-- Eventual equality `Descriptive.eventualEqSetoid (ℕ → Bool)` (`E₁`) on `ℕ → (ℕ → Bool)` is not
hyperfinite Borel. -/
theorem not_isHyperfiniteBorel_eventualEqSetoid_cantor :
    ¬ (eventualEqSetoid (ℕ → Bool)).IsHyperfiniteBorel :=
  fun h ↦ not_isCountableBorel_eventualEqSetoid_cantor h.isCountableBorel

/-- Sharpness of `Setoid.IsCountableBorel` in
`Setoid.IsCountableBorel.isHyperfiniteBorel_of_isHypersmooth`: on the standard Borel space
`ℕ → (ℕ → Bool)`, `Descriptive.eventualEqSetoid (ℕ → Bool)` (`E₁`) is hypersmooth (and Borel), yet
neither countable Borel nor hyperfinite Borel. -/
theorem isHypersmooth_and_not_isHyperfiniteBorel_eventualEqSetoid_cantor :
    (eventualEqSetoid (ℕ → Bool)).IsHypersmooth ∧
      ¬ (eventualEqSetoid (ℕ → Bool)).IsCountableBorel ∧
      ¬ (eventualEqSetoid (ℕ → Bool)).IsHyperfiniteBorel :=
  ⟨Setoid.isHypersmooth_eventualEqSetoid_cantor,
    not_isCountableBorel_eventualEqSetoid_cantor,
    not_isHyperfiniteBorel_eventualEqSetoid_cantor⟩

/-- Negative witness for `Setoid.IsHypersmooth`: on `(ℕ, ⊥)` equipped with the indiscrete
σ-algebra, `Descriptive.paritySetoid` is not hypersmooth. -/
theorem not_isHypersmooth_paritySetoid_bot :
    ¬ @Setoid.IsHypersmooth ℕ ⊥ paritySetoid :=
  fun h ↦ not_isBorel_paritySetoid_bot (@Setoid.IsHypersmooth.isBorel ℕ ⊥ paritySetoid h)

/-- Concrete witness for `Setoid.saturation` on `ℕ`: the `Descriptive.paritySetoid`-saturation of
`{0}` consists of all even natural numbers. -/
theorem mem_saturation_paritySetoid_zero_iff (n : ℕ) :
    n ∈ paritySetoid.saturation {0} ↔ n % 2 = 0 := by
  simp [Setoid.mem_saturation_iff, eq_comm]

/-- Concrete `[Nontrivial]` witness on `ℝ` for
`Descriptive.exists_isFiniteBorel_of_analyticSet_orbit_ncard_le` under the sign action of `ℤˣ`:
`[-1, 1] ⊆ ℝ` extends to a measurable set `B` meeting every `{x, -x}`-orbit in at most `2` points
with an induced finite Borel equivalence relation `F'` relating `-1` and `1`. -/
theorem exists_isFiniteBorel_units_int_Icc_real :
    ∃ (B : Set ℝ) (F' : Setoid ℝ),
      MeasurableSet B ∧ Set.Icc (-1 : ℝ) 1 ⊆ B ∧
      (∀ x : ℝ, (B ∩ MulAction.orbit ℤˣ x).Finite ∧ (B ∩ MulAction.orbit ℤˣ x).ncard ≤ 2) ∧
      F'.IsFiniteBorel ∧ F' (-1) 1 := by
  have hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (Set.Icc (-1 : ℝ) 1 ∩ MulAction.orbit ℤˣ x).Finite ∧
        (Set.Icc (-1 : ℝ) 1 ∩ MulAction.orbit ℤˣ x).ncard ≤ 2 := by
    intro x _
    have hsub : Set.Icc (-1 : ℝ) 1 ∩ MulAction.orbit ℤˣ x ⊆ ({x, -x} : Set ℝ) := by
      rintro y ⟨_, u, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp [Units.smul_def]
    have hfin : ({x, -x} : Set ℝ).Finite := (finite_singleton (-x)).insert x
    exact ⟨hfin.subset hsub,
      (ncard_le_ncard hsub hfin).trans ((ncard_insert_le x {-x}).trans (by simp))⟩
  obtain ⟨B, F', hBm, hAB, hBb, hF'fin, _, hF'A⟩ :=
    exists_isFiniteBorel_of_analyticSet_orbit_ncard_le (G := ℤˣ) (X := ℝ)
      isClosed_Icc.analyticSet hbound
  refine ⟨B, F', hBm, hAB, hBb, hF'fin, hF'A (-1) (by norm_num) 1 (by norm_num) ?_⟩
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨-1, by simp [Units.smul_def]⟩

private instance instSMulUnitsIntSubtypeNeZeroReal : SMul ℤˣ {x : ℝ // x ≠ 0} where
  smul u x := ⟨u • x.val, by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using x.property
    · simpa [Units.smul_def] using neg_ne_zero.mpr x.property⟩

private instance instMulActionUnitsIntSubtypeNeZeroReal : MulAction ℤˣ {x : ℝ // x ≠ 0} where
  one_smul x := Subtype.ext (one_smul ℤˣ x.val)
  mul_smul u v x := Subtype.ext (mul_smul u v x.val)

private instance instMeasurableConstSMulUnitsIntSubtypeNeZeroReal :
    MeasurableConstSMul ℤˣ {x : ℝ // x ≠ 0} where
  measurable_const_smul u :=
    Measurable.subtype_mk ((measurable_const_smul u).comp measurable_subtypeVal)

/-- Concrete `[Nontrivial]` witness on `ℝ` for
`MulAction.isHyperfiniteBorel_orbitRel_of_injective_equivariant_countable_compl` extending the sign
action of `ℤˣ` from `{x : ℝ // x ≠ 0}` across the countable complement `{(0 : ℝ)}`. -/
theorem isHyperfiniteBorel_orbitRel_units_int_real :
    (MulAction.orbitRel ℤˣ ℝ).IsHyperfiniteBorel := by
  have : StandardBorelSpace {x : ℝ // x ≠ 0} := isOpen_ne.measurableSet.standardBorel
  have hX_fin : (MulAction.orbitRel ℤˣ {x : ℝ // x ≠ 0}).IsFiniteBorel := by
    refine Setoid.isFiniteBorel_iff.mpr ⟨Setoid.instIsCountableBorelOrbitRel.isBorel, fun x ↦ ?_⟩
    refine (finite_range (fun u : ℤˣ ↦ u • x)).subset fun y hy ↦ ?_
    obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hy)
    exact ⟨u⁻¹, hu ▸ inv_smul_smul u y⟩
  have hcompl : (Set.range (Subtype.val : {x : ℝ // x ≠ 0} → ℝ))ᶜ.Countable := by
    refine (countable_singleton (0 : ℝ)).mono fun y hy ↦ ?_
    by_contra hy0; exact hy ⟨⟨y, hy0⟩, rfl⟩
  exact MulAction.isHyperfiniteBorel_orbitRel_of_injective_equivariant_countable_compl
    measurable_subtypeVal Subtype.coe_injective (fun _ _ ↦ rfl) hcompl hX_fin.isHyperfiniteBorel

end Witnesses

end Descriptive
