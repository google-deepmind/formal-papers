module

public import PaperLib.FieldTheory.Galois.Compositum
public import PaperLib.FieldTheory.Transcendence.LinearDisjointness
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.FieldTheory.Normal.Closure

/-!
# Radical Towers, Purely Transcendental Galois Base Change, and Separated Indeterminate Towers

This module develops radical and quadratic intermediate field towers together with purely
transcendental Galois base change, building on `PaperLib.FieldTheory.Galois.Compositum` and
`PaperLib.FieldTheory.Transcendence.LinearDisjointness`:

1. `IntermediateField.IsRadicalTower`, `IntermediateField.IsQuadraticTower`,
   `IntermediateField.IsRadicallySolvable`, and `IntermediateField.IsQuadraticallySolvable`: closure
   properties, $2$-power degree divisibility, unconditional `normalClosure` stability,
   minimal-normal characterization, solvability equivalences, and separating witnesses.
2. Commutation of `normalClosure` with linearly disjoint adjunctions and purely transcendental base
   change (`IntermediateField.normalClosureAdjoinRangeGalMulEquiv`), plus finiteness descent and
   Galois group isomorphisms in separated indeterminate towers `(X, Y, Z)`.

## Main declarations

- `IsRadicalTower`, `IsQuadraticTower`, `IsRadicallySolvable`, `IsQuadraticallySolvable`,
  `IsQuadraticTower.exists_finrank_dvd_two_pow`,
  `IsQuadraticallySolvable.exists_finrank_dvd_two_pow`
- `IsRadicalTower.normalClosure`, `IsQuadraticTower.normalClosure`,
  `eq_normalClosure_iff_minimal_normal`, `isRadicallySolvable_normalClosure_iff`,
  `isQuadraticallySolvable_normalClosure_iff`,
  `isRadicallySolvable_normalClosure_iff_of_isAlgClosed`,
  `isQuadraticallySolvable_normalClosure_iff_of_isAlgClosed`,
  `isRadicallySolvable_iff_of_minimal_normal`, `isQuadraticallySolvable_iff_of_minimal_normal`
- `exists_bot_lt_and_isQuadraticTower_splittingField_rat`,
  `isRadicalTower_top_galoisField_two_three`,
  `not_isQuadraticallySolvable_top_galoisField_two_three`, `not_isRadicallySolvable_top_ratFunc`
- `normalClosure_adjoin_eq`, `normalClosure_adjoin_range_eq`, `normalClosureAdjoinRangeGalMulEquiv`,
  `separatedTower_algebraicIndependent`, `separatedTower_finiteDimensional_base_of_top`,
  `separatedTowerNormalClosureGalMulEquiv`
-/

@[expose] public section

namespace IntermediateField

/-! ### Radical and quadratic intermediate field towers -/

section RadicalAndQuadraticTowers

open Polynomial

/-- If `x ^ n = algebraMap K E a` with `0 < n`, then `x` is integral over `K`. -/
lemma isIntegral_of_pow_eq_algebraMap {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
    {x : E} {n : ℕ} (hn : 0 < n) {a : K} (hx : x ^ n = algebraMap K E a) : IsIntegral K x :=
  ⟨X ^ n - C a, monic_X_pow_sub_C a hn.ne', by simp [hx]⟩

/-- If `x ^ n = algebraMap K E a` over a field `K` with `0 < n`, `(minpoly K x).natDegree ≤ n`. -/
lemma natDegree_minpoly_le_of_pow_eq_algebraMap {K E : Type*} [Field K] [Ring E] [Algebra K E]
    {x : E} {n : ℕ} (hn : 0 < n) {a : K} (hx : x ^ n = algebraMap K E a) :
    (minpoly K x).natDegree ≤ n :=
  (natDegree_le_of_dvd (minpoly.dvd K x (by simp [hx])) (monic_X_pow_sub_C a hn.ne').ne_zero).trans
    ((natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le n) (by simp)))

/-- If `x ^ 2 = algebraMap K E a` in a field extension `E / K`, then `[K⟮x⟯ : K] ∣ 2`. -/
lemma finrank_adjoin_simple_dvd_two_of_sq_eq_algebraMap {K E : Type*} [Field K] [Field E]
    [Algebra K E] {x : E} {a : K} (hx : x ^ 2 = algebraMap K E a) : Module.finrank K ↥K⟮x⟯ ∣ 2 := by
  have hint : IsIntegral K x := isIntegral_of_pow_eq_algebraMap two_pos hx; rw [adjoin.finrank hint]
  have := minpoly.natDegree_pos hint; have := natDegree_minpoly_le_of_pow_eq_algebraMap two_pos hx
  interval_cases (minpoly K x).natDegree <;> decide

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `IsRadicalTower K M` builds `M` from `K` by steps `N ↦ N ⊔ F⟮x⟯` (`x ^ n ∈ N`, `0 < n`). -/
inductive IsRadicalTower (K : IntermediateField F E) : IntermediateField F E → Prop
  | refl : IsRadicalTower K K
  | step {N : IntermediateField F E} (x : E) {n : ℕ} (hn : 0 < n) (hx : x ^ n ∈ N)
      (hN : IsRadicalTower K N) : IsRadicalTower K (N ⊔ F⟮x⟯)

/-- `IsQuadraticTower K M` builds `M` from `K` by quadratic steps `N ↦ N ⊔ F⟮x⟯` (`x ^ 2 ∈ N`). -/
inductive IsQuadraticTower (K : IntermediateField F E) : IntermediateField F E → Prop
  | refl : IsQuadraticTower K K
  | step {N : IntermediateField F E} (x : E) (hx : x ^ 2 ∈ N) (hN : IsQuadraticTower K N) :
      IsQuadraticTower K (N ⊔ F⟮x⟯)

/-- `L` is radically solvable over `K` if `L ≤ M` for some radical tower `M` over `K`. -/
def IsRadicallySolvable (K L : IntermediateField F E) : Prop :=
  ∃ M : IntermediateField F E, L ≤ M ∧ IsRadicalTower K M

/-- Definitional characterization of `IntermediateField.IsRadicallySolvable`. -/
@[simp, grind =] lemma isRadicallySolvable_iff (K L : IntermediateField F E) :
    IsRadicallySolvable K L ↔ ∃ M : IntermediateField F E, L ≤ M ∧ IsRadicalTower K M := Iff.rfl

/-- `L` is quadratically solvable over `K` if `L ≤ M` for some quadratic tower `M` over `K`. -/
def IsQuadraticallySolvable (K L : IntermediateField F E) : Prop :=
  ∃ M : IntermediateField F E, L ≤ M ∧ IsQuadraticTower K M

/-- Definitional characterization of `IntermediateField.IsQuadraticallySolvable`. -/
@[simp, grind =] lemma isQuadraticallySolvable_iff (K L : IntermediateField F E) :
    IsQuadraticallySolvable K L ↔ ∃ M : IntermediateField F E, L ≤ M ∧ IsQuadraticTower K M :=
  Iff.rfl

private inductive IsExpTower (S : Set ℕ) (K : IntermediateField F E) :
    IntermediateField F E → Prop
  | refl : IsExpTower S K K
  | step {N : IntermediateField F E} (x : E) {n : ℕ} (hn : n ∈ S) (hx : x ^ n ∈ N)
      (hN : IsExpTower S K N) : IsExpTower S K (N ⊔ F⟮x⟯)

private lemma isRadicalTower_iff_isExpTower {K M : IntermediateField F E} :
    IsRadicalTower K M ↔ IsExpTower {n : ℕ | 0 < n} K M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (induction h with | refl => exact .refl | step x hn hx _ ih => exact .step x hn hx ih)

private lemma isQuadraticTower_iff_isExpTower {K M : IntermediateField F E} :
    IsQuadraticTower K M ↔ IsExpTower {2} K M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with | refl => exact .refl | step x hx _ ih => exact .step x rfl hx ih
  · induction h with
    | refl => exact .refl
    | step x hn hx _ ih => obtain rfl : _ = 2 := hn; exact .step x hx ih

private lemma IsExpTower.le {S : Set ℕ} {K M : IntermediateField F E} (h : IsExpTower S K M) :
    K ≤ M := by
  induction h with | refl => exact le_rfl | step _ _ _ _ ih => exact ih.trans le_sup_left

private lemma IsExpTower.trans {S : Set ℕ} {K L M : IntermediateField F E}
    (hKL : IsExpTower S K L) (hLM : IsExpTower S L M) : IsExpTower S K M := by
  induction hLM with | refl => exact hKL | step x hn hx _ ih => exact .step x hn hx ih

private lemma IsExpTower.sup_left {S : Set ℕ} {K L M : IntermediateField F E}
    (h : IsExpTower S K M) (hKL : K ≤ L) : IsExpTower S L (L ⊔ M) := by
  induction h with
  | refl => simpa [sup_eq_left.mpr hKL] using IsExpTower.refl
  | @step N x n hn hx _ ih =>
    rw [← sup_assoc]; exact .step x hn (le_sup_right (a := L) (b := N) hx) ih

private lemma IsExpTower.sup {S : Set ℕ} {K M₁ M₂ : IntermediateField F E}
    (h₁ : IsExpTower S K M₁) (h₂ : IsExpTower S K M₂) : IsExpTower S K (M₁ ⊔ M₂) :=
  h₁.trans (h₂.sup_left h₁.le)

private lemma IsExpTower.sup_finsetSup {ι : Type*} {S : Set ℕ} (s : Finset ι)
    (K : IntermediateField F E) {f : ι → IntermediateField F E}
    (hf : ∀ i ∈ s, IsExpTower S K (f i)) : IsExpTower S K (K ⊔ s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsExpTower.refl
  | insert a s ha ih =>
    have heq : K ⊔ (insert a s).sup f = f a ⊔ (K ⊔ s.sup f) := by
      rw [Finset.sup_insert, ← sup_assoc, sup_comm K (f a),
        ← sup_eq_left.mpr (hf a (Finset.mem_insert_self a s)).le, sup_assoc]
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma restrictScalars_sup_adjoin_simple {K : IntermediateField F E}
    (N : IntermediateField K E) (x : E) :
    (N ⊔ K⟮x⟯).restrictScalars F = N.restrictScalars F ⊔ F⟮x⟯ := by
  ext z; simp only [mem_restrictScalars, ← restrictScalars_adjoin_eq_sup]; rfl

private lemma IsExpTower.restrictScalars {S : Set ℕ} {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} (h : IsExpTower S M₁ M₂) :
    IsExpTower S (M₁.restrictScalars F) (M₂.restrictScalars F) := by
  induction h with
  | refl => exact .refl
  | step x hn hx _ ih => rw [restrictScalars_sup_adjoin_simple]; exact .step x hn hx ih

private lemma IsExpTower.extendScalars {S : Set ℕ} {K M₁ M₂ : IntermediateField F E} (hK : K ≤ M₁)
    (h : IsExpTower S M₁ M₂) : IsExpTower S (_root_.IntermediateField.extendScalars hK)
      (_root_.IntermediateField.extendScalars (hK.trans h.le)) := by
  induction h with
  | refl => exact .refl
  | @step N x n hn hx hN ih =>
    have hsup : _root_.IntermediateField.extendScalars
        (hK.trans (hN.le.trans (le_sup_left (b := F⟮x⟯)))) =
        _root_.IntermediateField.extendScalars (hK.trans hN.le) ⊔ K⟮x⟯ :=
      restrictScalars_injective F (by rw [extendScalars_restrictScalars,
        restrictScalars_sup_adjoin_simple, extendScalars_restrictScalars])
    exact hsup ▸ .step x hn hx ih

private lemma fieldRange_comp_inclusion_sup_adjoin_simple {E' : Type*} [Field E'] [Algebra F E']
    {M N : IntermediateField F E} {x : E} (hN'M : N ⊔ F⟮x⟯ ≤ M) (φ : M →ₐ[F] E') :
    (φ.comp (inclusion hN'M)).fieldRange = (φ.comp (inclusion (le_sup_left.trans hN'M))).fieldRange
      ⊔ F⟮φ ⟨x, hN'M (le_sup_right (a := N) (b := F⟮x⟯) (mem_adjoin_simple_self F x))⟩⟯ := by
  let ψ := φ.comp (inclusion hN'M); let ψN := φ.comp (inclusion (le_sup_left.trans hN'M))
  let xN' : ↥(N ⊔ F⟮x⟯) := ⟨x, le_sup_right (a := N) (b := F⟮x⟯) (mem_adjoin_simple_self F x)⟩
  refine le_antisymm ?_ (sup_le ?_ (adjoin_simple_le_iff.mpr ⟨xN', rfl⟩))
  · rintro _ ⟨y, rfl⟩
    have hle : N ⊔ F⟮x⟯ ≤ ((ψN.fieldRange ⊔ F⟮ψ xN'⟯).comap ψ).map (N ⊔ F⟮x⟯).val :=
      sup_le (fun z hz ↦ ⟨⟨z, le_sup_left (a := N) (b := F⟮x⟯) hz⟩,
        le_sup_left (a := ψN.fieldRange) (b := F⟮ψ xN'⟯) ⟨⟨z, hz⟩, rfl⟩, rfl⟩)
        (adjoin_simple_le_iff.mpr ⟨xN', le_sup_right (a := ψN.fieldRange) (b := F⟮ψ xN'⟯)
          (mem_adjoin_simple_self F (ψ xN')), rfl⟩)
    obtain ⟨w, hw, hwy⟩ := hle y.property; exact Subtype.ext hwy ▸ hw
  · rintro _ ⟨z, rfl⟩; exact ⟨⟨z.val, le_sup_left (a := N) (b := F⟮x⟯) z.property⟩, rfl⟩

private lemma IsExpTower.fieldRange {E' : Type*} [Field E'] [Algebra F E'] {S : Set ℕ}
    {M : IntermediateField F E} (h : IsExpTower S (⊥ : IntermediateField F E) M)
    (φ : M →ₐ[F] E') : IsExpTower S (⊥ : IntermediateField F E') φ.fieldRange := by
  suffices ∀ {N : IntermediateField F E} (hN : IsExpTower S ⊥ N) (hNM : N ≤ M),
      IsExpTower S (⊥ : IntermediateField F E') (φ.comp (inclusion hNM)).fieldRange from
    this h le_rfl
  intro N hN; induction hN with
  | refl =>
    intro hNM
    have hbot : (φ.comp (inclusion hNM)).fieldRange = ⊥ := by
      refine eq_bot_iff.mpr ?_; rintro _ ⟨⟨_, hx⟩, rfl⟩; obtain ⟨c, rfl⟩ := mem_bot.mp hx
      exact mem_bot.mpr ⟨c, ((φ.comp (inclusion hNM)).commutes c).symm⟩
    exact hbot ▸ .refl
  | @step N x n hn hx _ ih =>
    intro hN'M; rw [fieldRange_comp_inclusion_sup_adjoin_simple hN'M φ]
    have hxM : x ∈ M := hN'M (le_sup_right (a := N) (b := F⟮x⟯) (mem_adjoin_simple_self F x))
    refine .step _ hn ⟨⟨x ^ n, hx⟩, ?_⟩ (ih (le_sup_left.trans hN'M))
    simpa [← map_pow] using
      congr_arg φ (Subtype.ext rfl : inclusion (le_sup_left.trans hN'M) ⟨x ^ n, hx⟩ = ⟨x, hxM⟩ ^ n)

/-- Reflexivity of `IntermediateField.IsRadicalTower`. -/
@[simp] lemma IsRadicalTower.self (K : IntermediateField F E) : IsRadicalTower K K := .refl

/-- Reflexivity of `IntermediateField.IsQuadraticTower`. -/
@[simp] lemma IsQuadraticTower.self (K : IntermediateField F E) : IsQuadraticTower K K := .refl

/-- Every radical tower over `K` contains `K`. -/
theorem IsRadicalTower.le {K M : IntermediateField F E} (h : IsRadicalTower K M) : K ≤ M :=
  (isRadicalTower_iff_isExpTower.mp h).le

/-- Every quadratic tower over `K` contains `K`. -/
theorem IsQuadraticTower.le {K M : IntermediateField F E} (h : IsQuadraticTower K M) : K ≤ M :=
  (isQuadraticTower_iff_isExpTower.mp h).le

/-- Every quadratic tower is a radical tower. -/
theorem IsQuadraticTower.isRadicalTower {K M : IntermediateField F E} (h : IsQuadraticTower K M) :
    IsRadicalTower K M := by
  induction h with | refl => exact .refl | step x hx _ ih => exact .step x two_pos hx ih

/-- Every radical tower over `K` is radically solvable over `K`. -/
theorem IsRadicalTower.isRadicallySolvable {K M : IntermediateField F E} (h : IsRadicalTower K M) :
    IsRadicallySolvable K M := ⟨M, le_rfl, h⟩

/-- Every quadratic tower over `K` is quadratically solvable over `K`. -/
theorem IsQuadraticTower.isQuadraticallySolvable {K M : IntermediateField F E}
    (h : IsQuadraticTower K M) : IsQuadraticallySolvable K M := ⟨M, le_rfl, h⟩

/-- Every quadratically solvable intermediate field is radically solvable. -/
theorem IsQuadraticallySolvable.isRadicallySolvable {K L : IntermediateField F E}
    (h : IsQuadraticallySolvable K L) : IsRadicallySolvable K L :=
  let ⟨M, hLM, hM⟩ := h; ⟨M, hLM, hM.isRadicalTower⟩

/-- Downward monotonicity of `IsRadicallySolvable` in the target field. -/
theorem IsRadicallySolvable.mono_right {K L₁ L₂ : IntermediateField F E}
    (h₂ : IsRadicallySolvable K L₂) (hL : L₁ ≤ L₂) : IsRadicallySolvable K L₁ :=
  let ⟨M, hLM, hM⟩ := h₂; ⟨M, hL.trans hLM, hM⟩

/-- Downward monotonicity of `IsQuadraticallySolvable` in the target field. -/
theorem IsQuadraticallySolvable.mono_right {K L₁ L₂ : IntermediateField F E}
    (h₂ : IsQuadraticallySolvable K L₂) (hL : L₁ ≤ L₂) : IsQuadraticallySolvable K L₁ :=
  let ⟨M, hLM, hM⟩ := h₂; ⟨M, hL.trans hLM, hM⟩

/-- Binary compositum closure of `IsRadicalTower`. -/
theorem IsRadicalTower.sup {K M₁ M₂ : IntermediateField F E}
    (h₁ : IsRadicalTower K M₁) (h₂ : IsRadicalTower K M₂) : IsRadicalTower K (M₁ ⊔ M₂) :=
  isRadicalTower_iff_isExpTower.mpr
    ((isRadicalTower_iff_isExpTower.mp h₁).sup (isRadicalTower_iff_isExpTower.mp h₂))

/-- Binary compositum closure of `IsQuadraticTower`. -/
theorem IsQuadraticTower.sup {K M₁ M₂ : IntermediateField F E}
    (h₁ : IsQuadraticTower K M₁) (h₂ : IsQuadraticTower K M₂) : IsQuadraticTower K (M₁ ⊔ M₂) :=
  isQuadraticTower_iff_isExpTower.mpr
    ((isQuadraticTower_iff_isExpTower.mp h₁).sup (isQuadraticTower_iff_isExpTower.mp h₂))

/-- Finite supremum closure of `IsRadicalTower`. -/
theorem IsRadicalTower.sup_finsetSup {ι : Type*} (s : Finset ι) (K : IntermediateField F E)
    {f : ι → IntermediateField F E} (hf : ∀ i ∈ s, IsRadicalTower K (f i)) :
    IsRadicalTower K (K ⊔ s.sup f) :=
  isRadicalTower_iff_isExpTower.mpr
    (IsExpTower.sup_finsetSup s K fun i hi ↦ isRadicalTower_iff_isExpTower.mp (hf i hi))

/-- Finite supremum closure of `IsQuadraticTower`. -/
theorem IsQuadraticTower.sup_finsetSup {ι : Type*} (s : Finset ι) (K : IntermediateField F E)
    {f : ι → IntermediateField F E} (hf : ∀ i ∈ s, IsQuadraticTower K (f i)) :
    IsQuadraticTower K (K ⊔ s.sup f) :=
  isQuadraticTower_iff_isExpTower.mpr
    (IsExpTower.sup_finsetSup s K fun i hi ↦ isQuadraticTower_iff_isExpTower.mp (hf i hi))

private def IsExpSolvable (S : Set ℕ) (K L : IntermediateField F E) : Prop :=
  ∃ M : IntermediateField F E, L ≤ M ∧ IsExpTower S K M

private lemma isRadicallySolvable_iff_isExpSolvable {K L : IntermediateField F E} :
    IsRadicallySolvable K L ↔ IsExpSolvable {n : ℕ | 0 < n} K L :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ isRadicalTower_iff_isExpTower

private lemma isQuadraticallySolvable_iff_isExpSolvable {K L : IntermediateField F E} :
    IsQuadraticallySolvable K L ↔ IsExpSolvable {2} K L :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ isQuadraticTower_iff_isExpTower

private lemma isExpSolvable_restrictScalars_iff {S : Set ℕ} {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} :
    IsExpSolvable S (M₁.restrictScalars F) (M₂.restrictScalars F) ↔ IsExpSolvable S M₁ M₂ := by
  refine ⟨fun ⟨P, hP, hTP⟩ ↦ ?_, fun ⟨P, hP, hTP⟩ ↦ ⟨P.restrictScalars F, hP, hTP.restrictScalars⟩⟩
  have hKM : K ≤ M₁.restrictScalars F := fun x hx ↦ M₁.algebraMap_mem ⟨x, hx⟩
  have hKP : K ≤ P := hKM.trans hTP.le
  have heq : extendScalars hKM = M₁ := restrictScalars_injective F (extendScalars_restrictScalars _)
  refine ⟨extendScalars hKP, hP, ?_⟩; rw [← heq]; exact hTP.extendScalars hKM

private lemma isExpSolvable_bot_extendScalars {S : Set ℕ} {K L : IntermediateField F E}
    (hKL : K ≤ L) (h : IsExpSolvable S K L) :
    IsExpSolvable S (⊥ : IntermediateField K E) (extendScalars hKL) := by
  rwa [← isExpSolvable_restrictScalars_iff (F := F), restrictScalars_bot_eq_self,
    extendScalars_restrictScalars]

/-- Image of a radical tower over `⊥` under an `F`-algebra homomorphism `φ : M →ₐ[F] E'`. -/
theorem IsRadicalTower.fieldRange {E' : Type*} [Field E'] [Algebra F E']
    {M : IntermediateField F E} (h : IsRadicalTower ⊥ M) (φ : M →ₐ[F] E') :
    IsRadicalTower (⊥ : IntermediateField F E') φ.fieldRange :=
  isRadicalTower_iff_isExpTower.mpr ((isRadicalTower_iff_isExpTower.mp h).fieldRange φ)

/-- Image of a quadratic tower over `⊥` under an `F`-algebra homomorphism `φ : M →ₐ[F] E'`. -/
theorem IsQuadraticTower.fieldRange {E' : Type*} [Field E'] [Algebra F E']
    {M : IntermediateField F E} (h : IsQuadraticTower ⊥ M) (φ : M →ₐ[F] E') :
    IsQuadraticTower (⊥ : IntermediateField F E') φ.fieldRange :=
  isQuadraticTower_iff_isExpTower.mpr ((isQuadraticTower_iff_isExpTower.mp h).fieldRange φ)

private lemma IsRadicalTower.finiteDimensional_of_bot {M : IntermediateField F E}
    (h : IsRadicalTower ⊥ M) : FiniteDimensional F M := by
  induction h with
  | refl => infer_instance
  | @step N x n hn hx _ ih =>
    have : FiniteDimensional N ↥N⟮x⟯ :=
      adjoin.finiteDimensional (isIntegral_of_pow_eq_algebraMap hn (a := ⟨x ^ n, hx⟩) rfl)
    have : FiniteDimensional F ↥(N⟮x⟯.restrictScalars F) := FiniteDimensional.trans F N ↥N⟮x⟯
    rwa [restrictScalars_adjoin_eq_sup] at this

/-- Every radical tower `M` over `K` is finite-dimensional over `K`. -/
theorem IsRadicalTower.finiteDimensional {K M : IntermediateField F E} (h : IsRadicalTower K M) :
    FiniteDimensional K ↥(extendScalars h.le) :=
  (isRadicalTower_iff_isExpTower.mpr (extendScalars_self K ▸
    (isRadicalTower_iff_isExpTower.mp h).extendScalars (le_refl K))).finiteDimensional_of_bot

/-- Every radically solvable intermediate field `L` over `K ≤ L` is finite-dimensional over `K`. -/
theorem IsRadicallySolvable.finiteDimensional {K L : IntermediateField F E} (hKL : K ≤ L)
    (h : IsRadicallySolvable K L) : FiniteDimensional K ↥(extendScalars hKL) := by
  obtain ⟨M, hLM, hM⟩ := isExpSolvable_bot_extendScalars hKL
    (isRadicallySolvable_iff_isExpSolvable.mp h)
  have := (isRadicalTower_iff_isExpTower.mpr hM).finiteDimensional_of_bot
  exact .of_injective (inclusion hLM).toLinearMap (inclusion hLM).injective

private lemma IsQuadraticTower.exists_finrank_dvd_two_pow_of_bot {M : IntermediateField F E}
    (h : IsQuadraticTower ⊥ M) : ∃ k : ℕ, Module.finrank F M ∣ 2 ^ k := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @step N x hx hTN ih =>
    obtain ⟨k, hk⟩ := ih
    have : FiniteDimensional F N := hTN.isRadicalTower.finiteDimensional_of_bot
    have : FiniteDimensional N ↥N⟮x⟯ :=
      adjoin.finiteDimensional (isIntegral_of_pow_eq_algebraMap two_pos (a := ⟨x ^ 2, hx⟩) rfl)
    have hdvd : Module.finrank N ↥N⟮x⟯ ∣ 2 :=
      finrank_adjoin_simple_dvd_two_of_sq_eq_algebraMap (a := ⟨x ^ 2, hx⟩) rfl
    have hmul : Module.finrank F ↥(N⟮x⟯.restrictScalars F) =
        Module.finrank F N * Module.finrank N ↥N⟮x⟯ := (Module.finrank_mul_finrank F N ↥N⟮x⟯).symm
    rw [restrictScalars_adjoin_eq_sup] at hmul
    exact ⟨k + 1, hmul ▸ pow_succ 2 k ▸ mul_dvd_mul hk hdvd⟩

/-- Every quadratic tower `M` over `K` has degree `[M : K]` dividing `2 ^ k` for some `k : ℕ`. -/
theorem IsQuadraticTower.exists_finrank_dvd_two_pow {K M : IntermediateField F E}
    (h : IsQuadraticTower K M) : ∃ k : ℕ, Module.finrank K ↥(extendScalars h.le) ∣ 2 ^ k :=
  (isQuadraticTower_iff_isExpTower.mpr (extendScalars_self K ▸
    (isQuadraticTower_iff_isExpTower.mp h).extendScalars
      (le_refl K))).exists_finrank_dvd_two_pow_of_bot

/-- Every quadratically solvable `L` over `K ≤ L` has `[L : K] ∣ 2 ^ k` for some `k : ℕ`. -/
theorem IsQuadraticallySolvable.exists_finrank_dvd_two_pow {K L : IntermediateField F E}
    (hKL : K ≤ L) (h : IsQuadraticallySolvable K L) :
    ∃ k : ℕ, Module.finrank K ↥(extendScalars hKL) ∣ 2 ^ k := by
  obtain ⟨M, hLM, hTM⟩ := isExpSolvable_bot_extendScalars hKL
    (isQuadraticallySolvable_iff_isExpSolvable.mp h)
  have hM := isQuadraticTower_iff_isExpTower.mpr hTM; let L' := extendScalars hKL
  have : FiniteDimensional K M := hM.isRadicalTower.finiteDimensional_of_bot
  have : FiniteDimensional K L' :=
    .of_injective (inclusion hLM).toLinearMap (inclusion hLM).injective
  let : Algebra L' M := (inclusion hLM).toRingHom.toAlgebra
  have : IsScalarTower K L' M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional L' M := FiniteDimensional.right K L' M
  obtain ⟨k, hk⟩ := hM.exists_finrank_dvd_two_pow_of_bot
  exact ⟨k, (dvd_mul_right (Module.finrank K L') (Module.finrank L' M)).trans
    (Module.finrank_mul_finrank K L' M ▸ hk)⟩

end RadicalAndQuadraticTowers

/-! ### Unconditional normal-closure stability, minimal-normal characterization, and witnesses -/

section RadicalNormalClosure

open Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma IsExpTower.finiteDimensional_of_bot {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n)
    {M : IntermediateField F E} (h : IsExpTower S ⊥ M) : FiniteDimensional F M :=
  (show IsRadicalTower ⊥ M by
    induction h with
    | refl => exact .refl
    | step x hn hx _ ih => exact .step x (hS _ hn) hx ih).finiteDimensional_of_bot

private lemma IsExpTower.normalClosure_of_bot {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n)
    {M : IntermediateField F E} (h : IsExpTower S ⊥ M) : IsExpTower S ⊥ (normalClosure F M E) := by
  have : FiniteDimensional F M := h.finiteDimensional_of_bot hS
  let : Fintype (M →ₐ[F] E) := Fintype.ofFinite (M →ₐ[F] E)
  have heq : normalClosure F M E = ⊥ ⊔ Finset.univ.sup fun f : M →ₐ[F] E ↦ f.fieldRange := by
    rw [bot_sup_eq, normalClosure_def, ← Finset.sup_univ_eq_iSup]
  exact heq ▸ IsExpTower.sup_finsetSup Finset.univ _ fun f _ ↦ h.fieldRange f

private lemma IsExpTower.normalClosure {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n)
    {K M : IntermediateField F E} (h : IsExpTower S K M) :
    IsExpTower S K ((_root_.IntermediateField.normalClosure K
      ↥(_root_.IntermediateField.extendScalars h.le) E).restrictScalars F) := by
  have hbot : IsExpTower S (⊥ : IntermediateField K E)
      (_root_.IntermediateField.extendScalars h.le) :=
    extendScalars_self K ▸ h.extendScalars (le_refl K)
  simpa only [restrictScalars_bot_eq_self] using
    (hbot.normalClosure_of_bot hS).restrictScalars (F := F)

/-- Unconditional normal-closure stability of `IsRadicalTower`. -/
theorem IsRadicalTower.normalClosure {K M : IntermediateField F E} (h : IsRadicalTower K M) :
    IsRadicalTower K
      ((_root_.IntermediateField.normalClosure K ↥(extendScalars h.le) E).restrictScalars F) :=
  isRadicalTower_iff_isExpTower.mpr
    ((isRadicalTower_iff_isExpTower.mp h).normalClosure fun _ hn ↦ hn)

/-- Unconditional normal-closure stability of `IsQuadraticTower`. -/
theorem IsQuadraticTower.normalClosure {K M : IntermediateField F E} (h : IsQuadraticTower K M) :
    IsQuadraticTower K
      ((_root_.IntermediateField.normalClosure K ↥(extendScalars h.le) E).restrictScalars F) :=
  isQuadraticTower_iff_isExpTower.mpr
    ((isQuadraticTower_iff_isExpTower.mp h).normalClosure (by rintro _ rfl; exact two_pos))

private lemma isExpSolvable_normalClosure_iff {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n)
    {K L : IntermediateField F E} (hKL : K ≤ L) [Normal K E] :
    IsExpSolvable S K ((normalClosure K ↥(extendScalars hKL) E).restrictScalars F) ↔
      IsExpSolvable S K L := by
  have h1 : ∀ M : IntermediateField K E,
      IsExpSolvable S K (M.restrictScalars F) ↔ IsExpSolvable S ⊥ M := fun M ↦ by
    simpa only [restrictScalars_bot_eq_self] using
      isExpSolvable_restrictScalars_iff (F := F) (K := K) (M₁ := ⊥) (M₂ := M)
  have hmid : IsExpSolvable S ⊥ (normalClosure K ↥(extendScalars hKL) E) ↔
      IsExpSolvable S ⊥ (extendScalars hKL) :=
    ⟨fun ⟨M, hLM, hM⟩ ↦ ⟨M, (le_normalClosure _).trans hLM, hM⟩, fun ⟨M, hLM, hM⟩ ↦
      ⟨normalClosure K M E, normalClosure_mono _ M hLM, hM.normalClosure_of_bot hS⟩⟩
  exact (h1 _).trans (hmid.trans (by
    simpa only [extendScalars_restrictScalars] using (h1 (extendScalars hKL)).symm))

/-- In `[Normal K E]`, `L` (`K ≤ L`) is radically solvable over `K` iff its normal closure is. -/
theorem isRadicallySolvable_normalClosure_iff {K L : IntermediateField F E} (hKL : K ≤ L)
    [Normal K E] :
    IsRadicallySolvable K ((normalClosure K ↥(extendScalars hKL) E).restrictScalars F) ↔
      IsRadicallySolvable K L :=
  (isRadicallySolvable_iff_isExpSolvable.trans
    (isExpSolvable_normalClosure_iff (fun _ hn ↦ hn) hKL)).trans
    isRadicallySolvable_iff_isExpSolvable.symm

/-- In `[Normal K E]`, `L` (`K ≤ L`) is quadratically solvable iff its normal closure is. -/
theorem isQuadraticallySolvable_normalClosure_iff {K L : IntermediateField F E} (hKL : K ≤ L)
    [Normal K E] :
    IsQuadraticallySolvable K ((normalClosure K ↥(extendScalars hKL) E).restrictScalars F) ↔
      IsQuadraticallySolvable K L :=
  (isQuadraticallySolvable_iff_isExpSolvable.trans
    (isExpSolvable_normalClosure_iff (by rintro _ rfl; exact two_pos) hKL)).trans
    isQuadraticallySolvable_iff_isExpSolvable.symm

/-- For any field extension `E / F`, `normalClosure F ⊥ E = ⊥`. -/
@[simp, grind =]
theorem normalClosure_bot : normalClosure F (⊥ : IntermediateField F E) E = ⊥ :=
  normalClosure_of_normal ⊥

/-- Minimal-normal characterization of `normalClosure` inside an algebraically closed field `E`. -/
theorem eq_normalClosure_iff_minimal_normal [IsAlgClosed E] (L N : IntermediateField F E)
    [Algebra.IsAlgebraic F L] : N = normalClosure F L E ↔
      L ≤ N ∧ Normal F N ∧ ∀ M : IntermediateField F E, L ≤ M → Normal F M → N ≤ M := by
  refine ⟨?_, fun ⟨hLN, _, hMin⟩ ↦ le_antisymm
    (hMin (normalClosure F L E) (le_normalClosure L) inferInstance)
    (TauCeti.normalClosure_le_iff_le_of_normal.mpr hLN)⟩
  rintro rfl
  exact ⟨le_normalClosure L, inferInstance, fun M hLM _ ↦
    TauCeti.normalClosure_le_iff_le_of_normal.mpr hLM⟩

private lemma isExpSolvable_normalClosure_bot_iff_of_isAlgClosed [IsAlgClosed E] {S : Set ℕ}
    (hS : ∀ n ∈ S, 0 < n) (L : IntermediateField F E) :
    IsExpSolvable S ⊥ (normalClosure F L E) ↔ IsExpSolvable S ⊥ L := by
  refine ⟨fun ⟨M, hLM, hM⟩ ↦ ⟨M, (le_normalClosure L).trans hLM, hM⟩, fun ⟨M, hLM, hM⟩ ↦ ?_⟩
  have : FiniteDimensional F M := hM.finiteDimensional_of_bot hS
  exact ⟨normalClosure F M E,
    TauCeti.normalClosure_mono_of_splits (fun _ ↦ IsAlgClosed.splits _) hLM,
    hM.normalClosure_of_bot hS⟩

private lemma isExpSolvable_normalClosure_iff_of_isAlgClosed [IsAlgClosed E] {S : Set ℕ}
    (hS : ∀ n ∈ S, 0 < n) {K L : IntermediateField F E} (hKL : K ≤ L) :
    IsExpSolvable S K ((normalClosure K ↥(extendScalars hKL) E).restrictScalars F) ↔
      IsExpSolvable S K L := by
  have h1 : ∀ M : IntermediateField K E,
      IsExpSolvable S K (M.restrictScalars F) ↔ IsExpSolvable S ⊥ M := fun M ↦ by
    simpa only [restrictScalars_bot_eq_self] using
      isExpSolvable_restrictScalars_iff (F := F) (K := K) (M₁ := ⊥) (M₂ := M)
  rw [h1, isExpSolvable_normalClosure_bot_iff_of_isAlgClosed hS]
  simpa only [extendScalars_restrictScalars] using (h1 (extendScalars hKL)).symm

private lemma isExpSolvable_iff_of_minimal_normal [IsAlgClosed E] {S : Set ℕ} (hS : ∀ n ∈ S, 0 < n)
    (L N : IntermediateField F E) (hLN : L ≤ N) (hNorm : Normal F N)
    (hMin : ∀ M : IntermediateField F E, L ≤ M → Normal F M → N ≤ M) :
    IsExpSolvable S ⊥ N ↔ IsExpSolvable S ⊥ L := by
  have : Algebra.IsAlgebraic F L :=
    Algebra.IsAlgebraic.of_injective (inclusion hLN) (inclusion hLN).injective
  exact ((eq_normalClosure_iff_minimal_normal L N).mpr ⟨hLN, hNorm, hMin⟩) ▸
    isExpSolvable_normalClosure_bot_iff_of_isAlgClosed hS L

/-- Inside `[IsAlgClosed E]`, `L` (`K ≤ L`) is radically solvable over `K` iff its normal closure
over `K` in `E` is. -/
theorem isRadicallySolvable_normalClosure_iff_of_isAlgClosed [IsAlgClosed E]
    {K L : IntermediateField F E} (hKL : K ≤ L) :
    IsRadicallySolvable K ((normalClosure K ↥(extendScalars hKL) E).restrictScalars F) ↔
      IsRadicallySolvable K L :=
  (isRadicallySolvable_iff_isExpSolvable.trans
    (isExpSolvable_normalClosure_iff_of_isAlgClosed (fun _ hn ↦ hn) hKL)).trans
    isRadicallySolvable_iff_isExpSolvable.symm

/-- Inside `[IsAlgClosed E]`, `L` (`K ≤ L`) is quadratically solvable over `K` iff its normal
closure over `K` in `E` is. -/
theorem isQuadraticallySolvable_normalClosure_iff_of_isAlgClosed [IsAlgClosed E]
    {K L : IntermediateField F E} (hKL : K ≤ L) :
    IsQuadraticallySolvable K ((normalClosure K ↥(extendScalars hKL) E).restrictScalars F) ↔
      IsQuadraticallySolvable K L :=
  (isQuadraticallySolvable_iff_isExpSolvable.trans
    (isExpSolvable_normalClosure_iff_of_isAlgClosed (by rintro _ rfl; exact two_pos) hKL)).trans
    isQuadraticallySolvable_iff_isExpSolvable.symm

/-- Minimal-normal corollary for `IsRadicallySolvable` inside an algebraically closed field `E`. -/
theorem isRadicallySolvable_iff_of_minimal_normal [IsAlgClosed E] (L N : IntermediateField F E)
    (hLN : L ≤ N) (hNorm : Normal F N)
    (hMin : ∀ M : IntermediateField F E, L ≤ M → Normal F M → N ≤ M) :
    IsRadicallySolvable ⊥ N ↔ IsRadicallySolvable ⊥ L :=
  (isRadicallySolvable_iff_isExpSolvable.trans
    (isExpSolvable_iff_of_minimal_normal (fun _ hn ↦ hn) L N hLN hNorm hMin)).trans
    isRadicallySolvable_iff_isExpSolvable.symm

/-- Minimal-normal corollary for `IsQuadraticallySolvable` inside an algebraically closed `E`. -/
theorem isQuadraticallySolvable_iff_of_minimal_normal [IsAlgClosed E] (L N : IntermediateField F E)
    (hLN : L ≤ N) (hNorm : Normal F N)
    (hMin : ∀ M : IntermediateField F E, L ≤ M → Normal F M → N ≤ M) :
    IsQuadraticallySolvable ⊥ N ↔ IsQuadraticallySolvable ⊥ L :=
  (isQuadraticallySolvable_iff_isExpSolvable.trans
    (isExpSolvable_iff_of_minimal_normal (by rintro _ rfl; exact two_pos) L N hLN hNorm hMin)).trans
    isQuadraticallySolvable_iff_isExpSolvable.symm

end RadicalNormalClosure

section RadicalTowerWitnesses

open Polynomial

/-- Positive nontrivial witness `⊥ < M` with `IsQuadraticTower ⊥ M` over `ℚ`. -/
theorem exists_bot_lt_and_isQuadraticTower_splittingField_rat :
    ∃ M : IntermediateField ℚ (X ^ 2 - C (2 : ℚ)).SplittingField, ⊥ < M ∧ IsQuadraticTower ⊥ M := by
  let f : ℚ[X] := X ^ 2 - C 2
  have hf_deg : (f.map (algebraMap ℚ f.SplittingField)).degree ≠ 0 := by
    have hnat : (f.map (algebraMap ℚ f.SplittingField)).natDegree = 2 := by
      rw [natDegree_map]; dsimp [f]; compute_degree!
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnat; simp at hnat)]; simp [hnat]
  obtain ⟨r, hr⟩ := (SplittingField.splits f).exists_eval_eq_zero hf_deg
  rw [eval_map, ← aeval_def] at hr
  have hr2 : r ^ 2 = algebraMap ℚ f.SplittingField 2 := by
    dsimp [f] at hr; rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hr; exact hr
  refine ⟨⊥ ⊔ ℚ⟮r⟯, bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_,
    IsQuadraticTower.step r (hr2 ▸ mem_bot.mpr ⟨2, rfl⟩) .refl⟩
  rw [bot_sup_eq] at hbot; obtain ⟨q, rfl⟩ := mem_bot.mp (hbot ▸ mem_adjoin_simple_self ℚ r)
  have hq2 : q ^ 2 = 2 := (algebraMap ℚ f.SplittingField).injective (by rwa [← map_pow] at hr2)
  have hsq : IsSquare ((2 : ℤ) : ℚ) := ⟨q, by push_cast; linear_combination -hq2⟩
  rcases Rat.isSquare_intCast_iff.mp hsq with ⟨k, hk⟩
  exact (by decide : ∀ z : ZMod 3, z * z ≠ 2) (k : ZMod 3)
    (by simpa using (congr_arg (Int.cast : ℤ → ZMod 3) hk).symm)

/-- Separating witness (part 1): `⊥ < ⊤` and `IsRadicalTower ⊥ ⊤` on `GaloisField 2 3 / ZMod 2`. -/
theorem isRadicalTower_top_galoisField_two_three :
    (⊥ : IntermediateField (ZMod 2) (GaloisField 2 3)) < ⊤ ∧
      IsRadicalTower (⊥ : IntermediateField (ZMod 2) (GaloisField 2 3)) ⊤ := by
  let K := GaloisField 2 3
  have hfin : Module.finrank (ZMod 2) K = 3 := GaloisField.finrank 2 (by decide)
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have htop : (⊥ : IntermediateField (ZMod 2) K) ⊔ (ZMod 2)⟮(g : K)⟯ = ⊤ := by
    rw [bot_sup_eq, eq_top_iff]; intro x _
    by_cases hx : x = 0
    · exact hx ▸ zero_mem _
    · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
      have hval : (g : K) ^ n = x := by
        simpa [Units.val_zpow_eq_zpow_val] using congr_arg Units.val hn
      exact hval ▸ zpow_mem (mem_adjoin_simple_self (ZMod 2) (g : K)) n
  have hg_pow : (g : K) ^ Fintype.card Kˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hlt : (⊥ : IntermediateField (ZMod 2) K) < ⊤ := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
    have h1 := topEquiv.toLinearEquiv.finrank_eq.trans hfin
    rw [hbot, IntermediateField.finrank_bot] at h1; omega
  exact ⟨hlt, htop ▸ IsRadicalTower.step (g : K) Fintype.card_pos (hg_pow ▸ one_mem ⊥) .refl⟩

/-- Separating witness (part 2): `¬ IsQuadraticallySolvable ⊥ ⊤` on `GaloisField 2 3 / ZMod 2`. -/
theorem not_isQuadraticallySolvable_top_galoisField_two_three :
    ¬ IsQuadraticallySolvable (⊥ : IntermediateField (ZMod 2) (GaloisField 2 3)) ⊤ := by
  intro hsolv; obtain ⟨k, hk⟩ := hsolv.exists_finrank_dvd_two_pow bot_le
  let T : IntermediateField (ZMod 2) (GaloisField 2 3) := ⊤
  have hfin : Module.finrank ↥(⊥ : IntermediateField (ZMod 2) (GaloisField 2 3))
      ↥(extendScalars (bot_le (a := T))) = 3 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2)
      ↥(⊥ : IntermediateField (ZMod 2) (GaloisField 2 3)) ↥(extendScalars (bot_le (a := T)))
    rw [IntermediateField.finrank_bot, one_mul] at hmul
    exact hmul.trans (topEquiv.toLinearEquiv.finrank_eq.trans (GaloisField.finrank 2 (by decide)))
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hfin ▸ hk); omega

/-- Transcendental negative witness: `¬ IsRadicallySolvable ⊥ ⊤` on `RatFunc F / F`. -/
theorem not_isRadicallySolvable_top_ratFunc (F : Type*) [Field F] :
    ¬ IsRadicallySolvable (⊥ : IntermediateField F (RatFunc F)) ⊤ := by
  rintro ⟨M, hTM, hM⟩
  have : FiniteDimensional F M := hM.finiteDimensional_of_bot
  have hint : IsIntegral F (⟨RatFunc.X, hTM mem_top⟩ : M) :=
    (Algebra.IsIntegral.of_finite F M).isIntegral _
  exact RatFunc.transcendental_X (K := F) (hint.map M.val).isAlgebraic

end RadicalTowerWitnesses

/-! ### Purely transcendental Galois base change -/

section CompositumGaloisAndNormalClosureBaseChange

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω]

attribute [local instance]
  normal_adjoin_intermediateField isSeparable_adjoin_intermediateField
  isGalois_adjoin_intermediateField finiteDimensional_adjoin_intermediateField

/-- Commutation of `normalClosure` with linearly disjoint adjunction (`N ⊓ M = ⊥`). -/
theorem normalClosure_adjoin_eq (L M : IntermediateField K Ω) [FiniteDimensional K L]
    [IsGalois K (normalClosure K L Ω)] (hNM : normalClosure K L Ω ⊓ M = ⊥) :
    normalClosure M (adjoin M (L : Set Ω)) Ω =
      adjoin M ((normalClosure K L Ω : IntermediateField K Ω) : Set Ω) := by
  let N := normalClosure K L Ω; let L_M := adjoin M (L : Set Ω); let N_M := adjoin M (N : Set Ω)
  apply le_antisymm
  · rw [normalClosure_le_iff]; intro f
    have hLM : L ≤ L_M.restrictScalars K := fun _ hx ↦ subset_adjoin M (L : Set Ω) hx
    let f_L : L →ₐ[K] Ω := (f.restrictScalars K).comp (inclusion hLM)
    have h_le : L_M ≤ (N_M.comap f).map L_M.val := adjoin_le_iff.mpr fun z hz ↦
      ⟨⟨z, subset_adjoin M (L : Set Ω) hz⟩,
        subset_adjoin M (N : Set Ω) (f_L.fieldRange_le_normalClosure ⟨⟨z, hz⟩, rfl⟩), rfl⟩
    rintro _ ⟨x, rfl⟩; obtain ⟨y, hy, hyx⟩ := h_le x.property; exact Subtype.ext hyx ▸ hy
  · rw [adjoin_le_iff]
    change N ≤ (normalClosure M L_M Ω).restrictScalars K; rw [normalClosure_le_iff]; intro g
    let g_N : L →ₐ[K] N := (normalClosure.algHomEquiv K L Ω).symm g
    let τ : Gal(N/K) := (Algebra.IsAlgebraic.algEquivEquivAlgHom K N).symm (g_N.liftNormal N)
    obtain ⟨σ, hσ⟩ := (adjoinGalRestrictHom_bijective N M hNM).2 τ
    have hLM_NM : L_M ≤ N_M :=
      adjoin_le_iff.mpr fun _ hx ↦ subset_adjoin M (N : Set Ω) (le_normalClosure L hx)
    let f_σ : L_M →ₐ[M] Ω := N_M.val.comp (σ.toAlgHom.comp (inclusion hLM_NM)); rintro _ ⟨a, rfl⟩
    have ha_eq : f_σ ⟨a.val, subset_adjoin M (L : Set Ω) a.property⟩ = g a := by
      change (σ ⟨a.val, subset_adjoin M (N : Set Ω) (le_normalClosure L a.property)⟩ : Ω) = g a
      rw [← adjoinGalRestrictHom_apply N M σ ⟨a.val, le_normalClosure L a.property⟩, hσ]
      exact congr_arg Subtype.val (g_N.liftNormal_commutes N a)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_restrictScalars, ← ha_eq]
    exact f_σ.fieldRange_le_normalClosure ⟨⟨a.val, subset_adjoin M (L : Set Ω) a.property⟩, rfl⟩

section TranscendentalRange

open PaperLib.IntermediateField (inf_adjoin_range_eq_bot_of_isAlgebraic)

variable [IsAlgClosed Ω] (L : IntermediateField K Ω) [FiniteDimensional K L]
  [Algebra.IsSeparable K L] {X : ι → Ω}

/-- Commutation of `normalClosure` with purely transcendental base change `adjoin K (range X)`. -/
theorem normalClosure_adjoin_range_eq (hX : AlgebraicIndependent K X) :
    normalClosure ↥(adjoin K (Set.range X)) ↥(adjoin (adjoin K (Set.range X)) (L : Set Ω)) Ω =
      adjoin (adjoin K (Set.range X)) ((normalClosure K L Ω : IntermediateField K Ω) : Set Ω) :=
  normalClosure_adjoin_eq L (adjoin K (Set.range X))
    (inf_adjoin_range_eq_bot_of_isAlgebraic (normalClosure K L Ω) hX)

/-- Canonical group isomorphism `Gal(normalClosure K_X (adjoin K_X L) Ω / K_X) ≃* Gal(N / K)`. -/
noncomputable def normalClosureAdjoinRangeGalMulEquiv (hX : AlgebraicIndependent K X) :
    Gal(↥(normalClosure ↥(adjoin K (Set.range X))
      ↥(adjoin (adjoin K (Set.range X)) (L : Set Ω)) Ω)/↥(adjoin K (Set.range X))) ≃*
      Gal(↥(normalClosure K L Ω)/K) :=
  (AlgEquiv.autCongr (equivOfEq (normalClosure_adjoin_range_eq L hX))).trans
    (compositumGalRestrictMulEquiv (normalClosure K L Ω) (adjoin K (Set.range X))
      (inf_adjoin_range_eq_bot_of_isAlgebraic (normalClosure K L Ω) hX))

/-- Definitional unfolding of `IntermediateField.normalClosureAdjoinRangeGalMulEquiv`. -/
lemma normalClosureAdjoinRangeGalMulEquiv_def (hX : AlgebraicIndependent K X) :
    normalClosureAdjoinRangeGalMulEquiv L hX =
      (AlgEquiv.autCongr (equivOfEq (normalClosure_adjoin_range_eq L hX))).trans
        (compositumGalRestrictMulEquiv (normalClosure K L Ω) (adjoin K (Set.range X))
          (inf_adjoin_range_eq_bot_of_isAlgebraic (normalClosure K L Ω) hX)) := rfl

/-- Evaluation formula for `IntermediateField.normalClosureAdjoinRangeGalMulEquiv`. -/
@[simp, grind =]
lemma normalClosureAdjoinRangeGalMulEquiv_apply (hX : AlgebraicIndependent K X)
    (φ : Gal(↥(normalClosure ↥(adjoin K (Set.range X))
      ↥(adjoin (adjoin K (Set.range X)) (L : Set Ω)) Ω)/↥(adjoin K (Set.range X))))
    (x : ↥(normalClosure K L Ω)) : (normalClosureAdjoinRangeGalMulEquiv L hX φ x : Ω) =
      (φ ⟨x.val, (normalClosure_adjoin_range_eq L hX).symm ▸ subset_adjoin (adjoin K (Set.range X))
        ((normalClosure K L Ω : IntermediateField K Ω) : Set Ω) x.property⟩ : Ω) := by
  simp only [normalClosureAdjoinRangeGalMulEquiv, MulEquiv.trans_apply,
    compositumGalRestrictMulEquiv_apply]; rfl

/-- Evaluation formula for `(IntermediateField.normalClosureAdjoinRangeGalMulEquiv L hX).symm`. -/
@[simp, grind =]
lemma normalClosureAdjoinRangeGalMulEquiv_symm_apply (hX : AlgebraicIndependent K X)
    (ψ : Gal(↥(normalClosure K L Ω)/K)) (x : ↥(normalClosure K L Ω)) :
    ((normalClosureAdjoinRangeGalMulEquiv L hX).symm ψ
      ⟨x.val, (normalClosure_adjoin_range_eq L hX).symm ▸ subset_adjoin (adjoin K (Set.range X))
        ((normalClosure K L Ω : IntermediateField K Ω) : Set Ω) x.property⟩ : Ω) = (ψ x : Ω) := by
  simpa only [MulEquiv.apply_symm_apply] using (normalClosureAdjoinRangeGalMulEquiv_apply L hX
    ((normalClosureAdjoinRangeGalMulEquiv L hX).symm ψ) x).symm

/-- Preservation of `Group.IsSolvable` under purely transcendental base change. -/
theorem normalClosure_adjoin_range_gal_isSolvable_iff (hX : AlgebraicIndependent K X) :
    Group.IsSolvable Gal(↥(normalClosure ↥(adjoin K (Set.range X))
      ↥(adjoin (adjoin K (Set.range X)) (L : Set Ω)) Ω)/↥(adjoin K (Set.range X))) ↔
      Group.IsSolvable Gal(↥(normalClosure K L Ω)/K) := by
  let e := normalClosureAdjoinRangeGalMulEquiv L hX
  exact ⟨fun _ ↦ Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective,
    fun _ ↦ Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- Preservation of `IsPGroup p` under purely transcendental base change. -/
theorem normalClosure_adjoin_range_gal_isPGroup_iff (hX : AlgebraicIndependent K X) (p : ℕ) :
    IsPGroup p Gal(↥(normalClosure ↥(adjoin K (Set.range X))
      ↥(adjoin (adjoin K (Set.range X)) (L : Set Ω)) Ω)/↥(adjoin K (Set.range X))) ↔
      IsPGroup p Gal(↥(normalClosure K L Ω)/K) := by
  let e := normalClosureAdjoinRangeGalMulEquiv L hX
  exact ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end TranscendentalRange

end CompositumGaloisAndNormalClosureBaseChange

/-! ### Separated indeterminate towers -/

section SeparatedIndeterminateTower

variable {F Ω ι_X ι_Y ι_Z : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Algebraic independence of `Z` over `adjoin F (range X ∪ range Y)` from `(X, Y, Z)`. -/
theorem separatedTower_algebraicIndependent {X : ι_X → Ω} {Y : ι_Y → Ω} {Z : ι_Z → Ω}
    (hXYZ : AlgebraicIndependent F (Sum.elim X (Sum.elim Y Z))) :
    AlgebraicIndependent ↥(adjoin F (Set.range X ∪ Set.range Y)) Z := by
  let e : ι_Z ⊕ (ι_X ⊕ ι_Y) ≃ ι_X ⊕ (ι_Y ⊕ ι_Z) :=
    (Equiv.sumComm ι_Z (ι_X ⊕ ι_Y)).trans (Equiv.sumAssoc ι_X ι_Y ι_Z)
  have h_eq : Sum.elim Z (Sum.elim X Y) = Sum.elim X (Sum.elim Y Z) ∘ e := by
    ext (i | (j | k)) <;> rfl
  have h_alg : AlgebraicIndependent ↥(Algebra.adjoin F (Set.range (Sum.elim X Y))) Z :=
    (AlgebraicIndependent.sumElim_iff.mp (h_eq ▸ hXYZ.comp _ e.injective)).2
  rw [Set.Sum.elim_range] at h_alg; exact algebraicIndependent_adjoin_iff.mpr h_alg

/-- Inclusion `adjoin F (S_f ∪ Y) ≤ adjoin F (X ∪ Y)` from `S_f ⊆ adjoin F (X ∪ Y)`. -/
theorem separatedTower_base_le (X : ι_X → Ω) (Y : ι_Y → Ω) {S_f : Set Ω}
    (hf : S_f ⊆ adjoin F (Set.range X ∪ Set.range Y)) :
    adjoin F (S_f ∪ Set.range Y) ≤ adjoin F (Set.range X ∪ Set.range Y) := by
  rw [adjoin_le_iff]; rintro x (hxf | hxY)
  · exact hf hxf
  · exact subset_adjoin F _ (Or.inr hxY)

/-- Inclusion `adjoin F (S_f ∪ S_g) ≤ adjoin F (S_f ∪ Y ∪ Z)` from `S_g ⊆ adjoin F (Y ∪ Z)`. -/
theorem separatedTower_le_left (Y : ι_Y → Ω) (Z : ι_Z → Ω) {S_f S_g : Set Ω}
    (hg : S_g ⊆ adjoin F (Set.range Y ∪ Set.range Z)) :
    adjoin F (S_f ∪ S_g) ≤ adjoin F (S_f ∪ Set.range Y ∪ Set.range Z) := by
  rw [adjoin_le_iff]; rintro x (hxf | hxg)
  · exact subset_adjoin F _ (Or.inl (Or.inl hxf))
  · refine (adjoin_le_iff.mpr ?_) (hg hxg)
    rintro y (hyY | hyZ)
    · exact subset_adjoin F _ (Or.inl (Or.inr hyY))
    · exact subset_adjoin F _ (Or.inr hyZ)

/-- Inclusion `adjoin F (S_f ∪ Y ∪ Z) ≤ adjoin F (X ∪ Y ∪ Z)` from `S_f ⊆ adjoin F (X ∪ Y)`. -/
theorem separatedTower_le_right (X : ι_X → Ω) (Y : ι_Y → Ω) (Z : ι_Z → Ω) {S_f : Set Ω}
    (hf : S_f ⊆ adjoin F (Set.range X ∪ Set.range Y)) : adjoin F (S_f ∪ Set.range Y ∪ Set.range Z) ≤
      adjoin F (Set.range X ∪ Set.range Y ∪ Set.range Z) := by
  rw [adjoin_le_iff]; rintro x ((hxf | hxY) | hxZ)
  · refine (adjoin_le_iff.mpr ?_) (hf hxf)
    rintro y (hyX | hyY)
    · exact subset_adjoin F _ (Or.inl (Or.inl hyX))
    · exact subset_adjoin F _ (Or.inl (Or.inr hyY))
  · exact subset_adjoin F _ (Or.inl (Or.inr hxY))
  · exact subset_adjoin F _ (Or.inr hxZ)

/-- Adjoining `L` (`K ≤ L`) over `adjoin K (range Z)` and restricting scalars equals `L ⊔ F(Z)`. -/
theorem restrictScalars_adjoin_adjoin_range_eq_sup {K L : IntermediateField F Ω} (hKL : K ≤ L)
    (Z : ι_Z → Ω) :
    (adjoin (adjoin K (Set.range Z)) (extendScalars hKL : Set Ω)).restrictScalars F =
      L ⊔ adjoin F (Set.range Z) := by
  change restrictScalars F (adjoin ↥(restrictScalars F (adjoin K (Set.range Z))) (L : Set Ω)) = _
  rw [restrictScalars_adjoin, adjoin_union, adjoin_self, restrictScalars_adjoin,
    adjoin_union, adjoin_self, adjoin_self, sup_right_comm, sup_eq_right.mpr hKL]

/-- Tower finiteness along `F(S_f ∪ S_g) ≤ F(S_f ∪ Y ∪ Z) ≤ F(X ∪ Y ∪ Z)`. -/
theorem separatedTower_finiteDimensional_right (X : ι_X → Ω) (Y : ι_Y → Ω) (Z : ι_Z → Ω)
    {S_f S_g : Set Ω} (hf : S_f ⊆ adjoin F (Set.range X ∪ Set.range Y))
    (hg : S_g ⊆ adjoin F (Set.range Y ∪ Set.range Z)) [FiniteDimensional ↥(adjoin F (S_f ∪ S_g))
      ↥(extendScalars ((separatedTower_le_left Y Z hg).trans (separatedTower_le_right X Y Z hf)))] :
    FiniteDimensional ↥(adjoin F (S_f ∪ Set.range Y ∪ Set.range Z))
      ↥(extendScalars (separatedTower_le_right X Y Z hf)) := by
  let A := adjoin F (S_f ∪ S_g); let B := adjoin F (S_f ∪ Set.range Y ∪ Set.range Z)
  let C := extendScalars (separatedTower_le_right X Y Z hf)
  let : Algebra A B := (inclusion (separatedTower_le_left Y Z hg)).toRingHom.toAlgebra
  let : Algebra A C := (inclusion ((separatedTower_le_left Y Z hg).trans
    (separatedTower_le_right X Y Z hf))).toRingHom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional A C := ‹_›; exact FiniteDimensional.right A B C

/-- Separated indeterminate finiteness descent from `F(X, Y, Z) / F(S_f ∪ S_g)` to `F(X, Y)`. -/
theorem separatedTower_finiteDimensional_base_of_top {X : ι_X → Ω} {Y : ι_Y → Ω} {Z : ι_Z → Ω}
    (hXYZ : AlgebraicIndependent F (Sum.elim X (Sum.elim Y Z))) {S_f S_g : Set Ω}
    (hf : S_f ⊆ adjoin F (Set.range X ∪ Set.range Y))
    (hg : S_g ⊆ adjoin F (Set.range Y ∪ Set.range Z)) [FiniteDimensional ↥(adjoin F (S_f ∪ S_g))
      ↥(extendScalars ((separatedTower_le_left Y Z hg).trans (separatedTower_le_right X Y Z hf)))] :
    FiniteDimensional ↥(adjoin F (S_f ∪ Set.range Y))
      ↥(extendScalars (separatedTower_base_le X Y hf)) := by
  have := separatedTower_finiteDimensional_right X Y Z hf hg
  have hM : (adjoin ↥(adjoin F (S_f ∪ Set.range Y)) (Set.range Z)).restrictScalars F =
      adjoin F (S_f ∪ Set.range Y ∪ Set.range Z) := by
    rw [restrictScalars_adjoin, adjoin_union, adjoin_self, ← adjoin_union]
  exact PaperLib.IntermediateField.finiteDimensional_of_le_of_algebraicIndependent
    (separatedTower_base_le X Y hf) (separatedTower_le_right X Y Z hf)
    (adjoin.mono F _ _ Set.subset_union_left) (separatedTower_algebraicIndependent hXYZ) hM

/-- Descent of algebraic independence along a finite-dimensional extension `K_fY ≤ E`. -/
theorem algebraicIndependent_of_le_of_finiteDimensional {K_fY E : IntermediateField F Ω}
    (h : K_fY ≤ E) {Z : ι_Z → Ω} (hZ : AlgebraicIndependent ↥E Z)
    [FiniteDimensional K_fY ↥(extendScalars h)] : AlgebraicIndependent K_fY Z := by
  have : Algebra.IsAlgebraic K_fY ↥(extendScalars h) := Algebra.IsAlgebraic.of_finite _ _
  have hZ' : AlgebraicIndependent ↥(extendScalars h) Z := hZ
  let : IsScalarTower ↥K_fY ↥(extendScalars h) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (Algebra.IsAlgebraic.algebraicIndependent_iff K_fY ↥(extendScalars h)).mpr hZ'

section SeparatedTowerGal

variable [IsAlgClosed Ω] {K_fY E : IntermediateField F Ω} (h : K_fY ≤ E) {Z : ι_Z → Ω}
  [FiniteDimensional K_fY ↥(extendScalars h)] [Algebra.IsSeparable K_fY ↥(extendScalars h)]

/-- Canonical Galois isomorphism across separated indeterminate adjunction `adjoin K_fY Z`. -/
noncomputable def separatedTowerNormalClosureGalMulEquiv (hZ : AlgebraicIndependent ↥E Z) :
    Gal(↥(normalClosure ↥(adjoin K_fY (Set.range Z))
      ↥(adjoin (adjoin K_fY (Set.range Z)) ((E) : Set Ω)) Ω)/↥(adjoin K_fY (Set.range Z))) ≃*
      Gal(↥(normalClosure K_fY ↥(extendScalars h) Ω)/↥K_fY) :=
  normalClosureAdjoinRangeGalMulEquiv (extendScalars h)
    (algebraicIndependent_of_le_of_finiteDimensional h hZ)

/-- Definitional unfolding of `IntermediateField.separatedTowerNormalClosureGalMulEquiv`. -/
lemma separatedTowerNormalClosureGalMulEquiv_def (hZ : AlgebraicIndependent ↥E Z) :
    separatedTowerNormalClosureGalMulEquiv h hZ =
      normalClosureAdjoinRangeGalMulEquiv (extendScalars h)
        (algebraicIndependent_of_le_of_finiteDimensional h hZ) := rfl

/-- Evaluation formula for `IntermediateField.separatedTowerNormalClosureGalMulEquiv`. -/
@[simp, grind =]
lemma separatedTowerNormalClosureGalMulEquiv_apply (hZ : AlgebraicIndependent ↥E Z)
    (φ : Gal(↥(normalClosure ↥(adjoin K_fY (Set.range Z))
      ↥(adjoin (adjoin K_fY (Set.range Z)) ((E) : Set Ω)) Ω)/↥(adjoin K_fY (Set.range Z))))
    (x : ↥(normalClosure K_fY ↥(extendScalars h) Ω)) :
    (separatedTowerNormalClosureGalMulEquiv h hZ φ x : Ω) =
      (φ ⟨x.val, (normalClosure_adjoin_range_eq (extendScalars h)
        (algebraicIndependent_of_le_of_finiteDimensional h hZ)).symm ▸
        subset_adjoin (adjoin K_fY (Set.range Z))
          ((normalClosure K_fY ↥(extendScalars h) Ω : IntermediateField K_fY Ω) : Set Ω)
              x.property⟩ :
        Ω) :=
  normalClosureAdjoinRangeGalMulEquiv_apply (extendScalars h)
    (algebraicIndependent_of_le_of_finiteDimensional h hZ) φ x

/-- Evaluation formula for
`(IntermediateField.separatedTowerNormalClosureGalMulEquiv h hZ).symm`. -/
@[simp, grind =]
lemma separatedTowerNormalClosureGalMulEquiv_symm_apply (hZ : AlgebraicIndependent ↥E Z)
    (ψ : Gal(↥(normalClosure K_fY ↥(extendScalars h) Ω)/↥K_fY))
    (x : ↥(normalClosure K_fY ↥(extendScalars h) Ω)) :
    ((separatedTowerNormalClosureGalMulEquiv h hZ).symm ψ
      ⟨x.val, (normalClosure_adjoin_range_eq (extendScalars h)
        (algebraicIndependent_of_le_of_finiteDimensional h hZ)).symm ▸
        subset_adjoin (adjoin K_fY (Set.range Z))
          ((normalClosure K_fY ↥(extendScalars h) Ω : IntermediateField K_fY Ω) : Set Ω)
              x.property⟩ :
        Ω) = (ψ x : Ω) :=
  normalClosureAdjoinRangeGalMulEquiv_symm_apply (extendScalars h)
    (algebraicIndependent_of_le_of_finiteDimensional h hZ) ψ x

end SeparatedTowerGal

end SeparatedIndeterminateTower

end IntermediateField
