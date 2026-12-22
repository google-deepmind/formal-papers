module

public import PaperLib.InformationTheory.Entropy.Shannon

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropic Polymatroids, Shearer's Lemma, Han's Inequality, and Loomis–Whitney

Real polymatroid rank functions on `Finset I`, subset joint entropies `subsetEntropyReal` and
`subsetEntropyRVReal`, Fujishige's entropic polymatroid theorem, Shearer's fractional covering
inequality, Han's subset-average monotonicity, and Loomis–Whitney projection bounds.

## Main declarations

- `InformationTheory.IsPolymatroidRank`, `InformationTheory.subsetEntropyReal`,
  `InformationTheory.subsetEntropyRVReal`, `InformationTheory.isPolymatroidRank_subsetEntropyReal`.
- `InformationTheory.IsPolymatroidRank.insert_sub_le_insert_sub`,
  `InformationTheory.IsPolymatroidRank.eq_sum_fin_insert_sub`,
  `InformationTheory.IsPolymatroidRank.mul_univ_le_sum_mul`,
  `InformationTheory.mul_shannonEntropyReal_le_sum_subsetEntropyReal`.
- `InformationTheory.polymatroidSubsetAvg`,
  `InformationTheory.IsPolymatroidRank.polymatroidSubsetAvg_anti`,
  `InformationTheory.subsetEntropyReal_subsetAvg_anti`.
- `InformationTheory.card_rpow_le_prod_card_image_restrict_rpow`,
  `InformationTheory.ncard_rpow_le_prod_ncard_image_restrict_rpow`,
  `InformationTheory.card_pow_pred_le_prod_card_image_erase`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### Polymatroid rank functions and marginal diminishing returns -/

section PolymatroidDefs

variable {I : Type*}
/-- A set function `f : Finset I → ℝ` is a *polymatroid rank function* if `f ∅ = 0`, `Monotone f`,
and `f (S ∪ T) + f (S ∩ T) ≤ f S + f T` for all `S, T : Finset I`. -/
def IsPolymatroidRank [DecidableEq I] (f : Finset I → ℝ) : Prop :=
  f ∅ = 0 ∧ Monotone f ∧ ∀ S T : Finset I, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- Definitional unfolding of `IsPolymatroidRank`. -/
lemma isPolymatroidRank_def [DecidableEq I] (f : Finset I → ℝ) :
    IsPolymatroidRank f =
      (f ∅ = 0 ∧ Monotone f ∧ ∀ S T : Finset I, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) := rfl

/-- Equivalence characterization of `IsPolymatroidRank`. -/
@[simp, grind =] lemma isPolymatroidRank_iff [DecidableEq I] {f : Finset I → ℝ} :
    IsPolymatroidRank f ↔
      f ∅ = 0 ∧ Monotone f ∧ ∀ S T : Finset I, f (S ∪ T) + f (S ∩ T) ≤ f S + f T := Iff.rfl

/-- A polymatroid rank function vanishes on `∅`. -/
lemma IsPolymatroidRank.map_empty [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f) :
    f ∅ = 0 := hf.1

/-- A polymatroid rank function is monotone under subset inclusion. -/
lemma IsPolymatroidRank.mono [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f) :
    Monotone f := hf.2.1

/-- A polymatroid rank function satisfies submodularity `f (S ∪ T) + f (S ∩ T) ≤ f S + f T`. -/
lemma IsPolymatroidRank.submodular [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (S T : Finset I) : f (S ∪ T) + f (S ∩ T) ≤ f S + f T := hf.2.2 S T

/-- The identically zero function on `Finset I` is a polymatroid rank function. -/
theorem IsPolymatroidRank.zero [DecidableEq I] : IsPolymatroidRank (fun _ : Finset I ↦ (0 : ℝ)) :=
  ⟨rfl, monotone_const, fun _ _ ↦ by simp⟩

/-- Pointwise sums of polymatroid rank functions are polymatroid rank functions. -/
theorem IsPolymatroidRank.add [DecidableEq I] {f g : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (hg : IsPolymatroidRank g) : IsPolymatroidRank (fun S ↦ f S + g S) :=
  ⟨by simp [hf.map_empty, hg.map_empty], hf.mono.add hg.mono,
    fun S T ↦ by linarith [hf.submodular S T, hg.submodular S T]⟩

/-- Nonnegative scalar multiples of polymatroid rank functions are polymatroid rank functions. -/
theorem IsPolymatroidRank.const_mul [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    {c : ℝ} (hc : 0 ≤ c) : IsPolymatroidRank (fun S ↦ c * f S) :=
  ⟨by simp [hf.map_empty], fun _ _ hST ↦ mul_le_mul_of_nonneg_left (hf.mono hST) hc,
    fun S T ↦ by linarith [mul_le_mul_of_nonneg_left (hf.submodular S T) hc]⟩

/-- Restricting a polymatroid rank function `f : Finset I → ℝ` to subsets of `U : Finset I` yields
a polymatroid rank function on `↥U`. -/
theorem IsPolymatroidRank.subtype [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (U : Finset I) : IsPolymatroidRank (fun S : Finset ↥U ↦ f (S.image Subtype.val)) := by
  refine ⟨by simp [hf.map_empty], fun A B hAB ↦ hf.mono (Finset.image_subset_image hAB),
    fun A B ↦ ?_⟩
  dsimp only
  rw [Finset.image_union, Finset.image_inter _ _ fun _ _ h ↦ Subtype.ext h]
  exact hf.submodular _ _

/-- Every polymatroid rank function is nonnegative on all finite subsets. -/
theorem IsPolymatroidRank.nonneg [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (S : Finset I) : 0 ≤ f S :=
  hf.map_empty ▸ hf.mono (Finset.empty_subset S)

/-- **Marginal diminishing returns**: for any polymatroid rank function `f`, any inclusion `S ⊆ T`,
and any element `i : I` (whether or not `i ∈ T`), `f (insert i T) - f T ≤ f (insert i S) - f S`. -/
theorem IsPolymatroidRank.insert_sub_le_insert_sub [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) {S T : Finset I} (hST : S ⊆ T) (i : I) :
    f (insert i T) - f T ≤ f (insert i S) - f S := by
  by_cases hi : i ∈ T
  · rw [Finset.insert_eq_of_mem hi, sub_self]
    exact sub_nonneg.mpr (hf.mono (Finset.subset_insert i S))
  · have hsub := hf.submodular (insert i S) T
    rw [Finset.insert_union, Finset.union_eq_right.mpr hST, Finset.insert_inter_of_notMem hi,
      Finset.inter_eq_left.mpr hST] at hsub
    linarith

private lemma fin_sum_prefix_sub [DecidableEq I] (f : Finset I → ℝ) {m : ℕ} (e : Fin m → I) :
    f (Finset.univ.image e) - f ∅ =
      ∑ r : Fin m,
        (f ((Finset.univ.filter (· ≤ r)).image e) - f ((Finset.univ.filter (· < r)).image e)) := by
  have hrange : ∀ k : ℕ, k ≤ m →
      f ((Finset.univ.filter (fun r : Fin m ↦ r.val < k)).image e) - f ∅ =
        ∑ r : Fin m with r.val < k,
          (f ((Finset.univ.filter (· ≤ r)).image e) -
            f ((Finset.univ.filter (· < r)).image e)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      let r₀ : Fin m := ⟨k, hk⟩
      have hfilt_succ : Finset.univ.filter (fun r : Fin m ↦ r.val < k + 1) =
          insert r₀ (Finset.univ.filter (fun r : Fin m ↦ r.val < k)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r₀]; omega
      have hnot_mem : r₀ ∉ Finset.univ.filter (fun r : Fin m ↦ r.val < k) := by simp [r₀]
      have hlt_eq : Finset.univ.filter (fun r : Fin m ↦ r.val < k) =
          Finset.univ.filter (· < r₀) := by ext r; simp [Fin.lt_def, r₀]
      have hle_eq : insert r₀ (Finset.univ.filter (· < r₀)) = Finset.univ.filter (· ≤ r₀) := by
        ext r; simp [le_iff_eq_or_lt]
      rw [hfilt_succ, Finset.image_insert, Finset.sum_insert hnot_mem, ← ih (Nat.le_of_lt hk),
        hlt_eq, ← Finset.image_insert, hle_eq]
      linarith
  have hall : Finset.univ.filter (fun r : Fin m ↦ r.val < m) = Finset.univ := by ext r; simp
  simpa [hall] using hrange m le_rfl

/-- **Polymatroid prefix telescoping identity**: for any enumeration `e : Fin m → I` of a subset
`S = Finset.univ.image e`, `f S` telescopes as the sum of prefix increments
`f ({e 0, ..., e r}) - f ({e 0, ..., e (r - 1)})`. -/
theorem IsPolymatroidRank.eq_sum_fin_insert_sub [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) {m : ℕ} (e : Fin m → I) :
    f (Finset.univ.image e) =
      ∑ r : Fin m,
        (f ((Finset.univ.filter (· ≤ r)).image e) - f ((Finset.univ.filter (· < r)).image e)) := by
  have h := fin_sum_prefix_sub f e
  rwa [hf.map_empty, sub_zero] at h

end PolymatroidDefs
/-! ### Joint Shannon entropy of coordinate subsets and Fujishige's theorem -/

section SubsetEntropy

private lemma shannonEntropyReal_fintype_congr {Y : Type*} (inst₁ inst₂ : Fintype Y)
    [MeasurableSpace Y] (ν : Measure Y) :
    @shannonEntropyReal Y inst₁ _ ν = @shannonEntropyReal Y inst₂ _ ν := by
  rw [@shannonEntropyReal_def Y inst₁ _, @shannonEntropyReal_def Y inst₂ _]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y; simp [@Finset.mem_univ Y inst₁, @Finset.mem_univ Y inst₂]

private lemma shannonEntropyRVReal_fintype_congr {Ω Y : Type*} [MeasurableSpace Ω]
    (inst₁ inst₂ : Fintype Y) [MeasurableSpace Y] (V : Ω → Y) (P : Measure Ω) :
    @shannonEntropyRVReal Y Ω _ inst₁ _ V P = @shannonEntropyRVReal Y Ω _ inst₂ _ V P := by
  rw [@shannonEntropyRVReal_def Y Ω _ inst₁ _, @shannonEntropyRVReal_def Y Ω _ inst₂ _]
  exact shannonEntropyReal_fintype_congr inst₁ inst₂ (P.map V)

private lemma measurable_finset_restrict {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (S : Finset I) : Measurable (S.restrict : (∀ i : I, X i) → (∀ i : S, X i)) :=
  measurable_pi_iff.mpr fun (i : ↥S) ↦ measurable_pi_apply i.val

private lemma measurable_finset_restrict₂ {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {S T : Finset I} (hST : S ⊆ T) : Measurable (Finset.restrict₂ (π := X) hST) :=
  measurable_pi_iff.mpr fun (i : ↥S) ↦ measurable_pi_apply (⟨i.val, hST i.property⟩ : ↥T)

/-- Real-valued joint Shannon entropy $h_\mu(S) = H_{\mathbb{R}}((\pi_S)_\# \mu)$ of the coordinate
projection `S.restrict : (∀ i : I, X i) → (∀ i : S, X i)` under a measure `μ`. -/
def subsetEntropyReal {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S : Finset I) : ℝ := by
  classical exact shannonEntropyReal (μ.map S.restrict)

/-- Definitional unfolding of `subsetEntropyReal`. -/
lemma subsetEntropyReal_def {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    subsetEntropyReal μ S = by classical exact shannonEntropyReal (μ.map S.restrict) := rfl

/-- When `[DecidableEq I]` is in scope, `subsetEntropyReal μ S` equals
`shannonEntropyReal (μ.map S.restrict)`. -/
theorem subsetEntropyReal_eq_shannonEntropyReal {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i))
    (S : Finset I) :
    subsetEntropyReal μ S = shannonEntropyReal (μ.map S.restrict) := by
  rw [subsetEntropyReal_def]
  exact shannonEntropyReal_fintype_congr _ _ (μ.map S.restrict)

/-- Joint Shannon entropy of the empty coordinate subset vanishes. -/
@[simp, grind =] theorem subsetEntropyReal_empty {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] :
    subsetEntropyReal μ ∅ = 0 := by
  classical
  rw [subsetEntropyReal_eq_shannonEntropyReal]
  let x₀ : ∀ i : (∅ : Finset I), X i := fun i ↦ False.elim (Finset.notMem_empty _ i.property)
  have hmap : μ.map (∅ : Finset I).restrict = Measure.dirac x₀ := by
    ext s hs
    have hs_eq : s = ∅ ∨ s = Set.univ := by
      by_cases hx : x₀ ∈ s
      · right; ext y; simp [Subsingleton.elim y x₀, hx]
      · left; ext y; simp [Subsingleton.elim y x₀, hx]
    rcases hs_eq with rfl | rfl <;>
      simp [Measure.map_apply (measurable_finset_restrict (X := X) ∅) hs]
  rw [hmap, shannonEntropyReal_dirac]

/-- On a finite index type `I`, `subsetEntropyReal μ Finset.univ` equals `shannonEntropyReal μ`. -/
@[simp, grind =] theorem subsetEntropyReal_univ {I : Type*} [DecidableEq I] [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) :
    subsetEntropyReal μ Finset.univ = shannonEntropyReal μ := by
  rw [subsetEntropyReal_eq_shannonEntropyReal]
  let e : (∀ i : I, X i) ≃ᵐ (∀ i : (Finset.univ : Finset I), X i) :=
    { toEquiv :=
        { toFun := (Finset.univ : Finset I).restrict
          invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_finset_restrict Finset.univ
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        measurable_pi_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset I)) }
  exact shannonEntropyReal_map_equiv e μ

/-- Joint Shannon entropy $H_{P,\mathbb{R}}((U_i)_{i \in S})$ of the coordinate tuple
`(fun ω (i : S) ↦ U i.1 ω)` of random variables `U : ∀ i : I, Ω → X i` under `P`. -/
def subsetEntropyRVReal {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) : ℝ := by
  classical exact shannonEntropyRVReal (fun ω (i : S) ↦ U i.val ω) P

/-- Definitional unfolding of `subsetEntropyRVReal`. -/
lemma subsetEntropyRVReal_def {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    (S : Finset I) :
    subsetEntropyRVReal U P S =
        by classical exact shannonEntropyRVReal (fun ω (i : S) ↦ U i.val ω) P
      := rfl

/-- When `[DecidableEq I]` is in scope, `subsetEntropyRVReal U P S` equals
`shannonEntropyRVReal (fun ω (i : S) ↦ U i.1 ω) P`. -/
theorem subsetEntropyRVReal_eq_shannonEntropyRVReal {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    subsetEntropyRVReal U P S = shannonEntropyRVReal (fun ω (i : S) ↦ U i.val ω) P := by
  rw [subsetEntropyRVReal_def]
  exact shannonEntropyRVReal_fintype_congr _ _ (fun ω (i : S) ↦ U i.val ω) P

/-- When every coordinate `U i` is measurable, `subsetEntropyRVReal U P S` coincides with
`subsetEntropyReal (P.map fun ω i ↦ U i ω) S`. -/
theorem subsetEntropyRVReal_eq_subsetEntropyReal_map {Ω I : Type*} [MeasurableSpace Ω]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] {U : ∀ i : I, Ω → X i}
    (hU : ∀ i, Measurable (U i)) (P : Measure Ω) (S : Finset I) :
    subsetEntropyRVReal U P S = subsetEntropyReal (P.map fun ω i ↦ U i ω) S := by
  classical
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal, subsetEntropyReal_eq_shannonEntropyReal,
    shannonEntropyRVReal_def, Measure.map_map (measurable_finset_restrict S)
      (measurable_pi_iff.mpr hU)]; rfl

/-- Joint random-variable subset Shannon entropy of the empty subset vanishes. -/
@[simp, grind =] theorem subsetEntropyRVReal_empty {Ω I : Type*} [MeasurableSpace Ω]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] (U : ∀ i : I, Ω → X i)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    subsetEntropyRVReal U P ∅ = 0 := by
  classical
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal, shannonEntropyRVReal_def]
  let x₀ : ∀ i : (∅ : Finset I), X i := fun i ↦ False.elim (Finset.notMem_empty _ i.property)
  rw [show (fun ω (i : (∅ : Finset I)) ↦ U i.val ω) = fun _ : Ω ↦ x₀ by
        funext ω; exact Subsingleton.elim _ _,
    Measure.map_const, measure_univ, one_smul, shannonEntropyReal_dirac]

/-- On a finite index type `I`, `subsetEntropyRVReal U P Finset.univ` equals the joint entropy
`shannonEntropyRVReal (fun ω i ↦ U i ω) P` for a.e.-measurable coordinates `U i`. -/
@[simp, grind =] theorem subsetEntropyRVReal_univ {Ω I : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    (hU : ∀ i, AEMeasurable (U i) P) :
    subsetEntropyRVReal U P Finset.univ = shannonEntropyRVReal (fun ω i ↦ U i ω) P := by
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal]
  let e : (∀ i : I, X i) ≃ᵐ (∀ i : (Finset.univ : Finset I), X i) :=
    { toEquiv :=
        { toFun := (Finset.univ : Finset I).restrict
          invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_finset_restrict Finset.univ
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        measurable_pi_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset I)) }
  exact shannonEntropyRVReal_comp_equiv e (AEMeasurable.of_eval hU)

/-- Coordinate monotonicity of subset joint Shannon entropy: `S ⊆ T → h_μ(S) ≤ h_μ(T)`. -/
theorem subsetEntropyReal_mono {I : Type*} {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] {S T : Finset I} (hST : S ⊆ T) :
    subsetEntropyReal μ S ≤ subsetEntropyReal μ T := by
  classical
  rw [subsetEntropyReal_eq_shannonEntropyReal, subsetEntropyReal_eq_shannonEntropyReal]
  have hcomp : (S.restrict : (∀ i : I, X i) → (∀ i : S, X i)) =
      Finset.restrict₂ (π := X) hST ∘ T.restrict := rfl
  rw [hcomp, ← Measure.map_map (measurable_finset_restrict₂ hST) (measurable_finset_restrict T)]
  exact shannonEntropyReal_map_le (μ.map T.restrict) (measurable_finset_restrict₂ hST)

private lemma pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    (p.map f y).toReal = ∑ x : α, if f x = y then (p x).toReal else 0 := by
  have h1 : p.map f y = ∑ x : α, if f x = y then p x else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases h : f x = y <;> [simp [h]; simp [h, Ne.symm h]]
  rw [h1, ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> [exact p.apply_ne_top x; simp]]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

private lemma pmfShannonEntropyReal_map_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) :
    pmfShannonEntropyReal (p.map f) =
      ∑ x : α, -(p x).toReal * Real.log (p.map f (f x)).toReal := by
  classical
  rw [pmfShannonEntropyReal_def]
  have hterm : ∀ y : β, Real.negMulLog (p.map f y).toReal =
      ∑ x : α, if f x = y then -(p x).toReal * Real.log (p.map f (f x)).toReal else 0 := fun y ↦ by
    set L : ℝ := Real.log (p.map f y).toReal
    calc
      Real.negMulLog (p.map f y).toReal
        = -(p.map f y).toReal * L := rfl
      _ = -(∑ x : α, if f x = y then (p x).toReal else 0) * L := by
            rw [pmf_map_apply_toReal p f y]
      _ = ∑ x : α, -(if f x = y then (p x).toReal else 0) * L := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : α, if f x = y then -(p x).toReal * Real.log (p.map f (f x)).toReal else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by by_cases h : f x = y <;> simp [h, L]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private lemma pmf_conditional_subadd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : PMF (A × B × C)) :
    pmfShannonEntropyReal p + pmfShannonEntropyReal (p.map fun z ↦ z.2.2) ≤
      pmfShannonEntropyReal (p.map fun z ↦ (z.1, z.2.2)) +
        pmfShannonEntropyReal (p.map fun z ↦ (z.2.1, z.2.2)) := by
  classical
  let fAC : A × B × C → A × C := fun z ↦ (z.1, z.2.2)
  let fBC : A × B × C → B × C := fun z ↦ (z.2.1, z.2.2)
  let fC : A × B × C → C := fun z ↦ z.2.2
  let qAC : A × C → ℝ := fun y ↦ (p.map fAC y).toReal
  let qBC : B × C → ℝ := fun y ↦ (p.map fBC y).toReal
  let qC : C → ℝ := fun c ↦ (p.map fC c).toReal
  have hqAC_sum : ∀ (a : A) (c : C), qAC (a, c) = ∑ b : B, (p (a, b, c)).toReal := fun a c ↦ by
    dsimp only [qAC]; rw [pmf_map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp_rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single c] <;> simp +contextual [fAC]
    · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [fAC, hne]
    · simp
  have hqBC_sum : ∀ (b : B) (c : C), qBC (b, c) = ∑ a : A, (p (a, b, c)).toReal := fun b c ↦ by
    dsimp only [qBC]; rw [pmf_map_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (b, c)] <;> simp +contextual [fBC]
  have hqC_sum : ∀ c : C, qC c = ∑ a : A, ∑ b : B, (p (a, b, c)).toReal := fun c ↦ by
    dsimp only [qC]; rw [pmf_map_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single c] <;> simp +contextual [fC]
  have hpos_marginals : ∀ {a : A} {b : B} {c : C}, 0 < (p (a, b, c)).toReal →
      0 < qAC (a, c) ∧ 0 < qBC (b, c) ∧ 0 < qC c := fun {a b c} hp_pos ↦ by
    have hAC : 0 < qAC (a, c) := by
      rw [hqAC_sum]; exact hp_pos.trans_le (Finset.single_le_sum
        (f := fun b' ↦ (p (a, b', c)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ b))
    have hBC : 0 < qBC (b, c) := by
      rw [hqBC_sum]; exact hp_pos.trans_le (Finset.single_le_sum
        (f := fun a' ↦ (p (a', b, c)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a))
    have hC : 0 < qC c := by
      rw [hqC_sum]
      have hb : 0 < ∑ b' : B, (p (a, b', c)).toReal := hqAC_sum a c ▸ hAC
      exact hb.trans_le (Finset.single_le_sum
        (f := fun a' ↦ ∑ b' : B, (p (a', b', c)).toReal)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a))
    exact ⟨hAC, hBC, hC⟩
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_eq_sum p fC,
    pmfShannonEntropyReal_map_eq_sum p fAC, pmfShannonEntropyReal_map_eq_sum p fBC]
  have hdiff :
      (∑ z : A × B × C, -(p z).toReal * Real.log (qAC (fAC z)) +
        ∑ z : A × B × C, -(p z).toReal * Real.log (qBC (fBC z))) -
      (∑ z : A × B × C, Real.negMulLog (p z).toReal +
        ∑ z : A × B × C, -(p z).toReal * Real.log (qC (fC z))) =
      ∑ z : A × B × C,
        ((p z).toReal * Real.log ((p z).toReal * qC (fC z) / (qAC (fAC z) * qBC (fBC z)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p (a, b, c))) with hp0 | hp_pos
    · simp [← hp0]
    · obtain ⟨hAC_pos, hBC_pos, hC_pos⟩ := hpos_marginals hp_pos
      dsimp only [fAC, fBC, fC]
      rw [Real.negMulLog,
        Real.log_div (mul_pos hp_pos hC_pos).ne' (mul_pos hAC_pos hBC_pos).ne',
        Real.log_mul hp_pos.ne' hC_pos.ne', Real.log_mul hAC_pos.ne' hBC_pos.ne']; ring
  have hpoint : ∀ z : A × B × C,
      (p z).toReal -
        (if qC (fC z) = 0 then 0 else qAC (fAC z) * qBC (fBC z) / qC (fC z)) ≤
      (p z).toReal * Real.log ((p z).toReal * qC (fC z) / (qAC (fAC z) * qBC (fBC z))) := by
    rintro ⟨a, b, c⟩; dsimp only [fAC, fBC, fC]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p (a, b, c))) with hp0 | hp_pos
    · rw [← hp0]; simp only [zero_sub, zero_mul, neg_nonpos]
      split_ifs with hC0
      · exact le_rfl
      · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    · obtain ⟨hAC_pos, hBC_pos, hC_pos⟩ := hpos_marginals hp_pos
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hC_pos.ne' h)]
      let r : ℝ := qAC (a, c) * qBC (b, c) / ((p (a, b, c)).toReal * qC c)
      have hr_pos : 0 < r := div_pos (mul_pos hAC_pos hBC_pos) (mul_pos hp_pos hC_pos)
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) hp_pos.le
      have hinv : Real.log ((p (a, b, c)).toReal * qC c / (qAC (a, c) * qBC (b, c))) =
          -Real.log r := by
        rw [show (p (a, b, c)).toReal * qC c / (qAC (a, c) * qBC (b, c)) = r⁻¹ by
          dsimp only [r]; rw [inv_div], Real.log_inv]
      have hprod : (p (a, b, c)).toReal * (r - 1) =
          qAC (a, c) * qBC (b, c) / qC c - (p (a, b, c)).toReal := by
        dsimp only [r]; field_simp [hp_pos.ne', hC_pos.ne']
      rw [hinv]; linarith
  have hsum_zero :
      ∑ z : A × B × C,
        ((p z).toReal -
          (if qC (fC z) = 0 then 0 else qAC (fAC z) * qBC (fBC z) / qC (fC z))) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_toReal_eq_one]
    suffices h1 : (∑ z : A × B × C,
        if qC (fC z) = 0 then 0 else qAC (fAC z) * qBC (fBC z) / qC (fC z)) = 1 by linarith
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; dsimp only [fAC, fBC, fC]
    have hcomm : (∑ a : A, ∑ b : B, ∑ c : C,
        if qC c = 0 then 0 else qAC (a, c) * qBC (b, c) / qC c) =
        ∑ c : C, ∑ a : A, ∑ b : B,
          if qC c = 0 then 0 else qAC (a, c) * qBC (b, c) / qC c := by
      have h1 : ∀ a : A,
          (∑ b : B, ∑ c : C, if qC c = 0 then 0 else qAC (a, c) * qBC (b, c) / qC c) =
          ∑ c : C, ∑ b : B, if qC c = 0 then 0 else qAC (a, c) * qBC (b, c) / qC c :=
        fun _ ↦ Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [hcomm]
    have hfiber : ∀ c : C,
        (∑ a : A, ∑ b : B, if qC c = 0 then 0 else qAC (a, c) * qBC (b, c) / qC c) = qC c := by
      intro c; by_cases hC0 : qC c = 0
      · simp [hC0]
      · simp_rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hC0 h)]
        have hfac : (∑ a : A, ∑ b : B, qAC (a, c) * qBC (b, c) / qC c) =
            ((∑ a : A, qAC (a, c)) * (∑ b : B, qBC (b, c))) / qC c := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsumA : ∑ a : A, qAC (a, c) = qC c := by
          rw [hqC_sum c]; exact Finset.sum_congr rfl fun a _ ↦ hqAC_sum a c
        have hsumB : ∑ b : B, qBC (b, c) = qC c := by
          rw [hqC_sum c, Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ hqBC_sum b c
        rw [hfac, hsumA, hsumB, mul_div_cancel_right₀ _ hC0]
    simp_rw [hfiber]; exact (p.map fC).sum_toReal_eq_one
  have hle := hsum_zero.symm.trans_le (Finset.sum_le_sum fun z _ ↦ hpoint z)
  dsimp only [qAC, qBC, qC] at hdiff hle; linarith

private def unionSplitEquiv {I : Type*} [DecidableEq I] {X : I → Type*} (S T : Finset I) :
    (∀ i : ↥(S ∪ T), X i) ≃
      (∀ i : ↥(S \ T), X i) × (∀ i : ↥(T \ S), X i) × (∀ i : ↥(S ∩ T), X i) where
  toFun f := (fun i ↦ f ⟨i.val, Finset.mem_union_left T (Finset.mem_sdiff.mp i.property).1⟩,
    fun i ↦ f ⟨i.val, Finset.mem_union_right S (Finset.mem_sdiff.mp i.property).1⟩,
    fun i ↦ f ⟨i.val, Finset.mem_union_left T (Finset.mem_inter.mp i.property).1⟩)
  invFun x i := if hS : i.val ∈ S then
      if hT : i.val ∈ T then x.2.2 ⟨i.val, Finset.mem_inter.mpr ⟨hS, hT⟩⟩
      else x.1 ⟨i.val, Finset.mem_sdiff.mpr ⟨hS, hT⟩⟩
    else x.2.1 ⟨i.val, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp i.property).resolve_left hS, hS⟩⟩
  left_inv f := by ext ⟨i, _⟩; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
  right_inv := fun ⟨_, _, _⟩ ↦ by
    ext1
    · ext ⟨i, hi⟩; obtain ⟨hS, hT⟩ := Finset.mem_sdiff.mp hi; simp [hS, hT]
    · ext1 <;> [ (ext ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]);
        (ext ⟨i, hi⟩; obtain ⟨hS, hT⟩ := Finset.mem_inter.mp hi; simp [hS, hT]) ]

private def sdiffInterEquiv {I : Type*} [DecidableEq I] {X : I → Type*} (S T : Finset I) :
    (∀ i : ↥S, X i) ≃ (∀ i : ↥(S \ T), X i) × (∀ i : ↥(S ∩ T), X i) where
  toFun f := (fun i ↦ f ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩,
    fun i ↦ f ⟨i.val, (Finset.mem_inter.mp i.property).1⟩)
  invFun x i := if hT : i.val ∈ T then x.2 ⟨i.val, Finset.mem_inter.mpr ⟨i.property, hT⟩⟩
    else x.1 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hT⟩⟩
  left_inv f := by ext ⟨i, _⟩; by_cases hT : i ∈ T <;> simp [hT]
  right_inv := fun ⟨_, _⟩ ↦ by
    ext1 <;> [ (ext ⟨i, hi⟩; simp [(Finset.mem_sdiff.mp hi).2]);
      (ext ⟨i, hi⟩; simp [(Finset.mem_inter.mp hi).2]) ]

/-- **Submodularity of subset joint Shannon entropy** (strong subadditivity on coordinate subsets):
`h_μ(S ∪ T) + h_μ(S ∩ T) ≤ h_μ(S) + h_μ(T)`. -/
theorem subsetEntropyReal_submodular {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (S T : Finset I) :
    subsetEntropyReal μ (S ∪ T) + subsetEntropyReal μ (S ∩ T) ≤
      subsetEntropyReal μ S + subsetEntropyReal μ T := by
  simp only [subsetEntropyReal_eq_shannonEntropyReal]
  let ν : Measure (∀ i : ↥(S ∪ T), X i) := μ.map (S ∪ T).restrict
  let r : PMF (∀ i : ↥(S ∪ T), X i) := ν.toPMF
  have hr_meas : r.toMeasure = μ.map (S ∪ T).restrict := ν.toPMF_toMeasure
  have hmap_sub : ∀ {U : Finset I} (hU : U ⊆ S ∪ T),
      shannonEntropyReal (μ.map U.restrict) =
        pmfShannonEntropyReal (r.map (Finset.restrict₂ (π := X) hU)) := by
    intro U hU
    have hcomp : (U.restrict : (∀ i : I, X i) → (∀ i : U, X i)) =
        Finset.restrict₂ (π := X) hU ∘ (S ∪ T).restrict := rfl
    rw [hcomp, ← Measure.map_map (measurable_finset_restrict₂ hU) (measurable_finset_restrict _),
      ← hr_meas, PMF.toMeasure_map _ r (measurable_finset_restrict₂ hU),
      shannonEntropyReal_toMeasure]
  rw [show shannonEntropyReal (μ.map (S ∪ T).restrict) = pmfShannonEntropyReal r by
        rw [← hr_meas, shannonEntropyReal_toMeasure],
    hmap_sub Finset.inter_subset_union, hmap_sub Finset.subset_union_left,
    hmap_sub Finset.subset_union_right]
  let eU := unionSplitEquiv (X := X) S T
  let p := r.map eU
  have hr_eq : pmfShannonEntropyReal r = pmfShannonEntropyReal p :=
    (pmfShannonEntropyReal_map_of_injective r eU.injective).symm
  have hC_eq : r.map (Finset.restrict₂ (π := X) Finset.inter_subset_union) =
      p.map (fun z ↦ z.2.2) := by simp only [p, PMF.map_comp]; rfl
  have hS_map : (r.map (Finset.restrict₂ (π := X) Finset.subset_union_left)).map
      (sdiffInterEquiv (X := X) S T) = p.map (fun z ↦ (z.1, z.2.2)) := by
    simp only [p, PMF.map_comp]; rfl
  have hS_eq : pmfShannonEntropyReal (r.map (Finset.restrict₂ (π := X) Finset.subset_union_left)) =
      pmfShannonEntropyReal (p.map fun z ↦ (z.1, z.2.2)) := by
    rw [← hS_map]
    exact (pmfShannonEntropyReal_map_of_injective _ (sdiffInterEquiv (X := X) S T).injective).symm
  let eT : (∀ i : ↥T, X i) ≃ (∀ i : ↥(T \ S), X i) × (∀ i : ↥(S ∩ T), X i) :=
    (sdiffInterEquiv (X := X) T S).trans
      (Equiv.prodCongr (Equiv.refl _)
        { toFun := fun f i ↦ f ⟨i.val, Finset.inter_comm S T ▸ i.property⟩
          invFun := fun f i ↦ f ⟨i.val, Finset.inter_comm T S ▸ i.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
  have hT_map : (r.map (Finset.restrict₂ (π := X) Finset.subset_union_right)).map eT =
      p.map (fun z ↦ (z.2.1, z.2.2)) := by
    simp only [p, PMF.map_comp]
    refine congrArg (fun g ↦ r.map g) (funext fun f ↦ ?_)
    ext1 <;> rfl
  have hT_eq : pmfShannonEntropyReal (r.map (Finset.restrict₂ (π := X) Finset.subset_union_right)) =
      pmfShannonEntropyReal (p.map fun z ↦ (z.2.1, z.2.2)) := by
    rw [← hT_map]; exact (pmfShannonEntropyReal_map_of_injective _ eT.injective).symm
  rw [hr_eq, hC_eq, hS_eq, hT_eq]
  exact pmf_conditional_subadd p

/-- **Fujishige's Entropic Polymatroid Theorem**: for any family `(X i)_{i ∈ I}` of finite
measurable singleton spaces and any probability measure `μ` on `∀ i : I, X i`, `subsetEntropyReal μ`
is a polymatroid rank function on `I`. -/
theorem isPolymatroidRank_subsetEntropyReal {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] :
    IsPolymatroidRank (subsetEntropyReal μ) :=
  ⟨subsetEntropyReal_empty μ, fun _ _ hST ↦ subsetEntropyReal_mono μ hST,
    subsetEntropyReal_submodular μ⟩

private lemma subsetEntropyRVReal_eq_filter {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    (hU : ∀ i, AEMeasurable (U i) P) {W A : Finset I} (hAW : A ⊆ W) :
    subsetEntropyRVReal U P A = subsetEntropyReal (P.map fun ω (i : ↥W) ↦ U i.val ω)
      (Finset.univ.filter fun i : ↥W ↦ i.val ∈ A) := by
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal, subsetEntropyReal_eq_shannonEntropyReal,
    shannonEntropyRVReal_def]
  let AF : Finset ↥W := Finset.univ.filter fun i : ↥W ↦ i.val ∈ A
  let e : (∀ j : ↥AF, X j.val.val) ≃ᵐ (∀ i : ↥A, X i.val) :=
    ⟨⟨fun f i ↦ f ⟨⟨i.val, hAW i.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩,
      fun g j ↦ g ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  rw [← shannonEntropyReal_map_equiv e ((P.map fun ω (i : ↥W) ↦ U i.val ω).map AF.restrict),
    AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (measurable_finset_restrict AF).aemeasurable,
    AEMeasurable.map_map_of_aemeasurable
      (e.measurable.comp (measurable_finset_restrict AF)).aemeasurable
      (AEMeasurable.of_eval fun i : ↥W ↦ hU i.val)]; rfl

/-- Random-variable form of Fujishige's entropic polymatroid theorem for a family of
a.e.-measurable random variables `U : ∀ i : I, Ω → X i` on a probability space `(Ω, P)`. -/
theorem isPolymatroidRank_subsetEntropyRVReal {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) :
    IsPolymatroidRank (subsetEntropyRVReal U P) := by
  refine ⟨subsetEntropyRVReal_empty U P, fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · rw [subsetEntropyRVReal_eq_filter hU hST, subsetEntropyRVReal_eq_filter hU Finset.Subset.rfl]
    exact subsetEntropyReal_mono _ fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hST (Finset.mem_filter.mp hi).2⟩
  · let W : Finset I := S ∪ T
    rw [subsetEntropyRVReal_eq_filter hU (W := W) Finset.Subset.rfl,
      subsetEntropyRVReal_eq_filter hU (W := W) Finset.inter_subset_union,
      subsetEntropyRVReal_eq_filter hU (W := W) Finset.subset_union_left,
      subsetEntropyRVReal_eq_filter hU (W := W) Finset.subset_union_right,
      show (Finset.univ.filter fun i : ↥W ↦ i.val ∈ W) =
        (Finset.univ.filter fun i : ↥W ↦ i.val ∈ S) ∪ (Finset.univ.filter fun i : ↥W ↦ i.val ∈ T) by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ Finset.mem_union.mp h, fun h ↦ Finset.mem_union.mpr h⟩,
      show (Finset.univ.filter fun i : ↥W ↦ i.val ∈ S ∩ T) =
        (Finset.univ.filter fun i : ↥W ↦ i.val ∈ S) ∩ (Finset.univ.filter fun i : ↥W ↦ i.val ∈ T) by
        ext i; simp [Finset.mem_inter]]
    exact subsetEntropyReal_submodular _ _ _

end SubsetEntropy
/-! ### Shearer's fractional covering inequality and Han's subset-average monotonicity -/

section ShearerAndHan
/-- **Abstract Shearer's Fractional Covering Inequality**: if `f` is a polymatroid rank function on
a finite index type `I`, `(S a)_{a ∈ s}` is a finite family of subsets with nonnegative weights
`w a ≥ 0`, and every element `i : I` has fractional coverage `∑_{a ∈ s : i ∈ S a} w a ≥ k`, then
`k * f Finset.univ ≤ ∑ a ∈ s, w a * f (S a)`. -/
theorem IsPolymatroidRank.mul_univ_le_sum_mul {I α : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (s : Finset α) (S : α → Finset I)
    {w : α → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) {k : ℝ}
    (hcov : ∀ i : I, k ≤ ∑ a ∈ s with i ∈ S a, w a) :
    k * f Finset.univ ≤ ∑ a ∈ s, w a * f (S a) := by
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let P : Fin n → Finset I := fun r ↦ (Finset.univ.filter (· ≤ r)).image e
  let Q : Fin n → Finset I := fun r ↦ (Finset.univ.filter (· < r)).image e
  have hPQ : ∀ r : Fin n, P r = insert (e r) (Q r) := fun r ↦ by
    have hins : Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r)) := by
      ext j; simp [le_iff_eq_or_lt]
    dsimp only [P, Q]; rw [hins, Finset.image_insert]
  have himg_univ : Finset.univ.image (e : Fin n → I) = Finset.univ := by ext i; simp
  have hU_bound : ∀ U : Finset I,
      ∑ r : Fin n, (if e r ∈ U then f (P r) - f (Q r) else 0) ≤ f U := fun U ↦ by
    have htele := fin_sum_prefix_sub (fun A ↦ f (U ∩ A)) e
    rw [himg_univ, Finset.inter_univ, Finset.inter_empty, hf.map_empty, sub_zero] at htele
    rw [htele]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    change (if e r ∈ U then f (P r) - f (Q r) else 0) ≤ f (U ∩ P r) - f (U ∩ Q r)
    by_cases hmem : e r ∈ U
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), hPQ r, Finset.inter_insert_of_mem hmem]
      exact hf.insert_sub_le_insert_sub Finset.inter_subset_right (e r)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h), hPQ r,
        Finset.inter_insert_of_notMem hmem, sub_self]
  have hstep_nn : ∀ r : Fin n, 0 ≤ f (P r) - f (Q r) := fun r ↦ by
    rw [hPQ r]; exact sub_nonneg.mpr (hf.mono (Finset.subset_insert _ _))
  calc
    k * f Finset.univ
      = k * ∑ r : Fin n, (f (P r) - f (Q r)) := by
          rw [← hf.eq_sum_fin_insert_sub e, himg_univ]
    _ = ∑ r : Fin n, k * (f (P r) - f (Q r)) := Finset.mul_sum _ _ _
    _ ≤ ∑ r : Fin n, (∑ a ∈ s with e r ∈ S a, w a) * (f (P r) - f (Q r)) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hcov (e r)) (hstep_nn r)
    _ = ∑ a ∈ s, w a * ∑ r : Fin n, (if e r ∈ S a then f (P r) - f (Q r) else 0) := by
          simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases h : e r ∈ S a <;> simp [h]
    _ ≤ ∑ a ∈ s, w a * f (S a) :=
          Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hU_bound (S a)) (hw a ha)

/-- Uniform $k$-cover specialization of abstract Shearer's inequality ($w_a = 1$). -/
theorem IsPolymatroidRank.natCast_mul_univ_le_sum {I α : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (s : Finset α) (S : α → Finset I) {k : ℕ}
    (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ S a).card) :
    (k : ℝ) * f Finset.univ ≤ ∑ a ∈ s, f (S a) := by
  have h := hf.mul_univ_le_sum_mul s S (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (k := (k : ℝ))
    fun i ↦ by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcov i
  simpa using h

/-- **Entropic Shearer's Lemma**: for any probability measure `μ` on a finite product
`∀ i : I, X i` of finite measurable singleton spaces and any fractional $k$-cover `(S a, w a)`,
`k * shannonEntropyReal μ ≤ ∑ a ∈ s, w a * subsetEntropyReal μ (S a)`. -/
theorem mul_shannonEntropyReal_le_sum_subsetEntropyReal {I α : Type*} [DecidableEq I] [Fintype I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ]
    (s : Finset α) (S : α → Finset I) {w : α → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) {k : ℝ}
    (hcov : ∀ i : I, k ≤ ∑ a ∈ s with i ∈ S a, w a) :
    k * shannonEntropyReal μ ≤ ∑ a ∈ s, w a * subsetEntropyReal μ (S a) := by
  rw [← subsetEntropyReal_univ μ]
  exact (isPolymatroidRank_subsetEntropyReal μ).mul_univ_le_sum_mul s S hw hcov

/-- Uniform $k$-cover specialization of entropic Shearer's lemma. -/
theorem natCast_mul_shannonEntropyReal_le_sum_subsetEntropyReal {I α : Type*} [DecidableEq I]
    [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ]
    (s : Finset α) (S : α → Finset I) {k : ℕ}
    (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ S a).card) :
    (k : ℝ) * shannonEntropyReal μ ≤ ∑ a ∈ s, subsetEntropyReal μ (S a) := by
  rw [← subsetEntropyReal_univ μ]
  exact (isPolymatroidRank_subsetEntropyReal μ).natCast_mul_univ_le_sum s S hcov

/-- Leave-one-out polymatroid inequality on an arbitrary finite subset `T : Finset I`:
`(|T| - 1) * f T ≤ ∑ j ∈ T, f (T.erase j)`. -/
theorem IsPolymatroidRank.card_pred_mul_le_sum_erase {I : Type*} [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (T : Finset I) :
    ((T.card - 1 : ℕ) : ℝ) * f T ≤ ∑ j ∈ T, f (T.erase j) := by
  rcases eq_or_ne T ∅ with rfl | hne
  · simp
  · let g : Finset ↥T → ℝ := fun A ↦ f (A.image Subtype.val)
    have hg : IsPolymatroidRank g := hf.subtype T
    have hcov : ∀ i : ↥T, ((T.card - 1 : ℕ) : ℝ) ≤
        ∑ j ∈ (Finset.univ : Finset ↥T) with i ∈ Finset.univ.erase j, (1 : ℝ) := fun i ↦ by
      have hfilt : (Finset.univ.filter fun j : ↥T ↦ i ∈ Finset.univ.erase j) =
          Finset.univ.erase i := by ext j; simp [ne_comm]
      rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    have hsh := hg.mul_univ_le_sum_mul Finset.univ (fun j : ↥T ↦ Finset.univ.erase j)
      (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hcov
    have huniv_img : (Finset.univ : Finset ↥T).image Subtype.val = T := by ext x; simp
    have herase_img : ∀ j : ↥T, (Finset.univ.erase j).image Subtype.val = T.erase j.val :=
        fun j ↦ by
      ext x; simp
    simp only [g, huniv_img, herase_img, one_mul] at hsh
    rwa [Finset.sum_coe_sort T (fun x ↦ f (T.erase x))] at hsh

/-- **Han's inequality (clearing-denominators form)**: for every polymatroid rank function `f` on
`I` and every `k : ℕ`, `k * ∑_{|T| = k + 1} f T ≤ (|I| - k) * ∑_{|S| = k} f S`. -/
theorem IsPolymatroidRank.mul_sum_powersetCard_succ_le {I : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) (k : ℕ) :
    (k : ℝ) * ∑ T ∈ (Finset.univ : Finset I).powersetCard (k + 1), f T ≤
      ((Fintype.card I - k : ℕ) : ℝ) * ∑ S ∈ (Finset.univ : Finset I).powersetCard k, f S := by
  have hstep : (k : ℝ) * ∑ T ∈ (Finset.univ : Finset I).powersetCard (k + 1), f T ≤
      ∑ T ∈ (Finset.univ : Finset I).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    have hcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
    simpa [hcard] using hf.card_pred_mul_le_sum_erase T
  have hdouble :
      (∑ T ∈ (Finset.univ : Finset I).powersetCard (k + 1), ∑ j ∈ T, f (T.erase j)) =
        ((Fintype.card I - k : ℕ) : ℝ) *
          ∑ S ∈ (Finset.univ : Finset I).powersetCard k, f S := by
    rw [Finset.sum_sigma', Finset.mul_sum]
    have h1 : ∀ S ∈ (Finset.univ : Finset I).powersetCard k,
        ((Fintype.card I - k : ℕ) : ℝ) * f S = ∑ _j ∈ Finset.univ \ S, f S := fun S hS ↦ by
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScard,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨T, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, not_false_eq_true, and_true] at hp ⊢
      rw [Finset.card_erase_of_mem hp.2, hp.1, Nat.add_sub_cancel]
    · rintro ⟨T₁, j₁⟩ hp₁ ⟨T₂, j₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq; rcases heq with ⟨hT_eq, rfl⟩
      simp only [Finset.mem_sigma] at hp₁ hp₂
      have hins : insert j₁ (T₁.erase j₁) = insert j₁ (T₂.erase j₁) := congrArg (insert j₁) hT_eq
      rw [Finset.insert_erase hp₁.2, Finset.insert_erase hp₂.2] at hins; subst hins; rfl
    · rintro ⟨S, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_sdiff, Finset.mem_univ] at hq
      refine ⟨⟨insert j S, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
          Finset.card_insert_of_notMem hq.2, hq.1, Finset.mem_insert_self, and_self]
      · ext1; exacts [Finset.erase_insert hq.2, HEq.rfl]
    · rintro ⟨T, j⟩ _; rfl
  exact hstep.trans_eq hdouble

/-- Normalized $k$-subset average $\overline{f}_k = \binom{|I|}{k}^{-1} \sum_{|S| = k} f(S) / k$
of a set function `f : Finset I → ℝ`. -/
def polymatroidSubsetAvg {I : Type*} [Fintype I] (f : Finset I → ℝ) (k : ℕ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset I).powersetCard k, f S / (k : ℝ)) /
    (Nat.choose (Fintype.card I) k : ℝ)

/-- Definitional unfolding of `polymatroidSubsetAvg`. -/
lemma polymatroidSubsetAvg_def {I : Type*} [Fintype I] (f : Finset I → ℝ) (k : ℕ) :
    polymatroidSubsetAvg f k =
      (∑ S ∈ (Finset.univ : Finset I).powersetCard k, f S / (k : ℝ)) /
        (Nat.choose (Fintype.card I) k : ℝ) := rfl

/-- At `k = Fintype.card I`, `polymatroidSubsetAvg f (Fintype.card I) = f univ / |I|`. -/
@[simp, grind =] theorem polymatroidSubsetAvg_card {I : Type*} [Fintype I] (f : Finset I → ℝ) :
    polymatroidSubsetAvg f (Fintype.card I) = f Finset.univ / (Fintype.card I : ℝ) := by
  have hps : (Finset.univ : Finset I).powersetCard (Fintype.card I) = {Finset.univ} := by
    rw [← Finset.card_univ]; exact Finset.powersetCard_self Finset.univ
  simp [polymatroidSubsetAvg_def, hps]

/-- **Han's one-step subset-average monotonicity**: for `1 ≤ k` and `k < Fintype.card I`,
`polymatroidSubsetAvg f (k + 1) ≤ polymatroidSubsetAvg f k`. -/
theorem IsPolymatroidRank.polymatroidSubsetAvg_succ_le {I : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < Fintype.card I) :
    polymatroidSubsetAvg f (k + 1) ≤ polymatroidSubsetAvg f k := by
  set n := Fintype.card I
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hch_k_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
  have hch_k1_pos : (0 : ℝ) < (Nat.choose n (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hbinom : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n k
  have hclear := hf.mul_sum_powersetCard_succ_le k
  rw [polymatroidSubsetAvg_def, polymatroidSubsetAvg_def, ← Finset.sum_div, ← Finset.sum_div,
    div_div, div_div, div_le_div_iff₀ (mul_pos hk1_pos hch_k1_pos) (mul_pos hk_pos hch_k_pos)]
  set A := ∑ T ∈ (Finset.univ : Finset I).powersetCard (k + 1), f T
  set B := ∑ S ∈ (Finset.univ : Finset I).powersetCard k, f S
  calc
    A * ((k : ℝ) * (Nat.choose n k : ℝ))
      = ((k : ℝ) * A) * (Nat.choose n k : ℝ) := by ring
    _ ≤ (((n - k : ℕ) : ℝ) * B) * (Nat.choose n k : ℝ) :=
          mul_le_mul_of_nonneg_right hclear hch_k_pos.le
    _ = B * ((Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
    _ = B * (((k + 1 : ℕ) : ℝ) * (Nat.choose n (k + 1) : ℝ)) := by rw [← hbinom]; ring

/-- **Han's subset-average monotonicity**: for `1 ≤ j ≤ k ≤ Fintype.card I`,
`polymatroidSubsetAvg f k ≤ polymatroidSubsetAvg f j`. -/
theorem IsPolymatroidRank.polymatroidSubsetAvg_anti {I : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hkn : k ≤ Fintype.card I) :
    polymatroidSubsetAvg f k ≤ polymatroidSubsetAvg f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : j + d < Fintype.card I := by omega
    exact (hf.polymatroidSubsetAvg_succ_le (by omega) hlt).trans (ih (by omega) hlt.le)

/-- Leave-one-out polymatroid bound: `(|I| - 1) * f Finset.univ ≤ ∑ i : I, f (univ.erase i)`. -/
theorem IsPolymatroidRank.card_pred_mul_univ_le_sum_erase {I : Type*} [Fintype I] [DecidableEq I]
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) :
    ((Fintype.card I - 1 : ℕ) : ℝ) * f Finset.univ ≤ ∑ i : I, f (Finset.univ.erase i) := by
  simpa using hf.card_pred_mul_le_sum_erase (Finset.univ : Finset I)

/-- **Entropic Han's inequality**: on any finite product `∀ i : I, X i` of finite measurable
singleton spaces (without requiring `[DecidableEq I]`), `polymatroidSubsetAvg (subsetEntropyReal μ)`
is antitone across `1 ≤ j ≤ k ≤ |I|`. -/
theorem subsetEntropyReal_subsetAvg_anti {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hkn : k ≤ Fintype.card I) :
    polymatroidSubsetAvg (subsetEntropyReal μ) k ≤
      polymatroidSubsetAvg (subsetEntropyReal μ) j := by
  classical
  exact (isPolymatroidRank_subsetEntropyReal μ).polymatroidSubsetAvg_anti hj1 hjk hkn

/-- Leave-one-out entropic Han bound: `(|I| - 1) * H_ℝ(μ) ≤ ∑ i : I, h_μ(I \ {i})`. -/
theorem card_pred_mul_shannonEntropyReal_le_sum_subsetEntropyReal_erase {I : Type*} [DecidableEq I]
    [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] :
    ((Fintype.card I - 1 : ℕ) : ℝ) * shannonEntropyReal μ ≤
      ∑ i : I, subsetEntropyReal μ (Finset.univ.erase i) := by
  rw [← subsetEntropyReal_univ μ]
  exact (isPolymatroidRank_subsetEntropyReal μ).card_pred_mul_univ_le_sum_erase

end ShearerAndHan
/-! ### Fractional and classical Loomis–Whitney combinatorial projection inequalities -/

section LoomisWhitney
/-- **Fractional Loomis–Whitney Projection Inequality** (`Finset` form, on arbitrary coordinate
types without requiring `[∀ i, Fintype (X i)]`): for any finite subset `A : Finset (∀ i : I, X i)`,
any family `(S a)_{a ∈ s}` of coordinate subsets, and nonnegative weights `w a ≥ 0` covering every
coordinate to total weight at least `k > 0`,
`(|A| : ℝ) ^ k ≤ ∏ a ∈ s, (|π_{S a}(A)| : ℝ) ^ (w a)`. -/
theorem card_rpow_le_prod_card_image_restrict_rpow {I α : Type*} [Finite I] [DecidableEq I]
    {X : I → Type*} [∀ i, DecidableEq (X i)] (A : Finset (∀ i : I, X i)) (s : Finset α)
    (S : α → Finset I) {w : α → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) {k : ℝ} (hk : 0 < k)
    (hcov : ∀ i : I, k ≤ ∑ a ∈ s with i ∈ S a, w a) :
    (A.card : ℝ) ^ k ≤ ∏ a ∈ s, ((A.image (S a).restrict).card : ℝ) ^ w a := by
  let _ : Fintype I := Fintype.ofFinite I
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [Finset.card_empty, Nat.cast_zero, Real.zero_rpow hk.ne']
    exact Finset.prod_nonneg fun a _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  · have _ : Nonempty ↥A := hAne.coe_sort
    let Y : I → Type _ := fun i ↦ ↥(A.image fun x ↦ x i)
    let _ : ∀ i, MeasurableSpace (Y i) := fun _ ↦ ⊤
    have _ : ∀ i, MeasurableSingletonClass (Y i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
    let g : ↥A → ∀ i : I, Y i := fun x i ↦ ⟨x.val i, Finset.mem_image_of_mem _ x.property⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext <| funext fun i ↦
      congrArg Subtype.val (congrFun h i)
    let uA : PMF ↥A := PMF.uniformFintype ↥A
    let p : PMF (∀ i : I, Y i) := uA.map g
    let μ : Measure (∀ i : I, Y i) := p.toMeasure
    have hH_univ : shannonEntropyReal μ = Real.log A.card := by
      rw [shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective uA hg_inj,
        (pmfShannonEntropyReal_eq_log_card_iff uA).mpr rfl, Fintype.card_coe]
    have hH_sub : ∀ a : α,
        subsetEntropyReal μ (S a) ≤ Real.log ((A.image (S a).restrict).card) := fun a ↦ by
      have hmap_p : μ.map (S a).restrict = (p.map (S a).restrict).toMeasure :=
        PMF.toMeasure_map (S a).restrict p (measurable_finset_restrict (S a))
      rw [subsetEntropyReal_eq_shannonEntropyReal, hmap_p, shannonEntropyReal_toMeasure,
        PMF.map_comp]
      let projA : ↥A → ↥(A.image (S a).restrict) :=
        fun x ↦ ⟨(S a).restrict x.val, Finset.mem_image_of_mem _ x.property⟩
      let embA : ↥(A.image (S a).restrict) → ∀ i : S a, Y i := fun y i ↦
        ⟨y.val i, by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
          rw [← hxy]; exact Finset.mem_image_of_mem _ hx⟩
      have hemb_inj : Function.Injective embA := fun y₁ y₂ h ↦ Subtype.ext <| funext fun i ↦
        congrArg Subtype.val (congrFun h i)
      have hcomp_eq : (S a).restrict ∘ g = embA ∘ projA := rfl
      rw [hcomp_eq, ← PMF.map_comp, pmfShannonEntropyReal_map_of_injective _ hemb_inj]
      simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card (uA.map projA)
    have hsh := mul_shannonEntropyReal_le_sum_subsetEntropyReal μ s S hw hcov
    have hlog_le : k * Real.log A.card ≤
        ∑ a ∈ s, w a * Real.log ((A.image (S a).restrict).card) :=
      hH_univ ▸ hsh.trans
        (Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hH_sub a) (hw a ha))
    have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [mul_comm k, ← Real.rpow_def_of_pos hA_pos, Real.exp_sum] at hexp
    refine hexp.trans_eq (Finset.prod_congr rfl fun a _ ↦ ?_)
    have hproj_pos : (0 : ℝ) < (A.image (S a).restrict).card :=
      Nat.cast_pos.mpr (hAne.image _).card_pos
    rw [mul_comm (w a), ← Real.rpow_def_of_pos hproj_pos]

/-- **Set-cardinality Fractional Loomis–Whitney Inequality** (`Set.ncard` form, requiring zero
`DecidableEq (X i)` assumptions on the coordinate spaces): for any finite set
`A : Set (∀ i : I, X i)` (`A.Finite`) and fractional $k$-cover `(S a, w a)` with `0 < k`,
`(A.ncard : ℝ) ^ k ≤ ∏ a ∈ s, (((S a).restrict '' A).ncard : ℝ) ^ (w a)`. -/
theorem ncard_rpow_le_prod_ncard_image_restrict_rpow {I α : Type*} [Finite I] [DecidableEq I]
    {X : I → Type*} {A : Set (∀ i : I, X i)} (hA : A.Finite) (s : Finset α)
    (S : α → Finset I) {w : α → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) {k : ℝ} (hk : 0 < k)
    (hcov : ∀ i : I, k ≤ ∑ a ∈ s with i ∈ S a, w a) :
    (A.ncard : ℝ) ^ k ≤ ∏ a ∈ s, (((S a).restrict '' A).ncard : ℝ) ^ w a := by
  classical
  let Afin : Finset (∀ i : I, X i) := hA.toFinset
  have hcardImg : ∀ a : α, ((S a).restrict '' A).ncard = (Afin.image (S a).restrict).card :=
    fun a ↦ by rw [Set.ncard_eq_toFinset_card _ (hA.image _)]; congr 1; ext y; simp [Afin]
  rw [Set.ncard_eq_toFinset_card A hA]; simp_rw [hcardImg]
  exact card_rpow_le_prod_card_image_restrict_rpow Afin s S hw hk hcov

/-- **Classical Loomis–Whitney Projection Inequality**: for any finite index set `I` of cardinality
`2 ≤ Fintype.card I` and any finite set `A : Finset (∀ i : I, X i)`,
`A.card ^ (Fintype.card I - 1) ≤ ∏ i : I, (A.image (Finset.univ.erase i).restrict).card`. -/
theorem card_pow_pred_le_prod_card_image_erase {I : Type*} [Fintype I] [DecidableEq I]
    (hI : 2 ≤ Fintype.card I) {X : I → Type*} [∀ i, DecidableEq (X i)]
    (A : Finset (∀ i : I, X i)) :
    A.card ^ (Fintype.card I - 1) ≤
      ∏ i : I, (A.image (Finset.univ.erase i).restrict).card := by
  have hk_pos : (0 : ℝ) < ((Fintype.card I - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card I - 1)
  have hcov : ∀ i : I, ((Fintype.card I - 1 : ℕ) : ℝ) ≤
      ∑ j ∈ (Finset.univ : Finset I) with i ∈ Finset.univ.erase j, (1 : ℝ) := fun i ↦ by
    have hfilt : (Finset.univ.filter fun j : I ↦ i ∈ Finset.univ.erase j) =
        Finset.univ.erase i := by ext j; simp [ne_comm]
    rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hreal := card_rpow_le_prod_card_image_restrict_rpow A Finset.univ
    (fun j : I ↦ Finset.univ.erase j) (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hk_pos hcov
  simp only [Real.rpow_natCast, Real.rpow_one] at hreal
  exact_mod_cast hreal

end LoomisWhitney
/-! ### Non-vacuity, separation, and sharpness witnesses on `[Nontrivial]` carriers -/

section Witnesses
/-- Positive witness for `IsPolymatroidRank`: the subset entropy profile of the uniform law on
`Fin 3 → Bool` is a polymatroid rank function with full rank `3 * log 2 > 0`. -/
theorem exists_fin_three_bool_isPolymatroidRank_pos :
    ∃ f : Finset (Fin 3) → ℝ, IsPolymatroidRank f ∧ 0 < f Finset.univ := by
  let μ : Measure (Fin 3 → Bool) := (PMF.uniformFintype (Fin 3 → Bool)).toMeasure
  refine ⟨subsetEntropyReal μ, isPolymatroidRank_subsetEntropyReal μ, ?_⟩
  rw [subsetEntropyReal_univ, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
  exact Real.log_pos (by simp)

/-- Negative witness for `IsPolymatroidRank`: on `Fin 2`, `f S = if S.card = 2 then 3 else S.card`
satisfies `f ∅ = 0` and `Monotone f`, yet fails `IsPolymatroidRank` by violating submodularity. -/
theorem exists_fin_two_monotone_not_isPolymatroidRank :
    ∃ f : Finset (Fin 2) → ℝ, f ∅ = 0 ∧ Monotone f ∧ ¬ IsPolymatroidRank f := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S.card = 2 then 3 else S.card
  refine ⟨f, by simp [f], fun A B hAB ↦ ?_, fun hf ↦ ?_⟩
  · have hle := Finset.card_le_card hAB
    have hB2 : B.card ≤ 2 := (Finset.card_le_univ B).trans_eq (Fintype.card_fin 2)
    dsimp only [f]
    by_cases hA : A.card = 2
    · have hB : B.card = 2 := by omega
      simp [hA, hB]
    · by_cases hB : B.card = 2
      · simp only [hA, hB, ↓reduceIte]
        have : (A.card : ℝ) ≤ 1 := by exact_mod_cast (show A.card ≤ 1 by omega)
        linarith
      · simp only [hA, hB, ↓reduceIte]; exact_mod_cast hle
  · have hsub := hf.submodular {0} {1}
    have hunion : ({0} ∪ {1} : Finset (Fin 2)).card = 2 := by decide
    have hinter : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
    simp only [f, hunion, hinter, Finset.card_empty, Finset.card_singleton] at hsub
    norm_num at hsub

/-- Cartesian-box attainment witness for Loomis–Whitney on `Fin 3 → Bool`: the full cube
`Finset.univ` of cardinality `8` attains exact equality `8 ^ 2 = 64 = 4 * 4 * 4`. -/
theorem exists_fin_three_bool_loomis_whitney_eq :
    ∃ A : Finset (Fin 3 → Bool), A.Nonempty ∧
      A.card ^ (Fintype.card (Fin 3) - 1) =
        ∏ i : Fin 3, (A.image (Finset.univ.erase i).restrict).card := by
  refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
  have hproj : ∀ i : Fin 3,
      ((Finset.univ : Finset (Fin 3 → Bool)).image (Finset.univ.erase i).restrict) =
        Finset.univ := fun i ↦ by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    refine ⟨fun j ↦ if hj : j ∈ Finset.univ.erase i then y ⟨j, hj⟩ else false, ?_⟩
    ext ⟨j, hj⟩; simp [hj]
  have hcard : ∀ i : Fin 3,
      ((Finset.univ : Finset (Fin 3 → Bool)).image (Finset.univ.erase i).restrict).card = 4 :=
    fun i ↦ by rw [hproj i]; fin_cases i <;> decide
  simp only [hcard, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin,
    Finset.prod_const]; norm_num

/-- Strictness witness for Loomis–Whitney on `Fin 3 → Bool`: the 2-element diagonal
`{fun _ ↦ false, fun _ ↦ true}` satisfies strict inequality `2 ^ 2 = 4 < 8 = 2 * 2 * 2`. -/
theorem exists_fin_three_bool_loomis_whitney_strict :
    ∃ A : Finset (Fin 3 → Bool),
      A.card ^ (Fintype.card (Fin 3) - 1) <
        ∏ i : Fin 3, (A.image (Finset.univ.erase i).restrict).card := by
  let c₀ : Fin 3 → Bool := fun _ ↦ false
  let c₁ : Fin 3 → Bool := fun _ ↦ true
  let A : Finset (Fin 3 → Bool) := {c₀, c₁}
  have hc_ne : c₀ ≠ c₁ := fun h ↦ by have := congrFun h 0; simp [c₀, c₁] at this
  have hA_card : A.card = 2 := Finset.card_pair hc_ne
  have hproj_card : ∀ i : Fin 3, (A.image (Finset.univ.erase i).restrict).card = 2 := fun i ↦ by
    rw [show A.image (Finset.univ.erase i).restrict =
      {(Finset.univ.erase i).restrict c₀, (Finset.univ.erase i).restrict c₁} by simp [A]]
    refine Finset.card_pair fun h ↦ ?_
    let j : Fin 3 := if i = 0 then 1 else 0
    have hji : j ∈ Finset.univ.erase i := by dsimp [j]; fin_cases i <;> decide
    have hj_eq := congrFun h ⟨j, hji⟩; simp [c₀, c₁] at hj_eq
  refine ⟨A, ?_⟩
  simp only [hA_card, hproj_card, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  norm_num

end Witnesses

end InformationTheory

end
