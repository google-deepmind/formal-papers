/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionalEquation.ConeHom

/-!
# Maksa's Special Associativity Equation on Positive Cones

This module develops the functional-equation theory of the **left-right associativity equation**
$$A(u + v, w) = A(u, v + w)$$
on cones and subsets of `ι → ℝ`, focusing on Maksa's reduction theorem on the open positive orthant
`Real.openPosOrthant ι` (for an arbitrary index type `ι`) and its application to symmetric
functions satisfying the swap-add identity `H(x, y + z) = H(y, x + z)`.

Without any regularity or finiteness hypotheses, every solution `A` of left-right associativity on
`Real.openPosOrthant ι` factors through the sum `u + v` via the diagonal profile
`Real.assocSumProfile A s = A (s / 2) (s / 2)`. When `Function.uncurry A` is continuous on
`Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι`, the resulting profile `Real.assocSumProfile A`
is continuous on `Real.openPosOrthant ι`.

## Main declarations

- `Real.IsLeftRightAssocOn`, `Real.isLeftRightAssocOn_def`, `Real.isLeftRightAssocOn_iff`,
  `Real.isLeftRightAssocOn_congr`, `Real.isLeftRightAssocOn_openPosOrthant_congr`,
  `Real.isLeftRightAssocOn_comp_add`, `Real.not_isLeftRightAssocOn_fst_openPosOrthant`:
  left-right associativity predicate, congruence and sum-composition API, and first-coordinate
  negative witness.
- `Real.assocSumProfile`, `Real.assocSumProfile_def`, `Real.assocSumProfile_apply`,
  `Real.assocSumProfile_comp_add`, `Real.continuousOn_assocSumProfile`:
  the diagonal sum profile `s ↦ A (s / 2) (s / 2)` and its continuity on `Real.openPosOrthant ι`.
- `Real.eq_assocSumProfile_of_isLeftRightAssocOn_openPosOrthant`,
  `Real.exists_eq_add_of_isLeftRightAssocOn_openPosOrthant`,
  `Real.isLeftRightAssocOn_openPosOrthant_iff_exists_eq_add`,
  `Real.exists_continuousOn_eq_add_of_isLeftRightAssocOn_openPosOrthant`:
  Maksa's special associativity theorem on `Real.openPosOrthant ι` (for arbitrary `ι`) and its
  continuous refinement.
- `Real.isLeftRightAssocOn_of_symm_of_swap_add`,
  `Real.exists_eq_add_of_symm_of_swap_add_openPosOrthant`,
  `Real.exists_continuousOn_eq_add_of_symm_of_swap_add_openPosOrthant`:
  reduction of the symmetric swap-add equation `H x (y + z) = H y (x + z)` to left-right
  associativity and sum factorization on `Real.openPosOrthant ι`.
- `Real.exists_isLeftRightAssocOn_not_eq_middle`:
  sharpness witness refuting the middle-variable variant `A (u + v) v = A u (v + w)`.

## References

* Eszter Gselmann, *On the modified entropy equation*, arXiv:1307.0655 (2013) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

open Set

namespace Real

section LeftRightAssoc

/-- A two-variable map `A : (ι → ℝ) → (ι → ℝ) → ℝ` satisfies the **left-right associativity**
equation on `I` if `A (u + v) w = A u (v + w)` for all `u, v, w ∈ I`. -/
def IsLeftRightAssocOn {ι : Type*} (I : Set (ι → ℝ)) (A : (ι → ℝ) → (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃u v w : ι → ℝ⦄, u ∈ I → v ∈ I → w ∈ I → A (u + v) w = A u (v + w)

/-- Definitional equality for `Real.IsLeftRightAssocOn`. -/
theorem isLeftRightAssocOn_def {ι : Type*} (I : Set (ι → ℝ)) (A : (ι → ℝ) → (ι → ℝ) → ℝ) :
    IsLeftRightAssocOn I A =
      ∀ ⦃u v w : ι → ℝ⦄, u ∈ I → v ∈ I → w ∈ I → A (u + v) w = A u (v + w) := rfl

/-- Characterization of `Real.IsLeftRightAssocOn` by the left-right associativity equation. -/
@[simp, grind =]
theorem isLeftRightAssocOn_iff {ι : Type*} {I : Set (ι → ℝ)} {A : (ι → ℝ) → (ι → ℝ) → ℝ} :
    IsLeftRightAssocOn I A ↔
      ∀ ⦃u v w : ι → ℝ⦄, u ∈ I → v ∈ I → w ∈ I → A (u + v) w = A u (v + w) :=
  Iff.rfl

/-- Congruence for `Real.IsLeftRightAssocOn` under pointwise equality. -/
theorem isLeftRightAssocOn_congr {ι : Type*} {I : Set (ι → ℝ)}
    {A₁ A₂ : (ι → ℝ) → (ι → ℝ) → ℝ} (h : ∀ u v, A₁ u v = A₂ u v) :
    IsLeftRightAssocOn I A₁ ↔ IsLeftRightAssocOn I A₂ := by
  simp only [isLeftRightAssocOn_iff, h]

/-- Congruence for `Real.IsLeftRightAssocOn` on `Real.openPosOrthant ι` under pointwise equality
on `Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι`. -/
theorem isLeftRightAssocOn_openPosOrthant_congr {ι : Type*} {A₁ A₂ : (ι → ℝ) → (ι → ℝ) → ℝ}
    (h : ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, A₁ u v = A₂ u v) :
    IsLeftRightAssocOn (openPosOrthant ι) A₁ ↔ IsLeftRightAssocOn (openPosOrthant ι) A₂ := by
  simp only [isLeftRightAssocOn_iff]
  refine ⟨fun hA u v w hu hv hw ↦ ?_, fun hA u v w hu hv hw ↦ ?_⟩
  · rw [← h _ (add_mem_openPosOrthant hu hv) _ hw, ← h _ hu _ (add_mem_openPosOrthant hv hw)]
    exact hA hu hv hw
  · rw [h _ (add_mem_openPosOrthant hu hv) _ hw, h _ hu _ (add_mem_openPosOrthant hv hw)]
    exact hA hu hv hw

/-- Every function of the sum `fun u v ↦ φ (u + v)` satisfies `Real.IsLeftRightAssocOn` on every
subset `I`. -/
theorem isLeftRightAssocOn_comp_add {ι : Type*} (I : Set (ι → ℝ)) (φ : (ι → ℝ) → ℝ) :
    IsLeftRightAssocOn I (fun u v ↦ φ (u + v)) := fun u v w _ _ _ ↦ by
  dsimp only
  rw [add_assoc]

/-- Negative witness: for nonempty `ι`, the first-argument coordinate map
`fun u _ ↦ u (Classical.arbitrary ι)` does not satisfy `Real.IsLeftRightAssocOn` on
`Real.openPosOrthant ι`. -/
theorem not_isLeftRightAssocOn_fst_openPosOrthant (ι : Type*) [Nonempty ι] :
    ¬ IsLeftRightAssocOn (openPosOrthant ι) (fun u _ ↦ u (Classical.arbitrary ι)) := by
  intro h
  have h1 := one_mem_openPosOrthant ι
  have heq := h h1 h1 h1
  simp only [Pi.add_apply, Pi.one_apply] at heq
  norm_num at heq

end LeftRightAssoc

section SumProfile

/-- The diagonal sum profile `s ↦ A (s / 2) (s / 2)` associated with a two-variable map
`A : (ι → ℝ) → (ι → ℝ) → ℝ`. -/
noncomputable def assocSumProfile {ι : Type*} (A : (ι → ℝ) → (ι → ℝ) → ℝ) (s : ι → ℝ) : ℝ :=
  A (s / 2) (s / 2)

/-- Definitional equality for `Real.assocSumProfile`. -/
theorem assocSumProfile_def {ι : Type*} (A : (ι → ℝ) → (ι → ℝ) → ℝ) :
    assocSumProfile A = fun s ↦ A (s / 2) (s / 2) := rfl

/-- Pointwise evaluation of `Real.assocSumProfile`. -/
@[simp, grind =]
theorem assocSumProfile_apply {ι : Type*} (A : (ι → ℝ) → (ι → ℝ) → ℝ) (s : ι → ℝ) :
    assocSumProfile A s = A (s / 2) (s / 2) := rfl

/-- Evaluating `Real.assocSumProfile` on a pure sum map `fun u v ↦ φ (u + v)` recovers `φ`. -/
theorem assocSumProfile_comp_add {ι : Type*} (φ : (ι → ℝ) → ℝ) (s : ι → ℝ) :
    assocSumProfile (fun u v ↦ φ (u + v)) s = φ s := by
  rw [assocSumProfile_apply, show s / 2 + s / 2 = s from funext fun i ↦ add_halves (s i)]

/-- If `Function.uncurry A` is continuous on `Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι`,
then `Real.assocSumProfile A` is continuous on `Real.openPosOrthant ι`. -/
theorem continuousOn_assocSumProfile {ι : Type*} {A : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hA : ContinuousOn (Function.uncurry A) (openPosOrthant ι ×ˢ openPosOrthant ι)) :
    ContinuousOn (assocSumProfile A) (openPosOrthant ι) := by
  have hhalf : Continuous (fun s : ι → ℝ ↦ s / 2) :=
    continuous_pi fun i ↦ (continuous_apply i).div_const 2
  have hpair : Continuous (fun s : ι → ℝ ↦ (s / 2, s / 2)) := hhalf.prodMk hhalf
  have hmaps : MapsTo (fun s : ι → ℝ ↦ (s / 2, s / 2))
      (openPosOrthant ι) (openPosOrthant ι ×ˢ openPosOrthant ι) := by
    intro s hs
    have hs2 : s / 2 ∈ openPosOrthant ι :=
      mem_openPosOrthant_iff.mpr fun i ↦ half_pos (mem_openPosOrthant_iff.mp hs i)
    exact mk_mem_prod hs2 hs2
  exact (hA.comp hpair.continuousOn hmaps).congr fun s _ ↦ assocSumProfile_apply A s

end SumProfile

section MaksaAssociativity

/-- **Maksa's special associativity theorem on `Real.openPosOrthant ι`**: if `A` satisfies
`Real.IsLeftRightAssocOn (Real.openPosOrthant ι) A`, then `A u v = Real.assocSumProfile A (u + v)`
for all `u, v ∈ Real.openPosOrthant ι` (for arbitrary index type `ι`). -/
theorem eq_assocSumProfile_of_isLeftRightAssocOn_openPosOrthant {ι : Type*}
    {A : (ι → ℝ) → (ι → ℝ) → ℝ} (hA : IsLeftRightAssocOn (openPosOrthant ι) A)
    {u v : ι → ℝ} (hu : u ∈ openPosOrthant ι) (hv : v ∈ openPosOrthant ι) :
    A u v = assocSumProfile A (u + v) := by
  let w : ι → ℝ := fun i ↦ min (u i) (v i) / 2
  have hmin : ∀ i, 0 < min (u i) (v i) := fun i ↦
    lt_min (mem_openPosOrthant_iff.mp hu i) (mem_openPosOrthant_iff.mp hv i)
  have hw : w ∈ openPosOrthant ι :=
    mem_openPosOrthant_iff.mpr fun i ↦ half_pos (hmin i)
  have huw : u - w ∈ openPosOrthant ι :=
    mem_openPosOrthant_iff.mpr fun i ↦ by
      dsimp only [w, Pi.sub_apply]
      linarith [min_le_left (u i) (v i), hmin i]
  have huv2 : (u + v) / 2 ∈ openPosOrthant ι :=
    mem_openPosOrthant_iff.mpr fun i ↦
      half_pos (mem_openPosOrthant_iff.mp (add_mem_openPosOrthant hu hv) i)
  have huvw : (u + v) / 2 - w ∈ openPosOrthant ι :=
    mem_openPosOrthant_iff.mpr fun i ↦ by
      dsimp only [w, Pi.sub_apply, Pi.div_apply, Pi.add_apply, Pi.ofNat_apply]
      linarith [min_le_left (u i) (v i), min_le_right (u i) (v i), hmin i]
  have hu_eq : w + (u - w) = u := by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hv_eq : (u - w) + v = ((u + v) / 2 - w) + (u + v) / 2 := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.ofNat_apply]; ring
  have hs_eq : w + ((u + v) / 2 - w) = (u + v) / 2 := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [assocSumProfile_apply]
  calc A u v
      = A (w + (u - w)) v := by rw [hu_eq]
    _ = A w ((u - w) + v) := hA hw huw hv
    _ = A w (((u + v) / 2 - w) + (u + v) / 2) := by rw [hv_eq]
    _ = A (w + ((u + v) / 2 - w)) ((u + v) / 2) := (hA hw huvw huv2).symm
    _ = A ((u + v) / 2) ((u + v) / 2) := by rw [hs_eq]

/-- Any map `A` satisfying `Real.IsLeftRightAssocOn` on `Real.openPosOrthant ι` depends on
`(u, v) ∈ Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι` solely through the sum `u + v`. -/
theorem exists_eq_add_of_isLeftRightAssocOn_openPosOrthant {ι : Type*}
    {A : (ι → ℝ) → (ι → ℝ) → ℝ} (hA : IsLeftRightAssocOn (openPosOrthant ι) A) :
    ∃ φ : (ι → ℝ) → ℝ, ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, A u v = φ (u + v) :=
  ⟨assocSumProfile A,
    fun _ hu _ hv ↦ eq_assocSumProfile_of_isLeftRightAssocOn_openPosOrthant hA hu hv⟩

/-- **Characterization of left-right associativity on `Real.openPosOrthant ι`**: `A` satisfies
`Real.IsLeftRightAssocOn (Real.openPosOrthant ι) A` if and only if `A u v = φ (u + v)` on
`Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι` for some `φ : (ι → ℝ) → ℝ`. -/
theorem isLeftRightAssocOn_openPosOrthant_iff_exists_eq_add {ι : Type*}
    {A : (ι → ℝ) → (ι → ℝ) → ℝ} :
    IsLeftRightAssocOn (openPosOrthant ι) A ↔
      ∃ φ : (ι → ℝ) → ℝ, ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, A u v = φ (u + v) := by
  refine ⟨exists_eq_add_of_isLeftRightAssocOn_openPosOrthant, ?_⟩
  rintro ⟨φ, hφ⟩
  exact (isLeftRightAssocOn_openPosOrthant_congr hφ).mpr
    (isLeftRightAssocOn_comp_add (openPosOrthant ι) φ)

/-- Any continuous map `A` satisfying `Real.IsLeftRightAssocOn` on `Real.openPosOrthant ι` equals
`φ (u + v)` on `Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι` for some function `φ` that is
continuous on `Real.openPosOrthant ι`. -/
theorem exists_continuousOn_eq_add_of_isLeftRightAssocOn_openPosOrthant {ι : Type*}
    {A : (ι → ℝ) → (ι → ℝ) → ℝ} (hA : IsLeftRightAssocOn (openPosOrthant ι) A)
    (hcont : ContinuousOn (Function.uncurry A) (openPosOrthant ι ×ˢ openPosOrthant ι)) :
    ∃ φ : (ι → ℝ) → ℝ, ContinuousOn φ (openPosOrthant ι) ∧
      ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, A u v = φ (u + v) :=
  ⟨assocSumProfile A, continuousOn_assocSumProfile hcont,
    fun _ hu _ hv ↦ eq_assocSumProfile_of_isLeftRightAssocOn_openPosOrthant hA hu hv⟩

end MaksaAssociativity

section SymmetricSwapAdd

/-- **Symmetric swap-add reduction**: on any additively closed set `I ⊆ (ι → ℝ)`, a symmetric map
`H` satisfying `H x (y + z) = H y (x + z)` on `I` satisfies `Real.IsLeftRightAssocOn I H`. -/
theorem isLeftRightAssocOn_of_symm_of_swap_add {ι : Type*} {I : Set (ι → ℝ)}
    {H : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hadd : ∀ ⦃u v : ι → ℝ⦄, u ∈ I → v ∈ I → u + v ∈ I)
    (hsymm : ∀ u ∈ I, ∀ v ∈ I, H u v = H v u)
    (hswap : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, H x (y + z) = H y (x + z)) :
    IsLeftRightAssocOn I H := by
  intro u v w hu hv hw
  rw [hsymm (u + v) (hadd hu hv) w hw, hswap w hw u hu v hv, add_comm w v]

/-- Any symmetric map `H` on `Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι` satisfying the
swap-add identity `H x (y + z) = H y (x + z)` on `Real.openPosOrthant ι` depends on
`(u, v) ∈ Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι` solely through the sum `u + v`. -/
theorem exists_eq_add_of_symm_of_swap_add_openPosOrthant {ι : Type*}
    {H : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hsymm : ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, H u v = H v u)
    (hswap : ∀ x ∈ openPosOrthant ι, ∀ y ∈ openPosOrthant ι, ∀ z ∈ openPosOrthant ι,
      H x (y + z) = H y (x + z)) :
    ∃ φ : (ι → ℝ) → ℝ, ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, H u v = φ (u + v) :=
  exists_eq_add_of_isLeftRightAssocOn_openPosOrthant
    (isLeftRightAssocOn_of_symm_of_swap_add (fun _ _ hu hv ↦ add_mem_openPosOrthant hu hv)
      hsymm hswap)

/-- Any continuous symmetric map `H` on `Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι`
satisfying the swap-add identity `H x (y + z) = H y (x + z)` on `Real.openPosOrthant ι` equals
`φ (u + v)` on `Real.openPosOrthant ι ×ˢ Real.openPosOrthant ι` for some function `φ` that is
continuous on `Real.openPosOrthant ι`. -/
theorem exists_continuousOn_eq_add_of_symm_of_swap_add_openPosOrthant {ι : Type*}
    {H : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hsymm : ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, H u v = H v u)
    (hswap : ∀ x ∈ openPosOrthant ι, ∀ y ∈ openPosOrthant ι, ∀ z ∈ openPosOrthant ι,
      H x (y + z) = H y (x + z))
    (hcont : ContinuousOn (Function.uncurry H) (openPosOrthant ι ×ˢ openPosOrthant ι)) :
    ∃ φ : (ι → ℝ) → ℝ, ContinuousOn φ (openPosOrthant ι) ∧
      ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, H u v = φ (u + v) :=
  exists_continuousOn_eq_add_of_isLeftRightAssocOn_openPosOrthant
    (isLeftRightAssocOn_of_symm_of_swap_add (fun _ _ hu hv ↦ add_mem_openPosOrthant hu hv)
      hsymm hswap)
    hcont

end SymmetricSwapAdd

section SharpnessWitnesses

/-- Sharpness witness refuting the middle-variable variant `A (u + v) v = A u (v + w)`: for
nonempty `ι`, the map `A u v := u i₀ + v i₀` satisfies
`Real.IsLeftRightAssocOn (Real.openPosOrthant ι) A`, yet `A (u + v) v ≠ A u (v + w)` at
`u = v = 1` and `w = 2`. -/
theorem exists_isLeftRightAssocOn_not_eq_middle (ι : Type*) [Nonempty ι] :
    ∃ A : (ι → ℝ) → (ι → ℝ) → ℝ, IsLeftRightAssocOn (openPosOrthant ι) A ∧
      ∃ u ∈ openPosOrthant ι, ∃ v ∈ openPosOrthant ι, ∃ w ∈ openPosOrthant ι,
        A (u + v) v ≠ A u (v + w) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun u v ↦ u i₀ + v i₀, fun u v w _ _ _ ↦ by simp only [Pi.add_apply]; ring,
    1, one_mem_openPosOrthant ι, 1, one_mem_openPosOrthant ι, 2,
    mem_openPosOrthant_iff.mpr fun _ ↦ by norm_num, ?_⟩
  simp only [Pi.add_apply, Pi.ofNat_apply]
  norm_num

end SharpnessWitnesses

end Real
