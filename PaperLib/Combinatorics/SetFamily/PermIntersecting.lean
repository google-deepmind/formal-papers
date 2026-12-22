module

public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

/-!
# $t$-Intersecting Families of Permutations and the Deza–Frankl Conjecture

This module develops the foundational set-family and group-translation API for $t$-intersecting
families of permutations on $\mathrm{Fin}\ n$, the Ahlswede–Khachatrian candidate families
$\mathcal{A}_k$, the Deza–Frankl conjecture, and partial-permutation star counts in
`BooleanFunction.perfectMatchingGraphs`:

1. **Permutation-family primitives (`Equiv.Perm`)**: $t$-intersecting permutation families
   (`Equiv.Perm.IsPermTIntersecting`), two-sided group translations
   (`Equiv.Perm.translateFamily`), the candidate families `Equiv.Perm.akPermFamily`, their maximum
   size `Equiv.Perm.maxAkCard`, and cardinality bounds.
2. **Deza–Frankl conjecture (`Equiv.Perm.PermTIntersectingConjecture`)**: canonical statement of the
   extremal and uniqueness conjecture of Frankl and Deza (1977), conditional corollaries under
   standard Lean axioms, and unconditional proofs in the boundary regimes $t = 0$, $t = n - 1$,
   $t = n$, and $t > n$.
3. **Partial permutations (`Finset.IsPartialPerm`)**: characterization by coordinatewise
   injectivity and exact star cardinalities in `BooleanFunction.perfectMatchingGraphs`.

## Main declarations

- `Equiv.Perm.IsPermTIntersecting`, `Equiv.Perm.isPermTIntersecting_def`,
  `Equiv.Perm.isPermTIntersecting_iff`, `Equiv.Perm.card_inter_permGraph`,
  `Equiv.Perm.isPermTIntersecting_iff_isTIntersecting_permGraph`
- `Equiv.Perm.translateFamily`, `Equiv.Perm.translateFamily_def`,
  `Equiv.Perm.mem_translateFamily_iff`, `Equiv.Perm.card_translateFamily`,
  `Equiv.Perm.isPermTIntersecting_translateFamily_iff`
- `Equiv.Perm.akPermFamily`, `Equiv.Perm.akPermFamily_def`, `Equiv.Perm.mem_akPermFamily_iff`,
  `Equiv.Perm.isPermTIntersecting_akPermFamily`, `Equiv.Perm.card_akPermFamily_zero`,
  `Equiv.Perm.card_akPermFamily_le`
- `Equiv.Perm.maxAkCard`, `Equiv.Perm.maxAkCard_def`, `Equiv.Perm.card_akPermFamily_le_maxAkCard`,
  `Equiv.Perm.le_maxAkCard_iff`, `Equiv.Perm.maxAkCard_le_iff`,
  `Equiv.Perm.factorial_sub_le_maxAkCard`
- `Equiv.Perm.PermTIntersectingConjecture`, `Equiv.Perm.permTIntersectingConjecture_def`,
  `Equiv.Perm.permTIntersectingConjecture_iff`, `Equiv.Perm.PermTIntersectingConjecture.card_le`,
  `Equiv.Perm.PermTIntersectingConjecture.exists_translateFamily_of_card_eq`,
  `Equiv.Perm.permTIntersectingConjecture_zero`, `Equiv.Perm.permTIntersectingConjecture_self`,
  `Equiv.Perm.permTIntersectingConjecture_pred`, `Equiv.Perm.permTIntersectingConjecture_of_gt`,
  `Equiv.Perm.exists_isPermTIntersecting_and_not_fin_four`
- `Finset.IsPartialPerm`, `Finset.isPartialPerm_def`, `Finset.isPartialPerm_iff`,
  `Finset.isPartialPerm_of_subset`, `Finset.card_le_of_isPartialPerm`,
  `Finset.isPartialPerm_iff_inj`, `Finset.card_starAt_perfectMatchingGraphs_eq`,
  `Finset.card_starAt_perfectMatchingGraphs_eq_zero`,
  `Finset.card_starAt_perfectMatchingGraphs_le`

## References

* Pitchayut Saengrungkongka, *Extremal $t$-intersecting Families of Permutations for Large $t$*,
  arXiv:2605.26051 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Permutation-family primitives (`Equiv.Perm`) -/

namespace Equiv.Perm

section PermPrimitives

private def equivPermCompl {α : Type*} [DecidableEq α] (D : Finset α) :
    {σ : Equiv.Perm α // ∀ i ∈ D, σ i = i} ≃ Equiv.Perm {i : α // i ∉ D} where
  toFun τ :=
    have hFix : ∀ i ∈ D, τ.val i = i := τ.property
    have hFixI : ∀ i ∈ D, τ.val⁻¹ i = i := fun i hi ↦ (inv_eq_iff_eq).mpr (hFix i hi).symm
    ⟨fun x ↦ ⟨τ.val x.val, fun hM ↦ x.property (τ.val.injective (hFix (τ.val x.val) hM) ▸ hM)⟩,
     fun x ↦ ⟨τ.val⁻¹ x.val, fun hM ↦ x.property (τ.val⁻¹.injective (hFixI
         (τ.val⁻¹ x.val) hM) ▸ hM)⟩,
     fun x ↦ Subtype.ext (τ.val.symm_apply_apply x.val),
     fun x ↦ Subtype.ext (τ.val.apply_symm_apply x.val)⟩
  invFun ρ :=
    ⟨⟨fun i ↦ if hi : i ∈ D then i else (ρ ⟨i, hi⟩).val,
      fun i ↦ if hi : i ∈ D then i else (ρ.symm ⟨i, hi⟩).val,
      fun i ↦ by
        by_cases hi : i ∈ D
        · simp only [hi, ↓reduceDIte]
        · have hρ : (ρ ⟨i, hi⟩).val ∉ D := (ρ ⟨i, hi⟩).property
          simp only [hi, hρ, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply],
      fun i ↦ by
        by_cases hi : i ∈ D
        · simp only [hi, ↓reduceDIte]
        · have hρ : (ρ.symm ⟨i, hi⟩).val ∉ D := (ρ.symm ⟨i, hi⟩).property
          simp only [hi, hρ, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]⟩,
     fun i hi ↦ by simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]⟩
  left_inv τ := by
    ext i
    by_cases hi : i ∈ D
    · change (if hi' : i ∈ D then i else _) = τ.val i
      simp only [hi, ↓reduceDIte]
      exact (τ.property i hi).symm
    · change (if hi' : i ∈ D then i else _) = τ.val i
      simp only [hi, ↓reduceDIte]
      rfl
  right_inv ρ := by
    ext ⟨i, hi⟩
    change (if hi' : i ∈ D then i else _) = (ρ ⟨i, hi⟩).val
    simp only [hi, ↓reduceDIte]

private lemma card_perm_fix {α : Type*} [Fintype α] [DecidableEq α] (D : Finset α)
    [DecidablePred fun σ : Equiv.Perm α ↦ ∀ i ∈ D, σ i = i] :
    (Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ i ∈ D, σ i = i).card =
      (Fintype.card α - D.card).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (equivPermCompl D), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- A finite family of permutations on `Fin n` is `t`-intersecting if every pair of members
agrees on at least `t` inputs. -/
def IsPermTIntersecting {n : ℕ} (t : ℕ) (ℱ : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ ℱ, ∀ τ ∈ ℱ, t ≤ (Finset.univ.filter fun i : Fin n ↦ σ i = τ i).card

/-- Definitional unfolding of `Equiv.Perm.IsPermTIntersecting`. -/
theorem isPermTIntersecting_def {n : ℕ} (t : ℕ) (ℱ : Finset (Equiv.Perm (Fin n))) :
    IsPermTIntersecting t ℱ =
      (∀ σ ∈ ℱ, ∀ τ ∈ ℱ, t ≤ (Finset.univ.filter fun i : Fin n ↦ σ i = τ i).card) := by rfl

/-- Characterization of `Equiv.Perm.IsPermTIntersecting`. -/
theorem isPermTIntersecting_iff {n t : ℕ} {ℱ : Finset (Equiv.Perm (Fin n))} :
    IsPermTIntersecting t ℱ ↔
      ∀ σ ∈ ℱ, ∀ τ ∈ ℱ, t ≤ (Finset.univ.filter fun i : Fin n ↦ σ i = τ i).card := by rfl

/-- The intersection of two permutation graphs has cardinality equal to the number of inputs
where the two permutations agree. -/
theorem card_inter_permGraph {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (BooleanFunction.permGraph n σ ∩ BooleanFunction.permGraph n τ).card =
      (Finset.univ.filter fun i : Fin n ↦ σ i = τ i).card := by
  have hEq : BooleanFunction.permGraph n σ ∩ BooleanFunction.permGraph n τ =
      (Finset.univ.filter fun i : Fin n ↦ σ i = τ i).image (fun i ↦ (i, σ i)) := by
    ext x
    simp only [Finset.mem_inter, BooleanFunction.mem_permGraph_iff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨x.1, h1.trans h2.symm, Prod.ext rfl h1⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact ⟨rfl, hi.symm⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]

/-- `IsPermTIntersecting t ℱ` is equivalent to `Set.IsTIntersecting t` on the image of `ℱ`
under `BooleanFunction.permGraph n`. -/
theorem isPermTIntersecting_iff_isTIntersecting_permGraph {n t : ℕ}
    {ℱ : Finset (Equiv.Perm (Fin n))} :
    IsPermTIntersecting t ℱ ↔
      ((ℱ.image (BooleanFunction.permGraph n) : Finset (Finset (Fin n × Fin n))) :
        Set (Finset (Fin n × Fin n))).IsTIntersecting t := by
  rw [isPermTIntersecting_iff, Set.isTIntersecting_iff]
  refine ⟨fun h A hA B hB ↦ ?_, fun h σ hσ τ hτ ↦ ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    rw [card_inter_permGraph]
    exact h σ hσ τ hτ
  · rw [← card_inter_permGraph]
    exact h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hσ))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hτ))

/-- Two-sided group translation `σ * ℱ * τ = {σ * π * τ | π ∈ ℱ}` of a permutation family. -/
def translateFamily {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (ℱ : Finset (Equiv.Perm (Fin n))) : Finset (Equiv.Perm (Fin n)) :=
  ℱ.image (fun π ↦ σ * π * τ)

/-- Definitional unfolding of `Equiv.Perm.translateFamily`. -/
theorem translateFamily_def {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (ℱ : Finset (Equiv.Perm (Fin n))) :
    translateFamily σ τ ℱ = ℱ.image (fun π ↦ σ * π * τ) := by rfl

@[simp, grind =]
theorem mem_translateFamily_iff {n : ℕ} {σ τ π : Equiv.Perm (Fin n)}
    {ℱ : Finset (Equiv.Perm (Fin n))} :
    π ∈ translateFamily σ τ ℱ ↔ σ⁻¹ * π * τ⁻¹ ∈ ℱ := by
  rw [translateFamily_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨σ⁻¹ * π * τ⁻¹, h, by simp [mul_assoc]⟩⟩
  rintro ⟨π₀, hπ₀, rfl⟩
  simpa [mul_assoc] using hπ₀

@[simp]
theorem card_translateFamily {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (ℱ : Finset (Equiv.Perm (Fin n))) :
    (translateFamily σ τ ℱ).card = ℱ.card := by
  rw [translateFamily_def]
  exact Finset.card_image_of_injective _ fun _ _ h ↦ mul_right_cancel (mul_left_cancel h)

private lemma card_filter_eq_translate {n : ℕ} (σ τ π₁ π₂ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ (σ * π₁ * τ) i = (σ * π₂ * τ) i).card =
      (Finset.univ.filter fun j : Fin n ↦ π₁ j = π₂ j).card := by
  refine Finset.card_nbij' (fun i ↦ τ i) (fun j ↦ τ⁻¹ j) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : (σ * π₁ * τ) i = (σ * π₂ * τ) i :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    simp only [mul_apply] at hi'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective hi'⟩)
  · intro j hj
    have hj' : π₁ j = π₂ j := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj']⟩)
  · intro i _; simp
  · intro j _; simp

/-- Two-sided translation preserves `Equiv.Perm.IsPermTIntersecting`. -/
theorem isPermTIntersecting_translateFamily_iff {n t : ℕ} (σ τ : Equiv.Perm (Fin n))
    (ℱ : Finset (Equiv.Perm (Fin n))) :
    IsPermTIntersecting t (translateFamily σ τ ℱ) ↔ IsPermTIntersecting t ℱ := by
  simp only [isPermTIntersecting_iff, mem_translateFamily_iff]
  refine ⟨fun h π₁ hπ₁ π₂ hπ₂ ↦ ?_, fun h π₁ hπ₁ π₂ hπ₂ ↦ ?_⟩
  · have h1 : σ⁻¹ * (σ * π₁ * τ) * τ⁻¹ ∈ ℱ := by simpa [mul_assoc] using hπ₁
    have h2 : σ⁻¹ * (σ * π₂ * τ) * τ⁻¹ ∈ ℱ := by simpa [mul_assoc] using hπ₂
    rw [← card_filter_eq_translate σ τ π₁ π₂]
    exact h (σ * π₁ * τ) h1 (σ * π₂ * τ) h2
  · have hEq := card_filter_eq_translate σ τ (σ⁻¹ * π₁ * τ⁻¹) (σ⁻¹ * π₂ * τ⁻¹)
    have h1 : σ * (σ⁻¹ * π₁ * τ⁻¹) * τ = π₁ := by simp [mul_assoc]
    have h2 : σ * (σ⁻¹ * π₂ * τ⁻¹) * τ = π₂ := by simp [mul_assoc]
    rw [h1, h2] at hEq
    rw [hEq]
    exact h _ hπ₁ _ hπ₂

/-- The Ahlswede–Khachatrian permutation family `𝒜_k`: all permutations on `Fin n` fixing at
least `t + k` indices with value `< t + 2 * k`. -/
def akPermFamily (n t k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦
    t + k ≤ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card

/-- Definitional unfolding of `Equiv.Perm.akPermFamily`. -/
theorem akPermFamily_def (n t k : ℕ) :
    akPermFamily n t k = Finset.univ.filter fun σ ↦
      t + k ≤ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card := by rfl

@[simp, grind =]
theorem mem_akPermFamily_iff {n t k : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ akPermFamily n t k ↔
      t + k ≤ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card := by
  simp [akPermFamily_def]

/-- Every Ahlswede–Khachatrian family `akPermFamily n t k` is `t`-intersecting. -/
theorem isPermTIntersecting_akPermFamily (n t k : ℕ) :
    IsPermTIntersecting t (akPermFamily n t k) := by
  rw [isPermTIntersecting_iff]
  intro σ hσ τ hτ
  rw [mem_akPermFamily_iff] at hσ hτ
  let T₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k
  set A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i
  set B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ τ i = i
  have hT₀ : T₀.card ≤ t + 2 * k := by
    have hinj : Set.InjOn Fin.val (T₀ : Set (Fin n)) := fun _ _ _ _ h ↦ Fin.ext h
    calc T₀.card = (T₀.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (t + 2 * k)).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ = t + 2 * k := Finset.card_range _
  have hAB_sub : A ∪ B ⊆ T₀ := Finset.union_subset
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
  have hUnion : (A ∪ B).card ≤ t + 2 * k := (Finset.card_le_card hAB_sub).trans hT₀
  have hIE := Finset.card_union_add_card_inter A B
  have hInter_sub : A ∩ B ⊆ Finset.univ.filter fun i : Fin n ↦ σ i = τ i := fun i hi ↦ by
    obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hiA).2.2).trans ((Finset.mem_filter.mp hiB).2.2).symm⟩
  have hInter_ge : t ≤ (A ∩ B).card := by omega
  exact hInter_ge.trans (Finset.card_le_card hInter_sub)

private lemma card_filter_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  have hImg :
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).image Fin.val = Finset.range m := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi,
      fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
  have hinj : Set.InjOn Fin.val
      ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m : Finset (Fin n)) : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  rw [← Finset.card_image_of_injOn hinj, hImg, Finset.card_range]

/-- For `t ≤ n`, the trivial family `akPermFamily n t 0` has cardinality `(n - t)!`. -/
theorem card_akPermFamily_zero {n t : ℕ} (ht : t ≤ n) :
    (akPermFamily n t 0).card = (n - t).factorial := by
  let T₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t
  have hT₀ : T₀.card = t := card_filter_lt n t ht
  have hEq : akPermFamily n t 0 =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ T₀, σ i = i := by
    ext σ
    rw [mem_akPermFamily_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, mul_zero, add_zero]
    let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t ∧ σ i = i
    have hFT₀ : F ⊆ T₀ := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
    · have hFEq : F = T₀ := Finset.eq_of_subset_of_card_le hFT₀ (hT₀.symm ▸ h)
      have hiF : i ∈ F := hFEq ▸ hi
      exact (Finset.mem_filter.mp hiF).2.2
    · have hFEq : T₀ ⊆ F := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, h i hi⟩
      calc t = T₀.card := hT₀.symm
        _ ≤ F.card := Finset.card_le_card hFEq
  rw [hEq, card_perm_fix, Fintype.card_fin, hT₀]

/-- Upper bound for `|𝒜_k|`: for all `n t k : ℕ`,
`(akPermFamily n t k).card ≤ (t + 2 * k).choose k * (n - t - k).factorial`. -/
theorem card_akPermFamily_le (n t k : ℕ) :
    (akPermFamily n t k).card ≤ (t + 2 * k).choose k * (n - t - k).factorial := by
  by_cases hntk : n < t + k
  · have hemp : akPermFamily n t k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
      rw [mem_akPermFamily_iff] at hσ
      have hle : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      omega
    simp [hemp]
  · let T₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k
    have hcov : akPermFamily n t k ⊆
        (T₀.powersetCard (t + k)).biUnion
          (fun S ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ i = i) := by
      intro σ hσ
      rw [mem_akPermFamily_iff] at hσ
      let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i
      obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq hσ
      have hST₀ : S ⊆ T₀ := hSF.trans fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hST₀, hScard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hi ↦ (Finset.mem_filter.mp (hSF hi)).2.2⟩⟩
    have hT₀_le : T₀.card ≤ t + 2 * k := by
      have hinj : Set.InjOn Fin.val (T₀ : Set (Fin n)) := fun _ _ _ _ h ↦ Fin.ext h
      calc T₀.card = (T₀.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (t + 2 * k)).card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = t + 2 * k := Finset.card_range _
    calc (akPermFamily n t k).card
        ≤ ∑ S ∈ T₀.powersetCard (t + k),
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ∀ i ∈ S, σ i = i).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ _S ∈ T₀.powersetCard (t + k), (n - (t + k)).factorial :=
          Finset.sum_congr rfl fun S hS ↦ by
            rw [card_perm_fix, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
      _ = (T₀.card).choose (t + k) * (n - t - k).factorial := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, Nat.sub_add_eq]
      _ ≤ (t + 2 * k).choose (t + k) * (n - t - k).factorial :=
          Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hT₀_le)
      _ = (t + 2 * k).choose k * (n - t - k).factorial := by
          rw [← Nat.choose_symm (by omega : t + k ≤ t + 2 * k),
            show t + 2 * k - (t + k) = k by omega]

/-- Maximum cardinality among the Ahlswede–Khachatrian families `akPermFamily n t k` over
`0 ≤ k ≤ (n - t) / 2`. -/
def maxAkCard (n t : ℕ) : ℕ :=
  (Finset.range ((n - t) / 2 + 1)).sup (fun k ↦ (akPermFamily n t k).card)

/-- Definitional unfolding of `Equiv.Perm.maxAkCard`. -/
theorem maxAkCard_def (n t : ℕ) :
    maxAkCard n t =
      (Finset.range ((n - t) / 2 + 1)).sup (fun k ↦ (akPermFamily n t k).card) := by rfl

/-- Every `akPermFamily n t k` with `k ≤ (n - t) / 2` has cardinality at most `maxAkCard n t`. -/
theorem card_akPermFamily_le_maxAkCard {n t k : ℕ} (hk : k ≤ (n - t) / 2) :
    (akPermFamily n t k).card ≤ maxAkCard n t := by
  rw [maxAkCard_def]
  exact Finset.le_sup (f := fun k ↦ (akPermFamily n t k).card)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Characterization of `m ≤ maxAkCard n t` as existence of `k ≤ (n - t) / 2` with
`m ≤ (akPermFamily n t k).card`. -/
theorem le_maxAkCard_iff {n t m : ℕ} :
    m ≤ maxAkCard n t ↔ ∃ k ≤ (n - t) / 2, m ≤ (akPermFamily n t k).card := by
  refine ⟨fun hm ↦ ?_, fun ⟨k, hk, hm⟩ ↦ hm.trans (card_akPermFamily_le_maxAkCard hk)⟩
  rw [maxAkCard_def] at hm
  obtain ⟨k, hkmem, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.range ((n - t) / 2 + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun k ↦ (akPermFamily n t k).card)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmem), hm.trans_eq hkeq⟩

/-- Characterization of `maxAkCard n t ≤ m`. -/
theorem maxAkCard_le_iff {n t m : ℕ} :
    maxAkCard n t ≤ m ↔ ∀ k ≤ (n - t) / 2, (akPermFamily n t k).card ≤ m := by
  rw [maxAkCard_def, Finset.sup_le_iff]
  exact ⟨fun h k hk ↦ h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    fun h k hk ↦ h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩

/-- For `t ≤ n`, `maxAkCard n t` is at least `(n - t)!`. -/
theorem factorial_sub_le_maxAkCard {n t : ℕ} (ht : t ≤ n) :
    (n - t).factorial ≤ maxAkCard n t := by
  rw [← card_akPermFamily_zero ht]
  exact card_akPermFamily_le_maxAkCard (Nat.zero_le _)

/-- The Deza–Frankl conjecture (Frankl and Deza, *J. Combin. Theory Ser. A* 22 (1977), 352–360,
generalized to all `t` following Ahlswede and Khachatrian, *European J. Combin.* 18 (1997),
125–136): every `t`-intersecting family of permutations of `Fin n` has size at most
`maxAkCard n t`, with equality only for two-sided translations of some `akPermFamily n t k` with
`k ≤ (n - t) / 2`. -/
def PermTIntersectingConjecture (n t : ℕ) : Prop :=
  ∀ ℱ : Finset (Equiv.Perm (Fin n)), IsPermTIntersecting t ℱ →
    ℱ.card ≤ maxAkCard n t ∧
      (ℱ.card = maxAkCard n t →
        ∃ k ≤ (n - t) / 2, ∃ σ τ : Equiv.Perm (Fin n),
          ℱ = translateFamily σ τ (akPermFamily n t k))

/-- Definitional unfolding of `Equiv.Perm.PermTIntersectingConjecture`. -/
theorem permTIntersectingConjecture_def (n t : ℕ) :
    PermTIntersectingConjecture n t =
      (∀ ℱ : Finset (Equiv.Perm (Fin n)), IsPermTIntersecting t ℱ →
        ℱ.card ≤ maxAkCard n t ∧
          (ℱ.card = maxAkCard n t →
            ∃ k ≤ (n - t) / 2, ∃ σ τ : Equiv.Perm (Fin n),
              ℱ = translateFamily σ τ (akPermFamily n t k))) := by rfl

/-- Characterization of `Equiv.Perm.PermTIntersectingConjecture`. -/
theorem permTIntersectingConjecture_iff {n t : ℕ} :
    PermTIntersectingConjecture n t ↔
      ∀ ℱ : Finset (Equiv.Perm (Fin n)), IsPermTIntersecting t ℱ →
        ℱ.card ≤ maxAkCard n t ∧
          (ℱ.card = maxAkCard n t →
            ∃ k ≤ (n - t) / 2, ∃ σ τ : Equiv.Perm (Fin n),
              ℱ = translateFamily σ τ (akPermFamily n t k)) := by rfl

/-- Conditional cardinality bound deduced from `Equiv.Perm.PermTIntersectingConjecture`. -/
theorem PermTIntersectingConjecture.card_le {n t : ℕ} (h : PermTIntersectingConjecture n t)
    {ℱ : Finset (Equiv.Perm (Fin n))} (hℱ : IsPermTIntersecting t ℱ) :
    ℱ.card ≤ maxAkCard n t :=
  (h ℱ hℱ).1

/-- Conditional equality characterization deduced from `Equiv.Perm.PermTIntersectingConjecture`. -/
theorem PermTIntersectingConjecture.exists_translateFamily_of_card_eq {n t : ℕ}
    (h : PermTIntersectingConjecture n t) {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ : IsPermTIntersecting t ℱ) (heq : ℱ.card = maxAkCard n t) :
    ∃ k ≤ (n - t) / 2, ∃ σ τ : Equiv.Perm (Fin n),
      ℱ = translateFamily σ τ (akPermFamily n t k) :=
  (h ℱ hℱ).2 heq

/-- Unconditional resolution of `PermTIntersectingConjecture` at `t = 0`. -/
theorem permTIntersectingConjecture_zero (n : ℕ) : PermTIntersectingConjecture n 0 := by
  intro ℱ _
  have hcard_univ : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hA0 : akPermFamily n 0 0 = Finset.univ := by ext σ; simp
  have hmax : maxAkCard n 0 = n.factorial := le_antisymm
    (maxAkCard_le_iff.mpr fun k _ ↦ (Finset.card_le_univ _).trans_eq hcard_univ)
    (by simpa using factorial_sub_le_maxAkCard (Nat.zero_le n))
  refine ⟨(Finset.card_le_univ ℱ).trans_eq (hcard_univ.trans hmax.symm),
    fun hcard ↦ ⟨0, Nat.zero_le _, 1, 1, ?_⟩⟩
  have hℱuniv : ℱ = Finset.univ :=
    Finset.eq_univ_of_card ℱ (hcard.trans (hmax.trans hcard_univ.symm))
  rw [hℱuniv, hA0, translateFamily_def]
  ext σ; simp

/-- Unconditional resolution of `PermTIntersectingConjecture` when `n < t`. -/
theorem permTIntersectingConjecture_of_gt {n t : ℕ} (ht : n < t) :
    PermTIntersectingConjecture n t := by
  have hemp_ak : ∀ k, akPermFamily n t k = ∅ := fun k ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
      rw [mem_akPermFamily_iff] at hσ
      have hle : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i).card ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      omega
  have hmax : maxAkCard n t = 0 :=
    Nat.le_zero.mp (maxAkCard_le_iff.mpr fun k _ ↦ by simp [hemp_ak k])
  intro ℱ hℱ
  have hemp : ℱ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
    have h1 := hℱ σ hσ σ hσ
    have h2 : (Finset.univ.filter fun i : Fin n ↦ σ i = σ i).card = n := by simp
    omega
  refine ⟨by simp [hemp, hmax],
    fun _ ↦ ⟨0, Nat.zero_le _, 1, 1, by simp [hemp, hemp_ak 0, translateFamily_def]⟩⟩

private lemma eq_of_card_agree_ge_sub_one {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : n - 1 ≤ (Finset.univ.filter fun i : Fin n ↦ σ i = τ i).card) : σ = τ := by
  by_contra hne
  have hex : ∃ i₀ : Fin n, σ i₀ ≠ τ i₀ := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ σ i = τ i
  have hi₀_not : i₀ ∉ A := fun hm ↦ hi₀ (Finset.mem_filter.mp hm).2
  have hsub : A ⊆ Finset.univ.erase i₀ := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hi₀_not (heq ▸ hi), Finset.mem_univ i⟩
  have hcard_erase : (Finset.univ.erase i₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hAeq : A = Finset.univ.erase i₀ :=
    Finset.eq_of_subset_of_card_le hsub (hcard_erase.symm ▸ h)
  have hagree : ∀ i : Fin n, i ≠ i₀ → σ i = τ i := fun i hi ↦ by
    have hiA : i ∈ A := hAeq.symm ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    exact (Finset.mem_filter.mp hiA).2
  obtain ⟨j, hj⟩ := σ.surjective (τ i₀)
  rcases eq_or_ne j i₀ with rfl | hjne
  · exact hi₀ hj
  · exact hjne (τ.injective ((hagree j hjne).symm.trans hj))

/-- Unconditional resolution of `PermTIntersectingConjecture` at `t = n`. -/
theorem permTIntersectingConjecture_self (n : ℕ) : PermTIntersectingConjecture n n := by
  have hA0 : akPermFamily n n 0 = {1} := by
    ext σ
    rw [mem_akPermFamily_iff, Finset.mem_singleton]
    simp only [mul_zero, add_zero, Fin.is_lt, true_and]
    refine ⟨fun h ↦ eq_of_card_agree_ge_sub_one (n := n) ?_, fun h ↦ by subst h; simp⟩
    exact (Nat.sub_le n 1).trans h
  have hmax : maxAkCard n n = 1 := by
    rw [maxAkCard_def]
    simp [hA0]
  intro ℱ hℱ
  have hle1 : ℱ.card ≤ 1 := Finset.card_le_one.mpr fun σ hσ τ hτ ↦
    eq_of_card_agree_ge_sub_one ((Nat.sub_le n 1).trans (hℱ σ hσ τ hτ))
  refine ⟨hle1.trans_eq hmax.symm, fun hcard ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hmax)
  refine ⟨0, Nat.zero_le _, σ, 1, ?_⟩
  rw [hA0, translateFamily_def]
  simp

/-- Unconditional resolution of `PermTIntersectingConjecture` at `t = n - 1` for `n ≥ 1`. -/
theorem permTIntersectingConjecture_pred {n : ℕ} (hn : 1 ≤ n) :
    PermTIntersectingConjecture n (n - 1) := by
  have hdiv : (n - (n - 1)) / 2 = 0 := by omega
  have hA0 : akPermFamily n (n - 1) 0 = {1} := by
    ext σ
    rw [mem_akPermFamily_iff, Finset.mem_singleton]
    simp only [mul_zero, add_zero]
    refine ⟨fun h ↦ eq_of_card_agree_ge_sub_one ?_, fun h ↦ ?_⟩
    · refine h.trans (Finset.card_le_card fun i hi ↦ ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
    · subst h
      have hcard := card_filter_lt n (n - 1) (Nat.sub_le n 1)
      simpa using hcard.ge
  have hmax : maxAkCard n (n - 1) = 1 := by
    rw [maxAkCard_def, hdiv]
    simp [hA0]
  intro ℱ hℱ
  have hle1 : ℱ.card ≤ 1 := Finset.card_le_one.mpr fun σ hσ τ hτ ↦
    eq_of_card_agree_ge_sub_one (hℱ σ hσ τ hτ)
  refine ⟨hle1.trans_eq hmax.symm, fun hcard ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hmax)
  refine ⟨0, Nat.zero_le _, σ, 1, ?_⟩
  rw [hA0, translateFamily_def]
  simp

/-- Non-degenerate positive and negative witnesses for `IsPermTIntersecting` on `Fin 4`:
`(akPermFamily 4 2 0).card = 2` and `IsPermTIntersecting 2 (akPermFamily 4 2 0)`, while
`(Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24` and
`¬ IsPermTIntersecting 2 (Finset.univ : Finset (Equiv.Perm (Fin 4)))`. -/
theorem exists_isPermTIntersecting_and_not_fin_four :
    (akPermFamily 4 2 0).card = 2 ∧
      IsPermTIntersecting 2 (akPermFamily 4 2 0) ∧
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 ∧
      ¬ IsPermTIntersecting 2 (Finset.univ : Finset (Equiv.Perm (Fin 4))) := by
  refine ⟨?_, isPermTIntersecting_akPermFamily 4 2 0, ?_, ?_⟩
  · rw [card_akPermFamily_zero (by omega : 2 ≤ 4)]; decide
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  · intro h
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    have h0 := h 1 (Finset.mem_univ 1) σ (Finset.mem_univ σ)
    revert h0
    decide

end PermPrimitives

end Equiv.Perm

/-! ### 2. Partial permutations and perfect-matching stars (`Finset`) -/

namespace Finset

section PartialPermutations

/-- A subset `X ⊆ Fin n × Fin n` is a partial permutation if it is contained in the graph
`BooleanFunction.permGraph n σ` of some permutation `σ : Equiv.Perm (Fin n)`. -/
def IsPartialPerm (n : ℕ) (X : Finset (Fin n × Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), X ⊆ BooleanFunction.permGraph n σ

/-- Definitional unfolding of `Finset.IsPartialPerm`. -/
theorem isPartialPerm_def (n : ℕ) (X : Finset (Fin n × Fin n)) :
    X.IsPartialPerm n = (∃ σ : Equiv.Perm (Fin n), X ⊆ BooleanFunction.permGraph n σ) := by rfl

/-- Characterization of `Finset.IsPartialPerm`. -/
theorem isPartialPerm_iff {n : ℕ} {X : Finset (Fin n × Fin n)} :
    X.IsPartialPerm n ↔ ∃ σ : Equiv.Perm (Fin n), X ⊆ BooleanFunction.permGraph n σ := by rfl

/-- Any subset of a partial permutation is a partial permutation. -/
theorem isPartialPerm_of_subset {n : ℕ} {X Y : Finset (Fin n × Fin n)}
    (hYX : Y ⊆ X) (hX : X.IsPartialPerm n) : Y.IsPartialPerm n :=
  let ⟨σ, hσ⟩ := hX
  ⟨σ, hYX.trans hσ⟩

/-- Every partial permutation on `Fin n × Fin n` has cardinality at most `n`. -/
theorem card_le_of_isPartialPerm {n : ℕ} {X : Finset (Fin n × Fin n)}
    (hX : X.IsPartialPerm n) : X.card ≤ n := by
  obtain ⟨σ, hσ⟩ := hX
  exact (card_le_card hσ).trans_eq (BooleanFunction.card_permGraph n σ)

/-- A set `X : Finset (Fin n × Fin n)` is a partial permutation iff its first and second
projections are both injective on `X`. -/
theorem isPartialPerm_iff_inj {n : ℕ} {X : Finset (Fin n × Fin n)} :
    X.IsPartialPerm n ↔ ∀ x ∈ X, ∀ y ∈ X, (x.1 = y.1 → x = y) ∧ (x.2 = y.2 → x = y) := by
  classical
  refine ⟨fun ⟨σ, hσ⟩ x hx y hy ↦ ?_, fun hInj ↦ ?_⟩
  · have hx' : σ x.1 = x.2 := BooleanFunction.mem_permGraph_iff.mp (hσ hx)
    have hy' : σ y.1 = y.2 := BooleanFunction.mem_permGraph_iff.mp (hσ hy)
    exact ⟨fun h1 ↦ Prod.ext h1 (by rw [← hx', ← hy', h1]),
      fun h2 ↦ Prod.ext (σ.injective (by rw [hx', hy', h2])) h2⟩
  · let D₁ : Finset (Fin n) := X.image Prod.fst
    let D₂ : Finset (Fin n) := X.image Prod.snd
    have hD₁ : D₁.card = X.card :=
      card_image_of_injOn fun x hx y hy h ↦ (hInj x hx y hy).1 h
    have hD₂ : D₂.card = X.card :=
      card_image_of_injOn fun x hx y hy h ↦ (hInj x hx y hy).2 h
    have hCardCompl : Fintype.card {i : Fin n // i ∉ D₁} =
        Fintype.card {j : Fin n // j ∉ D₂} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hD₁, hD₂]
    let e : {i : Fin n // i ∉ D₁} ≃ {j : Fin n // j ∉ D₂} := Fintype.equivOfCardEq hCardCompl
    let f : Fin n → Fin n := fun i ↦
      if hi : i ∈ D₁ then (mem_image.mp hi).choose.2 else (e ⟨i, hi⟩).val
    let g : Fin n → Fin n := fun j ↦
      if hj : j ∈ D₂ then (mem_image.mp hj).choose.1 else (e.symm ⟨j, hj⟩).val
    have hfg_left : Function.LeftInverse g f := fun i ↦ by
      by_cases hi : i ∈ D₁
      · change (if hj : _ ∈ D₂ then _ else _) = i
        have hfx : f i = (mem_image.mp hi).choose.2 := by simp only [f, hi, ↓reduceDIte]
        set p := (mem_image.mp hi).choose
        have hpX : p ∈ X := (mem_image.mp hi).choose_spec.1
        have hp1 : p.1 = i := (mem_image.mp hi).choose_spec.2
        have hp2 : p.2 ∈ D₂ := mem_image.mpr ⟨p, hpX, rfl⟩
        rw [hfx]
        simp only [hp2, ↓reduceDIte]
        set q := (mem_image.mp hp2).choose
        have hqX : q ∈ X := (mem_image.mp hp2).choose_spec.1
        have hq2 : q.2 = p.2 := (mem_image.mp hp2).choose_spec.2
        have hqp : q = p := (hInj q hqX p hpX).2 hq2
        exact (congrArg Prod.fst hqp).trans hp1
      · have hfx : f i = (e ⟨i, hi⟩).val := by simp only [f, hi, ↓reduceDIte]
        have he2 : (e ⟨i, hi⟩).val ∉ D₂ := (e ⟨i, hi⟩).property
        change (if hj : f i ∈ D₂ then _ else _) = i
        rw [hfx]
        simp only [he2, ↓reduceDIte]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
    have hfg_right : Function.RightInverse g f := fun j ↦ by
      by_cases hj : j ∈ D₂
      · change (if hi : _ ∈ D₁ then _ else _) = j
        have hgj : g j = (mem_image.mp hj).choose.1 := by simp only [g, hj, ↓reduceDIte]
        set q := (mem_image.mp hj).choose
        have hqX : q ∈ X := (mem_image.mp hj).choose_spec.1
        have hq2 : q.2 = j := (mem_image.mp hj).choose_spec.2
        have hq1 : q.1 ∈ D₁ := mem_image.mpr ⟨q, hqX, rfl⟩
        rw [hgj]
        simp only [hq1, ↓reduceDIte]
        set p := (mem_image.mp hq1).choose
        have hpX : p ∈ X := (mem_image.mp hq1).choose_spec.1
        have hp1 : p.1 = q.1 := (mem_image.mp hq1).choose_spec.2
        have hpq : p = q := (hInj p hpX q hqX).1 hp1
        exact (congrArg Prod.snd hpq).trans hq2
      · have hgj : g j = (e.symm ⟨j, hj⟩).val := by simp only [g, hj, ↓reduceDIte]
        have he1 : (e.symm ⟨j, hj⟩).val ∉ D₁ := (e.symm ⟨j, hj⟩).property
        change (if hi : g j ∈ D₁ then _ else _) = j
        rw [hgj]
        simp only [he1, ↓reduceDIte]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    refine ⟨⟨f, g, hfg_left, hfg_right⟩, fun x hx ↦ BooleanFunction.mem_permGraph_iff.mpr ?_⟩
    have hx1 : x.1 ∈ D₁ := mem_image.mpr ⟨x, hx, rfl⟩
    change (if hi : x.1 ∈ D₁ then (mem_image.mp hi).choose.2 else _) = x.2
    simp only [hx1, ↓reduceDIte]
    set p := (mem_image.mp hx1).choose
    have hpX : p ∈ X := (mem_image.mp hx1).choose_spec.1
    have hp1 : p.1 = x.1 := (mem_image.mp hx1).choose_spec.2
    exact congrArg Prod.snd ((hInj p hpX x hx).1 hp1)

/-- If `X` is a partial permutation on `Fin n × Fin n`, then the star of
`BooleanFunction.perfectMatchingGraphs n` at `X` has exact cardinality `(n - X.card)!`. -/
theorem card_starAt_perfectMatchingGraphs_eq {n : ℕ} {X : Finset (Fin n × Fin n)}
    (hX : X.IsPartialPerm n) :
    ((BooleanFunction.perfectMatchingGraphs n).starAt X).card = (n - X.card).factorial := by
  obtain ⟨σ₀, hσ₀⟩ := hX
  let D : Finset (Fin n) := X.image Prod.fst
  have hD : D.card = X.card := card_image_of_injOn fun x hx y hy hEq ↦
    Prod.ext hEq (by rw [← BooleanFunction.mem_permGraph_iff.mp (hσ₀ hx),
      ← BooleanFunction.mem_permGraph_iff.mp (hσ₀ hy), hEq])
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ X ⊆ BooleanFunction.permGraph n σ
  let Q : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun τ ↦ ∀ i ∈ D, τ i = i
  have hStarP : ((BooleanFunction.perfectMatchingGraphs n).starAt X).card = P.card := by
    symm
    refine card_nbij (BooleanFunction.permGraph n) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ BooleanFunction.permGraph_injective n h) (fun A hA ↦ ?_)
    · exact mem_coe.mpr (mem_starAt.mpr
        ⟨BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩,
          (mem_filter.mp (mem_coe.mp hσ)).2⟩)
    · obtain ⟨hAmem, hXA⟩ := mem_starAt.mp hA
      obtain ⟨σ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp hAmem
      exact ⟨σ, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hXA⟩), rfl⟩
  have hPQ : P.card = Q.card := by
    refine card_nbij' (fun σ ↦ σ₀⁻¹ * σ) (fun τ ↦ σ₀ * τ) ?_ ?_
      (fun σ _ ↦ mul_inv_cancel_left σ₀ σ) (fun τ _ ↦ inv_mul_cancel_left σ₀ τ)
    · intro σ hσ
      have hXσ : X ⊆ BooleanFunction.permGraph n σ := (mem_filter.mp (mem_coe.mp hσ)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun i hi ↦ ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      have h1 : σ x.1 = x.2 := BooleanFunction.mem_permGraph_iff.mp (hXσ hx)
      have h2 : σ₀ x.1 = x.2 := BooleanFunction.mem_permGraph_iff.mp (hσ₀ hx)
      simp [Equiv.Perm.mul_apply, h1, ← h2]
    · intro τ hτ
      have hfix : ∀ i ∈ D, τ i = i := (mem_filter.mp (mem_coe.mp hτ)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun x hx ↦ ?_⟩)
      rw [BooleanFunction.mem_permGraph_iff, Equiv.Perm.mul_apply,
        hfix x.1 (mem_image.mpr ⟨x, hx, rfl⟩)]
      exact BooleanFunction.mem_permGraph_iff.mp (hσ₀ hx)
  rw [hStarP, hPQ, Equiv.Perm.card_perm_fix, Fintype.card_fin, hD]

/-- If `X` is not a partial permutation on `Fin n × Fin n`, then the star of
`BooleanFunction.perfectMatchingGraphs n` at `X` is empty. -/
theorem card_starAt_perfectMatchingGraphs_eq_zero {n : ℕ} {X : Finset (Fin n × Fin n)}
    (hX : ¬ X.IsPartialPerm n) :
    ((BooleanFunction.perfectMatchingGraphs n).starAt X).card = 0 := by
  rw [card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_
  obtain ⟨hAmem, hXA⟩ := mem_starAt.mp hA
  obtain ⟨σ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp hAmem
  exact hX ⟨σ, hXA⟩

/-- For any `X : Finset (Fin n × Fin n)`,
`((BooleanFunction.perfectMatchingGraphs n).starAt X).card ≤ (n - X.card)!`. -/
theorem card_starAt_perfectMatchingGraphs_le {n : ℕ} (X : Finset (Fin n × Fin n)) :
    ((BooleanFunction.perfectMatchingGraphs n).starAt X).card ≤ (n - X.card).factorial := by
  by_cases hX : X.IsPartialPerm n
  · exact (card_starAt_perfectMatchingGraphs_eq hX).le
  · rw [card_starAt_perfectMatchingGraphs_eq_zero hX]
    exact Nat.zero_le _

end PartialPermutations

end Finset

end
