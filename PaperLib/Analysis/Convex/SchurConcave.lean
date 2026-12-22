/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization

/-!
# Schur-Convex and Schur-Concave Functions

Building on `PaperLib.Analysis.Convex.Majorization` (`TauCeti.incSort`, `TauCeti.decSort`,
`TauCeti.MajorizedBy`, `TauCeti.WeaklySubmajorizedBy`, `TauCeti.WeaklySupermajorizedBy`,
`TauCeti.IsMonotoneRobinHoodStep`), this module develops the domain-agnostic theory of Schur-convex
and Schur-concave functions on finite real tuples `Fin n → ℝ`: symmetric sets and convex-symmetric
containment under majorization, Robin Hood and two-coordinate pinch characterizations, symmetric
convex functions and separable sums, weak majorization transfer, elementary product inequalities on
`[0, ∞)^n` including boundary faces, and non-vacuity/sharpness witnesses.

## Main declarations

* `TauCeti.IsSymmetricSet`, `TauCeti.IsPermInvariantOn`, `TauCeti.IsPermInvariant`,
  `TauCeti.MajorizedBy.mem_of_convex_of_isSymmetricSet`, `TauCeti.convex_setOf_majorizedBy`,
  `TauCeti.majorizedBy_robinHood`, `TauCeti.majorizedBy_const_average`,
  `TauCeti.monotoneOn_iff_incSort_le_of_isPermInvariantOn`
* `TauCeti.IsSchurConvexOn`, `TauCeti.IsStrictSchurConvexOn`, `TauCeti.IsSchurConvex`,
  `TauCeti.IsSchurConcaveOn`, `TauCeti.IsSchurConcave`,
  `TauCeti.isSchurConvexOn_iff_isMonotoneRobinHoodStep`,
  `TauCeti.isSchurConcaveOn_iff_isMonotoneRobinHoodStep`, `TauCeti.isSchurConvexOn_iff_convex_swap`,
  `TauCeti.isSchurConcaveOn_iff_convex_swap`, `TauCeti.isSchurConvexOn_pi_iff_pinch`,
  `TauCeti.isSchurConcaveOn_pi_iff_pinch`
* `ConvexOn.isSchurConvexOn_of_isPermInvariantOn`,
  `ConcaveOn.isSchurConcaveOn_of_isPermInvariantOn`, `ConvexOn.isSchurConvexOn_sum`,
  `ConcaveOn.isSchurConcaveOn_sum`
* `TauCeti.IsSchurConcaveOn.le_of_weaklySupermajorizedBy`,
  `TauCeti.IsSchurConvexOn.le_of_weaklySubmajorizedBy`,
  `TauCeti.isSchurConcaveOn_and_monotoneOn_iff_weaklySupermajorizedBy`,
  `TauCeti.isSchurConvexOn_and_monotoneOn_iff_weaklySubmajorizedBy`
* `TauCeti.isSchurConcaveOn_prod_nonneg`, `TauCeti.monotoneOn_prod_nonneg`,
  `TauCeti.prod_le_prod_of_weaklySupermajorizedBy_nonneg`,
  `TauCeti.isSchurConcaveOn_prod_sq_nonneg`, `TauCeti.monotoneOn_prod_sq_nonneg`
* `TauCeti.exists_majorizedBy_strict_prod_fin2`,
  `TauCeti.exists_isSchurConcaveOn_not_monotoneOn_weaklySupermajorizedBy_fin2`,
  `TauCeti.not_isSchurConcave_prod_fin3`

## References

* Tanvi Jain, *Sums and products of symplectic eigenvalues*, arXiv:2108.10741 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace TauCeti

/-! ### 1. Symmetric sets, permutation invariance, and Schur monotonicity -/

section BasicAPI

variable {n : ℕ}

/-- A set `s ⊆ (Fin n → ℝ)` is **symmetric** (permutation-invariant) if precomposing any member
with a coordinate permutation keeps it in `s`. -/
def IsSymmetricSet (s : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s

theorem isSymmetricSet_def {s : Set (Fin n → ℝ)} :
    IsSymmetricSet s ↔ ∀ ⦃x⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s := by rw [IsSymmetricSet]

theorem isSymmetricSet_iff {s : Set (Fin n → ℝ)} :
    IsSymmetricSet s ↔ ∀ ⦃x⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ s := isSymmetricSet_def

theorem isSymmetricSet_empty : IsSymmetricSet (∅ : Set (Fin n → ℝ)) := fun _ hx _ ↦ False.elim hx

theorem isSymmetricSet_univ : IsSymmetricSet (Set.univ : Set (Fin n → ℝ)) :=
  fun _ _ _ ↦ Set.mem_univ _

/-- Every diagonal Cartesian power `{x : Fin n → ℝ | ∀ i, x i ∈ I}` is symmetric. -/
theorem isSymmetricSet_pi (I : Set ℝ) : IsSymmetricSet {x : Fin n → ℝ | ∀ i, x i ∈ I} :=
  fun _ hx σ i ↦ hx (σ i)

/-- Every Cartesian power `Set.pi Set.univ fun _ ↦ I` is symmetric. -/
theorem isSymmetricSet_pi_univ (I : Set ℝ) :
    IsSymmetricSet (Set.pi Set.univ fun _ : Fin n ↦ I) :=
  fun _ hx σ i hi ↦ hx (σ i) hi

/-- The nonnegative orthant `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}` is symmetric. -/
theorem isSymmetricSet_nonneg : IsSymmetricSet {x : Fin n → ℝ | ∀ i, 0 ≤ x i} :=
  isSymmetricSet_pi (Set.Ici 0)

/-- The strictly positive orthant `{x : Fin n → ℝ | ∀ i, 0 < x i}` is symmetric. -/
theorem isSymmetricSet_pos : IsSymmetricSet {x : Fin n → ℝ | ∀ i, 0 < x i} :=
  isSymmetricSet_pi (Set.Ioi 0)

private lemma convex_pi_setOf {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ {x : Fin n → ℝ | ∀ i, x i ∈ I} :=
  fun _ hu _ hv _ _ ha hb hab i ↦ hI (hu i) (hv i) ha hb hab

namespace IsSymmetricSet
theorem inter {s t : Set (Fin n → ℝ)} (hs : IsSymmetricSet s) (ht : IsSymmetricSet t) :
    IsSymmetricSet (s ∩ t) := fun _ hx σ ↦ ⟨hs hx.1 σ, ht hx.2 σ⟩

theorem union {s t : Set (Fin n → ℝ)} (hs : IsSymmetricSet s) (ht : IsSymmetricSet t) :
    IsSymmetricSet (s ∪ t) :=
  fun _ hx σ ↦ hx.elim (fun h ↦ Or.inl (hs h σ)) (fun h ↦ Or.inr (ht h σ))

theorem comp_perm_mem_iff {s : Set (Fin n → ℝ)} (hs : IsSymmetricSet s) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ s ↔ x ∈ s :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using hs h σ.symm, fun h ↦ hs h σ⟩

theorem swap {s : Set (Fin n → ℝ)} (hs : IsSymmetricSet s) {x : Fin n → ℝ} (hx : x ∈ s)
    (i j : Fin n) : x ∘ Equiv.swap i j ∈ s := hs hx (Equiv.swap i j)

theorem interior {s : Set (Fin n → ℝ)} (hs : IsSymmetricSet s) :
    IsSymmetricSet (_root_.interior s) := by
  intro x hx σ
  let U : Set (Fin n → ℝ) := (fun z : Fin n → ℝ ↦ z ∘ σ.symm) ⁻¹' _root_.interior s
  have hUopen : IsOpen U :=
    isOpen_interior.preimage (continuous_pi fun i ↦ continuous_apply (σ.symm i))
  have hxU : x ∘ σ ∈ U := by
    change (x ∘ σ) ∘ σ.symm ∈ _root_.interior s
    simpa [Function.comp_assoc] using hx
  have hUsub : U ⊆ s := fun z hz ↦ by
    have hz' : z ∘ σ.symm ∈ s := interior_subset hz
    simpa [Function.comp_assoc] using hs hz' σ
  exact interior_maximal hUsub hUopen hxU

theorem incSort_mem {s : Set (Fin n → ℝ)} (hs : IsSymmetricSet s) {x : Fin n → ℝ} (hx : x ∈ s) :
    incSort x ∈ s := by rw [incSort_def]; exact hs hx (Tuple.sort x)

theorem decSort_mem {s : Set (Fin n → ℝ)} (hs : IsSymmetricSet s) {x : Fin n → ℝ} (hx : x ∈ s) :
    decSort x ∈ s := by rw [decSort_eq_comp_sortDesc]; exact hs hx (Tuple.sortDesc x)
end IsSymmetricSet

private lemma perm_fin2_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  rcases h0 with h0 | h0
  · left
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h0
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      exact Fin.ext (by change (σ 1 : ℕ) = 1; omega)
  · right
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · simpa using h0
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      simpa using Fin.ext (show (σ 1 : ℕ) = (0 : Fin 2).val by change (σ 1 : ℕ) = 0; omega)

private lemma comp_swap_fin2 (x : Fin 2 → ℝ) : x ∘ Equiv.swap 0 1 = ![x 1, x 0] := by
  ext i; fin_cases i <;> rfl

/-- On `Fin 2 → ℝ`, a set `s` is symmetric iff swapping the two coordinates preserves membership
in `s`. -/
theorem isSymmetricSet_fin2_iff {s : Set (Fin 2 → ℝ)} :
    IsSymmetricSet s ↔ ∀ x ∈ s, ![x 1, x 0] ∈ s := by
  refine ⟨fun h x hx ↦ comp_swap_fin2 x ▸ h hx (Equiv.swap 0 1), fun h x hx σ ↦ ?_⟩
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
  · exact hx
  · exact comp_swap_fin2 x ▸ h x hx

/-- **Symmetric convex containment under majorization:** if `s ⊆ (Fin n → ℝ)` is convex and
symmetric, `y ∈ s`, and `x ≺ y`, then `x ∈ s`. -/
theorem MajorizedBy.mem_of_convex_of_isSymmetricSet {s : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hs_conv : Convex ℝ s) (hs_symm : IsSymmetricSet s) (hy : y ∈ s) :
    x ∈ s := by
  have hdec : decSort x ∈ s :=
    mem_of_prefixSum_le_of_sum_eq
      (fun u hu i j δ hδ hδ' ↦ hs_conv.robinHood_mem hu (hs_symm hu (Equiv.swap i j)) hδ hδ')
      (hs_symm.decSort_mem hy) (decSort_antitone x)
      (weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy)
      (by rw [sum_decSort, sum_decSort, hxy.sum_eq])
  have hx_eq : x = decSort x ∘ (Tuple.sortDesc x).symm := by ext i; simp [decSort_eq_comp_sortDesc]
  rw [hx_eq]; exact hs_symm hdec (Tuple.sortDesc x).symm

/-- For every `y : Fin n → ℝ`, the majorization sublevel set `{x | MajorizedBy x y}` is
symmetric. -/
theorem isSymmetricSet_setOf_majorizedBy (y : Fin n → ℝ) :
    IsSymmetricSet {x : Fin n → ℝ | MajorizedBy x y} := fun _ hx σ ↦ hx.comp_perm_left σ

/-- For every `y : Fin n → ℝ`, the majorization sublevel set `{x | MajorizedBy x y}` is convex. -/
theorem convex_setOf_majorizedBy (y : Fin n → ℝ) :
    Convex ℝ {x : Fin n → ℝ | MajorizedBy x y} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, hx₁.sum_eq, hx₂.sum_eq, ← add_mul, hab, one_mul]⟩
  rw [← prefixSum_min k, ← prefixSum_min k (decSort y)]
  set m := min k n
  set z := a • x₁ + b • x₂
  set S : Finset (Fin n) :=
    (univ.filter fun i : Fin n ↦ i.val < m).map (Tuple.sortDesc z).toEmbedding
  have hbij : (univ.filter fun i : Fin n ↦ i.val < m) =
      univ.map (Fin.castLEEmb (min_le_right k n)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hScard : S.card = m := by rw [card_map, hbij, card_map, card_fin]
  have hps : prefixSum m (decSort z) = ∑ i ∈ S, z i := by
    rw [prefixSum_def, sum_map]; exact sum_congr rfl fun i _ ↦ by rw [decSort_eq_comp_sortDesc]; rfl
  have h1 : ∑ i ∈ S, x₁ i ≤ prefixSum m (decSort y) :=
    (hScard ▸ sum_le_prefixSum_decSort x₁ S).trans
      (weaklySubmajorizedBy_def.mp hx₁.weaklySubmajorizedBy m)
  have h2 : ∑ i ∈ S, x₂ i ≤ prefixSum m (decSort y) :=
    (hScard ▸ sum_le_prefixSum_decSort x₂ S).trans
      (weaklySubmajorizedBy_def.mp hx₂.weaklySubmajorizedBy m)
  calc
    prefixSum m (decSort z) = a * ∑ i ∈ S, x₁ i + b * ∑ i ∈ S, x₂ i := by
      rw [hps]
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    _ ≤ a * prefixSum m (decSort y) + b * prefixSum m (decSort y) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = prefixSum m (decSort y) := by rw [← add_mul, hab, one_mul]

/-- Any convex combination of `x` with a transposition `x ∘ Equiv.swap p q` is majorized by `x`. -/
theorem majorizedBy_convex_swap (x : Fin n → ℝ) (p q : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MajorizedBy ((1 - t) • x + t • (x ∘ Equiv.swap p q)) x :=
  (convex_setOf_majorizedBy x) (MajorizedBy.refl x)
    ((MajorizedBy.refl x).comp_perm_left (Equiv.swap p q))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Zero-mass Robin Hood transfer leaves `x` unchanged. -/
theorem robinHood_zero (x : Fin n → ℝ) (i j : Fin n) : robinHood x i j 0 = x := by
  rcases eq_or_ne i j with rfl | hij
  · exact robinHood_self x i 0
  · ext k
    by_cases hki : k = i
    · subst hki; simp [robinHood_apply_left x hij]
    · by_cases hkj : k = j
      · subst hkj; simp [robinHood_apply_right x hij]
      · simp [robinHood_apply_of_ne x hki hkj]

/-- Mirror-swap symmetry of a Robin Hood transfer for distinct indices `i ≠ j`. -/
theorem robinHood_swap_symm (u : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (δ : ℝ) :
    robinHood u i j δ = robinHood u i j (u i - u j - δ) ∘ Equiv.swap i j := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp only [comp_apply, Equiv.swap_apply_left, robinHood_apply_left u hij,
      robinHood_apply_right u hij]
    ring
  · by_cases hkj : k = j
    · subst hkj
      simp only [comp_apply, Equiv.swap_apply_right, robinHood_apply_right u hij,
        robinHood_apply_left u hij]
      ring
    · simp [comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, robinHood_apply_of_ne u hki hkj]

/-- Algebraic affine-line form of a Robin Hood transfer:
`robinHood u i j δ = u + δ • (Pi.single j 1 - Pi.single i 1)`. -/
theorem robinHood_eq_add_smul (u : Fin n → ℝ) (i j : Fin n) (δ : ℝ) :
    robinHood u i j δ =
      u + δ • (Pi.single (M := fun _ ↦ ℝ) j 1 - Pi.single (M := fun _ ↦ ℝ) i 1) := by
  ext k
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rcases eq_or_ne k i with rfl | hki
    · rw [robinHood_apply_left u hij]
      simp [hij.symm, sub_eq_add_neg]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [robinHood_apply_right u hij]
        simp [hij]
      · rw [robinHood_apply_of_ne u hki hkj]
        simp [hki, hkj]

/-- An elementary Robin Hood transfer `robinHood x i j δ` with `0 ≤ δ ≤ x i - x j` is majorized by
`x` for every (not necessarily sorted) tuple `x : Fin n → ℝ`. -/
theorem majorizedBy_robinHood (x : Fin n → ℝ) (i j : Fin n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ x i - x j) : MajorizedBy (robinHood x i j δ) x :=
  (convex_setOf_majorizedBy x).robinHood_mem (MajorizedBy.refl x)
    ((MajorizedBy.refl x).comp_perm_left (Equiv.swap i j)) hδ hδ'

/-- Adding the same constant `c` to every coordinate preserves `MajorizedBy`. -/
theorem MajorizedBy.add_const {x y : Fin n → ℝ} (hxy : MajorizedBy x y) (c : ℝ) :
    MajorizedBy (fun i ↦ x i + c) (fun i ↦ y i + c) := by
  have hmono : Monotone (fun t : ℝ ↦ t + c) := fun _ _ h ↦ add_le_add_left h c
  have hinc (w : Fin n → ℝ) : incSort (fun i ↦ w i + c) = fun i ↦ incSort w i + c :=
    incSort_comp_monotone hmono w
  rw [majorizedBy_def, weaklySupermajorizedBy_def]
  refine ⟨fun k ↦ ?_, by simp [sum_add_distrib, hxy.sum_eq]⟩
  rw [hinc, hinc, show (fun i ↦ incSort y i + c) = incSort y + fun _ ↦ c from rfl,
    show (fun i ↦ incSort x i + c) = incSort x + fun _ ↦ c from rfl,
    prefixSum_add, prefixSum_add]
  exact add_le_add_left (weaklySupermajorizedBy_def.mp hxy.weaklySupermajorizedBy k) _

/-- For `0 < n`, the constant-coordinate average `fun _ ↦ (∑ r, z r) / n` is majorized by `z`. -/
theorem majorizedBy_const_average {z : Fin n → ℝ} (hn : 0 < n) :
    MajorizedBy (fun _ : Fin n ↦ (∑ r, z r) / (n : ℝ)) z := by
  set μ : ℝ := (∑ r, z r) / (n : ℝ)
  set zBar : Fin n → ℝ := fun _ ↦ μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_bar : ∑ i : Fin n, zBar i = ∑ r, z r := by
    simp only [zBar, μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_pos.ne'
  have hinc_bar : incSort zBar = zBar := incSort_eq_self_of_monotone antitone_const.dual_right
  rw [majorizedBy_def, weaklySupermajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum_bar⟩
  rw [← prefixSum_min k, ← prefixSum_min k (incSort zBar), hinc_bar]
  set m := min k n
  have hm_le : m ≤ n := min_le_right k n
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [hm0]
  · rcases hm_le.eq_or_lt with hmn | hmlt
    · rw [hmn, prefixSum_of_le le_rfl, prefixSum_of_le le_rfl, sum_incSort, hsum_bar]
    · set idx : Fin n := ⟨m - 1, by omega⟩
      set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.val < m
      set B : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ i.val < m
      have hbij : A = univ.map (Fin.castLEEmb hm_le) := by
        ext i; simp only [A, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      have hAcard : A.card = m := by rw [hbij, card_map, card_fin]
      have hAB : A.card + B.card = n := by
        simpa only [A, B, card_univ, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
            (fun i : Fin n ↦ i.val < m)
      have hBcard : B.card = n - m := by omega
      have hA_le : ∑ i ∈ A, incSort z i ≤ (m : ℝ) * incSort z idx := by
        simpa [hAcard, nsmul_eq_mul] using
          sum_le_card_nsmul A (incSort z) (incSort z idx) fun i hi ↦
            incSort_monotone z (Fin.le_def.mpr (by have := (mem_filter.mp hi).2; simp [idx]; omega))
      have hB_ge : ((n - m : ℕ) : ℝ) * incSort z idx ≤ ∑ i ∈ B, incSort z i := by
        simpa [hBcard, nsmul_eq_mul] using
          card_nsmul_le_sum B (incSort z) (incSort z idx) fun i hi ↦
            incSort_monotone z (Fin.le_def.mpr (by have := (mem_filter.mp hi).2; simp [idx]; omega))
      have hsplit : ∑ i ∈ A, incSort z i + ∑ i ∈ B, incSort z i = ∑ r, z r := by
        rw [sum_filter_add_sum_filter_not, sum_incSort]
      have hps_bar : prefixSum m zBar = (m : ℝ) * μ := by
        rw [prefixSum_def, sum_const, hAcard, nsmul_eq_mul]
      rw [prefixSum_def, hps_bar]
      have h1 := mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg (n - m))
      have h2 := mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg m)
      have hmid : ((n - m : ℕ) : ℝ) * ((m : ℝ) * incSort z idx) =
          (m : ℝ) * (((n - m : ℕ) : ℝ) * incSort z idx) := by ring
      have hcast : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm_le
      have hsum_nm : ((n - m : ℕ) : ℝ) * ∑ i ∈ A, incSort z i +
          (m : ℝ) * ∑ i ∈ A, incSort z i = (n : ℝ) * ∑ i ∈ A, incSort z i := by
        rw [← add_mul, hcast]
      have hsum_rhs : (m : ℝ) * ∑ i ∈ B, incSort z i + (m : ℝ) * ∑ i ∈ A, incSort z i =
          (m : ℝ) * ∑ r, z r := by rw [← mul_add, add_comm, hsplit]
      have hmul_le : (n : ℝ) * ∑ i ∈ A, incSort z i ≤ (m : ℝ) * ∑ r, z r := by
        linarith [h1, h2, hmid, hsum_nm, hsum_rhs]
      change ∑ i ∈ A, incSort z i ≤ (m : ℝ) * ((∑ r, z r) / (n : ℝ))
      rw [← mul_div_assoc, le_div_iff₀ hn_pos]
      linarith [hmul_le]

/-- A function `φ : (Fin n → ℝ) → ℝ` is **permutation-invariant on `s`** if `φ (x ∘ σ) = φ x`
for every `x ∈ s` and every permutation `σ : Equiv.Perm (Fin n)`. -/
def IsPermInvariantOn (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x

/-- A function `φ : (Fin n → ℝ) → ℝ` is globally **permutation-invariant** if `φ (x ∘ σ) = φ x`
for every tuple `x` and every permutation `σ : Equiv.Perm (Fin n)`. -/
def IsPermInvariant (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), φ (x ∘ σ) = φ x

theorem isPermInvariantOn_def {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsPermInvariantOn s φ ↔ ∀ ⦃x⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x := by
  rw [IsPermInvariantOn]

theorem isPermInvariantOn_iff {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsPermInvariantOn s φ ↔ ∀ ⦃x⦄, x ∈ s → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x :=
  isPermInvariantOn_def

theorem isPermInvariant_def {φ : (Fin n → ℝ) → ℝ} :
    IsPermInvariant φ ↔ ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), φ (x ∘ σ) = φ x := by
  rw [IsPermInvariant]

theorem isPermInvariant_iff {φ : (Fin n → ℝ) → ℝ} :
    IsPermInvariant φ ↔ ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), φ (x ∘ σ) = φ x :=
  isPermInvariant_def

theorem isPermInvariant_iff_isPermInvariantOn_univ {φ : (Fin n → ℝ) → ℝ} :
    IsPermInvariant φ ↔ IsPermInvariantOn Set.univ φ :=
  ⟨fun h x _ σ ↦ h x σ, fun h x σ ↦ h (Set.mem_univ x) σ⟩

namespace IsPermInvariant
theorem isPermInvariantOn {φ : (Fin n → ℝ) → ℝ} (h : IsPermInvariant φ) (s : Set (Fin n → ℝ)) :
    IsPermInvariantOn s φ := fun x _ σ ↦ h x σ

theorem apply_incSort_eq {φ : (Fin n → ℝ) → ℝ} (h : IsPermInvariant φ) (x : Fin n → ℝ) :
    φ (incSort x) = φ x := by rw [incSort_def]; exact h x (Tuple.sort x)

theorem apply_decSort_eq {φ : (Fin n → ℝ) → ℝ} (h : IsPermInvariant φ) (x : Fin n → ℝ) :
    φ (decSort x) = φ x := by rw [decSort_eq_comp_sortDesc]; exact h x (Tuple.sortDesc x)
end IsPermInvariant

theorem isPermInvariantOn_const (s : Set (Fin n → ℝ)) (c : ℝ) :
    IsPermInvariantOn s (fun _ ↦ c) :=
  fun _ _ _ ↦ rfl

namespace IsPermInvariantOn
theorem mono {s t : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (h : IsPermInvariantOn t φ) (hst : s ⊆ t) : IsPermInvariantOn s φ := fun _ hx σ ↦ h (hst hx) σ

theorem neg {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} (h : IsPermInvariantOn s φ) :
    IsPermInvariantOn s (-φ) :=
  fun _ hx σ ↦ neg_inj.mpr (h hx σ)

theorem add {s : Set (Fin n → ℝ)} {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : IsPermInvariantOn s φ) (hψ : IsPermInvariantOn s ψ) : IsPermInvariantOn s (φ + ψ) :=
  fun _ hx σ ↦ by simp only [Pi.add_apply, hφ hx σ, hψ hx σ]

theorem sub {s : Set (Fin n → ℝ)} {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : IsPermInvariantOn s φ) (hψ : IsPermInvariantOn s ψ) : IsPermInvariantOn s (φ - ψ) :=
  fun _ hx σ ↦ by simp only [Pi.sub_apply, hφ hx σ, hψ hx σ]

theorem const_smul {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} (h : IsPermInvariantOn s φ)
    (c : ℝ) : IsPermInvariantOn s (c • φ) :=
  fun _ hx σ ↦ by simp only [Pi.smul_apply, smul_eq_mul, h hx σ]

theorem comp {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} (h : IsPermInvariantOn s φ)
    (g : ℝ → ℝ) : IsPermInvariantOn s (g ∘ φ) :=
  fun _ hx σ ↦ by simp only [Function.comp_apply, h hx σ]

theorem apply_incSort_eq {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (h : IsPermInvariantOn s φ) {x : Fin n → ℝ} (hx : x ∈ s) : φ (incSort x) = φ x := by
  rw [incSort_def]; exact h hx (Tuple.sort x)

theorem apply_decSort_eq {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (h : IsPermInvariantOn s φ) {x : Fin n → ℝ} (hx : x ∈ s) : φ (decSort x) = φ x := by
  rw [decSort_eq_comp_sortDesc]; exact h hx (Tuple.sortDesc x)

theorem eq_of_incSort_eq {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (h : IsPermInvariantOn s φ) {x y : Fin n → ℝ} (hy : y ∈ s) (hsort : incSort x = incSort y) :
    φ x = φ y := by obtain ⟨σ, rfl⟩ := incSort_eq_iff_exists_perm.mp hsort; exact h hy σ
end IsPermInvariantOn

/-- On a symmetric domain `s`, permutation invariance of `φ` is equivalent to invariance under
all transpositions `Equiv.swap i j`. -/
theorem isPermInvariantOn_iff_swap {s : Set (Fin n → ℝ)} (hs : IsSymmetricSet s)
    {φ : (Fin n → ℝ) → ℝ} :
    IsPermInvariantOn s φ ↔ ∀ ⦃x⦄, x ∈ s → ∀ i j : Fin n, φ (x ∘ Equiv.swap i j) = φ x := by
  refine ⟨fun h _ hx i j ↦ h hx (Equiv.swap i j), fun hswap x hx σ ↦ ?_⟩
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ a b _ ih =>
    have hcomp : x ∘ ⇑(σ * Equiv.swap a b) = (x ∘ ⇑σ) ∘ ⇑(Equiv.swap a b) := by
      ext i; simp [Equiv.Perm.coe_mul]
    rw [hcomp, hswap (hs hx σ) a b, ih]

/-- On `Fin 2 → ℝ`, a function `φ` is permutation-invariant on `s` iff `φ ![x 1, x 0] = φ x` for
all `x ∈ s`. -/
theorem isPermInvariantOn_fin2_iff {s : Set (Fin 2 → ℝ)} {φ : (Fin 2 → ℝ) → ℝ} :
    IsPermInvariantOn s φ ↔ ∀ x ∈ s, φ ![x 1, x 0] = φ x := by
  refine ⟨fun h x hx ↦ comp_swap_fin2 x ▸ h hx (Equiv.swap 0 1), fun h x hx σ ↦ ?_⟩
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
  · rfl
  · exact comp_swap_fin2 x ▸ h x hx

/-- On a symmetric set `s`, coordinatewise monotonicity (`MonotoneOn φ s`) of a
permutation-invariant function `φ` is equivalent to monotonicity in `incSort x ≤ incSort y`. -/
theorem monotoneOn_iff_incSort_le_of_isPermInvariantOn {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hs : IsSymmetricSet s) (hφ : IsPermInvariantOn s φ) :
    MonotoneOn φ s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → incSort x ≤ incSort y → φ x ≤ φ y := by
  refine ⟨fun hmono x hx y hy hle ↦ ?_, fun h x hx y hy hxy ↦ h hx hy (incSort_mono hxy)⟩
  rw [← hφ.apply_incSort_eq hx, ← hφ.apply_incSort_eq hy]
  exact hmono (hs.incSort_mem hx) (hs.incSort_mem hy) hle

/-- On a symmetric set `s`, coordinatewise antitonicity (`AntitoneOn φ s`) of a
permutation-invariant function `φ` is equivalent to antitonicity in `incSort x ≤ incSort y`. -/
theorem antitoneOn_iff_incSort_le_of_isPermInvariantOn {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hs : IsSymmetricSet s) (hφ : IsPermInvariantOn s φ) :
    AntitoneOn φ s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → incSort x ≤ incSort y → φ y ≤ φ x := by
  refine ⟨fun hanti x hx y hy hle ↦ ?_, fun h x hx y hy hxy ↦ h hx hy (incSort_mono hxy)⟩
  rw [← hφ.apply_incSort_eq hx, ← hφ.apply_incSort_eq hy]
  exact hanti (hs.incSort_mem hx) (hs.incSort_mem hy) hle

/-- Global coordinatewise monotonicity of a permutation-invariant function is equivalent to
monotonicity with respect to `incSort x ≤ incSort y`. -/
theorem monotone_iff_incSort_le_of_isPermInvariant {φ : (Fin n → ℝ) → ℝ} (hφ : IsPermInvariant φ) :
    Monotone φ ↔ ∀ ⦃x y : Fin n → ℝ⦄, incSort x ≤ incSort y → φ x ≤ φ y := by
  rw [← monotoneOn_univ, monotoneOn_iff_incSort_le_of_isPermInvariantOn isSymmetricSet_univ
    (hφ.isPermInvariantOn Set.univ)]
  exact ⟨fun h x y hle ↦ h (Set.mem_univ x) (Set.mem_univ y) hle, fun h _ _ _ _ hle ↦ h hle⟩

/-- A function `φ : (Fin n → ℝ) → ℝ` is **Schur-convex on `s`** if `x ≺ y` in `s` implies
`φ x ≤ φ y`. -/
def IsSchurConvexOn (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → φ x ≤ φ y

/-- A function `φ : (Fin n → ℝ) → ℝ` is globally **Schur-convex** if `x ≺ y` implies `φ x ≤ φ y`. -/
def IsSchurConvex (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → φ x ≤ φ y

/-- A function `φ : (Fin n → ℝ) → ℝ` is **Schur-concave on `s`** if `x ≺ y` in `s` implies
`φ y ≤ φ x`. -/
def IsSchurConcaveOn (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → φ y ≤ φ x

/-- A function `φ : (Fin n → ℝ) → ℝ` is globally **Schur-concave** if `x ≺ y` implies
`φ y ≤ φ x`. -/
def IsSchurConcave (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → φ y ≤ φ x

theorem isSchurConvexOn_def {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvexOn s φ ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → φ x ≤ φ y := by
  rw [IsSchurConvexOn]

theorem isSchurConvexOn_iff {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvexOn s φ ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → φ x ≤ φ y :=
  isSchurConvexOn_def

theorem isSchurConvex_def {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvex φ ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → φ x ≤ φ y := by rw [IsSchurConvex]

theorem isSchurConvex_iff {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvex φ ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → φ x ≤ φ y := isSchurConvex_def

theorem isSchurConcaveOn_def {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn s φ ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → φ y ≤ φ x := by
  rw [IsSchurConcaveOn]

theorem isSchurConcaveOn_iff {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn s φ ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → φ y ≤ φ x :=
  isSchurConcaveOn_def

theorem isSchurConcave_def {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcave φ ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → φ y ≤ φ x := by rw [IsSchurConcave]

theorem isSchurConcave_iff {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcave φ ↔ ∀ ⦃x y : Fin n → ℝ⦄, MajorizedBy x y → φ y ≤ φ x := isSchurConcave_def

theorem isSchurConvex_iff_isSchurConvexOn_univ {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvex φ ↔ IsSchurConvexOn Set.univ φ :=
  ⟨fun h _ _ _ _ hxy ↦ h hxy, fun h _ _ hxy ↦ h (Set.mem_univ _) (Set.mem_univ _) hxy⟩

theorem isSchurConcave_iff_isSchurConcaveOn_univ {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcave φ ↔ IsSchurConcaveOn Set.univ φ :=
  ⟨fun h _ _ _ _ hxy ↦ h hxy, fun h _ _ hxy ↦ h (Set.mem_univ _) (Set.mem_univ _) hxy⟩

/-- Negation duality: `φ` is Schur-concave on `s` if and only if `-φ` is Schur-convex on `s`. -/
theorem isSchurConcaveOn_iff_neg_isSchurConvexOn {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn s φ ↔ IsSchurConvexOn s (-φ) := by
  simp only [isSchurConcaveOn_iff, isSchurConvexOn_iff, Pi.neg_apply, neg_le_neg_iff]

theorem isSchurConvexOn_iff_neg_isSchurConcaveOn {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvexOn s φ ↔ IsSchurConcaveOn s (-φ) := by
  simp only [isSchurConvexOn_iff, isSchurConcaveOn_iff, Pi.neg_apply, neg_le_neg_iff]

theorem isSchurConcave_iff_neg_isSchurConvex {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcave φ ↔ IsSchurConvex (-φ) := by
  simp only [isSchurConcave_iff, isSchurConvex_iff, Pi.neg_apply, neg_le_neg_iff]

theorem isSchurConvex_iff_neg_isSchurConcave {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvex φ ↔ IsSchurConcave (-φ) := by
  simp only [isSchurConvex_iff, isSchurConcave_iff, Pi.neg_apply, neg_le_neg_iff]

theorem isSchurConvexOn_const (s : Set (Fin n → ℝ)) (c : ℝ) : IsSchurConvexOn s (fun _ ↦ c) :=
  fun _ _ _ _ _ ↦ le_rfl

theorem isSchurConcaveOn_const (s : Set (Fin n → ℝ)) (c : ℝ) : IsSchurConcaveOn s (fun _ ↦ c) :=
  fun _ _ _ _ _ ↦ le_rfl

theorem isSchurConvex_const (c : ℝ) : IsSchurConvex (fun _ : Fin n → ℝ ↦ c) := fun _ _ _ ↦ le_rfl

theorem isSchurConcave_const (c : ℝ) : IsSchurConcave (fun _ : Fin n → ℝ ↦ c) := fun _ _ _ ↦ le_rfl

namespace IsSchurConvexOn
variable {s t : Set (Fin n → ℝ)} {φ ψ : (Fin n → ℝ) → ℝ}

theorem mono (hφ : IsSchurConvexOn t φ) (hst : s ⊆ t) : IsSchurConvexOn s φ :=
  fun _ hx _ hy hxy ↦ hφ (hst hx) (hst hy) hxy

theorem neg (hφ : IsSchurConvexOn s φ) : IsSchurConcaveOn s (-φ) :=
  isSchurConvexOn_iff_neg_isSchurConcaveOn.mp hφ

theorem add (hφ : IsSchurConvexOn s φ) (hψ : IsSchurConvexOn s ψ) : IsSchurConvexOn s (φ + ψ) :=
  fun _ hx _ hy hxy ↦ add_le_add (hφ hx hy hxy) (hψ hx hy hxy)

theorem smul (hφ : IsSchurConvexOn s φ) {c : ℝ} (hc : 0 ≤ c) : IsSchurConvexOn s (c • φ) :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hφ hx hy hxy) hc

theorem comp_monotone (hφ : IsSchurConvexOn s φ) {g : ℝ → ℝ} (hg : Monotone g) :
    IsSchurConvexOn s (g ∘ φ) := fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

theorem comp_antitone (hφ : IsSchurConvexOn s φ) {g : ℝ → ℝ} (hg : Antitone g) :
    IsSchurConcaveOn s (g ∘ φ) := fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

theorem comp_monotoneOn (hφ : IsSchurConvexOn s φ) {u : Set ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g u) (hmaps : Set.MapsTo φ s u) : IsSchurConvexOn s (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hmaps hx) (hmaps hy) (hφ hx hy hxy)

theorem comp_antitoneOn (hφ : IsSchurConvexOn s φ) {u : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g u) (hmaps : Set.MapsTo φ s u) : IsSchurConcaveOn s (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hmaps hx) (hmaps hy) (hφ hx hy hxy)

/-- Every function Schur-convex on a symmetric set `s` is permutation-invariant on `s`. -/
theorem isPermInvariantOn (hφ : IsSchurConvexOn s φ) (hs : IsSymmetricSet s) :
    IsPermInvariantOn s φ :=
  fun x hx σ ↦ le_antisymm
    (hφ (hs hx σ) hx ((MajorizedBy.refl x).comp_perm_left σ))
    (hφ hx (hs hx σ) ((MajorizedBy.refl x).comp_perm_right σ))

/-- On a symmetric set `s`, a Schur-convex function agrees with its value on `incSort x`. -/
theorem apply_incSort_eq (hφ : IsSchurConvexOn s φ) (hs : IsSymmetricSet s)
    {x : Fin n → ℝ} (hx : x ∈ s) : φ (incSort x) = φ x :=
  (hφ.isPermInvariantOn hs).apply_incSort_eq hx

theorem apply_decSort_eq (hφ : IsSchurConvexOn s φ) (hs : IsSymmetricSet s)
    {x : Fin n → ℝ} (hx : x ∈ s) : φ (decSort x) = φ x :=
  (hφ.isPermInvariantOn hs).apply_decSort_eq hx
end IsSchurConvexOn

namespace IsSchurConcaveOn
variable {s t : Set (Fin n → ℝ)} {φ ψ : (Fin n → ℝ) → ℝ}

theorem mono (hφ : IsSchurConcaveOn t φ) (hst : s ⊆ t) : IsSchurConcaveOn s φ :=
  fun _ hx _ hy hxy ↦ hφ (hst hx) (hst hy) hxy

theorem neg (hφ : IsSchurConcaveOn s φ) : IsSchurConvexOn s (-φ) :=
  isSchurConcaveOn_iff_neg_isSchurConvexOn.mp hφ

theorem add (hφ : IsSchurConcaveOn s φ) (hψ : IsSchurConcaveOn s ψ) : IsSchurConcaveOn s (φ + ψ) :=
  fun _ hx _ hy hxy ↦ add_le_add (hφ hx hy hxy) (hψ hx hy hxy)

theorem smul (hφ : IsSchurConcaveOn s φ) {c : ℝ} (hc : 0 ≤ c) : IsSchurConcaveOn s (c • φ) :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hφ hx hy hxy) hc

theorem comp_monotone (hφ : IsSchurConcaveOn s φ) {g : ℝ → ℝ} (hg : Monotone g) :
    IsSchurConcaveOn s (g ∘ φ) := fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

theorem comp_antitone (hφ : IsSchurConcaveOn s φ) {g : ℝ → ℝ} (hg : Antitone g) :
    IsSchurConvexOn s (g ∘ φ) := fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

theorem comp_monotoneOn (hφ : IsSchurConcaveOn s φ) {u : Set ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g u) (hmaps : Set.MapsTo φ s u) : IsSchurConcaveOn s (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hmaps hy) (hmaps hx) (hφ hx hy hxy)

theorem comp_antitoneOn (hφ : IsSchurConcaveOn s φ) {u : Set ℝ} {g : ℝ → ℝ}
    (hg : AntitoneOn g u) (hmaps : Set.MapsTo φ s u) : IsSchurConvexOn s (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hmaps hy) (hmaps hx) (hφ hx hy hxy)

/-- Every function Schur-concave on a symmetric set `s` is permutation-invariant on `s`. -/
theorem isPermInvariantOn (hφ : IsSchurConcaveOn s φ) (hs : IsSymmetricSet s) :
    IsPermInvariantOn s φ := fun _ hx σ ↦ neg_inj.mp (hφ.neg.isPermInvariantOn hs hx σ)

/-- On a symmetric set `s`, a Schur-concave function agrees with its value on `incSort x`. -/
theorem apply_incSort_eq (hφ : IsSchurConcaveOn s φ) (hs : IsSymmetricSet s)
    {x : Fin n → ℝ} (hx : x ∈ s) : φ (incSort x) = φ x :=
  (hφ.isPermInvariantOn hs).apply_incSort_eq hx

theorem apply_decSort_eq (hφ : IsSchurConcaveOn s φ) (hs : IsSymmetricSet s)
    {x : Fin n → ℝ} (hx : x ∈ s) : φ (decSort x) = φ x :=
  (hφ.isPermInvariantOn hs).apply_decSort_eq hx
end IsSchurConcaveOn

namespace IsSchurConvex
variable {φ ψ : (Fin n → ℝ) → ℝ}
theorem isSchurConvexOn (hφ : IsSchurConvex φ) (s : Set (Fin n → ℝ)) : IsSchurConvexOn s φ :=
  fun _ _ _ _ hxy ↦ hφ hxy

theorem neg (hφ : IsSchurConvex φ) : IsSchurConcave (-φ) :=
  isSchurConvex_iff_neg_isSchurConcave.mp hφ

theorem add (hφ : IsSchurConvex φ) (hψ : IsSchurConvex ψ) : IsSchurConvex (φ + ψ) :=
  fun _ _ hxy ↦ add_le_add (hφ hxy) (hψ hxy)

theorem smul (hφ : IsSchurConvex φ) {c : ℝ} (hc : 0 ≤ c) : IsSchurConvex (c • φ) :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_left (hφ hxy) hc

theorem comp_monotone (hφ : IsSchurConvex φ) {g : ℝ → ℝ} (hg : Monotone g) :
    IsSchurConvex (g ∘ φ) := fun _ _ hxy ↦ hg (hφ hxy)

theorem comp_antitone (hφ : IsSchurConvex φ) {g : ℝ → ℝ} (hg : Antitone g) :
    IsSchurConcave (g ∘ φ) := fun _ _ hxy ↦ hg (hφ hxy)

theorem isPermInvariant (hφ : IsSchurConvex φ) : IsPermInvariant φ :=
  isPermInvariant_iff_isPermInvariantOn_univ.mpr
    ((isSchurConvex_iff_isSchurConvexOn_univ.mp hφ).isPermInvariantOn isSymmetricSet_univ)

theorem apply_incSort_eq (hφ : IsSchurConvex φ) (x : Fin n → ℝ) : φ (incSort x) = φ x :=
  hφ.isPermInvariant.apply_incSort_eq x

theorem apply_decSort_eq (hφ : IsSchurConvex φ) (x : Fin n → ℝ) : φ (decSort x) = φ x :=
  hφ.isPermInvariant.apply_decSort_eq x
end IsSchurConvex

namespace IsSchurConcave
variable {φ ψ : (Fin n → ℝ) → ℝ}
theorem isSchurConcaveOn (hφ : IsSchurConcave φ) (s : Set (Fin n → ℝ)) : IsSchurConcaveOn s φ :=
  fun _ _ _ _ hxy ↦ hφ hxy

theorem neg (hφ : IsSchurConcave φ) : IsSchurConvex (-φ) :=
  isSchurConcave_iff_neg_isSchurConvex.mp hφ

theorem add (hφ : IsSchurConcave φ) (hψ : IsSchurConcave ψ) : IsSchurConcave (φ + ψ) :=
  fun _ _ hxy ↦ add_le_add (hφ hxy) (hψ hxy)

theorem smul (hφ : IsSchurConcave φ) {c : ℝ} (hc : 0 ≤ c) : IsSchurConcave (c • φ) :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_left (hφ hxy) hc

theorem comp_monotone (hφ : IsSchurConcave φ) {g : ℝ → ℝ} (hg : Monotone g) :
    IsSchurConcave (g ∘ φ) := fun _ _ hxy ↦ hg (hφ hxy)

theorem comp_antitone (hφ : IsSchurConcave φ) {g : ℝ → ℝ} (hg : Antitone g) :
    IsSchurConvex (g ∘ φ) := fun _ _ hxy ↦ hg (hφ hxy)

theorem isPermInvariant (hφ : IsSchurConcave φ) : IsPermInvariant φ :=
  isPermInvariant_iff_isPermInvariantOn_univ.mpr
    ((isSchurConcave_iff_isSchurConcaveOn_univ.mp hφ).isPermInvariantOn isSymmetricSet_univ)

theorem apply_incSort_eq (hφ : IsSchurConcave φ) (x : Fin n → ℝ) : φ (incSort x) = φ x :=
  hφ.isPermInvariant.apply_incSort_eq x

theorem apply_decSort_eq (hφ : IsSchurConcave φ) (x : Fin n → ℝ) : φ (decSort x) = φ x :=
  hφ.isPermInvariant.apply_decSort_eq x
end IsSchurConcave

/-- A function `φ : (Fin n → ℝ) → ℝ` is **strictly Schur-convex on `s`** if it is Schur-convex on
`s` and satisfies `φ x < φ y` whenever `x, y ∈ s` satisfy `x ≺ y` and `x` is not a permutation
of `y`. -/
def IsStrictSchurConvexOn (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  IsSchurConvexOn s φ ∧
    ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → MajorizedBy x y →
      ¬ (∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y

theorem isStrictSchurConvexOn_def {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsStrictSchurConvexOn s φ ↔
      IsSchurConvexOn s φ ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → MajorizedBy x y →
          ¬ (∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y :=
  Iff.rfl

theorem isStrictSchurConvexOn_iff {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsStrictSchurConvexOn s φ ↔
      IsSchurConvexOn s φ ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ s → y ∈ s → MajorizedBy x y →
          ¬ (∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y :=
  Iff.rfl

namespace IsStrictSchurConvexOn
variable {s t : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}

theorem isSchurConvexOn (h : IsStrictSchurConvexOn s φ) : IsSchurConvexOn s φ := h.1

theorem mono (h : IsStrictSchurConvexOn t φ) (hst : s ⊆ t) : IsStrictSchurConvexOn s φ :=
  ⟨h.1.mono hst, fun _ _ hx hy hxy hnp ↦ h.2 (hst hx) (hst hy) hxy hnp⟩

theorem isPermInvariantOn (h : IsStrictSchurConvexOn s φ) (hs : IsSymmetricSet s) :
    IsPermInvariantOn s φ :=
  h.1.isPermInvariantOn hs
end IsStrictSchurConvexOn

end BasicAPI

/-! ### 2. Robin Hood / $T$-transform and two-coordinate pinch criteria -/

section RobinHoodCriteria

variable {n : ℕ}

private lemma update_update_pinch_eq_convex_swap (x : Fin n → ℝ) {p q : Fin n} (hpq : p ≠ q)
    (t : ℝ) :
    Function.update (Function.update x p ((1 - t) * x p + t * x q)) q
      (t * x p + (1 - t) * x q) = (1 - t) • x + t • (x ∘ Equiv.swap p q) := by
  ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  by_cases hkq : k = q
  · subst hkq; rw [Function.update_self, Equiv.swap_apply_right]; ring
  · rw [Function.update_of_ne hkq]
    by_cases hkp : k = p
    · subst hkp; rw [Function.update_self, Equiv.swap_apply_left]
    · rw [Function.update_of_ne hkp, Equiv.swap_apply_of_ne_of_ne hkp hkq]; ring

/-- **Sorted Robin Hood step criterion for Schur-convexity:** on a convex symmetric set `s`, `φ` is
Schur-convex on `s` iff `φ` is permutation-invariant on `s` and `IsMonotoneRobinHoodStep u v` in
`s` implies `φ v ≤ φ u`. -/
theorem isSchurConvexOn_iff_isMonotoneRobinHoodStep {s : Set (Fin n → ℝ)} (hs_conv : Convex ℝ s)
    (hs_symm : IsSymmetricSet s) {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvexOn s φ ↔
      IsPermInvariantOn s φ ∧
        ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → IsMonotoneRobinHoodStep u v → φ v ≤ φ u := by
  refine ⟨fun hφ ↦ ⟨hφ.isPermInvariantOn hs_symm,
    fun u hu v hv hstep ↦ hφ hv hu hstep.majorizedBy⟩, ?_⟩
  rintro ⟨hperm, hstep_le⟩ x hx y hy hxy
  have hy' : incSort y ∈ s := hs_symm.incSort_mem hy
  have hxy' : MajorizedBy (incSort x) (incSort y) := by
    rw [incSort_def, incSort_def]
    exact (hxy.comp_perm_left (Tuple.sort x)).comp_perm_right (Tuple.sort y)
  obtain ⟨m, u, -, -, hu0, hulast, -, hustep⟩ :=
    exists_monotone_robinHood_chain_of_majorizedBy (incSort_monotone x) (incSort_monotone y) hxy'
  have hchain : ∀ k : Fin (m + 1), u k ∈ s ∧ φ (u k) ≤ φ (u 0) := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact ⟨hu0 ▸ hy', le_rfl⟩
    | succ k ih =>
      have hk1 : u k.succ ∈ s :=
        (hustep k).majorizedBy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm ih.1
      exact ⟨hk1, (hstep_le ih.1 hk1 (hustep k)).trans ih.2⟩
  have hlast := (hchain (Fin.last m)).2
  rwa [hulast, hu0, hperm.apply_incSort_eq hx, hperm.apply_incSort_eq hy] at hlast

/-- **Sorted Robin Hood step criterion for Schur-concavity:** on a convex symmetric set `s`, `φ` is
Schur-concave on `s` iff `φ` is permutation-invariant on `s` and `IsMonotoneRobinHoodStep u v` in
`s` implies `φ u ≤ φ v`. -/
theorem isSchurConcaveOn_iff_isMonotoneRobinHoodStep {s : Set (Fin n → ℝ)} (hs_conv : Convex ℝ s)
    (hs_symm : IsSymmetricSet s) {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn s φ ↔
      IsPermInvariantOn s φ ∧
        ∀ ⦃u⦄, u ∈ s → ∀ ⦃v⦄, v ∈ s → IsMonotoneRobinHoodStep u v → φ u ≤ φ v := by
  rw [isSchurConcaveOn_iff_neg_isSchurConvexOn,
    isSchurConvexOn_iff_isMonotoneRobinHoodStep hs_conv hs_symm]
  simp only [isPermInvariantOn_iff, Pi.neg_apply, neg_inj, neg_le_neg_iff]

/-- **Two-coordinate swap-segment criterion for Schur-convexity:** on a convex symmetric set `s`,
`φ` is Schur-convex on `s` iff `φ` is permutation-invariant on `s` and nonincreasing along
`(1 - t) • x + t • (x ∘ Equiv.swap p q)` for `p ≠ q` and `t ∈ [0, 1]`. -/
theorem isSchurConvexOn_iff_convex_swap {s : Set (Fin n → ℝ)} (hs_conv : Convex ℝ s)
    (hs_symm : IsSymmetricSet s) {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvexOn s φ ↔
      IsPermInvariantOn s φ ∧
        ∀ ⦃x⦄, x ∈ s → ∀ {p q : Fin n}, p ≠ q → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
          φ ((1 - t) • x + t • (x ∘ Equiv.swap p q)) ≤ φ x := by
  refine ⟨fun hφ ↦ ⟨hφ.isPermInvariantOn hs_symm, fun x hx p q _ t ht ↦ hφ
    (hs_conv hx (hs_symm hx (Equiv.swap p q)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)) hx
    (majorizedBy_convex_swap x p q ht)⟩, fun ⟨hperm, hpinch⟩ ↦ ?_⟩
  rw [isSchurConvexOn_iff_isMonotoneRobinHoodStep hs_conv hs_symm]
  refine ⟨hperm, fun u hu v _ hstep ↦ ?_⟩
  obtain ⟨p, q, t, ht, rfl⟩ := hstep.exists_convex_swap
  rcases eq_or_ne p q with rfl | hpq
  · have hid : t • u + (1 - t) • (u ∘ Equiv.swap p p) = u := by
      ext k
      simp only [Equiv.swap_self, Function.comp_apply, Equiv.refl_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hid]
  · simpa only [sub_sub_cancel] using hpinch hu hpq ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩

/-- **Two-coordinate swap-segment criterion for Schur-concavity:** on a convex symmetric set `s`,
`φ` is Schur-concave on `s` iff `φ` is permutation-invariant on `s` and nondecreasing along
`(1 - t) • x + t • (x ∘ Equiv.swap p q)` for `p ≠ q` and `t ∈ [0, 1]`. -/
theorem isSchurConcaveOn_iff_convex_swap {s : Set (Fin n → ℝ)} (hs_conv : Convex ℝ s)
    (hs_symm : IsSymmetricSet s) {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn s φ ↔
      IsPermInvariantOn s φ ∧
        ∀ ⦃x⦄, x ∈ s → ∀ {p q : Fin n}, p ≠ q → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
          φ x ≤ φ ((1 - t) • x + t • (x ∘ Equiv.swap p q)) := by
  rw [isSchurConcaveOn_iff_neg_isSchurConvexOn, isSchurConvexOn_iff_convex_swap hs_conv hs_symm]
  simp only [isPermInvariantOn_iff, Pi.neg_apply, neg_inj, neg_le_neg_iff]

/-- **Two-coordinate pinch characterization of Schur-convexity on `{x | ∀ i, x i ∈ I}`:**
for convex `I ⊆ ℝ`, `φ` is Schur-convex on `{x | ∀ i, x i ∈ I}` iff `φ` is permutation-invariant
and replacing `(x p, x q)` (`p ≠ q`) by `((1 - t) * x p + t * x q, t * x p + (1 - t) * x q)` for
`t ∈ [0, 1]` never increases `φ`. -/
theorem isSchurConvexOn_pi_iff_pinch {I : Set ℝ} (hI : Convex ℝ I) {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ ↔
      IsPermInvariantOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ ∧
        ∀ ⦃x⦄, (∀ i, x i ∈ I) → ∀ {p q : Fin n}, p ≠ q → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
          φ (Function.update (Function.update x p ((1 - t) * x p + t * x q)) q
            (t * x p + (1 - t) * x q)) ≤ φ x := by
  rw [isSchurConvexOn_iff_convex_swap (convex_pi_setOf hI) (isSymmetricSet_pi I)]
  refine and_congr_right' ⟨fun h x hx p q hpq t ht ↦ ?_, fun h x hx p q hpq t ht ↦ ?_⟩
  · rw [update_update_pinch_eq_convex_swap x hpq t]; exact h hx hpq ht
  · rw [← update_update_pinch_eq_convex_swap x hpq t]; exact h hx hpq ht

/-- **Two-coordinate pinch characterization of Schur-concavity on `{x | ∀ i, x i ∈ I}`:**
for convex `I ⊆ ℝ`, `φ` is Schur-concave on `{x | ∀ i, x i ∈ I}` iff `φ` is permutation-invariant
and replacing `(x p, x q)` (`p ≠ q`) by `((1 - t) * x p + t * x q, t * x p + (1 - t) * x q)` for
`t ∈ [0, 1]` never decreases `φ`. -/
theorem isSchurConcaveOn_pi_iff_pinch {I : Set ℝ} (hI : Convex ℝ I) {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ ↔
      IsPermInvariantOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ ∧
        ∀ ⦃x⦄, (∀ i, x i ∈ I) → ∀ {p q : Fin n}, p ≠ q → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
          φ x ≤ φ (Function.update (Function.update x p ((1 - t) * x p + t * x q)) q
            (t * x p + (1 - t) * x q)) := by
  rw [isSchurConcaveOn_iff_neg_isSchurConvexOn, isSchurConvexOn_pi_iff_pinch hI]
  simp only [isPermInvariantOn_iff, Pi.neg_apply, neg_inj, neg_le_neg_iff]

/-- Sufficient two-coordinate pinch criterion for `IsSchurConvexOn` on `{x | ∀ i, x i ∈ I}`. -/
theorem isSchurConvexOn_pi_of_pinch {I : Set ℝ} (hI : Convex ℝ I) {φ : (Fin n → ℝ) → ℝ}
    (hperm : IsPermInvariantOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ)
    (hpinch : ∀ ⦃x⦄, (∀ i, x i ∈ I) → ∀ {p q : Fin n}, p ≠ q → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      φ (Function.update (Function.update x p ((1 - t) * x p + t * x q)) q
        (t * x p + (1 - t) * x q)) ≤ φ x) :
    IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ :=
  (isSchurConvexOn_pi_iff_pinch hI).mpr ⟨hperm, hpinch⟩

/-- Sufficient two-coordinate pinch criterion for `IsSchurConcaveOn` on `{x | ∀ i, x i ∈ I}`. -/
theorem isSchurConcaveOn_pi_of_pinch {I : Set ℝ} (hI : Convex ℝ I) {φ : (Fin n → ℝ) → ℝ}
    (hperm : IsPermInvariantOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ)
    (hpinch : ∀ ⦃x⦄, (∀ i, x i ∈ I) → ∀ {p q : Fin n}, p ≠ q → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      φ x ≤ φ (Function.update (Function.update x p ((1 - t) * x p + t * x q)) q
        (t * x p + (1 - t) * x q))) :
    IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, x i ∈ I} φ :=
  (isSchurConcaveOn_pi_iff_pinch hI).mpr ⟨hperm, hpinch⟩

end RobinHoodCriteria

/-! ### 3. Symmetric convex functions and separable sums -/

section SeparableSum

variable {n : ℕ}

/-- Every permutation-invariant convex function on a symmetric set `s` is Schur-convex on `s`. -/
theorem _root_.ConvexOn.isSchurConvexOn_of_isPermInvariantOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ s φ) (hs_symm : IsSymmetricSet s)
    (hperm : IsPermInvariantOn s φ) : IsSchurConvexOn s φ := by
  rw [isSchurConvexOn_iff_convex_swap hconv.1 hs_symm]
  refine ⟨hperm, fun x hx p q _ t ht ↦ ?_⟩
  have hle := hconv.2 hx (hs_symm hx (Equiv.swap p q)) (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t)
  rwa [hperm hx (Equiv.swap p q), ← add_smul, sub_add_cancel, one_smul] at hle

/-- Every permutation-invariant concave function on a symmetric set `s` is Schur-concave on `s`. -/
theorem _root_.ConcaveOn.isSchurConcaveOn_of_isPermInvariantOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hconc : ConcaveOn ℝ s φ) (hs_symm : IsSymmetricSet s)
    (hperm : IsPermInvariantOn s φ) : IsSchurConcaveOn s φ :=
  isSchurConcaveOn_iff_neg_isSchurConvexOn.mpr <|
    hconc.neg.isSchurConvexOn_of_isPermInvariantOn hs_symm
      (fun _ hx σ ↦ congr_arg Neg.neg (hperm hx σ))

/-- **Schur's separable sum theorem (convex case):** if `g : ℝ → ℝ` is convex on `I ⊆ ℝ`, then
`x ↦ ∑ i, g (x i)` is Schur-convex on `{x : Fin n → ℝ | ∀ i, x i ∈ I}`. -/
theorem _root_.ConvexOn.isSchurConvexOn_sum {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g) :
    IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, g (x i)) :=
  fun _ _ _ hy hxy ↦ hxy.sum_comp_le_of_convexOn hg hy

/-- **Schur's separable sum theorem (concave case):** if `g : ℝ → ℝ` is concave on `I ⊆ ℝ`, then
`x ↦ ∑ i, g (x i)` is Schur-concave on `{x : Fin n → ℝ | ∀ i, x i ∈ I}`. -/
theorem _root_.ConcaveOn.isSchurConcaveOn_sum {I : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ I g) :
    IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, g (x i)) :=
  fun _ _ _ hy hxy ↦ hxy.sum_comp_ge_of_concaveOn hg hy

theorem _root_.ConvexOn.isSchurConvex_sum {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    IsSchurConvex (fun x : Fin n → ℝ ↦ ∑ i, g (x i)) :=
  fun _ _ hxy ↦ hxy.sum_comp_le_of_convexOn hg fun _ ↦ Set.mem_univ _

theorem _root_.ConcaveOn.isSchurConcave_sum {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) :
    IsSchurConcave (fun x : Fin n → ℝ ↦ ∑ i, g (x i)) :=
  fun _ _ hxy ↦ hxy.sum_comp_ge_of_concaveOn hg fun _ ↦ Set.mem_univ _

end SeparableSum

/-! ### 4. Weak majorization transfer -/

section WeakMajorizationTransfer

variable {n : ℕ}

/-- **Weak supermajorization transfer (Schur-concave + monotone):** on a convex symmetric set `s`,
`IsSchurConcaveOn s φ`, `MonotoneOn φ s`, and `x ≺^w y` in `s` imply `φ y ≤ φ x`. -/
theorem IsSchurConcaveOn.le_of_weaklySupermajorizedBy {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} (hφ : IsSchurConcaveOn s φ) (hmono : MonotoneOn φ s)
    (hs_conv : Convex ℝ s) (hs_symm : IsSymmetricSet s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : WeaklySupermajorizedBy x y) : φ y ≤ φ x := by
  obtain ⟨u, hux, huy⟩ := hxy.exists_ge_majorizedBy
  exact (hφ (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hy huy).trans
    (hmono (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hx hux)

/-- **Weak submajorization transfer (Schur-convex + monotone):** on a convex symmetric set `s`,
`IsSchurConvexOn s φ`, `MonotoneOn φ s`, and `x ≺_w y` in `s` imply `φ x ≤ φ y`. -/
theorem IsSchurConvexOn.le_of_weaklySubmajorizedBy {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} (hφ : IsSchurConvexOn s φ) (hmono : MonotoneOn φ s)
    (hs_conv : Convex ℝ s) (hs_symm : IsSymmetricSet s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : WeaklySubmajorizedBy x y) : φ x ≤ φ y := by
  obtain ⟨u, hxu, huy⟩ := hxy.exists_le_majorizedBy
  exact (hmono hx (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hxu).trans
    (hφ (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hy huy)

/-- **Weak supermajorization transfer (Schur-convex + antitone):** on a convex symmetric set `s`,
`IsSchurConvexOn s φ`, `AntitoneOn φ s`, and `x ≺^w y` in `s` imply `φ x ≤ φ y`. -/
theorem IsSchurConvexOn.le_of_weaklySupermajorizedBy_of_antitoneOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} (hφ : IsSchurConvexOn s φ) (hanti : AntitoneOn φ s)
    (hs_conv : Convex ℝ s) (hs_symm : IsSymmetricSet s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : WeaklySupermajorizedBy x y) : φ x ≤ φ y := by
  obtain ⟨u, hux, huy⟩ := hxy.exists_ge_majorizedBy
  exact (hanti (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hx hux).trans
    (hφ (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hy huy)

/-- **Weak submajorization transfer (Schur-concave + antitone):** on a convex symmetric set `s`,
`IsSchurConcaveOn s φ`, `AntitoneOn φ s`, and `x ≺_w y` in `s` imply `φ y ≤ φ x`. -/
theorem IsSchurConcaveOn.le_of_weaklySubmajorizedBy_of_antitoneOn {s : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} (hφ : IsSchurConcaveOn s φ) (hanti : AntitoneOn φ s)
    (hs_conv : Convex ℝ s) (hs_symm : IsSymmetricSet s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : WeaklySubmajorizedBy x y) : φ y ≤ φ x := by
  obtain ⟨u, hxu, huy⟩ := hxy.exists_le_majorizedBy
  exact (hφ (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hy huy).trans
    (hanti hx (huy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm hy) hxu)

/-- Exact characterization of functions reversing weak supermajorization on a convex symmetric set
`s`: `x ≺^w y → φ y ≤ φ x` on `s` holds iff `IsSchurConcaveOn s φ ∧ MonotoneOn φ s`. -/
theorem isSchurConcaveOn_and_monotoneOn_iff_weaklySupermajorizedBy {s : Set (Fin n → ℝ)}
    (hs_conv : Convex ℝ s) (hs_symm : IsSymmetricSet s) {φ : (Fin n → ℝ) → ℝ} :
    (IsSchurConcaveOn s φ ∧ MonotoneOn φ s) ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → WeaklySupermajorizedBy x y → φ y ≤ φ x :=
  ⟨fun ⟨hφ, hmono⟩ _ hx _ hy hxy ↦ hφ.le_of_weaklySupermajorizedBy hmono hs_conv hs_symm hx hy hxy,
    fun h ↦ ⟨fun _ hx _ hy hxy ↦ h hx hy hxy.weaklySupermajorizedBy,
      fun _ hy _ hx hyx ↦ h hx hy (WeaklySupermajorizedBy.of_le hyx)⟩⟩

/-- Exact characterization of functions preserving weak submajorization on a convex symmetric set
`s`: `x ≺_w y → φ x ≤ φ y` on `s` holds iff `IsSchurConvexOn s φ ∧ MonotoneOn φ s`. -/
theorem isSchurConvexOn_and_monotoneOn_iff_weaklySubmajorizedBy {s : Set (Fin n → ℝ)}
    (hs_conv : Convex ℝ s) (hs_symm : IsSymmetricSet s) {φ : (Fin n → ℝ) → ℝ} :
    (IsSchurConvexOn s φ ∧ MonotoneOn φ s) ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → WeaklySubmajorizedBy x y → φ x ≤ φ y :=
  ⟨fun ⟨hφ, hmono⟩ _ hx _ hy hxy ↦ hφ.le_of_weaklySubmajorizedBy hmono hs_conv hs_symm hx hy hxy,
    fun h ↦ ⟨fun _ hx _ hy hxy ↦ h hx hy hxy.weaklySubmajorizedBy,
      fun _ hx _ hy hxy ↦ h hx hy (WeaklySubmajorizedBy.of_le hxy)⟩⟩

/-- Global weak supermajorization transfer for Schur-concave monotone functions on `Fin n → ℝ`. -/
theorem IsSchurConcave.le_of_weaklySupermajorizedBy {φ : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ}
    (hφ : IsSchurConcave φ) (hmono : Monotone φ) (hxy : WeaklySupermajorizedBy x y) : φ y ≤ φ x :=
  (hφ.isSchurConcaveOn Set.univ).le_of_weaklySupermajorizedBy (monotoneOn_univ.mpr hmono)
    convex_univ isSymmetricSet_univ (Set.mem_univ x) (Set.mem_univ y) hxy

/-- Global weak submajorization transfer for Schur-convex monotone functions on `Fin n → ℝ`. -/
theorem IsSchurConvex.le_of_weaklySubmajorizedBy {φ : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ}
    (hφ : IsSchurConvex φ) (hmono : Monotone φ) (hxy : WeaklySubmajorizedBy x y) : φ x ≤ φ y :=
  (hφ.isSchurConvexOn Set.univ).le_of_weaklySubmajorizedBy (monotoneOn_univ.mpr hmono)
    convex_univ isSymmetricSet_univ (Set.mem_univ x) (Set.mem_univ y) hxy

/-- Weak supermajorization transfer on a product domain `{z | ∀ i, z i ∈ I}` for convex `I`. -/
theorem IsSchurConcaveOn.le_of_weaklySupermajorizedBy_pi {I : Set ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} (hI : Convex ℝ I) (hφ : IsSchurConcaveOn {z | ∀ i, z i ∈ I} φ)
    (hmono : MonotoneOn φ {z | ∀ i, z i ∈ I}) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hxy : WeaklySupermajorizedBy x y) : φ y ≤ φ x :=
  hφ.le_of_weaklySupermajorizedBy hmono (convex_pi_setOf hI) (isSymmetricSet_pi I) hx hy hxy

/-- Weak submajorization transfer on a product domain `{z | ∀ i, z i ∈ I}` for convex `I`. -/
theorem IsSchurConvexOn.le_of_weaklySubmajorizedBy_pi {I : Set ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} (hI : Convex ℝ I) (hφ : IsSchurConvexOn {z | ∀ i, z i ∈ I} φ)
    (hmono : MonotoneOn φ {z | ∀ i, z i ∈ I}) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hxy : WeaklySubmajorizedBy x y) : φ x ≤ φ y :=
  hφ.le_of_weaklySubmajorizedBy hmono (convex_pi_setOf hI) (isSymmetricSet_pi I) hx hy hxy

/-- Weak supermajorization transfer on the nonnegative orthant `{z | ∀ i, 0 ≤ z i}`. -/
theorem IsSchurConcaveOn.le_of_weaklySupermajorizedBy_nonneg {φ : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} (hφ : IsSchurConcaveOn {z | ∀ i, 0 ≤ z i} φ)
    (hmono : MonotoneOn φ {z | ∀ i, 0 ≤ z i}) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : WeaklySupermajorizedBy x y) : φ y ≤ φ x :=
  hφ.le_of_weaklySupermajorizedBy_pi (convex_Ici 0) hmono hx hy hxy

/-- Weak supermajorization transfer on the strictly positive orthant `{z | ∀ i, 0 < z i}`. -/
theorem IsSchurConcaveOn.le_of_weaklySupermajorizedBy_pos {φ : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} (hφ : IsSchurConcaveOn {z | ∀ i, 0 < z i} φ)
    (hmono : MonotoneOn φ {z | ∀ i, 0 < z i}) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : WeaklySupermajorizedBy x y) : φ y ≤ φ x :=
  hφ.le_of_weaklySupermajorizedBy_pi (convex_Ioi 0) hmono hx hy hxy

end WeakMajorizationTransfer

/-! ### 5. Elementary product functions on `[0, ∞)^n` -/

section ProductFunctions

variable {n : ℕ}

/-- The coordinate product `x ↦ ∏ i, x i` is globally permutation-invariant. -/
theorem isPermInvariant_prod : IsPermInvariant (fun x : Fin n → ℝ ↦ ∏ i, x i) :=
  fun x σ ↦ Equiv.prod_comp σ x

private lemma prod_eq_mul_mul_erase_erase (z : Fin n → ℝ) {p q : Fin n} (hpq : p ≠ q) :
    ∏ i, z i = (z p * z q) * ∏ i ∈ (univ.erase p).erase q, z i := by
  have h1 := (mul_prod_erase univ z (mem_univ p)).symm
  have h2 := (mul_prod_erase (univ.erase p) z (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩)).symm
  rw [h1, h2, mul_assoc]

/-- **Schur-concavity of the elementary product on `[0, ∞)^n`:** `x ↦ ∏ i, x i` is Schur-concave on
`{x : Fin n → ℝ | ∀ i, 0 ≤ x i}`, including boundary tuples with zero coordinates. -/
theorem isSchurConcaveOn_prod_nonneg :
    IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ ∏ i, x i) := by
  refine isSchurConcaveOn_pi_of_pinch (I := Set.Ici 0) (convex_Ici 0)
    (isPermInvariant_prod.isPermInvariantOn _) fun x hx p q hpq t ht ↦ ?_
  set y := Function.update (Function.update x p ((1 - t) * x p + t * x q)) q
    (t * x p + (1 - t) * x q)
  rw [prod_eq_mul_mul_erase_erase x hpq, prod_eq_mul_mul_erase_erase y hpq]
  have hrest : ∏ i ∈ (univ.erase p).erase q, y i = ∏ i ∈ (univ.erase p).erase q, x i :=
    prod_congr rfl fun i hi ↦ by
      simp only [y, Function.update_of_ne (mem_erase.mp hi).1,
        Function.update_of_ne (mem_erase.mp (mem_erase.mp hi).2).1]
  have hyp : y p = (1 - t) * x p + t * x q := by
    simp only [y, Function.update_of_ne hpq, Function.update_self]
  have hyq : y q = t * x p + (1 - t) * x q := by simp only [y, Function.update_self]
  have hpinch_mul : x p * x q ≤ y p * y q := by
    have hdiff : y p * y q - x p * x q = t * (1 - t) * (x p - x q) ^ 2 := by rw [hyp, hyq]; ring
    linarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x p - x q))]
  rw [hrest]
  exact mul_le_mul_of_nonneg_right hpinch_mul (prod_nonneg fun i _ ↦ hx i)

/-- Coordinatewise monotonicity of `x ↦ ∏ i, x i` on `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem monotoneOn_prod_nonneg :
    MonotoneOn (fun x : Fin n → ℝ ↦ ∏ i, x i) {x | ∀ i, 0 ≤ x i} :=
  fun _ hx _ _ hxy ↦ prod_le_prod₀ (fun i _ ↦ hx i) (fun i _ ↦ hxy i)

/-- If `x` and `y` have nonnegative coordinates and `x ≺ y`, then `∏ i, y i ≤ ∏ i, x i`. -/
theorem prod_le_prod_of_majorizedBy_nonneg {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : MajorizedBy x y) : ∏ i, y i ≤ ∏ i, x i :=
  isSchurConcaveOn_prod_nonneg hx hy hxy

/-- **Weak supermajorization inequality for products on `[0, ∞)^n`:** if `∀ i, 0 ≤ x i`,
`∀ i, 0 ≤ y i`, and `x ≺^w y`, then `∏ i, y i ≤ ∏ i, x i`. -/
theorem prod_le_prod_of_weaklySupermajorizedBy_nonneg {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : WeaklySupermajorizedBy x y) :
    ∏ i, y i ≤ ∏ i, x i :=
  isSchurConcaveOn_prod_nonneg.le_of_weaklySupermajorizedBy_nonneg
    monotoneOn_prod_nonneg hx hy hxy

/-- **Schur-concavity of the squared product `x ↦ ∏ i, (x i) ^ 2` on `[0, ∞)^n`.** -/
theorem isSchurConcaveOn_prod_sq_nonneg :
    IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, 0 ≤ x i} (fun x ↦ ∏ i, (x i) ^ 2) := by
  have hsq : (fun x : Fin n → ℝ ↦ ∏ i, (x i) ^ 2) =
      (fun r : ℝ ↦ r ^ 2) ∘ (fun x : Fin n → ℝ ↦ ∏ i, x i) := by ext x; exact prod_pow univ 2 x
  rw [hsq]
  exact isSchurConcaveOn_prod_nonneg.comp_monotoneOn (u := Set.Ici (0 : ℝ))
    (fun a ha b _ hab ↦ pow_le_pow_left₀ ha hab 2) (fun x hx ↦ prod_nonneg fun i _ ↦ hx i)

/-- Coordinatewise monotonicity of `x ↦ ∏ i, (x i) ^ 2` on `{x : Fin n → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem monotoneOn_prod_sq_nonneg :
    MonotoneOn (fun x : Fin n → ℝ ↦ ∏ i, (x i) ^ 2) {x | ∀ i, 0 ≤ x i} :=
  fun _ hx _ _ hxy ↦ prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
    (fun i _ ↦ pow_le_pow_left₀ (hx i) (hxy i) 2)

/-- If `∀ i, 0 ≤ x i`, `∀ i, 0 ≤ y i`, and `x ≺^w y`, then `∏ i, (y i) ^ 2 ≤ ∏ i, (x i) ^ 2`. -/
theorem prod_sq_le_prod_sq_of_weaklySupermajorizedBy_nonneg {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : WeaklySupermajorizedBy x y) :
    ∏ i, (y i) ^ 2 ≤ ∏ i, (x i) ^ 2 :=
  isSchurConcaveOn_prod_sq_nonneg.le_of_weaklySupermajorizedBy_nonneg
    monotoneOn_prod_sq_nonneg hx hy hxy

end ProductFunctions

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `[0, ∞)^2`: `![2, 2] ≺ ![1, 3]` with strict product inequality
`∏ i, ![1, 3] i = 3 < 4 = ∏ i, ![2, 2] i`. -/
theorem exists_majorizedBy_strict_prod_fin2 :
    ∃ x y : Fin 2 → ℝ,
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ MajorizedBy x y ∧ ∏ i, y i < ∏ i, x i := by
  refine ⟨![2, 2], ![1, 3], fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, by rw [majorizedBy_fin2_iff]; norm_num, ?_⟩
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Sharpness witness for weak-supermajorization transfer: `φ z = -(∑ i, (z i) ^ 2)` is
Schur-concave on `[0, ∞)^2` and `![2, 2] ≺^w ![1, 1]`, yet dropping `MonotoneOn` reverses the
conclusion (`φ ![2, 2] = -8 < -2 = φ ![1, 1]`). -/
theorem exists_isSchurConcaveOn_not_monotoneOn_weaklySupermajorizedBy_fin2 :
    ∃ (φ : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ),
      IsSchurConcaveOn {z | ∀ i, 0 ≤ z i} φ ∧ ¬ MonotoneOn φ {z | ∀ i, 0 ≤ z i} ∧
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ WeaklySupermajorizedBy x y ∧ φ x < φ y := by
  let φ : (Fin 2 → ℝ) → ℝ := fun z ↦ ∑ i, -((z i) ^ 2)
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ -(t ^ 2)) := by
    refine ⟨convex_Ici 0, fun r _ s _ a b ha hb hab ↦ ?_⟩
    have hid : -(a * r + b * s) ^ 2 - (a * -(r ^ 2) + b * -(s ^ 2)) =
        a * b * (r - s) ^ 2 + (1 - (a + b)) * (a * r ^ 2 + b * s ^ 2) := by ring
    simp only [smul_eq_mul]; rw [hab, sub_self, zero_mul, add_zero] at hid
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r - s))]
  have hx : ∀ i : Fin 2, 0 ≤ (![2, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hy : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hlt : φ ![2, 2] < φ ![1, 1] := by
    simp only [φ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨φ, ![2, 2], ![1, 1], hconc.isSchurConcaveOn_sum, fun hmono ↦ ?_, hx, hy,
    by rw [weaklySupermajorizedBy_fin2_iff]; norm_num, hlt⟩
  exact not_le_of_gt hlt (hmono hy hx fun i ↦ by fin_cases i <;> norm_num)

/-- Sharpness witness for the nonnegative domain of `isSchurConcaveOn_prod_nonneg`: on `Fin 3`,
`![-1, -1, -1] ≺ ![0, 0, -3]` yet `∏ i, ![-1, -1, -1] i = -1 < 0 = ∏ i, ![0, 0, -3] i`, so the
coordinate product is not globally Schur-concave on `ℝ^3`. -/
theorem not_isSchurConcave_prod_fin3 : ¬ IsSchurConcave (fun x : Fin 3 → ℝ ↦ ∏ i, x i) := by
  intro hschur
  set x : Fin 3 → ℝ := ![-1, -1, -1]; set y : Fin 3 → ℝ := ![0, 0, -3]
  have hx_anti : Antitone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  have hy_anti : Antitone y := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y]
  have hmaj : MajorizedBy x y := by
    rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_iff_forall_fin]
    refine ⟨fun k ↦ ?_, by simp [x, y, Fin.sum_univ_three]; norm_num⟩
    rw [decSort_eq_self_of_antitone hx_anti, decSort_eq_self_of_antitone hy_anti]
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · change ∑ i ∈ Iic (0 : Fin 3), x i ≤ ∑ i ∈ Iic (0 : Fin 3), y i
      rw [show (Iic (0 : Fin 3)) = {0} by decide]; simp [x, y]
    · change ∑ i ∈ Iic (1 : Fin 3), x i ≤ ∑ i ∈ Iic (1 : Fin 3), y i
      rw [show (Iic (1 : Fin 3)) = {0, 1} by decide]; simp [x, y]
    · change ∑ i ∈ Iic (2 : Fin 3), x i ≤ ∑ i ∈ Iic (2 : Fin 3), y i
      rw [show (Iic (2 : Fin 3)) = univ by decide]; simp [x, y, Fin.sum_univ_three]; norm_num
    · omega
  have hle := hschur hmaj
  simp only [x, y, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  norm_num at hle

end Witnesses

end TauCeti
