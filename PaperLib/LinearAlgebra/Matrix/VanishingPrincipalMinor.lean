module

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor

import PaperLib.LinearAlgebra.Matrix.MMatrix

/-!
# Diagonal-Perturbation Expansion and Vanishing Principal Minors

For a finite square matrix `A : Matrix ι ι R` over a commutative ring `R`, this module establishes
the multilinear diagonal-perturbation determinant expansion, multilinear parameter-vanishing
decoupling, permutation-supported and cyclic-shift determinants, the shortest-cycle zero-row
theorem and strict lower triangularization for matrices with vanishing principal minors, and the
contrast between single-parameter and multi-parameter vanishing:

1. **Diagonal-perturbation determinant expansion**:
   `(diagonal r + A).det = ∑ s : Finset ι, (∏ i ∈ s, r i) * A.principalMinor sᶜ` over any
   commutative ring `R` (reusing `Matrix.det_add_diagonal` from
   `PaperLib.LinearAlgebra.Matrix.MMatrix`), together with the scalar specialization
   `(t • 1 + A).det = ∑ k ≤ |ι|, t ^ (|ι| - k) * A.principalMinorSum k`.
2. **Multilinear parameter-vanishing decoupling**:
   if `b i - a i` is regular for every `i`, vanishing of a multilinear sum over `{a i, b i}` forces
   every coefficient to vanish; consequently `(diagonal r + A).det = ∏ i, r i` on `{a i, b i}`
   holds if and only if every nonempty principal minor of `A` vanishes (with corollaries for all
   `r`, all nonzero `r` over a domain with two distinct nonzero elements, and all unit `r`).
3. **Permutation-supported and cyclic-shift determinants**:
   exact determinant formulas when all entries outside the graph of a permutation `σ` (in
   particular `finRotate k` for `k ≥ 1`) vanish.
4. **Zero-row existence and strict lower triangularization**:
   over a commutative ring with no zero divisors, a matrix whose nonempty principal minors all
   vanish has a zero row (and a zero column), proved by taking a shortest directed cycle in the
   support digraph; induction yields a simultaneous permutation strictly lower-triangularizing `A`
   (van den Essen, Corollary 6.3.9).
5. **Single-parameter vs multi-parameter vanishing and `2 × 2` integral witnesses**:
   over an infinite integral domain, `(t • 1 + A).det = t ^ |ι|` for all `t` is equivalent only to
   vanishing of the principal minor sums `A.principalMinorSum k` (`1 ≤ k ≤ |ι|`), strictly weaker
   than vanishing of all individual principal minors, as witnessed on `Fin 2` over `ℤ`.

## Main declarations

* `Matrix.det_diagonal_add`, `Matrix.det_diagonal_const_add`, `Matrix.det_scalar_mul_one_add`
* `Matrix.forall_coeff_eq_zero_of_sum_prod_eq_zero`,
  `Matrix.det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero`,
  `Matrix.forall_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero`,
  `Matrix.forall_ne_zero_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero`,
  `Matrix.forall_isUnit_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero`
* `Matrix.det_of_forall_ne_eq_zero`, `Matrix.det_cyclicShift`
* `Matrix.exists_row_eq_zero_of_forall_principalMinor_eq_zero`,
  `Matrix.exists_col_eq_zero_of_forall_principalMinor_eq_zero`,
  `Matrix.forall_principalMinor_eq_zero_iff_exists_strictLowerTriangular`,
  `Matrix.forall_principalMinor_eq_zero_iff_exists_perm_strictLowerTriangular`
* `Matrix.forall_det_scalar_add_eq_pow_iff_forall_principalMinorSum_eq_zero`
* `Matrix.vanishing_principalMinor_fin_two_int_witness`,
  `Matrix.single_vs_multi_param_vanishing_fin_two_int_witness`
-/

@[expose] public section

namespace Matrix

/-! ### Diagonal-perturbation determinant expansion -/

section DiagonalPerturbation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Diagonal-perturbation determinant expansion**: for any vector `r : ι → R` and square matrix
`A : Matrix ι ι R` over a commutative ring `R`,
`(diagonal r + A).det = ∑ s : Finset ι, (∏ i ∈ s, r i) * A.principalMinor sᶜ`. -/
theorem det_diagonal_add (r : ι → R) (A : Matrix ι ι R) :
    (diagonal r + A).det = ∑ s : Finset ι, (∏ i ∈ s, r i) * A.principalMinor sᶜ := by
  rw [add_comm, det_add_diagonal]

/-- Constant-diagonal specialization of `Matrix.det_diagonal_add` in terms of
`Matrix.principalMinorSum`:
`(diagonal (fun _ ↦ t) + A).det = ∑ k ≤ |ι|, t ^ (|ι| - k) * A.principalMinorSum k`. -/
theorem det_diagonal_const_add (t : R) (A : Matrix ι ι R) :
    (diagonal (fun _ : ι ↦ t) + A).det =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        t ^ (Fintype.card ι - k) * A.principalMinorSum k := by
  rw [det_diagonal_add]
  have hcompl :
      (∑ s : Finset ι, (∏ _i ∈ s, t) * A.principalMinor sᶜ) =
        ∑ u : Finset ι, t ^ (Fintype.card ι - u.card) * A.principalMinor u := by
    let e : Finset ι ≃ Finset ι := ⟨Compl.compl, Compl.compl, compl_compl, compl_compl⟩
    refine Fintype.sum_equiv e _ _ fun s ↦ ?_
    simp [e, Finset.card_compl, Nat.sub_sub_self (Finset.card_le_univ s)]
  rw [hcompl]
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Finset ι)),
      u.card ∈ Finset.range (Fintype.card ι + 1) := by
    intro u _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_univ u)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [principalMinorSum_def, Finset.mul_sum]
  have hfilt : (Finset.univ.filter fun u : Finset ι ↦ u.card = k) = Finset.univ.powersetCard k := by
    ext u; simp [Finset.mem_powersetCard]
  rw [hfilt]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [(Finset.mem_powersetCard.mp hu).2]

/-- Scalar-identity perturbation determinant expansion:
`(t • 1 + A).det = ∑ k ≤ |ι|, t ^ (|ι| - k) * A.principalMinorSum k`. -/
theorem det_scalar_mul_one_add (t : R) (A : Matrix ι ι R) :
    (t • (1 : Matrix ι ι R) + A).det =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        t ^ (Fintype.card ι - k) * A.principalMinorSum k := by
  have hsmul : t • (1 : Matrix ι ι R) = diagonal (fun _ : ι ↦ t) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsmul, det_diagonal_const_add]

end DiagonalPerturbation

/-! ### Multilinear parameter-vanishing decoupling -/

section MultilinearDecoupling

variable {ι R : Type*} [CommRing R]

private lemma forall_coeff_eq_zero_of_sum_powerset_eq_zero (t : Finset ι)
    {c : Finset ι → R} {a b : ι → R} (hab : ∀ i ∈ t, IsRegular (b i - a i))
    (h : ∀ r : ι → R, (∀ i ∈ t, r i = a i ∨ r i = b i) →
      ∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c s = 0) :
    ∀ s ∈ t.powerset, c s = 0 := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    intro s hs
    have hs0 : s = ∅ := by simpa using hs
    subst hs0
    simpa using h (fun _ ↦ 0) (by simp)
  | insert x t hxt ih =>
    have hsplit (r : ι → R) (y : R) :
        ∑ s ∈ (insert x t).powerset, (∏ i ∈ s, Function.update r x y i) * c s =
          (∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c s) +
            y * (∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c (insert x s)) := by
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hxs : x ∉ s := fun h' ↦ hxt (Finset.mem_powerset.mp hs h')
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (show i ≠ x from fun hix ↦ hxs (hix ▸ hi))]
        · rw [Finset.sum_image (by
            intro s₁ hs₁ s₂ hs₂ heq
            have h₁ : x ∉ s₁ := fun h' ↦ hxt (Finset.mem_powerset.mp hs₁ h')
            have h₂ : x ∉ s₂ := fun h' ↦ hxt (Finset.mem_powerset.mp hs₂ h')
            have := congrArg (fun u ↦ u.erase x) heq
            simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using this),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hxs : x ∉ s := fun h' ↦ hxt (Finset.mem_powerset.mp hs h')
          rw [Finset.prod_insert hxs, Function.update_self, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (show i ≠ x from fun hix ↦ hxs (hix ▸ hi))]
      · rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        rcases Finset.mem_image.mp hs₂ with ⟨u, _, rfl⟩
        exact hxt (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self x u))
    have hP_and_Q (r : ι → R) (hr : ∀ i ∈ t, r i = a i ∨ r i = b i) :
        (∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c s = 0) ∧
          (∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c (insert x s) = 0) := by
      have ha_r : ∀ i ∈ insert x t,
          Function.update r x (a x) i = a i ∨ Function.update r x (a x) i = b i := by
        intro i hi
        by_cases hix : i = x
        · subst hix; left; simp
        · rw [Function.update_of_ne hix]
          exact hr i (Finset.mem_of_mem_insert_of_ne hi hix)
      have hb_r : ∀ i ∈ insert x t,
          Function.update r x (b x) i = a i ∨ Function.update r x (b x) i = b i := by
        intro i hi
        by_cases hix : i = x
        · subst hix; right; simp
        · rw [Function.update_of_ne hix]
          exact hr i (Finset.mem_of_mem_insert_of_ne hi hix)
      have h1 := h (Function.update r x (a x)) ha_r
      have h2 := h (Function.update r x (b x)) hb_r
      rw [hsplit r (a x)] at h1
      rw [hsplit r (b x)] at h2
      have hsub : (b x - a x) * (∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c (insert x s)) = 0 := by
        linear_combination h2 - h1
      have hQ : ∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c (insert x s) = 0 :=
        (hab x (Finset.mem_insert_self x t)).left (by simpa using hsub)
      have hP : ∑ s ∈ t.powerset, (∏ i ∈ s, r i) * c s = 0 := by
        simpa [hQ] using h1
      exact ⟨hP, hQ⟩
    have hab' : ∀ i ∈ t, IsRegular (b i - a i) :=
      fun i hi ↦ hab i (Finset.mem_insert_of_mem hi)
    have hc₀ : ∀ s ∈ t.powerset, c s = 0 :=
      ih hab' fun r hr ↦ (hP_and_Q r hr).1
    have hc₁ : ∀ s ∈ t.powerset, c (insert x s) = 0 :=
      ih hab' fun r hr ↦ (hP_and_Q r hr).2
    intro s hs
    by_cases hxs : x ∈ s
    · have hs' : s.erase x ∈ t.powerset := by
        rw [Finset.mem_powerset] at hs ⊢
        intro y hy
        exact Finset.mem_of_mem_insert_of_ne (hs (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy)
      have := hc₁ (s.erase x) hs'
      rwa [Finset.insert_erase hxs] at this
    · refine hc₀ s ?_
      rw [Finset.mem_powerset] at hs ⊢
      intro y hy
      exact Finset.mem_of_mem_insert_of_ne (hs hy) (fun hyx ↦ hxs (hyx ▸ hy))

/-- **Multilinear parameter-vanishing decoupling**: if `b i - a i` is regular in `R` for every
`i : ι` and a multilinear sum `∑ s, (∏ i ∈ s, r i) * c s` vanishes whenever each `r i ∈ {a i, b i}`,
then every coefficient `c s` vanishes. -/
theorem forall_coeff_eq_zero_of_sum_prod_eq_zero [Fintype ι]
    {c : Finset ι → R} {a b : ι → R} (hab : ∀ i, IsRegular (b i - a i))
    (h : ∀ r : ι → R, (∀ i, r i = a i ∨ r i = b i) →
      ∑ s : Finset ι, (∏ i ∈ s, r i) * c s = 0) :
    ∀ s : Finset ι, c s = 0 := by
  have hmain := forall_coeff_eq_zero_of_sum_powerset_eq_zero Finset.univ
    (c := c) (a := a) (b := b) (fun i _ ↦ hab i)
    (fun r hr ↦ by simpa using h r fun i ↦ hr i (Finset.mem_univ i))
  intro s
  exact hmain s (Finset.mem_powerset.mpr (Finset.subset_univ s))

/-- **Diagonal-perturbation characterization of vanishing principal minors**: given `a, b : ι → R`
with `b i - a i` regular for all `i`, `(diagonal r + A).det = ∏ i, r i` holds for every `r` taking
values in `{a i, b i}` if and only if every nonempty principal minor of `A` vanishes. -/
theorem det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) {a b : ι → R} (hab : ∀ i, IsRegular (b i - a i)) :
    (∀ r : ι → R, (∀ i, r i = a i ∨ r i = b i) → (diagonal r + A).det = ∏ i, r i) ↔
      ∀ s : Finset ι, s.Nonempty → A.principalMinor s = 0 := by
  constructor
  · intro h
    let c : Finset ι → R := fun s ↦ if s = Finset.univ then 0 else A.principalMinor sᶜ
    have hc_sum : ∀ r : ι → R, (∀ i, r i = a i ∨ r i = b i) →
        ∑ s : Finset ι, (∏ i ∈ s, r i) * c s = 0 := by
      intro r hr
      have hdet := h r hr
      rw [det_diagonal_add] at hdet
      have hsplit : (∑ s : Finset ι, (∏ i ∈ s, r i) * A.principalMinor sᶜ) =
          (∏ i, r i) + ∑ s : Finset ι, (∏ i ∈ s, r i) * c s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
        have htop : (∏ i ∈ (Finset.univ : Finset ι), r i) *
            A.principalMinor (Finset.univ : Finset ι)ᶜ = ∏ i, r i := by
          simp
        rw [htop]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
        have hzero : (∏ i ∈ (Finset.univ : Finset ι), r i) * c Finset.univ = 0 := by simp [c]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp [c, (Finset.mem_erase.mp hs).1]
      linear_combination hdet - hsplit
    have hc_zero := forall_coeff_eq_zero_of_sum_prod_eq_zero hab hc_sum
    intro s hs
    have hsc : sᶜ ≠ Finset.univ := by
      intro heq
      have hempty : s = ∅ := by simpa using congrArg Compl.compl heq
      exact hs.ne_empty hempty
    have h0 := hc_zero sᶜ
    simpa [c, hsc] using h0
  · intro h r _
    rw [det_diagonal_add, Finset.sum_eq_single Finset.univ]
    · simp
    · intro s _ hne
      have hs : sᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro heq
        exact hne (by simpa using congrArg Compl.compl heq)
      rw [h sᶜ hs, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- `(diagonal r + A).det = ∏ i, r i` holds for all `r : ι → R` if and only if every nonempty
principal minor of `A` vanishes. -/
theorem forall_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) :
    (∀ r : ι → R, (diagonal r + A).det = ∏ i, r i) ↔
      ∀ s : Finset ι, s.Nonempty → A.principalMinor s = 0 := by
  have hiff := det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero A
    (a := fun _ ↦ (0 : R)) (b := fun _ ↦ (1 : R)) (fun _ ↦ by simpa using isRegular_one)
  constructor
  · intro h
    exact hiff.mp fun r _ ↦ h r
  · intro h r
    rw [det_diagonal_add, Finset.sum_eq_single Finset.univ]
    · simp
    · intro s _ hne
      have hs : sᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro heq
        exact hne (by simpa using congrArg Compl.compl heq)
      rw [h sᶜ hs, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Over an integral domain `R` with two distinct nonzero elements `u, v`,
`(diagonal r + A).det = ∏ i, r i` holds for all everywhere-nonzero `r : ι → R` if and only if every
nonempty principal minor of `A` vanishes. -/
theorem forall_ne_zero_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero [Fintype ι]
    [DecidableEq ι] [IsDomain R] (A : Matrix ι ι R) {u v : R} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) :
    (∀ r : ι → R, (∀ i, r i ≠ 0) → (diagonal r + A).det = ∏ i, r i) ↔
      ∀ s : Finset ι, s.Nonempty → A.principalMinor s = 0 := by
  have hreg : ∀ _ : ι, IsRegular (v - u) :=
    fun _ ↦ isRegular_iff_ne_zero.mpr (sub_ne_zero.mpr huv.symm)
  have hiff := det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero A hreg
  constructor
  · intro h
    refine hiff.mp fun r hr ↦ h r fun i ↦ ?_
    rcases hr i with hiu | hiv
    · rw [hiu]; exact hu
    · rw [hiv]; exact hv
  · intro h r _
    exact (forall_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero A).mpr h r

/-- Given two units `u, v : R` with `v - u` regular, `(diagonal r + A).det = ∏ i, r i` holds for
all everywhere-unit `r : ι → R` if and only if every nonempty principal minor of `A` vanishes. -/
theorem forall_isUnit_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) {u v : R} (hu : IsUnit u) (hv : IsUnit v)
    (huv : IsRegular (v - u)) :
    (∀ r : ι → R, (∀ i, IsUnit (r i)) → (diagonal r + A).det = ∏ i, r i) ↔
      ∀ s : Finset ι, s.Nonempty → A.principalMinor s = 0 := by
  have hiff := det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero A
    (a := fun _ ↦ u) (b := fun _ ↦ v) (fun _ ↦ huv)
  constructor
  · intro h
    refine hiff.mp fun r hr ↦ h r fun i ↦ ?_
    rcases hr i with hiu | hiv
    · rw [hiu]; exact hu
    · rw [hiv]; exact hv
  · intro h r _
    exact (forall_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero A).mpr h r

end MultilinearDecoupling

/-! ### Permutation-supported and cyclic-shift determinants -/

section PermSupported

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Permutation-supported determinant**: if every entry of `A` outside the graph `{(i, σ i)}` of
a permutation `σ` vanishes, then `A.det = (Equiv.Perm.sign σ : R) * ∏ i, A i (σ i)`. -/
theorem det_of_forall_ne_eq_zero (A : Matrix ι ι R) (σ : Equiv.Perm ι)
    (hA : ∀ i j, j ≠ σ i → A i j = 0) :
    A.det = ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (σ i) := by
  rw [← det_transpose, det_apply', Finset.sum_eq_single σ]
  · simp [transpose_apply]
  · intro τ _ hne
    have hex : ∃ i : ι, τ i ≠ σ i := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    rcases hex with ⟨i, hi⟩
    have hprod : ∏ j : ι, A j (τ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hA i (τ i) hi)
    simp only [transpose_apply]
    rw [hprod, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Cyclic-shift determinant**: for `k ≥ 1`, if `C : Matrix (Fin k) (Fin k) R` is supported on
the cyclic shift `finRotate k`, then `C.det = (-1) ^ (k + 1) * ∏ i, C i (finRotate k i)`. -/
theorem det_cyclicShift {k : ℕ} (hk : 1 ≤ k) (C : Matrix (Fin k) (Fin k) R)
    (hC : ∀ i j : Fin k, j ≠ finRotate k i → C i j = 0) :
    C.det = (-1 : R) ^ (k + 1) * ∏ i : Fin k, C i (finRotate k i) := by
  rw [det_of_forall_ne_eq_zero C (finRotate k) hC, sign_finRotate]
  congr 1
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  have hpow : k + 1 = (k - 1) + 2 := by omega
  rw [hpow, pow_add]
  norm_num

end PermSupported

/-! ### Shortest-cycle zero-row theorem and strict lower triangularization -/

section VanishingPrincipalMinor

variable {ι R : Type*} [CommRing R]

private lemma finRotate_val_eq {k : ℕ} (i : Fin k) :
    (finRotate k i).val = (i.val + 1) % k := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases hlast : i = Fin.last n
    · subst hlast; rw [finRotate_last]; simp
    · rw [coe_finRotate_of_ne_last hlast,
        Nat.mod_eq_of_lt (by have := Fin.val_lt_last hlast; omega)]

private lemma finRotate_pow_val_eq {k : ℕ} (m : ℕ) (i : Fin k) :
    (((finRotate k ^ m) i) : ℕ) = (i.val + m) % k := by
  induction m with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]

/-- **Shortest-cycle zero-row theorem**: over a commutative ring with no zero divisors, a finite
nonempty square matrix whose nonempty principal minors all vanish has a zero row. -/
theorem exists_row_eq_zero_of_forall_principalMinor_eq_zero [Finite ι] [DecidableEq ι]
    [Nonempty ι] [NoZeroDivisors R] (A : Matrix ι ι R)
    (hA : ∀ s : Finset ι, s.Nonempty → A.principalMinor s = 0) :
    ∃ i : ι, ∀ j : ι, A i j = 0 := by
  classical
  nontriviality R
  by_contra hno
  push Not at hno
  choose f hf using hno
  let P : ℕ → Prop :=
    fun k ↦ 1 ≤ k ∧ ∃ v : Fin k → ι, ∀ t : Fin k, A (v t) (v (finRotate k t)) ≠ 0
  have hP : ∃ k, P k := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨m₁, m₂, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ f^[m] i₀)
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact this m₂ m₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    refine ⟨m₂ - m₁, by omega, fun t ↦ f^[m₁ + t.val] i₀, fun t ↦ ?_⟩
    dsimp only
    have hrot : f^[m₁ + (finRotate (m₂ - m₁) t).val] i₀ = f (f^[m₁ + t.val] i₀) := by
      by_cases htop : t.val + 1 < m₂ - m₁
      · rw [finRotate_val_eq, Nat.mod_eq_of_lt htop, ← add_assoc, Function.iterate_succ_apply']
      · have htop' : t.val + 1 = m₂ - m₁ := by omega
        calc f^[m₁ + (finRotate (m₂ - m₁) t).val] i₀
          _ = f^[m₁] i₀ := by rw [finRotate_val_eq, htop', Nat.mod_self, add_zero]
          _ = f^[m₂] i₀ := heq
          _ = f^[(m₁ + t.val) + 1] i₀ := congrArg (fun n ↦ f^[n] i₀) (by omega)
          _ = f (f^[m₁ + t.val] i₀) := Function.iterate_succ_apply' f _ i₀
    rw [hrot]
    exact hf _
  let k : ℕ := Nat.find hP
  obtain ⟨hk, v, hv⟩ := Nat.find_spec hP
  have hmin : ∀ d, d < k → ¬ P d := fun d hd ↦ Nat.find_min hP hd
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))
    let d := j.val - i.val
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < k := by omega
    refine hmin d hd_lt ⟨hd_pos, fun t ↦ v ⟨i.val + t.val, by omega⟩, fun t ↦ ?_⟩
    dsimp only
    have hstep : v ⟨i.val + (finRotate d t).val, by omega⟩ =
        v (finRotate k ⟨i.val + t.val, by omega⟩) := by
      by_cases htop : t.val + 1 < d
      · congr 1
        apply Fin.ext
        dsimp only
        rw [finRotate_val_eq, finRotate_val_eq]
        dsimp only
        rw [Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega)]
        omega
      · have htop' : t.val + 1 = d := by omega
        have hl : (⟨i.val + (finRotate d t).val, by omega⟩ : Fin k) = i := by
          apply Fin.ext
          dsimp only
          rw [finRotate_val_eq, htop', Nat.mod_self, add_zero]
        have hr : finRotate k ⟨i.val + t.val, by omega⟩ = j := by
          apply Fin.ext
          rw [finRotate_val_eq]
          dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hl, hr, hij]
    rw [hstep]
    exact hv ⟨i.val + t.val, by omega⟩
  have hnochord : ∀ i j : Fin k, j ≠ finRotate k i → A (v i) (v j) = 0 := by
    intro i j hne
    by_contra hnz
    let m : ℕ := (i.val + k - j.val) % k
    have hm_lt : m < k := Nat.mod_lt _ (by omega)
    have hpow_m : (finRotate k ^ m) j = i := by
      apply Fin.ext
      rw [finRotate_pow_val_eq]
      dsimp only [m]
      rw [Nat.add_mod_mod]
      have heq : j.val + (i.val + k - j.val) = i.val + k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hm_lt_pred : m + 1 < k := by
      by_contra hge
      have hmeq : m + 1 = k := by omega
      have hji : finRotate k i = j := by
        rw [← hpow_m]
        apply Fin.ext
        rw [← Equiv.Perm.mul_apply, ← pow_succ', finRotate_pow_val_eq, hmeq,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact hne hji.symm
    let d := m + 1
    refine hmin d hm_lt_pred ⟨by omega, fun t ↦ v ((finRotate k ^ t.val) j), fun t ↦ ?_⟩
    dsimp only
    by_cases htop : t.val + 1 < d
    · have hrot : (finRotate d t).val = t.val + 1 := by
        rw [finRotate_val_eq, Nat.mod_eq_of_lt htop]
      rw [hrot, pow_succ', Equiv.Perm.mul_apply]
      exact hv ((finRotate k ^ t.val) j)
    · have hteq : t.val = m := by omega
      have hrot : (finRotate d t).val = 0 := by
        rw [finRotate_val_eq, show t.val + 1 = d by omega, Nat.mod_self]
      rw [hteq, hrot, pow_zero, Equiv.Perm.coe_one, id_eq, hpow_m]
      exact hnz
  let e : Fin k ↪ ι := ⟨v, hv_inj⟩
  let C : Matrix (Fin k) (Fin k) R := A.submatrix e e
  have hCdet_zero : C.det = 0 := by
    rw [← principalMinor_univ, principalMinor_submatrix]
    refine hA _ ?_
    exact ⟨e ⟨0, by omega⟩, Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  have hCdet_cyc : C.det = (-1 : R) ^ (k + 1) * ∏ i : Fin k, A (v i) (v (finRotate k i)) :=
    det_cyclicShift hk C hnochord
  have hprod_zero : ∏ i : Fin k, A (v i) (v (finRotate k i)) = 0 := by
    have hmul : (-1 : R) ^ (k + 1) * C.det = 0 := by rw [hCdet_zero, mul_zero]
    rw [hCdet_cyc, ← mul_assoc, ← mul_pow] at hmul
    simpa using hmul
  rcases Finset.prod_eq_zero_iff.mp hprod_zero with ⟨t, _, ht⟩
  exact hv t ht

/-- Dual shortest-cycle zero-column theorem: over a commutative ring with no zero divisors, a
finite nonempty square matrix whose nonempty principal minors all vanish has a zero column. -/
theorem exists_col_eq_zero_of_forall_principalMinor_eq_zero [Finite ι] [DecidableEq ι]
    [Nonempty ι] [NoZeroDivisors R] (A : Matrix ι ι R)
    (hA : ∀ s : Finset ι, s.Nonempty → A.principalMinor s = 0) :
    ∃ j : ι, ∀ i : ι, A i j = 0 := by
  have hAt : ∀ s : Finset ι, s.Nonempty → Aᵀ.principalMinor s = 0 := by
    intro s hs; rw [principalMinor_transpose]; exact hA s hs
  exact exists_row_eq_zero_of_forall_principalMinor_eq_zero Aᵀ hAt

private def extendPermSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

private lemma exists_perm_strictLowerTriangular_of_forall_principalMinor_eq_zero
    [NoZeroDivisors R] :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
      (∀ s : Finset (Fin n), s.Nonempty → A.principalMinor s = 0) →
      ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → A (σ i) (σ j) = 0
  | 0, _, _ => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | n + 1, A, hA => by
    obtain ⟨r₀, hr₀⟩ := exists_row_eq_zero_of_forall_principalMinor_eq_zero A hA
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 r₀
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := A.submatrix τ τ
    let B' : Matrix (Fin n) (Fin n) R := B.submatrix Fin.succ Fin.succ
    have hB' : ∀ s : Finset (Fin n), s.Nonempty → B'.principalMinor s = 0 := by
      intro s hs
      let emb : Fin n ↪ Fin (n + 1) := ⟨fun i ↦ τ i.succ, τ.injective.comp (Fin.succ_injective n)⟩
      have hsub : B' = A.submatrix emb emb := by ext i j; rfl
      rw [hsub, principalMinor_submatrix]
      exact hA (s.map emb) hs.map
    obtain ⟨σ', hσ'⟩ := exists_perm_strictLowerTriangular_of_forall_principalMinor_eq_zero B' hB'
    refine ⟨(extendPermSucc σ').trans τ, fun i j hij ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [Equiv.trans_apply, extendPermSucc, Equiv.coe_fn_mk, Fin.cases_zero, τ,
        Equiv.swap_apply_left]
      exact hr₀ _
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
      | succ j' =>
        have hle' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        simpa [extendPermSucc, B', B] using hσ' i' j' hle'

/-- **Strict lower triangularization characterization (van den Essen, Cor. 6.3.9)**: over a
commutative ring with no zero divisors, a finite square matrix `A : Matrix ι ι R` has all nonempty
principal minors equal to zero if and only if there is a numbering `e : Fin (Fintype.card ι) ≃ ι`
making `A` strictly lower triangular. -/
theorem forall_principalMinor_eq_zero_iff_exists_strictLowerTriangular [Fintype ι] [DecidableEq ι]
    [NoZeroDivisors R] (A : Matrix ι ι R) :
    (∀ s : Finset ι, s.Nonempty → A.principalMinor s = 0) ↔
      ∃ e : Fin (Fintype.card ι) ≃ ι,
        ∀ i j : Fin (Fintype.card ι), i ≤ j → A (e i) (e j) = 0 := by
  constructor
  · intro hA
    let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R := A.submatrix e₀ e₀
    have hB : ∀ s : Finset (Fin (Fintype.card ι)), s.Nonempty → B.principalMinor s = 0 := by
      intro s hs
      rw [show B = A.submatrix e₀.toEmbedding e₀.toEmbedding from rfl, principalMinor_submatrix]
      exact hA (s.map e₀.toEmbedding) hs.map
    obtain ⟨σ, hσ⟩ := exists_perm_strictLowerTriangular_of_forall_principalMinor_eq_zero B hB
    exact ⟨σ.trans e₀, fun i j hij ↦ hσ i j hij⟩
  · rintro ⟨e, he⟩ s hs
    let t : Finset (Fin (Fintype.card ι)) := s.map e.symm.toEmbedding
    have ht : t.Nonempty := hs.map
    let m : Fin (Fintype.card ι) := t.min' ht
    have hm_mem : e m ∈ s := by
      have hm_t : m ∈ t := Finset.min'_mem t ht
      rcases Finset.mem_map.mp hm_t with ⟨x, hx, hxe⟩
      have hmx : e m = x := by
        have := congrArg e hxe
        simpa using this.symm
      rwa [hmx]
    refine principalMinor_eq_zero_of_row_eq_zero hm_mem fun j hj ↦ ?_
    have hj_t : e.symm j ∈ t := Finset.mem_map.mpr ⟨j, hj, rfl⟩
    have hle : m ≤ e.symm j := Finset.min'_le t (e.symm j) hj_t
    simpa using he m (e.symm j) hle

/-- Permutation form of strict lower triangularization on `Fin n`: over a commutative ring with no
zero divisors, all nonempty principal minors of `A : Matrix (Fin n) (Fin n) R` vanish if and only
if some permutation `σ : Equiv.Perm (Fin n)` strictly lower-triangularizes `A`. -/
theorem forall_principalMinor_eq_zero_iff_exists_perm_strictLowerTriangular {n : ℕ}
    [NoZeroDivisors R] (A : Matrix (Fin n) (Fin n) R) :
    (∀ s : Finset (Fin n), s.Nonempty → A.principalMinor s = 0) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → A (σ i) (σ j) = 0 := by
  constructor
  · exact exists_perm_strictLowerTriangular_of_forall_principalMinor_eq_zero A
  · rintro ⟨σ, hσ⟩
    refine (forall_principalMinor_eq_zero_iff_exists_strictLowerTriangular A).mpr ?_
    exact ⟨(finCongr (Fintype.card_fin n)).trans σ, fun i j hij ↦ hσ _ _ hij⟩

end VanishingPrincipalMinor

/-! ### Single-parameter vanishing vs multi-parameter vanishing -/

section SingleParameter

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Single-parameter scalar perturbation characterization**: over an infinite integral domain `R`,
`(t • 1 + A).det = t ^ |ι|` holds for all `t : R` if and only if every positive-order principal
minor sum `A.principalMinorSum k` (`1 ≤ k ≤ |ι|`) vanishes. -/
theorem forall_det_scalar_add_eq_pow_iff_forall_principalMinorSum_eq_zero
    [IsDomain R] [Infinite R] (A : Matrix ι ι R) :
    (∀ t : R, (t • (1 : Matrix ι ι R) + A).det = t ^ Fintype.card ι) ↔
      ∀ k, 1 ≤ k → k ≤ Fintype.card ι → A.principalMinorSum k = 0 := by
  constructor
  · intro h k hk1 hkle
    let p : Polynomial R :=
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        Polynomial.C (A.principalMinorSum j) * Polynomial.X ^ (Fintype.card ι - j)
    have hpeval : ∀ t : R, p.eval t = (Polynomial.X ^ Fintype.card ι : Polynomial R).eval t := by
      intro t
      have ht := h t
      rw [det_scalar_mul_one_add] at ht
      change Polynomial.evalRingHom t p = _
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← ht]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hp_eq : p = Polynomial.X ^ Fintype.card ι := Polynomial.funext hpeval
    have hcoeff := congrArg (fun q : Polynomial R ↦ q.coeff (Fintype.card ι - k)) hp_eq
    have hrhs : (Polynomial.X ^ Fintype.card ι : Polynomial R).coeff (Fintype.card ι - k) = 0 := by
      rw [Polynomial.coeff_X_pow]
      simp [show Fintype.card ι - k ≠ Fintype.card ι by omega]
    rw [hrhs] at hcoeff
    have hlhs : p.coeff (Fintype.card ι - k) = A.principalMinorSum k := by
      change Polynomial.lcoeff R (Fintype.card ι - k) p = A.principalMinorSum k
      rw [map_sum]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hjk
        have hjle : j ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [show Fintype.card ι - k ≠ Fintype.card ι - j by omega]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hkle))).elim
    rwa [hlhs] at hcoeff
  · intro h t
    rw [det_scalar_mul_one_add, Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hkle : k ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [h k (Nat.pos_of_ne_zero hk0) hkle, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (Nat.succ_pos _))).elim

end SingleParameter

/-! ### Concrete `2 × 2` integral witnesses -/

section Witnesses

/-- Positive `2 × 2` integral witness: the nonzero strictly lower-triangular matrix
`A = Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℤ) else 0)` has all nonempty
principal minors zero and satisfies `(diagonal r + A).det = ∏ i, r i` for all `r : Fin 2 → ℤ`. -/
theorem vanishing_principalMinor_fin_two_int_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℤ) else 0
    A ≠ 0 ∧
    (∀ s : Finset (Fin 2), s.Nonempty → A.principalMinor s = 0) ∧
    (∀ r : Fin 2 → ℤ, (diagonal r + A).det = ∏ i, r i) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℤ) else 0
  have hne : A ≠ 0 := by
    intro h0
    have h10 := congrFun (congrFun h0 1) 0
    simp [A] at h10
  have hpm : ∀ s : Finset (Fin 2), s.Nonempty → A.principalMinor s = 0 := by
    refine (forall_principalMinor_eq_zero_iff_exists_perm_strictLowerTriangular A).mpr ?_
    refine ⟨Equiv.refl _, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hdiag : ∀ r : Fin 2 → ℤ, (diagonal r + A).det = ∏ i, r i :=
    (forall_det_diagonal_add_eq_prod_iff_forall_principalMinor_eq_zero A).mpr hpm
  exact ⟨hne, hpm, hdiag⟩

/-- Sharpness `2 × 2` integral witness separating single-parameter from multi-parameter vanishing:
`A = Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1)` satisfies
`principalMinorSum 1 = 0`, `principalMinorSum 2 = 0`, and `(t • 1 + A).det = t ^ 2` for all
`t : ℤ`, yet `A.principalMinor {0} = 1 ≠ 0` and no permutation strictly lower-triangularizes `A`. -/
theorem single_vs_multi_param_vanishing_fin_two_int_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1
    A.principalMinorSum 1 = 0 ∧
    A.principalMinorSum 2 = 0 ∧
    (∀ t : ℤ, (t • (1 : Matrix (Fin 2) (Fin 2) ℤ) + A).det = t ^ 2) ∧
    A.principalMinor {0} = 1 ∧
    ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ i j : Fin 2, i ≤ j → A (σ i) (σ j) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1
  have hp1 : A.principalMinorSum 1 = 0 := by
    rw [principalMinorSum_one, trace_fin_two]; norm_num [A]
  have hp2 : A.principalMinorSum 2 = 0 := by
    have hcard := A.principalMinorSum_card
    rw [Fintype.card_fin, det_fin_two] at hcard; norm_num [A] at hcard; exact hcard
  have hscalar : ∀ t : ℤ, (t • (1 : Matrix (Fin 2) (Fin 2) ℤ) + A).det = t ^ 2 := by
    have hiff := forall_det_scalar_add_eq_pow_iff_forall_principalMinorSum_eq_zero A
    rw [Fintype.card_fin] at hiff
    refine hiff.mpr fun k hk1 hk2 ↦ ?_
    interval_cases k
    · exact hp1
    · exact hp2
  have hpm0 : A.principalMinor {0} = 1 := by
    rw [principalMinor_singleton]; norm_num [A]
  have hnotri : ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ i j : Fin 2, i ≤ j → A (σ i) (σ j) = 0 := by
    intro hex
    have hall := (forall_principalMinor_eq_zero_iff_exists_perm_strictLowerTriangular A).mpr hex
    have h0 := hall {0} (Finset.singleton_nonempty 0)
    rw [hpm0] at h0
    norm_num at h0
  exact ⟨hp1, hp2, hscalar, hpm0, hnotri⟩

end Witnesses

end Matrix
