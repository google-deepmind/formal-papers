module

public import PaperLib.RingTheory.HarrisonCenter.Polynomial
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Coordinate Projection Matrices and Variable Restriction for Forms

Building on `PaperLib.RingTheory.HarrisonCenter.Polynomial`, this module develops diagonal
coordinate projection matrices and variable-subset restriction for multivariate polynomials
`MvPolynomial σ R`:

1. **Diagonal coordinate projections (`MvPolynomial.projDiagMatrix`)**:
   the diagonal matrix with `1` on `s : Finset σ` and `0` off `s`, its idempotence, disjoint
   orthogonality, partition sum `∑ a, projDiagMatrix R (s a) = 1`, characterization of variable
   support `g.vars ⊆ s ↔ linearSubst (projDiagMatrix R s) g = g`, vanishing under disjointness
   (`MvPolynomial.linearSubst_projDiagMatrix_eq_zero_of_disjoint`), and singleton-variable power
   forms (`MvPolynomial.exists_eq_C_mul_X_pow_of_vars_subset_singleton`).
2. **Variable restriction (`MvPolynomial.restrictedSubform`)**:
   the projection `killCompl Subtype.val_injective : MvPolynomial σ R →ₐ[R] MvPolynomial ↥s R`,
   homogeneity preservation (`MvPolynomial.isHomogeneous_restrictedSubform`), recovery
   under `g.vars ⊆ s` (`MvPolynomial.rename_restrictedSubform_of_vars_subset`), and isometric
   invariance of the Fischer bilinear pairing and polar multilinear form under `rename Subtype.val`
   (`MvPolynomial.fischerBilin_rename_subtype`, `MvPolynomial.polarForm_rename_subtype`).

## Main declarations

- `MvPolynomial.projDiagMatrix`, `MvPolynomial.projDiagMatrix_def`,
  `MvPolynomial.projDiagMatrix_apply`, `MvPolynomial.projDiagMatrix_transpose`,
  `MvPolynomial.projDiagMatrix_isIdempotentElem`, `MvPolynomial.projDiagMatrix_mul_of_disjoint`,
  `MvPolynomial.sum_projDiagMatrix_eq_one`,
  `MvPolynomial.completeOrthogonalIdempotents_projDiagMatrix`
- `MvPolynomial.linearSubst_projDiagMatrix_X`,
  `MvPolynomial.vars_linearSubst_projDiagMatrix_subset`,
  `MvPolynomial.vars_subset_iff_linearSubst_projDiagMatrix_eq`,
  `MvPolynomial.linearSubst_projDiagMatrix_eq_zero_of_disjoint`,
  `MvPolynomial.exists_eq_C_mul_X_pow_of_vars_subset_singleton`
- `MvPolynomial.restrictedSubform`, `MvPolynomial.restrictedSubform_def`,
  `MvPolynomial.restrictedSubform_X_of_mem`, `MvPolynomial.restrictedSubform_X_of_notMem`,
  `MvPolynomial.isHomogeneous_restrictedSubform`,
  `MvPolynomial.rename_restrictedSubform_of_vars_subset`,
  `MvPolynomial.fischerBilin_rename_subtype`, `MvPolynomial.polarForm_rename_subtype`

## References

* Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang, *Harrison center and products of sums of
  powers*, arXiv:2210.03401 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace MvPolynomial

section ProjDiag

variable {R σ : Type*}

/-- The diagonal coordinate projection matrix `J_s : Matrix σ σ R` with `1` on `s` and `0` off
`s`. -/
@[expose] def projDiagMatrix (R : Type*) [Semiring R] {σ : Type*} [DecidableEq σ]
    (s : Finset σ) : Matrix σ σ R :=
  Matrix.diagonal fun i ↦ if i ∈ s then 1 else 0

/-- Definitional expansion of `MvPolynomial.projDiagMatrix`. -/
theorem projDiagMatrix_def [Semiring R] [DecidableEq σ] (s : Finset σ) :
    projDiagMatrix R s = Matrix.diagonal fun i ↦ if i ∈ s then 1 else 0 := rfl

@[simp, grind =]
theorem projDiagMatrix_apply [Semiring R] [DecidableEq σ] (s : Finset σ) (i j : σ) :
    projDiagMatrix R s i j = if i = j then (if i ∈ s then 1 else 0) else 0 := by
  by_cases hij : i = j <;> simp [projDiagMatrix_def, hij]

/-- Every coordinate projection matrix `projDiagMatrix R s` is symmetric. -/
theorem projDiagMatrix_transpose [Semiring R] [DecidableEq σ] (s : Finset σ) :
    (projDiagMatrix R s)ᵀ = projDiagMatrix R s := by
  rw [projDiagMatrix_def, Matrix.diagonal_transpose]

/-- Every coordinate projection matrix `projDiagMatrix R s` is idempotent. -/
theorem projDiagMatrix_isIdempotentElem [Semiring R] [Fintype σ] [DecidableEq σ]
    (s : Finset σ) : IsIdempotentElem (projDiagMatrix R s) := by
  rw [IsIdempotentElem, projDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

/-- Coordinate projection matrices on disjoint variable sets have zero product. -/
theorem projDiagMatrix_mul_of_disjoint [Semiring R] [Fintype σ] [DecidableEq σ]
    {s₁ s₂ : Finset σ} (hdj : Disjoint s₁ s₂) :
    projDiagMatrix R s₁ * projDiagMatrix R s₂ = 0 := by
  rw [projDiagMatrix_def, projDiagMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; ext i
  by_cases h1 : i ∈ s₁
  · simp [h1, Finset.disjoint_left.mp hdj h1]
  · simp [h1]

/-- Coordinate projection matrices over a pairwise disjoint partition of `Finset.univ` sum to
`1`. -/
theorem sum_projDiagMatrix_eq_one [CommSemiring R] [Fintype σ] [DecidableEq σ]
    {A : Type*} [Fintype A] {s : A → Finset σ}
    (hdisj : Pairwise (fun a b ↦ Disjoint (s a) (s b)))
    (huniv : Finset.univ.biUnion s = Finset.univ) :
    ∑ a : A, projDiagMatrix R (s a) = 1 := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hi : ∃! a : A, i ∈ s a := by
      have himem : i ∈ Finset.univ.biUnion s := huniv ▸ Finset.mem_univ i
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp himem
      exact ⟨a, ha, fun b hb ↦ by_contra fun hba ↦ Finset.disjoint_left.mp (hdisj hba) hb ha⟩
    obtain ⟨a₀, ha₀, ha₀_uniq⟩ := hi
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro b _ hba
      have hnb : i ∉ s b := fun hb ↦ hba (ha₀_uniq b hb)
      simp [hnb]
    · exact fun ha ↦ False.elim (ha (Finset.mem_univ a₀))
  · simp [hij]

/-- Coordinate projection matrices over a pairwise disjoint cover of `σ` form a
`CompleteOrthogonalIdempotents` family in `Matrix σ σ R`. -/
theorem completeOrthogonalIdempotents_projDiagMatrix [CommSemiring R] [Fintype σ]
    [DecidableEq σ] {A : Type*} [Fintype A] {s : A → Finset σ}
    (hdisj : Pairwise (fun a b ↦ Disjoint (s a) (s b)))
    (huniv : Finset.univ.biUnion s = Finset.univ) :
    CompleteOrthogonalIdempotents (fun a ↦ projDiagMatrix R (s a)) where
  idem a := projDiagMatrix_isIdempotentElem (s a)
  ortho {_ _} hab := projDiagMatrix_mul_of_disjoint (hdisj hab)
  complete := sum_projDiagMatrix_eq_one hdisj huniv

/-- Linear substitution along `projDiagMatrix R s` keeps `X i` for `i ∈ s` and sends `X i` to
`0` for `i ∉ s`. -/
@[grind =]
theorem linearSubst_projDiagMatrix_X [CommSemiring R] [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (i : σ) :
    linearSubst (projDiagMatrix R s) (X i) = if i ∈ s then X i else 0 := by
  rw [linearSubst_X, Finset.sum_eq_single i]
  · by_cases hi : i ∈ s <;> simp [hi]
  · intro j _ hji; simp [Ne.symm hji]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Every polynomial produced by `linearSubst (projDiagMatrix R s)` depends only on variables in
`s`. -/
theorem vars_linearSubst_projDiagMatrix_subset [CommSemiring R] [Fintype σ] [DecidableEq σ]
    (s : Finset σ) (g : MvPolynomial σ R) : (linearSubst (projDiagMatrix R s) g).vars ⊆ s := by
  classical
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
      rw [map_add]
      exact (vars_add_subset _ _).trans (Finset.union_subset hp hq)
  | mul_X p i hp =>
      rw [map_mul, linearSubst_projDiagMatrix_X]
      split_ifs with hi
      · refine (vars_mul _ _).trans (Finset.union_subset hp ?_)
        intro j hj
        rw [mem_vars_iff_mem_support] at hj
        obtain ⟨α, hα, hj_supp⟩ := hj
        rw [X, mem_support_iff, coeff_monomial] at hα
        split_ifs at hα with h
        · subst h
          have hji : j = i := by simpa using hj_supp
          exact hji ▸ hi
        · exact False.elim (hα rfl)
      · simp

/-- A polynomial `g` depends only on variables in `s` (`g.vars ⊆ s`) if and only if
`linearSubst (projDiagMatrix R s) g = g`. -/
theorem vars_subset_iff_linearSubst_projDiagMatrix_eq [CommSemiring R] [Fintype σ] [DecidableEq σ]
    (s : Finset σ) (g : MvPolynomial σ R) :
    g.vars ⊆ s ↔ linearSubst (projDiagMatrix R s) g = g := by
  refine ⟨fun hsub ↦ ?_, fun heq ↦ ?_⟩
  · conv_lhs => rw [g.as_sum, map_sum]
    conv_rhs => rw [g.as_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [monomial_eq, Finsupp.prod, map_mul, algHom_C, algebraMap_eq, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [map_pow, linearSubst_projDiagMatrix_X]
    have hi_vars : i ∈ g.vars := (mem_vars_iff_mem_support i).mpr ⟨α, hα, hi⟩
    simp only [hsub hi_vars, ↓reduceIte]
  · rw [← heq]
    exact vars_linearSubst_projDiagMatrix_subset s g

/-- A homogeneous polynomial of degree `d ≥ 1` whose variables are disjoint from `s` is annihilated
by `linearSubst (projDiagMatrix R s)`. -/
theorem linearSubst_projDiagMatrix_eq_zero_of_disjoint [CommSemiring R] [Fintype σ]
    [DecidableEq σ] {d : ℕ} (hd : 1 ≤ d) {s : Finset σ} {g : MvPolynomial σ R}
    (hg : g.IsHomogeneous d) (hdj : Disjoint g.vars s) :
    linearSubst (projDiagMatrix R s) g = 0 := by
  rw [g.as_sum, map_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hα_deg : Finsupp.degree α = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hg (mem_support_iff.mp hα)
  have hα_supp : (Finsupp.support α).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : α = 0 := Finsupp.support_eq_empty.mp hemp
    rw [h0, map_zero] at hα_deg
    omega
  obtain ⟨i, hi⟩ := hα_supp
  have hi_vars : i ∈ g.vars := (mem_vars_iff_mem_support i).mpr ⟨α, hα, hi⟩
  have hi_ns : i ∉ s := Finset.disjoint_left.mp hdj hi_vars
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
  have hprod0 :
      (∏ j ∈ α.support, (linearSubst (projDiagMatrix R s)) (X j ^ α j)) = 0 := by
    refine Finset.prod_eq_zero hi ?_
    rw [map_pow, linearSubst_projDiagMatrix_X, ite_eq_right (fun h ↦ False.elim (hi_ns h)),
      zero_pow (Finsupp.mem_support_iff.mp hi)]
  rw [hprod0, mul_zero]

/-- Any degree-`d` homogeneous polynomial depending on at most one variable `i₀` equals
`C c * X i₀ ^ d`. -/
theorem exists_eq_C_mul_X_pow_of_vars_subset_singleton [CommSemiring R]
    {d : ℕ} {i₀ : σ} {g : MvPolynomial σ R} (hg : g.IsHomogeneous d) (hsub : g.vars ⊆ {i₀}) :
    ∃ c : R, g = C c * X i₀ ^ d := by
  classical
  refine ⟨g.coeff (Finsupp.single i₀ d), ?_⟩
  ext α
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  split_ifs with hα
  · subst hα; rfl
  · by_contra hg0
    have hsupp : α ∈ g.support := mem_support_iff.mpr hg0
    have hsub_supp : α.support ⊆ {i₀} := fun j hj ↦
      hsub ((mem_vars_iff_mem_support j).mpr ⟨α, hsupp, hj⟩)
    have hdeg : Finsupp.degree α = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hg hg0
    have hα_eq : α = Finsupp.single i₀ d := by
      ext j
      by_cases hj : j = i₀
      · subst hj
        have hsum : Finsupp.degree α = α j := by
          rw [Finsupp.degree_apply]
          by_cases hmem : j ∈ α.support
          · have hset : α.support = {j} :=
              Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx ↦
                Finset.mem_singleton.mp (hsub_supp hx)⟩
            rw [hset, Finset.sum_singleton]
          · have hset : α.support = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
                hmem ((Finset.mem_singleton.mp (hsub_supp hx)) ▸ hx)
            rw [hset, Finset.sum_empty, Finsupp.notMem_support_iff.mp hmem]
        rw [← hdeg, hsum, Finsupp.single_eq_same]
      · simp only [Finsupp.single_apply, hj, ↓reduceIte]
        exact Finsupp.notMem_support_iff.mp fun hmem ↦
          hj (Finset.mem_singleton.mp (hsub_supp hmem))
    exact hα hα_eq

end ProjDiag

section RestrictedSubform

variable {R σ : Type*}

/-- Restrict a polynomial `g : MvPolynomial σ R` to the variable subset `s : Finset σ` by killing
all variables outside `s`. -/
@[expose] noncomputable def restrictedSubform [CommSemiring R] (s : Finset σ)
    (g : MvPolynomial σ R) : MvPolynomial ↥s R :=
  killCompl (Subtype.val_injective : Function.Injective (Subtype.val : ↥s → σ)) g

/-- Definitional expansion of `MvPolynomial.restrictedSubform`. -/
theorem restrictedSubform_def [CommSemiring R] (s : Finset σ) (g : MvPolynomial σ R) :
    restrictedSubform s g =
      killCompl (Subtype.val_injective : Function.Injective (Subtype.val : ↥s → σ)) g := rfl

@[simp, grind =]
theorem restrictedSubform_X_of_mem [CommSemiring R] (s : Finset σ) {i : σ} (hi : i ∈ s) :
    restrictedSubform s (X i : MvPolynomial σ R) = X ⟨i, hi⟩ := by
  rw [restrictedSubform_def, ← rename_X (Subtype.val : ↥s → σ) ⟨i, hi⟩, killCompl_rename_app]

@[simp, grind =]
theorem restrictedSubform_X_of_notMem [CommSemiring R] (s : Finset σ) {i : σ} (hi : i ∉ s) :
    restrictedSubform s (X i : MvPolynomial σ R) = 0 := by
  classical
  rw [restrictedSubform_def, killCompl, aeval_X]
  split_ifs with h
  · rcases h with ⟨⟨j, hj⟩, rfl⟩
    exact False.elim (hi hj)
  · rfl

/-- Restricting variables preserves degree-`d` homogeneity. -/
theorem isHomogeneous_restrictedSubform [CommSemiring R] {d : ℕ} (s : Finset σ)
    {g : MvPolynomial σ R} (hg : g.IsHomogeneous d) :
    (restrictedSubform s g).IsHomogeneous d := by
  classical
  intro α hα
  rw [restrictedSubform_def, coeff_killCompl] at hα
  have hdeg : (α.mapDomain (Subtype.val : ↥s → σ)).degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hg hα
  have hmap : Finsupp.degree (α.mapDomain (Subtype.val : ↥s → σ)) = Finsupp.degree α := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply,
      Finsupp.mapDomain_support_of_injective Subtype.val_injective α,
      Finset.sum_image (fun x _ y _ hxy ↦ Subtype.val_injective hxy)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective α x
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, ← hmap, hdeg]

/-- When `g.vars ⊆ s`, lifting `restrictedSubform s g` back to `MvPolynomial σ R` via `rename`
recovers `g` on the nose. -/
theorem rename_restrictedSubform_of_vars_subset [CommSemiring R] {s : Finset σ}
    {g : MvPolynomial σ R} (hsub : g.vars ⊆ s) :
    rename Subtype.val (restrictedSubform s g) = g := by
  obtain ⟨p, hp⟩ := exists_rename_eq_of_vars_subset_range g (Subtype.val : ↥s → σ)
    Subtype.val_injective (by simpa using Finset.coe_subset.mpr hsub)
  have hp' : rename (Subtype.val : ↥s → σ) p = g := hp
  rw [← hp', restrictedSubform_def, killCompl_rename_app Subtype.val_injective p]

/-- The Fischer bilinear pairing is invariant under lifting both arguments via
`rename Subtype.val` from `↥s` to `σ`. -/
theorem fischerBilin_rename_subtype [CommSemiring R] (s : Finset σ)
    (p q : MvPolynomial ↥s R) :
    fischerBilin σ R (rename Subtype.val p) (rename Subtype.val q) = fischerBilin ↥s R p q := by
  classical
  have hmf : ∀ α : ↥s →₀ ℕ,
      multiFactorial (α.mapDomain (Subtype.val : ↥s → σ)) = multiFactorial α := by
    intro α
    simp only [multiFactorial_def, Finsupp.prod]
    rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective α,
      Finset.prod_image (fun x _ y _ hxy ↦ Subtype.val_injective hxy)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  have hsupp : (rename (Subtype.val : ↥s → σ) p).support ⊆
      p.support.image (Finsupp.mapDomain Subtype.val) := by
    intro β hβ
    obtain ⟨α, rfl, hcoeff⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hβ)
    exact Finset.mem_image_of_mem _ (mem_support_iff.mpr hcoeff)
  rw [fischerBilin_def, fischerBilin_def, Finset.sum_subset hsupp]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hmf α, coeff_rename_mapDomain _ Subtype.val_injective,
        coeff_rename_mapDomain _ Subtype.val_injective]
    · intro α₁ _ α₂ _ heq
      exact Finsupp.mapDomain_injective Subtype.val_injective heq
  · intro β _ hnot
    rw [notMem_support_iff.mp hnot, mul_zero, zero_mul]

/-- The polar symmetric `d`-linear form of `rename Subtype.val g` restricted along coordinate
inclusion `(↥s → R) → (σ → R)` coincides with the polar form of `g`. -/
theorem polarForm_rename_subtype [CommRing R] [Fintype σ] [DecidableEq σ] {s : Finset σ}
    [Fintype ↥s] {d : ℕ} (hu : IsUnit (d.factorial : R)) (g : MvPolynomial ↥s R)
    (u : Fin d → (↥s → R)) :
    polarForm d hu (rename Subtype.val g)
        (fun t i ↦ if hi : i ∈ s then u t ⟨i, hi⟩ else 0) =
      polarForm d hu g u := by
  have hlin (v : ↥s → R) :
      linearForm (fun i : σ ↦ if hi : i ∈ s then v ⟨i, hi⟩ else 0) =
        rename Subtype.val (linearForm v) := by
    rw [linearForm_def, linearForm_def, map_sum]
    have hsub : (∑ i : σ, C (if hi : i ∈ s then v ⟨i, hi⟩ else 0) * X i) =
        ∑ i ∈ s, if hi : i ∈ s then C (v ⟨i, hi⟩) * X i else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [hi]
      · intro i _ hi
        simp [hi]
    rw [hsub, ← Finset.sum_attach s fun i ↦ if hi : i ∈ s then C (v ⟨i, hi⟩) * X i else 0]
    simp only [map_mul, rename_C, rename_X]
    refine Finset.sum_bij (fun (i : ↥s) _ ↦ i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ h) (fun i _ ↦ ⟨i, Finset.mem_attach _ _, rfl⟩) fun i _ ↦ ?_
    simp [i.property]
  rw [polarForm_apply, polarForm_apply]
  congr 1
  simp_rw [hlin, ← map_prod]
  exact fischerBilin_rename_subtype s (∏ t : Fin d, linearForm (u t)) g

end RestrictedSubform

end MvPolynomial
