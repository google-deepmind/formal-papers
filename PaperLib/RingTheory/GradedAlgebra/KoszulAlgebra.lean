module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Koszul Standard-Graded Quotient Algebras

This module defines Koszul standard-graded quotient algebras `k[X_σ] ⧸ I` over a field `k`,
establishes coordinate-relabeling invariance, and records negative benchmarks:

1. **Koszul standard-graded quotient algebras**:
   For a field `k`, a finite variable type `σ`, and an ideal `I : Ideal (MvPolynomial σ k)`,
   `MvPolynomial.IsKoszulQuotient k I` asserts that `I ≠ ⊤`, `I` is homogeneous for the standard
   total-degree grading (`w = fun _ ↦ 1`), and the residue field `k` admits a linear graded free
   resolution over `A = MvPolynomial σ k ⧸ I`: a sequence of finite generator types `B : ℕ → Type`
   with `B 0 ≃ Unit` and linear transition coefficients `M : ∀ i, B (i + 1) → B i → (σ → k)` whose
   induced `A`-linear differentials `MvPolynomial.koszulDiff I B M i` have image the maximal
   homogeneous ideal at `i = 0` and satisfy `LinearMap.ker (d i) = LinearMap.range (d (i + 1))`
   for every `i : ℕ`.
2. **Coordinate relabeling invariance**:
   `MvPolynomial.IsKoszulQuotient.renameEquiv` shows that Koszulity is invariant under any
   equivalence of variables `e : σ ≃ σ'`.
3. **Non-Koszul benchmarks**:
   `MvPolynomial.not_isKoszulQuotient_top` rules out the improper ideal `⊤`, and
   `MvPolynomial.not_isKoszulQuotient_span_X_pow_three` proves that the proper homogeneous ideal
   `(X^3) ⊆ ℚ[X]` does not define a Koszul quotient algebra.

## Main declarations

* `MvPolynomial.koszulDiff`, `MvPolynomial.koszulDiff_def`, `MvPolynomial.koszulDiff_single`.
* `MvPolynomial.IsKoszulQuotient`, `MvPolynomial.isKoszulQuotient_iff`,
  `MvPolynomial.IsKoszulQuotient.ne_top`, `MvPolynomial.IsKoszulQuotient.isHomogeneous`.
* `MvPolynomial.IsKoszulQuotient.renameEquiv`.
* `MvPolynomial.not_isKoszulQuotient_top`,
  `MvPolynomial.not_isKoszulQuotient_span_X_pow_three`.

## References

* Hidefumi Ohsugi, *Quadratic Gröbner bases for cut ideals of cycles and ring graphs*,
  arXiv:2609.11512 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped DirectSum

namespace MvPolynomial

/-! ### 1. Linear graded free resolutions and Koszul quotient algebras -/

section KoszulDiffDefs

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type*} [Field k] {σ : Type*}

/-- The `i`-th differential `(B (i + 1) →₀ A) →ₗ[A] (B i →₀ A)` of a linear graded free
resolution over `A = MvPolynomial σ k ⧸ I`, defined on basis vectors by
`e_{b'} ↦ ∑ b, (∑ x, M i b' b x • mk (X x)) • e_b`. -/
noncomputable def koszulDiff [Finite σ] (I : Ideal (MvPolynomial σ k)) (B : ℕ → Type)
    [∀ i, Finite (B i)] (M : ∀ i, B (i + 1) → B i → (σ → k)) (i : ℕ) :
    (B (i + 1) →₀ (MvPolynomial σ k ⧸ I)) →ₗ[MvPolynomial σ k ⧸ I]
      (B i →₀ (MvPolynomial σ k ⧸ I)) :=
  have := Fintype.ofFinite (B i)
  have := Fintype.ofFinite σ
  Finsupp.linearCombination (MvPolynomial σ k ⧸ I) fun b' ↦
    ∑ b : B i,
      (∑ x : σ, M i b' b x • Ideal.Quotient.mk I (X x)) • Finsupp.single b 1

/-- Definitional expansion of `MvPolynomial.koszulDiff`. -/
theorem koszulDiff_def [Finite σ] (I : Ideal (MvPolynomial σ k)) (B : ℕ → Type)
    [∀ i, Finite (B i)] (M : ∀ i, B (i + 1) → B i → (σ → k)) (i : ℕ) :
    koszulDiff I B M i =
      have := Fintype.ofFinite (B i)
      have := Fintype.ofFinite σ
      Finsupp.linearCombination (MvPolynomial σ k ⧸ I) fun b' ↦
        ∑ b : B i,
          (∑ x : σ, M i b' b x • Ideal.Quotient.mk I (X x)) • Finsupp.single b 1 :=
  rfl

/-- Evaluation of `MvPolynomial.koszulDiff` on a single basis generator `Finsupp.single b' 1`. -/
@[simp]
theorem koszulDiff_single [Fintype σ] (I : Ideal (MvPolynomial σ k)) (B : ℕ → Type)
    [∀ i, Finite (B i)] (M : ∀ i, B (i + 1) → B i → (σ → k))
    (i : ℕ) [Fintype (B i)] (b' : B (i + 1)) :
    koszulDiff I B M i (Finsupp.single b' 1) =
      ∑ b : B i,
        (∑ x : σ, M i b' b x • Ideal.Quotient.mk I (X x)) • Finsupp.single b 1 := by
  simp only [koszulDiff, Finsupp.linearCombination_single, one_smul]
  rw [Subsingleton.elim (Fintype.ofFinite (B i)) ‹Fintype (B i)›,
    Subsingleton.elim (Fintype.ofFinite σ) ‹Fintype σ›]

end KoszulDiffDefs

section Definitions

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable (k : Type*) [Field k] {σ : Type*} [Finite σ]

/-- A standard-graded quotient `MvPolynomial σ k ⧸ I` over a field `k` is a *Koszul algebra*
(`MvPolynomial.IsKoszulQuotient k I`) if `I ≠ ⊤`, `I` is homogeneous for total degree, and `k`
admits a linear graded free resolution over `MvPolynomial σ k ⧸ I`. -/
def IsKoszulQuotient (I : Ideal (MvPolynomial σ k)) : Prop :=
  I ≠ ⊤ ∧
    I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))) ∧
    ∃ (B : ℕ → Type) (_ : ∀ i, Finite (B i)) (_ : B 0 ≃ Unit)
      (M : ∀ i, B (i + 1) → B i → (σ → k)),
      LinearMap.range
          ((Finsupp.linearCombination (MvPolynomial σ k ⧸ I) fun _ : B 0 ↦ (1 : _)).comp
            (koszulDiff I B M 0)) =
        Ideal.span (Set.range fun x : σ ↦ Ideal.Quotient.mk I (X x)) ∧
      ∀ i : ℕ, LinearMap.ker (koszulDiff I B M i) = LinearMap.range (koszulDiff I B M (i + 1))

/-- Unfolding lemma for `MvPolynomial.IsKoszulQuotient`. -/
@[simp]
theorem isKoszulQuotient_iff (I : Ideal (MvPolynomial σ k)) :
    IsKoszulQuotient k I ↔
      I ≠ ⊤ ∧
        I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))) ∧
        ∃ (B : ℕ → Type) (_ : ∀ i, Finite (B i)) (_ : B 0 ≃ Unit)
          (M : ∀ i, B (i + 1) → B i → (σ → k)),
          LinearMap.range
              ((Finsupp.linearCombination (MvPolynomial σ k ⧸ I) fun _ : B 0 ↦ (1 : _)).comp
                (koszulDiff I B M 0)) =
            Ideal.span (Set.range fun x : σ ↦ Ideal.Quotient.mk I (X x)) ∧
          ∀ i : ℕ,
            LinearMap.ker (koszulDiff I B M i) = LinearMap.range (koszulDiff I B M (i + 1)) :=
  Iff.rfl

end Definitions

section Accessors

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type*} [Field k] {σ : Type*} [Finite σ]

/-- The defining ideal of a Koszul quotient algebra is proper (`I ≠ ⊤`). -/
theorem IsKoszulQuotient.ne_top {I : Ideal (MvPolynomial σ k)}
    (hI : IsKoszulQuotient k I) :
    I ≠ ⊤ :=
  hI.1

/-- The defining ideal of a Koszul quotient algebra is homogeneous for total degree. -/
theorem IsKoszulQuotient.isHomogeneous {I : Ideal (MvPolynomial σ k)}
    (hI : IsKoszulQuotient k I) :
    I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))) :=
  hI.2.1

end Accessors

/-! ### 2. Invariance under coordinate relabeling -/

section Rename

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type*} [Field k] {σ σ' : Type*} [Finite σ] [Finite σ']

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

omit [Finite σ] [Finite σ'] in
private theorem isHomogeneous_map_rename (e : σ ≃ σ') {I : Ideal (MvPolynomial σ k)}
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)))) :
    (I.map (rename (R := k) e).toRingHom).IsHomogeneous
      (weightedHomogeneousSubmodule k (fun _ : σ' ↦ (1 : ℕ))) := by
  classical
  intro d q hq
  obtain ⟨p, hpI, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (MvPolynomial.rename_surjective e e.surjective)).mp hq
  let 𝒜 := weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))
  let 𝒜' := weightedHomogeneousSubmodule k (fun _ : σ' ↦ (1 : ℕ))
  have hmap_mem : ∀ j : ℕ,
      rename (R := k) e (DirectSum.decompose 𝒜 p j : MvPolynomial σ k) ∈ 𝒜' j := by
    intro j
    rw [mem_weightedHomogeneousSubmodule]
    intro c' hc'
    rw [← MvPolynomial.mem_support_iff, support_rename_of_injective e.injective,
      Finset.mem_image] at hc'
    obtain ⟨u, hu, rfl⟩ := hc'
    have hwt : Finsupp.weight (fun _ : σ' ↦ (1 : ℕ)) (u.mapDomain e) =
        Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u := by
      simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
    exact hwt.trans ((mem_weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) j _).1
      (DirectSum.decompose 𝒜 p j).property (MvPolynomial.mem_support_iff.1 hu))
  have hp_sum : (MvPolynomial.rename (R := k) e) p =
      ∑ j ∈ (DirectSum.decompose 𝒜 p).support,
        rename (R := k) e (DirectSum.decompose 𝒜 p j : MvPolynomial σ k) := by
    rw [← map_sum, DirectSum.sum_support_decompose]
  have hd_eq : ((DirectSum.decompose 𝒜' ((MvPolynomial.rename (R := k) e) p) d :
      MvPolynomial σ' k)) =
      rename (R := k) e (DirectSum.decompose 𝒜 p d : MvPolynomial σ k) := by
    change ((DirectSum.decomposeAddEquiv 𝒜'
      ((MvPolynomial.rename (R := k) e) p) d : MvPolynomial σ' k)) = _
    rw [hp_sum, map_sum, DirectSum.sum_apply, Submodule.coe_sum]
    simp only [DirectSum.decomposeAddEquiv_apply]
    by_cases hd : d ∈ (DirectSum.decompose 𝒜 p).support
    · rw [Finset.sum_eq_single d
        (fun j _ hjd ↦ DirectSum.decompose_of_mem_ne 𝒜' (hmap_mem j) hjd)
        (fun h ↦ absurd hd h)]
      exact DirectSum.decompose_of_mem_same 𝒜' (hmap_mem d)
    · rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hjd : j ≠ d := fun h ↦ hd (h ▸ hj)
        exact DirectSum.decompose_of_mem_ne 𝒜' (hmap_mem j) hjd),
        DFinsupp.notMem_support_iff.mp hd]
      simp
  change (DirectSum.decompose 𝒜' ((MvPolynomial.rename (R := k) e) p) d :
    MvPolynomial σ' k) ∈ I.map (rename (R := k) e).toRingHom
  rw [hd_eq]
  exact Ideal.mem_map_of_mem _ (hhom d hpI)

/-- Koszulity of a standard-graded quotient is invariant under any bijection `e : σ ≃ σ'` of the
polynomial variables. -/
theorem IsKoszulQuotient.renameEquiv (e : σ ≃ σ') {I : Ideal (MvPolynomial σ k)}
    (hI : IsKoszulQuotient k I) :
    IsKoszulQuotient k (I.map (rename (R := k) e).toRingHom) := by
  classical
  have := Fintype.ofFinite σ; have := Fintype.ofFinite σ'
  obtain ⟨hne_top, hhom, B, hfin, e₀, M, hrange0, hexact⟩ := hI
  let φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ' k := MvPolynomial.renameEquiv k e
  let I' : Ideal (MvPolynomial σ' k) := I.map (rename (R := k) e).toRingHom
  have hne_top' : I' ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one]
    intro h1
    have h1' : (1 : MvPolynomial σ' k) ∈ I.map φ.toRingEquiv.toRingHom := h1
    obtain ⟨p, hpI, hp1⟩ := (Ideal.mem_map_iff_of_surjective _ φ.surjective).mp h1'
    have hp_eq : p = 1 := φ.injective (hp1.trans (map_one φ).symm)
    exact hne_top ((Ideal.eq_top_iff_one I).mpr (hp_eq ▸ hpI))
  let fQuot : (MvPolynomial σ k ⧸ I) ≃+* (MvPolynomial σ' k ⧸ I') :=
    Ideal.quotientEquiv I I' φ.toRingEquiv (by ext x; rfl)
  let eQuot : (MvPolynomial σ k ⧸ I) ≃ₐ[k] (MvPolynomial σ' k ⧸ I') :=
    AlgEquiv.ofCommutes fQuot (fun r ↦ by
      change fQuot (Ideal.Quotient.mk I (C r)) = Ideal.Quotient.mk I' (C r)
      dsimp only [fQuot]
      rw [Ideal.quotientEquiv_mk]
      exact congrArg (Ideal.Quotient.mk I') (φ.commutes r))
  have heQuot_mk : ∀ p : MvPolynomial σ k,
      eQuot (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I' (rename (R := k) e p) := fun p ↦ by
    change fQuot (Ideal.Quotient.mk I p) = _
    dsimp only [fQuot]; rw [Ideal.quotientEquiv_mk]; rfl
  let M' : ∀ i, B (i + 1) → B i → (σ' → k) := fun i b' b x' ↦ M i b' b (e.symm x')
  let mapF (i : ℕ) :
      (B i →₀ (MvPolynomial σ k ⧸ I)) ≃ₗ[k] (B i →₀ (MvPolynomial σ' k ⧸ I')) :=
    Finsupp.mapRange.linearEquiv eQuot.toLinearEquiv
  have hmap_single : ∀ (i : ℕ) (b : B i) (a : MvPolynomial σ k ⧸ I),
      mapF i (Finsupp.single b a) = Finsupp.single b (eQuot a) := fun i b a ↦ by
    ext c; by_cases hc : c = b <;> simp [mapF, hc]
  have hcomm_diff : ∀ (i : ℕ) (v : B (i + 1) →₀ (MvPolynomial σ k ⧸ I)),
      koszulDiff I' B M' i (mapF (i + 1) v) = mapF i (koszulDiff I B M i v) := by
    intro i v
    have := Fintype.ofFinite (B i)
    induction v using Finsupp.induction_linear with
    | zero => simp [mapF]
    | add u w ihu ihw =>
      rw [(mapF (i + 1)).map_add, map_add, map_add, (mapF i).map_add, ihu, ihw]
    | single b' a =>
      have hs1 : Finsupp.single b' (eQuot a) = eQuot a • Finsupp.single b' 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hs2 : Finsupp.single b' a = a • Finsupp.single b' 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hmap_single, hs1, hs2, map_smul, map_smul, koszulDiff_single, koszulDiff_single]
      ext b
      simp only [mapF, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
        smul_apply, finsupp_finset_sum_apply, Finsupp.single_apply, smul_eq_mul,
        AlgEquiv.toLinearEquiv_apply, map_mul, mul_ite, mul_one, mul_zero,
        map_sum, Algebra.smul_def]
      rw [Finset.sum_eq_single b (fun x _ hxb ↦ by simp [hxb.symm])
          (fun hb ↦ absurd (Finset.mem_univ _) hb),
        Finset.sum_eq_single b (fun x _ hxb ↦ by simp [hxb.symm])
          (fun hb ↦ absurd (Finset.mem_univ _) hb)]
      simp only [↓reduceIte]
      congr 1
      rw [map_sum]
      refine (Fintype.sum_equiv e
        (fun x ↦ eQuot (algebraMap k (MvPolynomial σ k ⧸ I) (M i b' b x) *
          Ideal.Quotient.mk I (X x)))
        (fun x' ↦ algebraMap k (MvPolynomial σ' k ⧸ I') (M' i b' b x') *
          Ideal.Quotient.mk I' (X x'))
        fun x ↦ ?_).symm
      simp [M', heQuot_mk, rename_X]
  have hcomm_aug : ∀ v : B 0 →₀ (MvPolynomial σ k ⧸ I),
      Finsupp.linearCombination (MvPolynomial σ' k ⧸ I') (fun _ : B 0 ↦ (1 : _)) (mapF 0 v) =
        eQuot (Finsupp.linearCombination (MvPolynomial σ k ⧸ I) (fun _ : B 0 ↦ (1 : _)) v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp [mapF]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [(mapF 0).map_add, map_add, map_add, map_add, ih₁, ih₂]
    | single b a => simp [hmap_single]
  refine ⟨hne_top', isHomogeneous_map_rename e hhom, B, hfin, e₀, M', ?_, ?_⟩
  · rw [SetLike.ext_iff]; intro y'
    constructor
    · rintro ⟨w', rfl⟩
      obtain ⟨w, rfl⟩ := (mapF 1).surjective w'
      rw [LinearMap.comp_apply, hcomm_diff 0 w, hcomm_aug]
      have hmem : Finsupp.linearCombination (MvPolynomial σ k ⧸ I)
          (fun _ : B 0 ↦ (1 : _)) (koszulDiff I B M 0 w) ∈
          Ideal.span (Set.range fun x : σ ↦ Ideal.Quotient.mk I (X x)) := by
        rw [← hrange0]; exact ⟨w, rfl⟩
      rw [Ideal.mem_span_range_iff_exists_fun] at hmem ⊢
      obtain ⟨c, hc⟩ := hmem
      refine ⟨fun x' ↦ eQuot (c (e.symm x')), ?_⟩
      rw [← hc, map_sum]
      refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
      simp [heQuot_mk, rename_X]; rfl
    · intro hy'
      rw [Ideal.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨c', hc'⟩ := hy'
      have hy : (∑ x : σ, eQuot.symm (c' (e x)) * Ideal.Quotient.mk I (X x)) ∈
          Ideal.span (Set.range fun x : σ ↦ Ideal.Quotient.mk I (X x)) := by
        rw [Ideal.mem_span_range_iff_exists_fun]; exact ⟨fun x ↦ eQuot.symm (c' (e x)), rfl⟩
      rw [← hrange0] at hy
      obtain ⟨w, hw⟩ := hy
      rw [LinearMap.comp_apply] at hw
      refine ⟨mapF 1 w, ?_⟩
      rw [LinearMap.comp_apply, hcomm_diff 0 w, hcomm_aug, hw, ← hc', map_sum]
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      simp [heQuot_mk, rename_X]; rfl
  · intro i
    have hxi := hexact i
    rw [SetLike.ext_iff] at hxi ⊢
    intro w'
    obtain ⟨w, rfl⟩ := (mapF (i + 1)).surjective w'
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun hker ↦ ?_, fun ⟨u', hu'⟩ ↦ ?_⟩
    · have hker0 : koszulDiff I B M i w = 0 :=
        (mapF i).injective ((hcomm_diff i w).symm.trans (hker.trans (map_zero _).symm))
      obtain ⟨u, hu⟩ := (hxi w).mp (LinearMap.mem_ker.mpr hker0)
      exact ⟨mapF (i + 2) u, by rw [hcomm_diff (i + 1) u, hu]⟩
    · obtain ⟨u, rfl⟩ := (mapF (i + 2)).surjective u'
      have hu : koszulDiff I B M (i + 1) u = w :=
        (mapF (i + 1)).injective ((hcomm_diff (i + 1) u).symm.trans hu')
      have hw : koszulDiff I B M i w = 0 :=
        LinearMap.mem_ker.mp ((hxi w).mpr ⟨u, hu⟩)
      rw [hcomm_diff i w, hw, map_zero]

end Rename

/-! ### 3. Non-Koszul negative benchmarks -/

section NegativeBenchmarks

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The improper ideal `⊤` does not define a Koszul quotient algebra. -/
theorem not_isKoszulQuotient_top (k : Type*) [Field k] {σ : Type*} [Finite σ] :
    ¬ IsKoszulQuotient k (⊤ : Ideal (MvPolynomial σ k)) :=
  fun h ↦ h.ne_top rfl

private theorem coeff_zero_of_mem_span_X_pow_three {p : MvPolynomial Unit ℚ}
    (hp : p ∈ Ideal.span ({X () ^ 3} : Set (MvPolynomial Unit ℚ)))
    {d : ℕ} (hd : d < 3) :
    p.coeff (Finsupp.single () d) = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [X_pow_eq_monomial]
  conv_lhs => rw [q.as_sum, Finset.mul_sum, coeff_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [monomial_mul_monomial, one_mul, coeff_monomial]
  refine ite_eq_right_iff.mpr fun hv ↦ ?_
  have hv_app := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hv
  simp only [add_apply, Finsupp.single_eq_same] at hv_app
  omega

/-- The proper homogeneous ideal `(X^3) ⊆ ℚ[X]` does not define a Koszul quotient algebra. -/
theorem not_isKoszulQuotient_span_X_pow_three :
    ¬ IsKoszulQuotient ℚ (Ideal.span ({X () ^ 3} : Set (MvPolynomial Unit ℚ))) := by
  classical
  set I : Ideal (MvPolynomial Unit ℚ) := Ideal.span ({X () ^ 3} : Set (MvPolynomial Unit ℚ))
  let xbar : MvPolynomial Unit ℚ ⧸ I := Ideal.Quotient.mk I (X ())
  have hxbar_ne : xbar ≠ 0 := by
    intro hx0
    have hmem : (X () : MvPolynomial Unit ℚ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx0
    have hc0 := coeff_zero_of_mem_span_X_pow_three hmem (by decide : 1 < 3)
    simp only [coeff_X, ↓reduceIte] at hc0
    exact one_ne_zero hc0
  have hxbar_pow3 : xbar ^ 3 = 0 := by
    dsimp only [xbar]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hxbar2_smul_eq_zero : ∀ {r : ℚ}, r • (xbar ^ 2) = 0 → r = 0 := by
    intro r hr
    have hmk : r • (xbar ^ 2) = Ideal.Quotient.mk I (C r * X () ^ 2) := by
      dsimp only [xbar]
      rw [Algebra.smul_def, ← map_pow]
      exact (map_mul (Ideal.Quotient.mk I) (C r) (X () ^ 2)).symm
    rw [hmk, C_mul_X_pow_eq_monomial, Ideal.Quotient.eq_zero_iff_mem] at hr
    have hc0 := coeff_zero_of_mem_span_X_pow_three hr (by decide : 2 < 3)
    simpa [coeff_monomial] using hc0
  rintro ⟨_, _, B, hfin, e₀, M, hrange0, hexact⟩
  have := Fintype.ofFinite (B 0)
  have := Fintype.ofFinite (B 1)
  have := Fintype.ofFinite (B 2)
  let b₀ : B 0 := e₀.symm ()
  have hb₀_eq : ∀ b : B 0, b = b₀ := fun b ↦ e₀.injective (Subsingleton.elim _ _)
  let c : B 1 → ℚ := fun b' ↦ M 0 b' b₀ ()
  have hd0_single : ∀ b' : B 1,
      koszulDiff I B M 0 (Finsupp.single b' 1) = (c b' • xbar) • Finsupp.single b₀ 1 := by
    intro b'
    rw [koszulDiff_single]
    rw [Finset.sum_eq_single b₀ (fun b _ hbb₀ ↦ absurd (hb₀_eq b) hbb₀)
      (fun hnot ↦ absurd (Finset.mem_univ b₀) hnot)]
    simp [c, xbar]
  have hex_c : ∃ b'₀ : B 1, c b'₀ ≠ 0 := by
    by_contra! hc_all
    have hd0_zero : ∀ u : B 1 →₀ (MvPolynomial Unit ℚ ⧸ I), koszulDiff I B M 0 u = 0 := by
      intro u
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
      | single b' a =>
        have hs : Finsupp.single b' a = a • Finsupp.single b' 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hs, map_smul, hd0_single, hc_all b', zero_smul, zero_smul, smul_zero]
    have hx_mem : xbar ∈ Ideal.span (Set.range fun x : Unit ↦ Ideal.Quotient.mk I (X x)) :=
      Ideal.subset_span ⟨(), rfl⟩
    rw [← hrange0] at hx_mem
    obtain ⟨u, hu⟩ := hx_mem
    rw [LinearMap.comp_apply, hd0_zero u, map_zero] at hu
    exact hxbar_ne hu.symm
  obtain ⟨b'₀, hb'₀⟩ := hex_c
  have hsum_zero : ∀ b'' : B 2, ∑ b' : B 1, M 1 b'' b' () * c b' = 0 := by
    intro b''
    have hmem_ker : koszulDiff I B M 1 (Finsupp.single b'' 1) ∈
        LinearMap.ker (koszulDiff I B M 0) := by
      rw [hexact 0]; exact ⟨Finsupp.single b'' 1, rfl⟩
    rw [LinearMap.mem_ker, koszulDiff_single, map_sum] at hmem_ker
    have heval := congrArg (fun f : B 0 →₀ (MvPolynomial Unit ℚ ⧸ I) ↦ f b₀) hmem_ker
    rw [zero_apply] at heval
    have hsum_app : (∑ b' : B 1, koszulDiff I B M 0
        ((∑ x : Unit, M 1 b'' b' x • Ideal.Quotient.mk I (X x)) • Finsupp.single b' 1)) b₀ =
        (∑ b' : B 1, M 1 b'' b' () * c b') • (xbar ^ 2) := by
      have hlin : ∀ (s : Finset (B 1)) (g : B 1 → B 0 →₀ (MvPolynomial Unit ℚ ⧸ I)),
          (∑ b' ∈ s, g b') b₀ = ∑ b' ∈ s, g b' b₀ := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hlin, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [Fintype.sum_unique, LinearMap.map_smul, hd0_single]
      simp only [smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        Algebra.smul_def, map_mul, xbar, sq]
      ring
    rw [hsum_app] at heval
    exact hxbar2_smul_eq_zero heval
  let z : B 1 →₀ (MvPolynomial Unit ℚ ⧸ I) := (xbar ^ 2) • Finsupp.single b'₀ 1
  have hz_ker : z ∈ LinearMap.ker (koszulDiff I B M 0) := by
    rw [LinearMap.mem_ker]
    dsimp only [z]
    rw [LinearMap.map_smul, hd0_single]
    ext b
    simp only [smul_apply, zero_apply, smul_eq_mul, Algebra.smul_def]
    have hx3 : xbar ^ 2 * xbar = xbar ^ 3 := (pow_succ xbar 2).symm
    have hmul : xbar ^ 2 *
        (algebraMap ℚ (MvPolynomial Unit ℚ ⧸ I) (c b'₀) * xbar *
          (Finsupp.single b₀ (1 : MvPolynomial Unit ℚ ⧸ I) b)) =
        algebraMap ℚ (MvPolynomial Unit ℚ ⧸ I) (c b'₀) * (xbar ^ 2 * xbar) *
          (Finsupp.single b₀ (1 : MvPolynomial Unit ℚ ⧸ I) b) := by ring
    rw [hmul, hx3, hxbar_pow3, mul_zero, zero_mul]
  rw [hexact 0] at hz_ker
  obtain ⟨w, hw⟩ := hz_ker
  let φ : (B 1 →₀ (MvPolynomial Unit ℚ ⧸ I)) →ₗ[MvPolynomial Unit ℚ ⧸ I]
      (MvPolynomial Unit ℚ ⧸ I) :=
    Finsupp.linearCombination (MvPolynomial Unit ℚ ⧸ I)
      (fun b' : B 1 ↦ algebraMap ℚ (MvPolynomial Unit ℚ ⧸ I) (c b'))
  have hφ_d1_zero : ∀ u : B 2 →₀ (MvPolynomial Unit ℚ ⧸ I), φ (koszulDiff I B M 1 u) = 0 := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
    | single b'' a =>
      have hs : Finsupp.single b'' a = a • Finsupp.single b'' 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, koszulDiff_single, map_sum]
      have hinner : ∑ b' : B 1,
          φ ((∑ x : Unit, M 1 b'' b' x • Ideal.Quotient.mk I (X x)) • Finsupp.single b' 1) =
          (∑ b' : B 1, M 1 b'' b' () * c b') • xbar := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Fintype.sum_unique, LinearMap.map_smul]
        simp only [φ, Finsupp.linearCombination_single, smul_eq_mul, Algebra.smul_def,
          map_mul, xbar]
        ring
      rw [hinner, hsum_zero b'', zero_smul, smul_zero]
  have hφ_z : φ z = c b'₀ • (xbar ^ 2) := by
    dsimp only [z, φ]
    rw [LinearMap.map_smul, Finsupp.linearCombination_single]
    simp only [smul_eq_mul, Algebra.smul_def]
    ring
  have h0 : c b'₀ • (xbar ^ 2) = 0 := by
    rw [← hφ_z, ← hw, hφ_d1_zero w]
  exact hb'₀ (hxbar2_smul_eq_zero h0)

end NegativeBenchmarks

end MvPolynomial
