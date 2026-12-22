module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.ProjIso
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.LinearAlgebra.Projectivization.Veronese

/-!
# The Scheme-Theoretic Veronese Embedding and Twisted Conic Witnesses

Specializing the Veronese graded subalgebra and projective spectrum isomorphism from
`PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.Localization` and
`PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.ProjIso` to polynomial rings over a
commutative ring `R`, evaluating the `M(n + 1, d)` Veronese coordinates on the lexicographically
ordered degree-`d` monomials defines the surjective graded homomorphism `veronesePolyHom R n d`
(`veroneseGradedHom R n d`) and the closed immersion
`veroneseEmbedding R n d : ℙⁿ_R ↪ ℙ^{M(n+1, d) - 1}_R` over `Spec (.of R)`. Every quadratic
Veronese binomial `TauCeti.veroneseRelation R (n + 1) d q` lies in `ker (veronesePolyHom R n d)`,
hyperplane sections `D₊(L_F)` and `V₊(L_F)` pull back to `D₊(F)` and `V₊(F)`, and sharp witnesses
show `IsIso (veroneseEmbedding R n 1)` and `¬ IsIso (veroneseEmbedding R 1 2)` over any nontrivial
`R`.

## Main declarations

* `AlgebraicGeometry.veroneseMonomialElem`, `AlgebraicGeometry.veronesePolyHom`, and
  `AlgebraicGeometry.veroneseGradedHom`: degree-`d` monomials, the Veronese polynomial `R`-algebra
  homomorphism, and its graded bundling.
* `AlgebraicGeometry.veroneseEmbedding`, `AlgebraicGeometry.isClosedImmersion_veroneseEmbedding`,
  `AlgebraicGeometry.veroneseEmbedding_toSpecCoeff`: the scheme-theoretic Veronese closed
  immersion over `Spec (.of R)`.
* `AlgebraicGeometry.veroneseRelation_eq_sub_X_mul_X`,
  `AlgebraicGeometry.veroneseRelation_mem_ker_veronesePolyHom`,
  `AlgebraicGeometry.coe_veronesePolyHom_veroneseLinearForm`,
  `AlgebraicGeometry.veroneseEmbedding_preimage_basicOpen_veroneseLinearForm`, and
  `AlgebraicGeometry.veroneseEmbedding_preimage_zeroLocus_veroneseLinearForm`: quadratic binomial
  relations and hyperplane section pullbacks.
* `AlgebraicGeometry.veronesePolyHom_one_bijective`,
  `AlgebraicGeometry.isIso_veroneseEmbedding_one`, `AlgebraicGeometry.veroneseDim_two_two`,
  `AlgebraicGeometry.twistedConicRelationIndex`,
  `AlgebraicGeometry.veroneseRelation_twistedConic_ne_zero`, and
  `AlgebraicGeometry.not_isIso_veroneseEmbedding_one_two`: positive (`d = 1`) and negative
  (`n = 1, d = 2`) isomorphism witnesses.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

universe u

section ProjectiveSpaceVeronese

private lemma exists_add_of_sum_eq_add {N d₁ d₂ : ℕ} {β : Fin N → ℕ} (hβ : ∑ i, β i = d₁ + d₂) :
    ∃ α γ : Fin N → ℕ, (∑ i, α i = d₁) ∧ (∑ i, γ i = d₂) ∧ β = α + γ := by
  induction d₁ generalizing β with
  | zero => exact ⟨0, β, by simp, by simpa using hβ, by ext; simp⟩
  | succ d₁ ih =>
    obtain ⟨j, hj⟩ : ∃ j : Fin N, 0 < β j := by
      by_contra! h0; have := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ Nat.le_zero.mp (h0 i)
      omega
    obtain ⟨β', rfl⟩ := Pi.exists_eq_add_single_one hj
    have hsum' : ∑ i, β' i = d₁ + d₂ := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single'] at hβ; omega
    obtain ⟨α', γ, hα', hγ, rfl⟩ := ih hsum'
    exact ⟨α' + Pi.single j 1, γ, by simp [Finset.sum_add_distrib, hα'], hγ, by abel⟩

private lemma finsupp_eq_single_of_apply_eq_sum {σ : Type*} [Fintype σ]
    {s : σ →₀ ℕ} {d : ℕ} {k : σ} (hsum : ∑ m : σ, s m = d) (hsk : s k = d) :
    s = Finsupp.single k d := by
  classical
  ext m; have hm := congrFun (Pi.eq_single_of_apply_eq_sum hsum hsk) m
  by_cases hmk : m = k; · subst hmk; simp [hsk]
  · rw [Finsupp.single_eq_of_ne' (Ne.symm hmk), hm, Pi.single_eq_of_ne hmk]

private lemma eq_zero_of_isHomogeneous_two_eval_eq_zero {σ R : Type*} [Finite σ]
    [CommRing R] {P : MvPolynomial σ R} (hP : P.IsHomogeneous 2)
    (hev : ∀ v : σ → R, MvPolynomial.eval v P = 0) : P = 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hsingle (i : σ) : P.coeff (Finsupp.single i 2) = 0 := by
    rw [hP.coeff_single_eq_eval i, hev]
  ext s; change P.coeff s = 0
  by_cases hs : s.degree = 2
  · by_cases hex : ∃ i, s = Finsupp.single i 2
    · obtain ⟨i, rfl⟩ := hex; exact hsingle i
    · push Not at hex
      have hsum : ∑ k : σ, s k = 2 := by rw [← Finsupp.degree_eq_sum, hs]
      have hle1 (k : σ) : s k ≤ 1 := by
        by_contra! hk2
        exact hex k (finsupp_eq_single_of_apply_eq_sum hsum (le_antisymm
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans_eq hsum) hk2))
      obtain ⟨i, hi_pos⟩ : ∃ i : σ, 0 < s i := by
        by_contra! h0
        have := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ Nat.le_zero.mp (h0 k); omega
      have hi1 : s i = 1 := le_antisymm (hle1 i) hi_pos
      obtain ⟨j, hji, hj_pos⟩ := Fintype.exists_ne_pos_of_apply_lt_sum (α := s) (i := i) (by omega)
      have hj1 : s j = 1 := le_antisymm (hle1 j) hj_pos
      have hs_eq : s = Finsupp.single i 1 + Finsupp.single j 1 := by
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, s k = 0 := by
          have := Finset.add_sum_erase Finset.univ (fun k ↦ s k) (Finset.mem_univ i)
          have := Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ s k)
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩); omega
        ext k; by_cases hki : k = i; · simp [hki, hi1, hji]
        by_cases hkj : k = j; · simp [hkj, hj1, hji]
        simp [(Finset.sum_eq_zero_iff.mp hrest) k
          (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩), hki, hkj]
      let v : σ → R := Pi.single i 1 + Pi.single j 1
      have hv_eval : MvPolynomial.aeval v P = 0 := by rw [MvPolynomial.aeval_eq_eval]; exact hev v
      rw [hP.aeval_eq_sum_finsuppAntidiag v] at hv_eval
      have hterm : ∀ l ∈ Finset.univ.finsuppAntidiag 2,
          algebraMap R R (P.coeff l) * (∏ k : σ, v k ^ l k) =
            if l = s then P.coeff s else 0 := fun l hl ↦ by
        rw [Algebra.algebraMap_self, RingHom.id_apply]
        by_cases hls : l = s
        · subst hls; rw [ite_eq_left rfl, hs_eq, Finset.prod_eq_one fun k _ ↦ by
            by_cases hki : k = i; · simp [hki, v, hji]
            by_cases hkj : k = j; · simp [hkj, v, hji]
            simp [v, hki, hkj], mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hls]
          have hl_sum : ∑ k : σ, l k = 2 := (Finset.mem_finsuppAntidiag.mp hl).1
          by_cases hsupp : ∀ k : σ, l k ≠ 0 → k = i ∨ k = j
          · have hsum_ij : l i + l j = 2 := by
              have := Finset.add_sum_erase Finset.univ (fun k ↦ l k) (Finset.mem_univ i)
              have := Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ l k)
                (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
              have h0 : ∑ k ∈ (Finset.univ.erase i).erase j, l k = 0 :=
                Finset.sum_eq_zero fun k hk ↦ by
                  by_contra hlk; rcases hsupp k hlk with rfl | rfl
                  · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1 rfl
                  · exact (Finset.mem_erase.mp hk).1 rfl
              omega
            by_cases hli1 : l i = 1
            · have hlj1 : l j = 1 := by omega
              exfalso; apply hls; rw [hs_eq]; ext k
              by_cases hki : k = i; · simp [hki, hli1, hji]
              by_cases hkj : k = j; · simp [hkj, hlj1, hji]
              have hlk0 : l k = 0 := by by_contra hlk; exact (hsupp k hlk).elim hki hkj
              simp [hlk0, hki, hkj]
            · rcases (show l i = 2 ∨ l j = 2 by omega) with h2 | h2 <;>
                simp [finsupp_eq_single_of_apply_eq_sum hl_sum h2, hsingle]
          · push Not at hsupp; obtain ⟨k, hlk, hki, hkj⟩ := hsupp
            rw [Finset.prod_eq_zero (Finset.mem_univ k)
              (by rw [show v k = 0 by simp [v, hki, hkj], zero_pow hlk]), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hv_eval
      rwa [ite_eq_left (Finset.mem_finsuppAntidiag.mpr ⟨hsum, Finset.subset_univ _⟩)] at hv_eval
  · exact hP.coeff_eq_zero hs

section PolyHom

variable (R : Type*) [CommRing R] (n d : ℕ)

/-- The `r`-th degree-`d` monomial `∏ i, X i ^ α^{(r)}_i` in `R[X₀, …, Xₙ]`, viewed as an element
of `veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d`. -/
noncomputable def veroneseMonomialElem (r : Fin (TauCeti.veroneseDim (n + 1) d)) :
    veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d :=
  ⟨∏ i : Fin (n + 1), MvPolynomial.X i ^ TauCeti.veroneseExponent (n + 1) d r i,
    mem_veroneseSubalgebra_of_mem_mul (k := 1) (by
      rw [one_mul, MvPolynomial.mem_homogeneousSubmodule]
      convert MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i ↦ MvPolynomial.X (R := R) i ^ TauCeti.veroneseExponent (n + 1) d r i)
        (TauCeti.veroneseExponent (n + 1) d r) (fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i _)
      exact (TauCeti.sum_veroneseExponent d r).symm)⟩

/-- Ambient polynomial underlying `veroneseMonomialElem R n d r`. -/
@[simp, grind =]
theorem coe_veroneseMonomialElem (r : Fin (TauCeti.veroneseDim (n + 1) d)) :
    (veroneseMonomialElem R n d r : MvPolynomial (Fin (n + 1)) R) =
      ∏ i : Fin (n + 1), MvPolynomial.X i ^ TauCeti.veroneseExponent (n + 1) d r i := (rfl)

/-- Every `veroneseMonomialElem R n d r` has Veronese degree `1`. -/
theorem veroneseMonomialElem_mem_veroneseGrading (r : Fin (TauCeti.veroneseDim (n + 1) d)) :
    veroneseMonomialElem R n d r ∈
      veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d 1 :=
  mem_veroneseGrading_iff.mpr <| by
    rw [one_mul, MvPolynomial.mem_homogeneousSubmodule, coe_veroneseMonomialElem]
    convert MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i ↦ MvPolynomial.X (R := R) i ^ TauCeti.veroneseExponent (n + 1) d r i)
      (TauCeti.veroneseExponent (n + 1) d r) (fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i _)
    exact (TauCeti.sum_veroneseExponent d r).symm

/-- The Veronese polynomial `R`-algebra homomorphism
`R[Y₀, …, Y_{M(n+1, d) - 1}] →ₐ[R] R[X₀, …, Xₙ]^{(d)}` sending `Y_r` to `X^{α^{(r)}}`. -/
noncomputable def veronesePolyHom :
    MvPolynomial (Fin (TauCeti.veroneseDim (n + 1) d)) R →ₐ[R]
      veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d :=
  MvPolynomial.aeval (veroneseMonomialElem R n d)

/-- Unfolding equation for `veronesePolyHom`. -/
theorem veronesePolyHom_def :
    veronesePolyHom R n d = MvPolynomial.aeval (veroneseMonomialElem R n d) := (rfl)

/-- Action of `veronesePolyHom R n d` on the `r`-th coordinate indeterminate `X r`. -/
@[simp, grind =]
theorem veronesePolyHom_X (r : Fin (TauCeti.veroneseDim (n + 1) d)) :
    veronesePolyHom R n d (MvPolynomial.X r) = veroneseMonomialElem R n d r :=
  MvPolynomial.aeval_X _ r

/-- Ambient polynomial value of `veronesePolyHom R n d (X r)`. -/
theorem coe_veronesePolyHom_X (r : Fin (TauCeti.veroneseDim (n + 1) d)) :
    (veronesePolyHom R n d (MvPolynomial.X r) : MvPolynomial (Fin (n + 1)) R) =
      ∏ i : Fin (n + 1), MvPolynomial.X i ^ TauCeti.veroneseExponent (n + 1) d r i := by
  rw [veronesePolyHom_X, coe_veroneseMonomialElem]

/-- Action of `veronesePolyHom R n d` on scalar polynomials `C c`. -/
theorem veronesePolyHom_C (c : R) :
    veronesePolyHom R n d (MvPolynomial.C c) =
      algebraMap R (veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d) c :=
  MvPolynomial.aeval_C _ c

private lemma coe_veronesePolyHom_eq_aeval
    (P : MvPolynomial (Fin (TauCeti.veroneseDim (n + 1) d)) R) :
    ((veronesePolyHom R n d P :
      veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d) :
        MvPolynomial (Fin (n + 1)) R) =
      MvPolynomial.aeval (TauCeti.veroneseMonomials d MvPolynomial.X) P := by
  change ((veroneseSubalgebra _ d).val.comp (veronesePolyHom R n d)) P = _
  exact DFunLike.congr_fun
    (MvPolynomial.algHom_ext fun r ↦ by simp [TauCeti.veroneseMonomials_apply]) P

/-- `veronesePolyHom R n d` bundled as a homogeneous homomorphism of `ℕ`-graded rings into
`veroneseGrading _ d`. -/
noncomputable def veroneseGradedHom :
    MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R →+*ᵍ
      veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d where
  toRingHom := (veronesePolyHom R n d).toRingHom
  map_mem {k P} hP := by
    rw [mem_veroneseGrading_iff, MvPolynomial.mem_homogeneousSubmodule]
    rw [MvPolynomial.mem_homogeneousSubmodule] at hP
    change ((veronesePolyHom R n d P :
      veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d) :
        MvPolynomial (Fin (n + 1)) R).IsHomogeneous (k * d)
    rw [coe_veronesePolyHom_eq_aeval R n d P, mul_comm]
    exact hP.aeval _ fun r ↦ by
      have hr := mem_veroneseGrading_iff.mp (veroneseMonomialElem_mem_veroneseGrading R n d r)
      rw [one_mul, MvPolynomial.mem_homogeneousSubmodule, coe_veroneseMonomialElem] at hr
      simpa [TauCeti.veroneseMonomials_apply] using hr

/-- Evaluation of `veroneseGradedHom R n d` agrees with `veronesePolyHom R n d`. -/
@[simp, grind =]
theorem veroneseGradedHom_apply
    (P : MvPolynomial (Fin (TauCeti.veroneseDim (n + 1) d)) R) :
    veroneseGradedHom R n d P = veronesePolyHom R n d P := (rfl)

private lemma prod_X_pow_mem_range_veronesePolyHom (k : ℕ) {β : Fin (n + 1) → ℕ}
    (hβ : ∑ i, β i = k * d) :
    ∃ P : MvPolynomial (Fin (TauCeti.veroneseDim (n + 1) d)) R,
      (veronesePolyHom R n d P : MvPolynomial (Fin (n + 1)) R) =
        ∏ i : Fin (n + 1), MvPolynomial.X i ^ β i := by
  induction k generalizing β with
  | zero =>
    have h0 (i) : β i = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega))
    exact ⟨1, by simp [h0]⟩
  | succ k ih =>
    obtain ⟨α, γ, hα, hγ, rfl⟩ := exists_add_of_sum_eq_add
      (by rw [hβ, add_one_mul, add_comm] : ∑ i, β i = d + k * d)
    obtain ⟨Q, hQ⟩ := ih hγ
    refine ⟨MvPolynomial.X ((TauCeti.veroneseExponentEquiv (n + 1) d).symm ⟨α, hα⟩) * Q, ?_⟩
    rw [map_mul, MulMemClass.coe_mul, coe_veronesePolyHom_X, hQ,
      TauCeti.veroneseExponent_veroneseExponentEquiv_symm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (pow_add _ _ _).symm

private lemma homogeneous_mem_range_veronesePolyHom (k : ℕ) {p : MvPolynomial (Fin (n + 1)) R}
    (hp : p.IsHomogeneous (k * d)) :
    ∃ P : MvPolynomial (Fin (TauCeti.veroneseDim (n + 1) d)) R,
      (veronesePolyHom R n d P : MvPolynomial (Fin (n + 1)) R) = p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨P, hP⟩ := ih₁; obtain ⟨Q, hQ⟩ := ih₂
    exact ⟨P + Q, by rw [map_add, AddMemClass.coe_add, hP, hQ]⟩
  | monomial s c hs =>
    have hdeg : ∑ i : Fin (n + 1), s i = k * d := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one, ← Pi.one_def, hs]
    obtain ⟨P, hP⟩ := prod_X_pow_mem_range_veronesePolyHom R n d k hdeg
    refine ⟨MvPolynomial.C c * P, ?_⟩
    rw [map_mul, MulMemClass.coe_mul, veronesePolyHom_C, Subalgebra.coe_algebraMap,
      MvPolynomial.algebraMap_eq, hP, MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm

/-- For `[NeZero d]`, the Veronese polynomial homomorphism `veronesePolyHom R n d` is surjective. -/
theorem veronesePolyHom_surjective [NeZero d] :
    Function.Surjective (veronesePolyHom R n d) := fun x ↦ by
  have hx := (GradedAlgebra.isInternal_veroneseGrading
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (NeZero.ne d)).submodule_iSup_eq_top ▸
    Submodule.mem_top (x := x)
  change x ∈ (veronesePolyHom R n d).range.toSubmodule
  refine Submodule.iSup_induction (veroneseGrading _ d) (motive := fun y ↦
    y ∈ (veronesePolyHom R n d).range.toSubmodule) hx (fun k y hy ↦ ?_)
    (Submodule.zero_mem _) (fun _ _ ↦ Submodule.add_mem _)
  obtain ⟨P, hP⟩ := homogeneous_mem_range_veronesePolyHom R n d k
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (mem_veroneseGrading_iff.mp hy))
  exact ⟨P, Subtype.ext hP⟩

/-- For `[NeZero d]`, `veroneseGradedHom R n d` is surjective. -/
theorem veroneseGradedHom_surjective [NeZero d] :
    Function.Surjective (veroneseGradedHom R n d) := veronesePolyHom_surjective R n d

/-- Explicit binomial formula `X_a * X_b - X_c * X_e` for `TauCeti.veroneseRelation` over any
commutative ring `R`. -/
theorem veroneseRelation_eq_sub_X_mul_X {N : ℕ} (q : TauCeti.VeroneseRelationIndex N d) :
    TauCeti.veroneseRelation R N d q =
      MvPolynomial.X q.val.1.1 * MvPolynomial.X q.val.1.2 -
        MvPolynomial.X q.val.2.1 * MvPolynomial.X q.val.2.2 :=
  sub_eq_zero.mp <| eq_zero_of_isHomogeneous_two_eval_eq_zero
    ((TauCeti.isHomogeneous_veroneseRelation R N d q).sub
      (((MvPolynomial.isHomogeneous_X R _).mul (MvPolynomial.isHomogeneous_X R _)).sub
        ((MvPolynomial.isHomogeneous_X R _).mul (MvPolynomial.isHomogeneous_X R _))))
    fun v ↦ by simp [TauCeti.eval_veroneseRelation]

/-- Every quadratic Veronese binomial `TauCeti.veroneseRelation R (n + 1) d q` lies in the kernel
of `veronesePolyHom R n d`. -/
theorem veroneseRelation_mem_ker_veronesePolyHom
    (q : TauCeti.VeroneseRelationIndex (n + 1) d) :
    TauCeti.veroneseRelation R (n + 1) d q ∈
      RingHom.ker (veronesePolyHom R n d).toRingHom := by
  rw [RingHom.mem_ker, veroneseRelation_eq_sub_X_mul_X]; apply Subtype.ext
  change ((veronesePolyHom R n d
    (MvPolynomial.X q.val.1.1 * MvPolynomial.X q.val.1.2 -
      MvPolynomial.X q.val.2.1 * MvPolynomial.X q.val.2.2) :
    veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d) :
      MvPolynomial (Fin (n + 1)) R) = 0
  rw [map_sub, Subalgebra.coe_sub, map_mul, map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
    coe_veronesePolyHom_X, coe_veronesePolyHom_X, coe_veronesePolyHom_X, coe_veronesePolyHom_X,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [← pow_add, ← Pi.add_apply, q.property, sub_self]

/-- Evaluating `veronesePolyHom R n d` on `TauCeti.veroneseLinearForm d F` recovers any homogeneous
degree-`d` polynomial `F ∈ R[X₀, …, Xₙ]_d`. -/
@[simp, grind =]
theorem coe_veronesePolyHom_veroneseLinearForm {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) :
    (veronesePolyHom R n d (TauCeti.veroneseLinearForm d F) :
      MvPolynomial (Fin (n + 1)) R) = F := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hF
  set term : (Fin (n + 1) → ℕ) → MvPolynomial (Fin (n + 1)) R := fun α ↦
    MvPolynomial.C (F.coeff (Finsupp.equivFunOnFinite.symm α)) *
      ∏ i : Fin (n + 1), MvPolynomial.X i ^ α i
  have hlin : TauCeti.veroneseLinearForm d F =
      ∑ r : Fin (TauCeti.veroneseDim (n + 1) d),
        MvPolynomial.C (F.coeff (Finsupp.equivFunOnFinite.symm
          (TauCeti.veroneseExponent (n + 1) d r))) * MvPolynomial.X r := by
    have h1 := MvPolynomial.homogeneousComponent_eq_self
      (TauCeti.isHomogeneous_veroneseLinearForm d F)
    rw [MvPolynomial.homogeneousComponent_one_eq_sum] at h1; rw [← h1]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [TauCeti.coeff_single_veroneseLinearForm, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hval : (veronesePolyHom R n d (TauCeti.veroneseLinearForm d F) :
      MvPolynomial (Fin (n + 1)) R) = ∑ r, term (TauCeti.veroneseExponent (n + 1) d r) := by
    rw [hlin, map_sum, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [map_mul, MulMemClass.coe_mul, veronesePolyHom_C, Subalgebra.coe_algebraMap,
        MvPolynomial.algebraMap_eq, coe_veronesePolyHom_X]
  rw [hval]; conv_rhs => rw [F.as_sum]
  calc ∑ r, term (TauCeti.veroneseExponent (n + 1) d r)
      = ∑ α ∈ Finset.Nat.antidiagonalTuple (n + 1) d, term α :=
        Finset.sum_bij (fun r _ ↦ TauCeti.veroneseExponent (n + 1) d r)
          (fun r _ ↦ Finset.Nat.mem_antidiagonalTuple.mpr (TauCeti.sum_veroneseExponent d r))
          (fun _ _ _ _ h ↦ TauCeti.veroneseExponent_injective d h)
          (fun α hα ↦ ⟨(TauCeti.veroneseExponentEquiv (n + 1) d).symm
            ⟨α, Finset.Nat.mem_antidiagonalTuple.mp hα⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ ↦ rfl)
    _ = ∑ α ∈ F.support.map Finsupp.equivFunOnFinite.toEmbedding, term α := by
        refine (Finset.sum_subset (fun α hα ↦ ?_) (fun α _ hα ↦ ?_)).symm
        · obtain ⟨β, hβ, rfl⟩ := Finset.mem_map.mp hα
          have hdeg : β.degree = d := by
            rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
            exact hF (MvPolynomial.mem_support_iff.mp hβ)
          simpa [Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum] using hdeg
        · have h0 := MvPolynomial.notMem_support_iff.mp fun h ↦
            hα (Finset.mem_map.mpr ⟨Finsupp.equivFunOnFinite.symm α, h, by simp⟩)
          simp [term, h0]
    _ = ∑ s ∈ F.support, MvPolynomial.monomial s (F.coeff s) := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply, term]
        rw [Equiv.symm_apply_apply, MvPolynomial.monomial_eq, Finsupp.prod]; congr 1
        exact (Finset.prod_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
          rw [Finsupp.equivFunOnFinite_apply, Finsupp.notMem_support_iff.mp hi, pow_zero]).symm

end PolyHom

section SchemeEmbedding

variable (R : Type u) [CommRing R] (n d : ℕ) [NeZero d]

/-- The scheme-theoretic degree-`d` Veronese embedding
`ν_{n, d} : Proj R[X₀, …, Xₙ] ⟶ Proj R[Y₀, …, Y_{M(n+1, d) - 1}]` over `Spec (.of R)`. -/
noncomputable def veroneseEmbedding :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R) :=
  (veroneseProjIso (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d).hom ≫
    Proj.map (veroneseGradedHom R n d)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (veroneseGradedHom_surjective R n d))

/-- Unfolding equation for `veroneseEmbedding`. -/
theorem veroneseEmbedding_def :
    veroneseEmbedding R n d =
      (veroneseProjIso (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d).hom ≫
        Proj.map (veroneseGradedHom R n d)
          (HomogeneousIdeal.irrelevant_le_map_of_surjective _
            (veroneseGradedHom_surjective R n d)) := (rfl)

/-- The Veronese morphism `veroneseEmbedding R n d` is a closed immersion of schemes. -/
instance isClosedImmersion_veroneseEmbedding : IsClosedImmersion (veroneseEmbedding R n d) := by
  rw [veroneseEmbedding_def]
  have := Proj.isClosedImmersion_map _
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (veroneseGradedHom_surjective R n d))
    (veroneseGradedHom_surjective R n d)
  exact IsClosedImmersion.comp _ _

/-- `veroneseEmbedding R n d` commutes with `Proj.toSpecCoeff` to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem veroneseEmbedding_toSpecCoeff :
    veroneseEmbedding R n d ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
  rw [veroneseEmbedding_def, Category.assoc, veroneseProjIso_hom, Proj.map_toSpecCoeff
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R)
    (ℬ := veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
    (veroneseGradedHom R n d)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (veroneseGradedHom_surjective R n d))
    fun r ↦ Subtype.ext (by
      rw [GradedRingHom.gradedZeroRingHom_apply_coe, veroneseGradedHom_apply,
        SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]),
    projToVeroneseProj_toSpecCoeff]

/-- Hyperplane section pullback on basic opens: for `F ∈ R[X₀, …, Xₙ]_d`,
`veroneseEmbedding R n d ⁻¹ᵁ D₊(L_F) = D₊(F)`. -/
@[simp, grind =]
theorem veroneseEmbedding_preimage_basicOpen_veroneseLinearForm
    {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) :
    veroneseEmbedding R n d ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R)
          (TauCeti.veroneseLinearForm d F) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) F := by
  rw [veroneseEmbedding_def, Scheme.Hom.comp_preimage, Proj.map_preimage_basicOpen,
    veroneseGradedHom_apply]
  have hmem : veronesePolyHom R n d (TauCeti.veroneseLinearForm d F) ∈
      veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d 1 := by
    rw [mem_veroneseGrading_iff, one_mul, coe_veronesePolyHom_veroneseLinearForm R n d hF]; exact hF
  rw [veroneseProjIso_preimage_basicOpen _ one_pos hmem,
    coe_veronesePolyHom_veroneseLinearForm R n d hF]

/-- Hyperplane section pullback on closed vanishing loci: for `F ∈ R[X₀, …, Xₙ]_d`,
`veroneseEmbedding R n d ⁻¹' V₊(L_F) = V₊(F)`. -/
@[simp, grind =]
theorem veroneseEmbedding_preimage_zeroLocus_veroneseLinearForm
    {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d) :
    veroneseEmbedding R n d ⁻¹'
        ProjectiveSpectrum.zeroLocus
          (MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R)
          {TauCeti.veroneseLinearForm d F} =
      ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) {F} := by
  refine Set.ext fun x ↦ ?_
  have hx := Set.ext_iff.mp (TopologicalSpace.Opens.ext_iff.mp
    (veroneseEmbedding_preimage_basicOpen_veroneseLinearForm R n d hF)) x
  let y : ProjectiveSpectrum
    (MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R) :=
    veroneseEmbedding R n d x
  let x₀ : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := x
  change y ∈ (ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) d)) R)
      (TauCeti.veroneseLinearForm d F) : Set _) ↔
    x₀ ∈ (ProjectiveSpectrum.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) F : Set _) at hx
  rw [ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl,
    ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl] at hx
  exact not_iff_not.mp hx

/-- At degree `d = 1`, `veronesePolyHom R n 1` is bijective (`M(n + 1, 1) = n + 1`). -/
theorem veronesePolyHom_one_bijective : Function.Bijective (veronesePolyHom R n 1) := by
  have hexp (r : Fin (TauCeti.veroneseDim (n + 1) 1)) :
      ∃ i : Fin (n + 1), TauCeti.veroneseExponent (n + 1) 1 r = Pi.single i 1 := by
    have hsum := TauCeti.sum_veroneseExponent (N := n + 1) 1 r
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), 0 < TauCeti.veroneseExponent (n + 1) 1 r i := by
      by_contra! h0
      have := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ Nat.le_zero.mp (h0 i); omega
    have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
    exact ⟨i, Pi.eq_single_of_apply_eq_sum hsum (by omega)⟩
  let invIdx (i : Fin (n + 1)) : Fin (TauCeti.veroneseDim (n + 1) 1) :=
    (TauCeti.veroneseExponentEquiv (n + 1) 1).symm ⟨Pi.single i 1, Fintype.sum_pi_single' i 1⟩
  let ψ : MvPolynomial (Fin (n + 1)) R →ₐ[R]
      MvPolynomial (Fin (TauCeti.veroneseDim (n + 1) 1)) R :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.X (invIdx i)
  have hleft : ∀ P, ψ ((veronesePolyHom R n 1 P : _)) = P := by
    change ∀ P, (ψ.comp ((veroneseSubalgebra _ 1).val.comp (veronesePolyHom R n 1))) P =
      AlgHom.id R _ P
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun r ↦ ?_)
    obtain ⟨i, hi⟩ := hexp r
    simp [ψ, hi, Fintype.prod_pow_pi_single,
      show invIdx i = r from TauCeti.veroneseExponent_injective 1 (by simp [invIdx, hi])]
  exact ⟨fun P Q hPQ ↦ by rw [← hleft P, ← hleft Q, hPQ], veronesePolyHom_surjective R n 1⟩

/-- Positive witness: at degree `d = 1`, the Veronese embedding `veroneseEmbedding R n 1` is an
isomorphism of schemes (`ℙⁿ_R ≅ ℙⁿ_R`). -/
theorem isIso_veroneseEmbedding_one : IsIso (veroneseEmbedding R n 1) := by
  rw [veroneseEmbedding_def]
  have hbij : Function.Bijective (veroneseGradedHom R n 1) := veronesePolyHom_one_bijective R n
  let gInv : veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1 →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim (n + 1) 1)) R :=
    { __ := (RingEquiv.ofBijective _ hbij).symm.toRingHom
      map_mem := fun {k y} hy ↦
        (Graded.map_mem_iff_of_injective (veroneseGradedHom R n 1) hbij.injective).1
          (by simpa [← RingEquiv.ofBijective_apply _ hbij] using hy) }
  have : IsIso (Proj.map (veroneseGradedHom R n 1)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (veroneseGradedHom_surjective R n 1))) := by
    rw [← Proj.mapIso_hom (veroneseGradedHom R n 1) gInv
      (RingEquiv.ofBijective _ hbij).apply_symm_apply
      (RingEquiv.ofBijective _ hbij).symm_apply_apply]; infer_instance
  exact IsIso.comp_isIso

end SchemeEmbedding

section TwistedConicWitness

variable (R : Type u) [CommRing R]

/-- Dimension count `M(2, 2) = 3` for the quadratic Veronese map of `ℙ¹_R` into `ℙ²_R`. -/
theorem veroneseDim_two_two : TauCeti.veroneseDim 2 2 = 3 := by
  have hcard : (Finset.Nat.antidiagonalTuple 2 2).card = 3 := by decide
  have heq := Fintype.card_congr ((TauCeti.veroneseExponentEquiv 2 2).trans
    { toFun := fun α ↦ (⟨α.val, Finset.Nat.mem_antidiagonalTuple.mpr α.property⟩ :
        ↥(Finset.Nat.antidiagonalTuple 2 2))
      invFun := fun α ↦ ⟨α.val, Finset.Nat.mem_antidiagonalTuple.mp α.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl })
  rwa [Fintype.card_fin, Fintype.card_coe, hcard] at heq

/-- The index quadric `((0, 2), (1, 1))` for the twisted conic relation `Y₀ Y₂ - Y₁²` in
`R[Y₀, Y₁, Y₂]`. -/
noncomputable def twistedConicRelationIndex : TauCeti.VeroneseRelationIndex 2 2 :=
  let idx (a b : ℕ) (h : a + b = 2) : Fin (TauCeti.veroneseDim 2 2) :=
    (TauCeti.veroneseExponentEquiv 2 2).symm ⟨![a, b], by rw [Fin.sum_univ_two]; exact h⟩
  ⟨((idx 0 2 rfl, idx 2 0 rfl), (idx 1 1 rfl, idx 1 1 rfl)), by
    ext i; simp only [Pi.add_apply, idx, TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
    fin_cases i <;> rfl⟩

/-- Over any nontrivial commutative ring `R`, the quadratic Veronese binomial attached to
`twistedConicRelationIndex` is a nonzero element of `ker (veronesePolyHom R 1 2)`. -/
theorem veroneseRelation_twistedConic_ne_zero [Nontrivial R] :
    TauCeti.veroneseRelation R 2 2 twistedConicRelationIndex ≠ 0 ∧
      TauCeti.veroneseRelation R 2 2 twistedConicRelationIndex ∈
        RingHom.ker (veronesePolyHom R 1 2).toRingHom := by
  refine ⟨fun h0 ↦ ?_, veroneseRelation_mem_ker_veronesePolyHom R 1 2 twistedConicRelationIndex⟩
  let y : Fin (TauCeti.veroneseDim 2 2) → R := fun r ↦
    if TauCeti.veroneseExponent 2 2 r 0 = 1 then 1 else 0
  have heval := congrArg (MvPolynomial.eval y) h0
  rw [TauCeti.eval_veroneseRelation, map_zero,
    show y twistedConicRelationIndex.val.1.1 = 0 by simp [y, twistedConicRelationIndex],
    show twistedConicRelationIndex.val.2.2 = twistedConicRelationIndex.val.2.1 from rfl,
    show y twistedConicRelationIndex.val.2.1 = 1 by simp [y, twistedConicRelationIndex],
    zero_mul, mul_one, zero_sub, neg_eq_zero] at heval
  exact one_ne_zero heval

/-- Negative witness: over any nontrivial commutative ring `R`, the quadratic Veronese embedding
`veroneseEmbedding R 1 2 : ℙ¹_R ↪ ℙ²_R` (the twisted conic) is not an isomorphism of schemes. -/
theorem not_isIso_veroneseEmbedding_one_two [Nontrivial R] :
    ¬ IsIso (veroneseEmbedding R 1 2) := fun hIso ↦ by
  have hmap_iso : IsIso (Proj.map (veroneseGradedHom R 1 2)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (veroneseGradedHom_surjective R 1 2))) := by
    rw [show Proj.map (veroneseGradedHom R 1 2) _ =
      (veroneseProjIso (MvPolynomial.homogeneousSubmodule (Fin 2) R) 2).inv ≫
        veroneseEmbedding R 1 2 by rw [veroneseEmbedding_def, Iso.inv_hom_id_assoc]]
    exact IsIso.comp_isIso
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let ℬ := MvPolynomial.homogeneousSubmodule (Fin (TauCeti.veroneseDim 2 2)) R
  let r₁ := twistedConicRelationIndex.val.2.1
  let φ : MvPolynomial (Fin (TauCeti.veroneseDim 2 2)) R →+* Polynomial (R ⧸ 𝔪) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (Ideal.Quotient.mk 𝔪))
      fun r ↦ if r = r₁ then Polynomial.X else 0
  have hX_ne : (Polynomial.X : Polynomial (R ⧸ 𝔪)) ≠ 0 := Polynomial.X_ne_zero
  have hφ_hom (k : ℕ) {Q : MvPolynomial (Fin (TauCeti.veroneseDim 2 2)) R}
      (hQ : Q.IsHomogeneous k) : ∃ c : R ⧸ 𝔪, φ Q = Polynomial.C c * Polynomial.X ^ k := by
    induction hQ using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁; obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add, add_mul]⟩
    | monomial u a hu =>
      by_cases hsupp : ∀ r ∈ u.support, r = r₁
      · have hu_eq : u = Finsupp.single r₁ k := by
          have hk : ∑ r ∈ u.support, u r = k := by
            have hdeg : u.degree = k := by
              rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hu
            rwa [Finsupp.degree] at hdeg
          ext r; by_cases hr : r = r₁
          · rw [hr, Finsupp.single_eq_same]; by_cases hmem : r₁ ∈ u.support
            · simpa [Finset.Subset.antisymm (fun x hx ↦ Finset.mem_singleton.mpr (hsupp x hx))
                (Finset.singleton_subset_iff.mpr hmem)] using hk
            · rw [Finsupp.notMem_support_iff.mp hmem]
              simpa [Finset.eq_empty_of_forall_notMem fun x hx ↦ hmem (hsupp x hx ▸ hx)] using hk
          · simp [hr, Finsupp.notMem_support_iff.mp fun hmem ↦ hr (hsupp r hmem)]
        exact ⟨Ideal.Quotient.mk 𝔪 a, by
          rw [hu_eq, MvPolynomial.monomial_eq, map_mul, Finsupp.prod_single_index (by simp)]
          simp [φ]⟩
      · push Not at hsupp; obtain ⟨r, hru, hrr₁⟩ := hsupp
        refine ⟨0, ?_⟩
        rw [map_zero, zero_mul, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        convert mul_zero _; exact Finset.prod_eq_zero hru
          (by simp [φ, hrr₁, zero_pow (Finsupp.mem_support_iff.mp hru)])
  have hker_hom : (RingHom.ker φ).IsHomogeneous ℬ := fun k P hP ↦ by
    rw [RingHom.mem_ker] at hP ⊢
    rw [show (DirectSum.decompose ℬ P k : MvPolynomial _ R) =
      MvPolynomial.homogeneousComponent k P from MvPolynomial.decomposition.decompose'_apply P k]
    have hφsum : ∑ i ∈ Finset.range (P.totalDegree + 1),
        φ (MvPolynomial.homogeneousComponent i P) = 0 := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent P, hP]
    obtain ⟨c, hc⟩ := hφ_hom k (MvPolynomial.homogeneousComponent_isHomogeneous k P); rw [hc]
    by_cases hk_range : k ∈ Finset.range (P.totalDegree + 1)
    · have hcoeff := congrArg (Polynomial.lcoeff (R ⧸ 𝔪) k) hφsum
      rw [map_sum, map_zero, Finset.sum_congr rfl fun i _ ↦ (by
        by_cases hik : i = k
        · subst hik; rw [ite_eq_left rfl, hc, Polynomial.lcoeff_apply,
            Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · obtain ⟨ci, hci⟩ := hφ_hom i (MvPolynomial.homogeneousComponent_isHomogeneous i P)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik, hci, Polynomial.lcoeff_apply,
            Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hik] :
        Polynomial.lcoeff (R ⧸ 𝔪) k (φ (MvPolynomial.homogeneousComponent i P)) =
          if i = k then c else 0), Finset.sum_ite_eq', ite_eq_left hk_range] at hcoeff
      rw [hcoeff, map_zero, zero_mul]
    · rw [Finset.mem_range] at hk_range
      rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero] at hc
      exact hc.symm
  let pt : ProjectiveSpectrum ℬ :=
    { asHomogeneousIdeal := ⟨RingHom.ker φ, hker_hom⟩
      isPrime := RingHom.ker_isPrime φ
      not_irrelevant_le := fun hle ↦ (show MvPolynomial.X r₁ ∉ RingHom.ker φ by
        rw [RingHom.mem_ker]; simp [φ, hX_ne]) <| hle <|
        HomogeneousIdeal.mem_irrelevant_of_mem ℬ Nat.one_pos
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R r₁)) }
  obtain ⟨x, hx⟩ := (Scheme.Hom.homeomorph (Proj.map (veroneseGradedHom R 1 2)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (veroneseGradedHom_surjective R 1 2)))).surjective pt
  let x' : ProjectiveSpectrum (veroneseGrading (MvPolynomial.homogeneousSubmodule (Fin 2) R) 2) := x
  have hphi_rel : φ (TauCeti.veroneseRelation R 2 2 twistedConicRelationIndex) = 0 := by
    change TauCeti.veroneseRelation R 2 2 twistedConicRelationIndex ∈ pt.asHomogeneousIdeal.toIdeal
    have hx_eq : ProjectiveSpectrum.comap (veroneseGradedHom R 1 2)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (veroneseGradedHom_surjective R 1 2)) x' = pt := hx
    rw [← hx_eq]
    change veroneseGradedHom R 1 2 (TauCeti.veroneseRelation R 2 2 twistedConicRelationIndex) ∈
      x'.asHomogeneousIdeal.toIdeal
    have hrel_ker : veronesePolyHom R 1 2
        (TauCeti.veroneseRelation R 2 2 twistedConicRelationIndex) = 0 :=
      RingHom.mem_ker.mp (veroneseRelation_mem_ker_veronesePolyHom R 1 2 twistedConicRelationIndex)
    rw [veroneseGradedHom_apply, hrel_ker]
    exact Ideal.zero_mem _
  have h0_ne : twistedConicRelationIndex.val.1.1 ≠ r₁ := fun h ↦ by
    have h0 := congrFun (congrArg (TauCeti.veroneseExponent 2 2) h) 0
    simp [r₁, twistedConicRelationIndex] at h0
  rw [veroneseRelation_eq_sub_X_mul_X] at hphi_rel
  simp only [φ, map_sub, map_mul, MvPolynomial.eval₂Hom_X', h0_ne, r₁,
    show twistedConicRelationIndex.val.2.2 = twistedConicRelationIndex.val.2.1 from rfl, ↓reduceIte,
    zero_mul, zero_sub, neg_eq_zero] at hphi_rel
  exact mul_self_ne_zero.mpr hX_ne hphi_rel

end TwistedConicWitness

end ProjectiveSpaceVeronese

end AlgebraicGeometry
