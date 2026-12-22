module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.FiniteType
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.MvPolynomial.Dominant
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Algebraic Independence via Jacobian Minors, Disjoint Variable Blocks, and Kernel Extraction

This module provides three algebraic-independence tools over multivariate polynomial rings and
algebras:

1. **Square-submatrix Jacobian criterion**: over any commutative ring `R`, if some square
   `ι × ι` submatrix `(TauCeti.jacobiMatrixAt p v).submatrix id e` of the Jacobian matrix at a
   point `v : σ → R` has unit determinant, then `(TauCeti.jacobiMatrixAt p v).mulVec` is
   surjective and `p : ι → MvPolynomial σ R` is `R`-algebraically independent (specializing over
   a field `K` to `det ≠ 0`). We also include the countable prefix criterion
   `MvPolynomial.algebraicIndependent_of_forall_prefix`.
2. **Disjoint-variable block preservation**: over an integral domain `R`, any family of
   nonconstant polynomials `Q : α → MvPolynomial ι R` whose variable supports `(Q a).vars` are
   pairwise disjoint is `R`-algebraically independent, and therefore `fun a ↦ aeval s (Q a)` is
   `R`-algebraically independent whenever `s : ι → A` is `R`-algebraically independent.
3. **Infinite-subalgebra kernel extraction**: if `φ : A →ₐ[R] MvPolynomial σ R` maps an
   `R`-algebra `A` into a polynomial ring in finitely many variables (`[Finite σ]`) over an
   integral domain `R`, and a subalgebra `S : Subalgebra R A` contains an infinite
   `R`-algebraically independent family `s : ℕ → A`, then `(S : Set A) ∩ RingHom.ker φ` still
   contains an infinite `R`-algebraically independent sequence `z : ℕ → A`. Consequently neither
   `S` nor `Algebra.adjoin R ((S : Set A) ∩ RingHom.ker φ)` is of finite type over `R`, and `φ`
   cannot be injective on `S`.

## Main declarations

- `MvPolynomial.mulVec_surjective_jacobiMatrixAt_of_isUnit_det_submatrix`,
  `MvPolynomial.algebraicIndependent_of_isUnit_det_submatrix_jacobiMatrixAt`,
  `MvPolynomial.algebraicIndependent_of_submatrix_jacobiMatrixAt_det_ne_zero`,
  `MvPolynomial.algebraicIndependent_of_forall_prefix`.
- `MvPolynomial.totalDegree_eq_zero_iff_mem_range_C`,
  `MvPolynomial.totalDegree_pos_iff_notMem_range_C`,
  `MvPolynomial.transcendental_of_totalDegree_pos`,
  `MvPolynomial.transcendental_iff_notMem_range_C`,
  `MvPolynomial.algebraicIndependent_of_disjoint_vars`,
  `MvPolynomial.algebraicIndependent_of_disjoint_support`,
  `MvPolynomial.algebraicIndependent_aeval_of_disjoint_vars`.
- `Subalgebra.exists_algebraicIndependent_mem_ker_of_mvPolynomial`,
  `Subalgebra.exists_infinite_algebraicIndependent_inter_ker_of_mvPolynomial`,
  `Subalgebra.not_finiteType_of_algebraicIndependent`,
  `Subalgebra.not_injOn_of_algebraicIndependent_mvPolynomial`,
  `Subalgebra.not_finiteType_adjoin_inter_ker_of_mvPolynomial`.

## References

* Felix Lotter, Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*,
  arXiv:2412.11283 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open Function Matrix

section JacobianSubmatrix

variable {R K A σ ι : Type*}

/-- If a square `ι × ι` column-submatrix `(TauCeti.jacobiMatrixAt p v).submatrix id e` has unit
determinant over a commutative ring `R`, then `(TauCeti.jacobiMatrixAt p v).mulVec` is
surjective. -/
theorem mulVec_surjective_jacobiMatrixAt_of_isUnit_det_submatrix
    [CommRing R] [Fintype σ] [Fintype ι] [DecidableEq ι]
    {p : ι → MvPolynomial σ R} {v : σ → R} (e : ι → σ)
    (hdet : IsUnit ((TauCeti.jacobiMatrixAt p v).submatrix id e).det) :
    (TauCeti.jacobiMatrixAt p v).mulVec.Surjective := by
  classical
  let J : Matrix ι σ R := TauCeti.jacobiMatrixAt p v
  let A : Matrix ι ι R := J.submatrix id e
  let B : Matrix σ ι R := Matrix.of fun j k ↦ ∑ i₀ : ι, if e i₀ = j then A⁻¹ i₀ k else 0
  have hJB : J * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, B, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    calc
      ∑ i₀ : ι, ∑ j : σ, (if e i₀ = j then J i j * A⁻¹ i₀ k else 0)
        = ∑ i₀ : ι, J i (e i₀) * A⁻¹ i₀ k :=
          Finset.sum_congr rfl fun i₀ _ ↦ by
            rw [Finset.sum_eq_single (e i₀)
              (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      _ = (A * A⁻¹) i k := rfl
      _ = (1 : Matrix ι ι R) i k := by rw [Matrix.mul_nonsing_inv A hdet]
  exact fun y ↦ ⟨B *ᵥ y, by rw [Matrix.mulVec_mulVec, hJB, Matrix.one_mulVec]⟩

/-- **Square-submatrix Jacobian criterion for algebraic independence**: over any commutative
ring `R`, if some square `ι × ι` column-submatrix `(TauCeti.jacobiMatrixAt p v).submatrix id e`
has unit determinant at a point `v : σ → R`, then `p : ι → MvPolynomial σ R` is algebraically
independent over `R`. -/
theorem algebraicIndependent_of_isUnit_det_submatrix_jacobiMatrixAt
    [CommRing R] [Finite σ] [Fintype ι] [DecidableEq ι]
    {p : ι → MvPolynomial σ R} {v : σ → R} (e : ι → σ)
    (hdet : IsUnit ((TauCeti.jacobiMatrixAt p v).submatrix id e).det) :
    AlgebraicIndependent R p := by
  have : Fintype σ := Fintype.ofFinite σ
  exact TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt
    (mulVec_surjective_jacobiMatrixAt_of_isUnit_det_submatrix e hdet)

/-- Over a field `K`, if some square `ι × ι` column-submatrix
`(TauCeti.jacobiMatrixAt p v).submatrix id e` has nonzero determinant at a point `v : σ → K`, then
`p : ι → MvPolynomial σ K` is algebraically independent over `K`. -/
theorem algebraicIndependent_of_submatrix_jacobiMatrixAt_det_ne_zero
    [Field K] [Finite σ] [Fintype ι] [DecidableEq ι]
    {p : ι → MvPolynomial σ K} {v : σ → K} (e : ι → σ)
    (hdet : ((TauCeti.jacobiMatrixAt p v).submatrix id e).det ≠ 0) :
    AlgebraicIndependent K p :=
  algebraicIndependent_of_isUnit_det_submatrix_jacobiMatrixAt e (isUnit_iff_ne_zero.mpr hdet)

/-- A countable sequence `s : ℕ → A` in an `R`-algebra `A` is algebraically independent over `R`
whenever every finite prefix `fun i : Fin n ↦ s i` is algebraically independent over `R`. -/
theorem algebraicIndependent_of_forall_prefix
    [CommRing R] [CommRing A] [Algebra R A] {s : ℕ → A}
    (h : ∀ n : ℕ, AlgebraicIndependent R (fun i : Fin n ↦ s i)) :
    AlgebraicIndependent R s := by
  refine algebraicIndependent_of_finite_type fun t ht ↦ ?_
  let n : ℕ := ht.toFinset.sup (· + 1)
  let f : t → Fin n := fun i ↦ ⟨i.val, Finset.le_sup (f :=
    (· + 1)) (ht.mem_toFinset.mpr i.property)⟩
  have hf : Function.Injective f := fun _ _ hij ↦ Subtype.ext (congrArg Fin.val hij)
  exact (h n).comp f hf

end JacobianSubmatrix

section DisjointBlocks

variable {R A σ ι α : Type*}

/-- A multivariate polynomial has total degree zero if and only if it is a constant polynomial. -/
theorem totalDegree_eq_zero_iff_mem_range_C [CommSemiring R] (p : MvPolynomial σ R) :
    p.totalDegree = 0 ↔ p ∈ Set.range (C : R → MvPolynomial σ R) := by
  classical
  refine ⟨fun h ↦ ⟨p.coeff 0, ?_⟩, ?_⟩
  · ext d
    by_cases hd : d = 0
    · subst hd; simp
    · rw [coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hd]
      by_contra hc
      exact hd (Finsupp.ext fun x ↦
        (totalDegree_eq_zero_iff (p := p)).mp h d (mem_support_iff.mpr (Ne.symm hc)) x)
  · rintro ⟨r, rfl⟩
    exact totalDegree_C r

/-- A multivariate polynomial has positive total degree if and only if it is nonconstant. -/
theorem totalDegree_pos_iff_notMem_range_C [CommSemiring R] (p : MvPolynomial σ R) :
    0 < p.totalDegree ↔ p ∉ Set.range (C : R → MvPolynomial σ R) := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, totalDegree_eq_zero_iff_mem_range_C]

private lemma homogeneousComponent_mul_of_totalDegree_le [CommSemiring R]
    {f g : MvPolynomial σ R} {d₁ d₂ : ℕ} (hf : f.totalDegree ≤ d₁) (hg : g.totalDegree ≤ d₂) :
    homogeneousComponent (d₁ + d₂) (f * g) =
      homogeneousComponent d₁ f * homogeneousComponent d₂ g := by
  conv_lhs =>
    rw [← sum_homogeneousComponent_of_totalDegree_le hf,
      ← sum_homogeneousComponent_of_totalDegree_le hg]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single d₁]
  · rw [Finset.sum_eq_single d₂]
    · have hmem : homogeneousComponent d₁ f * homogeneousComponent d₂ g ∈
          homogeneousSubmodule σ R (d₁ + d₂) :=
        (mem_homogeneousSubmodule _ _).mpr
          ((homogeneousComponent_isHomogeneous d₁ f).mul
            (homogeneousComponent_isHomogeneous d₂ g))
      rw [homogeneousComponent_of_mem hmem]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · intro j hj hne
      have hmem : homogeneousComponent d₁ f * homogeneousComponent j g ∈
          homogeneousSubmodule σ R (d₁ + j) :=
        (mem_homogeneousSubmodule _ _).mpr
          ((homogeneousComponent_isHomogeneous d₁ f).mul (homogeneousComponent_isHomogeneous j g))
      rw [homogeneousComponent_of_mem hmem]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne
    · intro hd₂; exact (hd₂ (Finset.mem_range.mpr (Nat.lt_succ_self d₂))).elim
  · intro i hi hne
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj
    have hmem : homogeneousComponent i f * homogeneousComponent j g ∈
        homogeneousSubmodule σ R (i + j) :=
      (mem_homogeneousSubmodule _ _).mpr
        ((homogeneousComponent_isHomogeneous i f).mul (homogeneousComponent_isHomogeneous j g))
    rw [homogeneousComponent_of_mem hmem]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne
  · intro hd₁; exact (hd₁ (Finset.mem_range.mpr (Nat.lt_succ_self d₁))).elim

private lemma homogeneousComponent_pow_of_totalDegree_le [CommSemiring R]
    (p : MvPolynomial σ R) {d : ℕ} (hp : p.totalDegree ≤ d) (n : ℕ) :
    homogeneousComponent (n * d) (p ^ n) = homogeneousComponent d p ^ n := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero, pow_zero, ← C_1, homogeneousComponent_zero]
    simp
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ, ← ih]
    exact homogeneousComponent_mul_of_totalDegree_le
      ((totalDegree_pow p n).trans (Nat.mul_le_mul_left n hp)) hp

/-- Over an integral domain `R`, every multivariate polynomial of positive total degree is
transcendental over `R`. -/
theorem transcendental_of_totalDegree_pos [CommRing R] [IsDomain R]
    {p : MvPolynomial σ R} (hp : 0 < p.totalDegree) : Transcendental R p := by
  refine transcendental_iff.mpr fun P hP ↦ ?_
  by_contra hP0
  set d := p.totalDegree
  set n := P.natDegree
  have hp0 : p ≠ 0 := fun h ↦ by simp [d, h] at hp
  have htop_p : homogeneousComponent d p ≠ 0 := homogeneousComponent_totalDegree_ne_zero p hp0
  have hcomp0 : homogeneousComponent (n * d) (Polynomial.aeval p P) = 0 := by
    rw [hP, map_zero]
  have haeval : Polynomial.aeval p P = ∑ k ∈ P.support, C (P.coeff k) * p ^ k := by
    conv_lhs => rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.algebraMap_eq]
  rw [haeval, map_sum, Finset.sum_eq_single n] at hcomp0
  · rw [homogeneousComponent_C_mul, homogeneousComponent_pow_of_totalDegree_le p le_rfl n]
      at hcomp0
    have hlead : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    exact mul_ne_zero (C_ne_zero.mpr hlead) (pow_ne_zero n htop_p) hcomp0
  · intro k hk hne
    have hk_lt : k < n := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp k hk) hne
    have hdeg_lt : (C (P.coeff k) * p ^ k).totalDegree < n * d := by
      refine lt_of_le_of_lt ((totalDegree_mul _ _).trans ?_)
        (Nat.mul_lt_mul_of_pos_right hk_lt hp)
      rw [totalDegree_C, zero_add]
      exact totalDegree_pow p k
    exact homogeneousComponent_eq_zero (n * d) _ hdeg_lt
  · intro hn
    exact False.elim
      ((Polynomial.leadingCoeff_ne_zero.mpr hP0) (Polynomial.notMem_support_iff.mp hn))

/-- Over an integral domain `R`, a multivariate polynomial `p : MvPolynomial σ R` is
transcendental over `R` if and only if it is nonconstant (`p ∉ Set.range C`). -/
theorem transcendental_iff_notMem_range_C [CommRing R] [IsDomain R] (p : MvPolynomial σ R) :
    Transcendental R p ↔ p ∉ Set.range (C : R → MvPolynomial σ R) := by
  refine ⟨fun hp ⟨r, hr⟩ ↦ ?_, fun hp ↦ ?_⟩
  · subst hr
    exact hp ⟨Polynomial.X - Polynomial.C r, Polynomial.X_sub_C_ne_zero r, by simp⟩
  · exact transcendental_of_totalDegree_pos ((totalDegree_pos_iff_notMem_range_C p).mpr hp)

private lemma transcendental_adjoin_of_disjoint [CommRing R] [IsDomain R]
    {s : Set ι} {q : MvPolynomial ι R} (hq_vars : (q.vars : Set ι) ⊆ s)
    (hq_nc : q ∉ Set.range (C : R → MvPolynomial ι R))
    {T : Finset α} {x : T → MvPolynomial ι R}
    (hx_vars : ∀ b : T, ((x b).vars : Set ι) ⊆ sᶜ) :
    Transcendental (Algebra.adjoin R (Set.range x)) q := by
  classical
  let e : MvPolynomial ι R ≃ₐ[R] MvPolynomial (↥s) (MvPolynomial (↥sᶜ) R) :=
    (renameEquiv R (Equiv.Set.sumCompl s)).symm.trans (sumAlgEquiv R (↥s) (↥sᶜ))
  let B₀ := MvPolynomial (↥sᶜ) R
  have he_inl : ∀ g : MvPolynomial (↥s) R,
      e (rename ((↑) : ↥s → ι) g) = MvPolynomial.map C g := by
    intro g
    have hcomp : (e.toAlgHom.comp (rename ((↑) : ↥s → ι))) =
        MvPolynomial.mapAlgHom (Algebra.ofId R B₀) := by
      refine algHom_ext fun j ↦ ?_
      simp [e, B₀, Equiv.Set.sumCompl_symm_apply]
    exact DFunLike.congr_fun hcomp g
  have he_inr : ∀ g : MvPolynomial (↥sᶜ) R,
      e (rename ((↑) : ↥sᶜ → ι) g) = C g := by
    intro g
    have hcomp : (e.toAlgHom.comp (rename ((↑) : ↥sᶜ → ι))) =
        IsScalarTower.toAlgHom R B₀ (MvPolynomial (↥s) B₀) := by
      refine algHom_ext fun j ↦ ?_
      simp [e, B₀, Equiv.Set.sumCompl_symm_apply_compl]
    exact DFunLike.congr_fun hcomp g
  let q₀ : MvPolynomial (↥s) R := supportedEquivMvPolynomial s ⟨q, mem_supported.mpr hq_vars⟩
  have hq₀_eq : rename ((↑) : ↥s → ι) q₀ = q := by
    have h1 : (supported R s).val ((supportedEquivMvPolynomial s).symm q₀) = q := by
      simp [q₀]
    simpa [supportedEquivMvPolynomial] using h1
  have hq₀_nc : q₀ ∉ Set.range (C : R → MvPolynomial (↥s) R) := by
    rintro ⟨r, hr⟩
    apply hq_nc
    refine ⟨r, ?_⟩
    rw [← hq₀_eq, ← hr, rename_C]
  have heq_vars : (e q).vars = q₀.vars := by
    rw [← hq₀_eq, he_inl]
    exact vars_map_of_injective q₀ (C_injective (↥sᶜ) R)
  have heq_nc : e q ∉ Set.range (C : B₀ → MvPolynomial (↥s) B₀) := by
    rintro ⟨b, hb⟩
    have h1 : (e q).vars = ∅ := by rw [← hb, vars_C]
    rw [heq_vars, vars_eq_empty_iff_eq_C] at h1
    exact hq₀_nc ⟨q₀.coeff 0, h1.symm⟩
  have heq_trans : Transcendental B₀ (e q) :=
    transcendental_of_totalDegree_pos ((totalDegree_pos_iff_notMem_range_C (e q)).mpr heq_nc)
  have hle : Algebra.adjoin R (Set.range x) ≤ supported R sᶜ := by
    refine Algebra.adjoin_le fun y hy ↦ ?_
    obtain ⟨b, rfl⟩ := hy
    exact mem_supported.mpr (hx_vars b)
  let inc : Algebra.adjoin R (Set.range x) →+* B₀ :=
    (supportedEquivMvPolynomial sᶜ).toRingHom.comp (Subalgebra.inclusion hle).toRingHom
  have hinc_inj : Function.Injective inc :=
    (supportedEquivMvPolynomial sᶜ).injective.comp (Subalgebra.inclusion_injective hle)
  have hinc_compat : ∀ c : Algebra.adjoin R (Set.range x),
      algebraMap B₀ (MvPolynomial (↥s) B₀) (inc c) = e.toRingHom (algebraMap _ _ c) := by
    intro c
    let c₀ : B₀ := inc c
    have hc_eq : rename ((↑) : ↥sᶜ → ι) c₀ = c.val := by
      have h1 : (supported R sᶜ).val ((supportedEquivMvPolynomial sᶜ).symm c₀) =
          (Subalgebra.inclusion hle c).val := by
        simp [c₀, inc]
      simpa [supportedEquivMvPolynomial] using h1
    change algebraMap B₀ (MvPolynomial (↥s) B₀) c₀ = e.toRingHom c.val
    rw [← hc_eq, MvPolynomial.algebraMap_eq]
    exact (he_inr c₀).symm
  refine transcendental_iff.mpr fun P hP ↦ ?_
  have hPmap : Polynomial.aeval (e q) (P.map inc) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcompat : (algebraMap B₀ (MvPolynomial (↥s) B₀)).comp inc =
        e.toRingHom.comp (algebraMap (Algebra.adjoin R (Set.range x)) (MvPolynomial ι R)) := by
      refine RingHom.ext fun c ↦ hinc_compat c
    change Polynomial.eval₂ ((algebraMap B₀ (MvPolynomial (↥s) B₀)).comp inc)
        (e.toRingHom q) P = 0
    rw [hcompat, ← Polynomial.hom_eval₂ P _ e.toRingHom q, ← Polynomial.aeval_def, hP, map_zero]
  by_contra hP0
  exact heq_trans ⟨P.map inc, mt (Polynomial.map_eq_zero_iff hinc_inj).mp hP0, hPmap⟩

/-- **Disjoint-variable block preservation**: over an integral domain `R`, if `S : α → Set ι` is a
pairwise disjoint family of variable sets and `Q : α → MvPolynomial ι R` is a family of
nonconstant polynomials with `((Q a).vars : Set ι) ⊆ S a` for each `a : α`, then `Q` is
algebraically independent over `R`. -/
theorem algebraicIndependent_of_disjoint_vars [CommRing R] [IsDomain R]
    {S : α → Set ι} (hS : Pairwise (Disjoint on S))
    {Q : α → MvPolynomial ι R} (hvars : ∀ a, ((Q a).vars : Set ι) ⊆ S a)
    (hnonconst : ∀ a, Q a ∉ Set.range (C : R → MvPolynomial ι R)) :
    AlgebraicIndependent R Q := by
  classical
  have hfin : ∀ T : Finset α, AlgebraicIndependent R (fun a : T ↦ Q a) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      refine algebraicIndependent_empty_type_iff.mpr ?_
      rw [MvPolynomial.algebraMap_eq]
      exact C_injective ι R
    | insert a T ha ih =>
      let e : Option T ≃ ↥(insert a T) :=
        { toFun := fun o ↦ o.elim ⟨a, Finset.mem_insert_self a T⟩
            fun b ↦ ⟨b.val, Finset.mem_insert_of_mem b.property⟩
          invFun := fun b ↦ if h : b.val ∈ T then some ⟨b.val, h⟩ else none
          left_inv := fun o ↦ by
            cases o with
            | none => simp [ha]
            | some b => simp [b.property]
          right_inv := fun b ↦ by
            by_cases h : b.val ∈ T
            · simp [h]
            · have hb : b.val = a := (Finset.mem_insert.mp b.property).resolve_right h
              dsimp only
              split_ifs
              exact Subtype.ext hb.symm }
      refine (algebraicIndependent_equiv' (g := fun o : Option T ↦ o.elim (Q a) (fun b ↦ Q b))
        e (_root_.funext fun o ↦ by cases o <;> rfl)).mp ?_
      refine (ih.option_iff_transcendental (Q a)).mpr ?_
      refine transcendental_adjoin_of_disjoint (hvars a) (hnonconst a) fun b ↦ ?_
      have hne : b.val ≠ a := fun h ↦ ha (h ▸ b.property)
      exact (hvars b.val).trans (hS hne).subset_compl_right
  refine algebraicIndependent_of_finite_type fun t ht ↦ ?_
  let e : ht.toFinset ≃ t :=
    { toFun := fun a ↦ ⟨a.val, ht.mem_toFinset.mp a.property⟩
      invFun := fun a ↦ ⟨a.val, ht.mem_toFinset.mpr a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (algebraicIndependent_equiv e).mp (hfin ht.toFinset)

/-- Disjoint-variable block preservation stated via `MvPolynomial.supported` and positive total
degree. -/
theorem algebraicIndependent_of_disjoint_support [CommRing R] [IsDomain R]
    {S : α → Set ι} (hS : Pairwise (Disjoint on S))
    {Q : α → MvPolynomial ι R} (hsupp : ∀ a, Q a ∈ supported R (S a))
    (hdeg : ∀ a, 0 < (Q a).totalDegree) :
    AlgebraicIndependent R Q :=
  algebraicIndependent_of_disjoint_vars hS (fun a ↦ mem_supported.mp (hsupp a))
    (fun a ↦ (totalDegree_pos_iff_notMem_range_C (Q a)).mp (hdeg a))

/-- Evaluation of nonconstant polynomials on pairwise disjoint variable blocks along an
`R`-algebraically independent family `s : ι → A` produces an `R`-algebraically independent family
in `A`. -/
theorem algebraicIndependent_aeval_of_disjoint_vars
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {s : ι → A} (hs : AlgebraicIndependent R s)
    {S : α → Set ι} (hS : Pairwise (Disjoint on S))
    {Q : α → MvPolynomial ι R} (hvars : ∀ a, ((Q a).vars : Set ι) ⊆ S a)
    (hnonconst : ∀ a, Q a ∉ Set.range (C : R → MvPolynomial ι R)) :
    AlgebraicIndependent R fun a ↦ aeval s (Q a) :=
  (AlgHom.algebraicIndependent_iff (aeval s : MvPolynomial ι R →ₐ[R] A)
    (algebraicIndependent_iff_injective_aeval.mp hs)).mpr
      (algebraicIndependent_of_disjoint_vars hS hvars hnonconst)

end DisjointBlocks

end MvPolynomial

namespace Subalgebra

open Function MvPolynomial

section KernelExtraction

variable {R A σ : Type*}

private def blockIndex (d n : ℕ) (j : Fin (d + 1)) : ℕ := n * (d + 1) + j.val

private lemma blockIndex_injective (d n : ℕ) : Function.Injective (blockIndex d n) := by
  intro j₁ j₂ h
  exact Fin.ext (Nat.add_left_cancel h)

private lemma pairwise_disjoint_blockRange (d : ℕ) :
    Pairwise (Disjoint on fun n : ℕ ↦ Set.range (blockIndex d n)) := by
  intro n₁ n₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
  dsimp only [blockIndex] at hj
  apply hne
  have h1 := j₁.isLt
  have h2 := j₂.isLt
  have hlt : ¬ n₁ < n₂ ∧ ¬ n₂ < n₁ := by
    constructor <;> intro hlt
    · have : (n₁ + 1) * (d + 1) ≤ n₂ * (d + 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (n₂ + 1) * (d + 1) ≤ n₁ * (d + 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this
      omega
  omega

/-- **Infinite-subalgebra kernel extraction**: if `φ : A →ₐ[R] MvPolynomial σ R` maps an
`R`-algebra `A` into a polynomial ring in finitely many variables over an integral domain `R`,
and a subalgebra `S : Subalgebra R A` contains an algebraically independent sequence `s : ℕ → A`,
then `S ∩ ker φ` still contains an `R`-algebraically independent sequence `z : ℕ → A`. -/
theorem exists_algebraicIndependent_mem_ker_of_mvPolynomial
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Finite σ]
    (φ : A →ₐ[R] MvPolynomial σ R) (S : Subalgebra R A)
    {s : ℕ → A} (hs_mem : ∀ n, s n ∈ S) (hs_ind : AlgebraicIndependent R s) :
    ∃ z : ℕ → A, (∀ n, z n ∈ S) ∧ (∀ n, φ (z n) = 0) ∧ AlgebraicIndependent R z := by
  have : Fintype σ := Fintype.ofFinite σ
  set d : ℕ := Fintype.card σ
  have hex : ∀ n : ℕ, ∃ q : MvPolynomial (Fin (d + 1)) R,
      q ≠ 0 ∧ aeval (fun j : Fin (d + 1) ↦ φ (s (blockIndex d n j))) q = 0 := by
    intro n
    have hnot : ¬ AlgebraicIndependent R (fun j : Fin (d + 1) ↦ φ (s (blockIndex d n j))) := by
      intro hind
      have hcard := hind.lift_cardinalMk_le_trdeg
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.mk_fintype,
        Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_lift,
        Cardinal.lift_natCast] at hcard
      exact Nat.not_succ_le_self d (Nat.cast_le.mp hcard)
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨p, hp_ev, hp_ne⟩ := hnot
    exact ⟨p, hp_ne, hp_ev⟩
  choose q hq_ne hq_ev using hex
  let Q : ℕ → MvPolynomial ℕ R := fun n ↦ rename (blockIndex d n) (q n)
  refine ⟨fun n ↦ aeval s (Q n), fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hsub : aeval s (Q n) =
        (aeval (fun j : Fin (d + 1) ↦ (⟨s (blockIndex d n j), hs_mem _⟩ : S)) (q n)).val := by
      dsimp only [Q]
      rw [aeval_rename]
      change aeval (S.val ∘ fun j ↦ ⟨s (blockIndex d n j), hs_mem _⟩) (q n) = _
      rw [← S.val_apply, ← AlgHom.comp_apply, comp_aeval]
      rfl
    dsimp only
    rw [hsub]
    exact SetLike.coe_mem _
  · dsimp only [Q]
    rw [aeval_rename, ← AlgHom.comp_apply, comp_aeval]
    exact hq_ev n
  · refine algebraicIndependent_aeval_of_disjoint_vars hs_ind (pairwise_disjoint_blockRange d)
      (fun n ↦ ?_) (fun n ⟨r, hr⟩ ↦ ?_)
    · exact (Finset.coe_subset.mpr (vars_rename (blockIndex d n) (q n))).trans
        (by simp [Finset.coe_image])
    · have h0 : C r = (0 : MvPolynomial σ R) := by
        calc
          C r = aeval (fun k ↦ φ (s k)) (C r) := by simp
          _ = aeval (fun k ↦ φ (s k)) (Q n) := by rw [hr]
          _ = 0 := by
            dsimp only [Q]
            rw [aeval_rename]
            exact hq_ev n
      have hr0 : r = 0 := C_injective σ R (h0.trans C_0.symm)
      subst hr0
      rw [map_zero] at hr
      exact hq_ne n (rename_injective _ (blockIndex_injective d n) (by simpa [Q] using hr.symm))

/-- Under the hypotheses of `exists_algebraicIndependent_mem_ker_of_mvPolynomial`, any infinite
`R`-algebraically independent subset `T ⊆ S` yields an infinite `R`-algebraically independent
subset `U ⊆ (S : Set A) ∩ RingHom.ker φ`. -/
theorem exists_infinite_algebraicIndependent_inter_ker_of_mvPolynomial
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Finite σ]
    (φ : A →ₐ[R] MvPolynomial σ R) (S : Subalgebra R A)
    {T : Set A} (hTS : T ⊆ (S : Set A)) (hTinf : T.Infinite)
    (hTind : AlgebraicIndependent R ((↑) : T → A)) :
    ∃ U : Set A, U ⊆ (S : Set A) ∩ (RingHom.ker φ.toRingHom : Set A) ∧
      U.Infinite ∧ AlgebraicIndependent R ((↑) : U → A) := by
  let emb : ℕ ↪ T := hTinf.natEmbedding
  let s : ℕ → A := fun n ↦ (emb n).val
  have hs_mem : ∀ n, s n ∈ S := fun n ↦ hTS (emb n).property
  have hs_ind : AlgebraicIndependent R s := hTind.comp emb emb.injective
  obtain ⟨z, hz_mem, hz_ker, hz_ind⟩ :=
    exists_algebraicIndependent_mem_ker_of_mvPolynomial φ S hs_mem hs_ind
  refine ⟨Set.range z, ?_, Set.infinite_range_of_injective hz_ind.injective, hz_ind.coe_range⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨hz_mem n, hz_ker n⟩

/-- A subalgebra `S : Subalgebra R A` containing an infinite `R`-algebraically independent
sequence `s : ℕ → A` is not of finite type over `R`. -/
theorem not_finiteType_of_algebraicIndependent
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    (S : Subalgebra R A) {s : ℕ → A} (hs_mem : ∀ n, s n ∈ S)
    (hs_ind : AlgebraicIndependent R s) : ¬ Algebra.FiniteType R S := by
  intro hft
  have htr : Algebra.trdeg R S < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType (R := R) (S := S)
  let s' : ℕ → S := fun n ↦ ⟨s n, hs_mem n⟩
  have hs'_ind : AlgebraicIndependent R s' := AlgebraicIndependent.of_comp S.val hs_ind
  have hle := hs'_ind.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_nat, Cardinal.lift_aleph0] at hle
  exact not_lt_of_ge hle ((Cardinal.lift_lt_aleph0).mpr htr)

/-- If a subalgebra `S : Subalgebra R A` contains an infinite `R`-algebraically independent
sequence, then no `R`-algebra homomorphism `φ : A →ₐ[R] MvPolynomial σ R` with `Finite σ` can be
injective on `S`. -/
theorem not_injOn_of_algebraicIndependent_mvPolynomial
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Finite σ]
    (φ : A →ₐ[R] MvPolynomial σ R) (S : Subalgebra R A)
    {s : ℕ → A} (hs_mem : ∀ n, s n ∈ S) (hs_ind : AlgebraicIndependent R s) :
    ¬ Set.InjOn φ S := by
  intro hinj
  obtain ⟨z, hz_mem, hz_ker, hz_ind⟩ :=
    exists_algebraicIndependent_mem_ker_of_mvPolynomial φ S hs_mem hs_ind
  have hz0 : z 0 ≠ 0 := hz_ind.ne_zero 0
  have heq : φ (z 0) = φ 0 := by rw [hz_ker 0, map_zero]
  exact hz0 (hinj (hz_mem 0) (S.zero_mem) heq)

/-- Under the hypotheses of `exists_algebraicIndependent_mem_ker_of_mvPolynomial`, the subalgebra
generated by `S ∩ ker φ` is not of finite type over `R`. -/
theorem not_finiteType_adjoin_inter_ker_of_mvPolynomial
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [Finite σ]
    (φ : A →ₐ[R] MvPolynomial σ R) (S : Subalgebra R A)
    {s : ℕ → A} (hs_mem : ∀ n, s n ∈ S) (hs_ind : AlgebraicIndependent R s) :
    ¬ Algebra.FiniteType R
      (Algebra.adjoin R ((S : Set A) ∩ (RingHom.ker φ.toRingHom : Set A))) := by
  obtain ⟨z, hz_mem, hz_ker, hz_ind⟩ :=
    exists_algebraicIndependent_mem_ker_of_mvPolynomial φ S hs_mem hs_ind
  refine not_finiteType_of_algebraicIndependent _ (fun n ↦ ?_) hz_ind
  exact Algebra.subset_adjoin ⟨hz_mem n, hz_ker n⟩

end KernelExtraction

end Subalgebra
