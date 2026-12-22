module

public import PaperLib.RingTheory.HarrisonCenter.Decomposition
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Indecomposable Forms, Primitive Idempotents, and Unique Decomposition

Building on `PaperLib.RingTheory.HarrisonCenter.Decomposition`, this module proves the
indecomposability and unique decomposition results of Harrison's structure theory:

1. **Indecomposability of rank-one powers**:
   `MvPolynomial.isIndecomposableForm_C_mul_linearForm_pow` and
   `MvPolynomial.isIndecomposableForm_X_pow` prove that every nonzero rank-one form
   `C c * linearForm v ^ d` (`2 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) and coordinate power
   `X i ^ d` is indecomposable.
2. **Primitivity--indecomposability correspondence**:
   `MvPolynomial.isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent` shows that for a
   nondegenerate degree-`d` form `f` (`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) and a nonzero
   idempotent `E ∈ Z(f)`, the summand `linearSubst E.val f` is indecomposable if and only if `E` is
   primitive in `Z(f)`.
3. **Existence and uniqueness of indecomposable direct sum decompositions**:
   - `MvPolynomial.exists_isDirectSumDecomp_isIndecomposableForm`: `f` decomposes as a finite
     direct sum of indecomposable forms (via Artinian primitive idempotent decomposition of `Z(f)`).
   - `MvPolynomial.directSumDecomp_unique_of_indecomposable` and
     `MvPolynomial.directSumDecomp_unique_of_indecomposable_fin`: any two indecomposable direct sum
     decompositions of `f` agree up to a permutation of their index sets.

## Main declarations

- `MvPolynomial.isIndecomposableForm_C_mul_linearForm_pow`,
  `MvPolynomial.isIndecomposableForm_X_pow`
- `MvPolynomial.isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent`
- `MvPolynomial.exists_isDirectSumDecomp_isIndecomposableForm`,
  `MvPolynomial.directSumDecomp_unique_of_indecomposable`,
  `MvPolynomial.directSumDecomp_unique_of_indecomposable_fin`

## References

* Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang, *Harrison center and products of sums of
  powers*, arXiv:2210.03401 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace MvPolynomial

open HarrisonCenter

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- Rank-one linear-form powers `C c * linearForm v ^ d` (`c ≠ 0`, `v ≠ 0`, `2 ≤ d`,
`ringChar k = 0 ∨ d < ringChar k`) are indecomposable (`IsIndecomposableForm d`). -/
theorem isIndecomposableForm_C_mul_linearForm_pow {d : ℕ} (hd : 2 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {c : k} (hc : c ≠ 0) {v : σ → k} (hv : v ≠ 0) :
    (C c * linearForm v ^ d).IsIndecomposableForm d := by
  have hne : C c * linearForm v ^ d ≠ 0 := by
    refine mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero d ?_)
    rwa [ne_eq, linearForm_eq_zero_iff]
  have hhom : (C c * linearForm v ^ d).IsHomogeneous d := by
    simpa only [zero_add, one_mul] using
      (isHomogeneous_C σ c).mul ((isHomogeneous_linearForm v).pow d)
  refine ⟨hne, hhom, ?_⟩
  rintro ⟨g, hg_ne, hg_hom, hg_sum, P, s, hdisj, _, hvars⟩
  let b : σ → k := v ᵥ* P.val
  let g' : Fin 2 → MvPolynomial σ k := fun r ↦ linearSubst P.val (g r)
  have hg'_ne : ∀ r : Fin 2, g' r ≠ 0 := fun r h0 ↦
    hg_ne r ((linearSubstGLEquiv P).injective (by simpa [g'] using h0))
  have hsub_eq : C c * linearForm b ^ d = g' 0 + g' 1 := by
    have h := congrArg (linearSubst P.val) hg_sum
    rw [map_mul, linearSubst_C, map_pow, linearSubst_apply_linearForm] at h
    simpa [g', b, Fin.sum_univ_two] using h.symm
  have hproj : ∀ r : Fin 2,
      g' r = C c * linearForm (fun j ↦ if j ∈ s r then b j else 0) ^ d := by
    intro r
    have hfix : linearSubst (projDiagMatrix k (s r)) (g' r) = g' r :=
      (vars_subset_iff_linearSubst_projDiagMatrix_eq (s r) (g' r)).mp (hvars r)
    have hkill : linearSubst (projDiagMatrix k (s r)) (g' (1 - r)) = 0 := by
      refine linearSubst_projDiagMatrix_eq_zero_of_disjoint (by omega)
        ((hg_hom (1 - r)).linearSubst P.val) ?_
      refine Disjoint.mono_left (hvars (1 - r)) (hdisj ?_)
      fin_cases r <;> decide
    have happ := congrArg (linearSubst (projDiagMatrix k (s r))) hsub_eq
    have hzero1 : g' 0 + g' 1 = g' r + g' (1 - r) := by
      fin_cases r
      · rfl
      · exact add_comm _ _
    rw [hzero1, map_add, hfix, hkill, add_zero, map_mul, linearSubst_C, map_pow] at happ
    have hlin : linearSubst (projDiagMatrix k (s r)) (linearForm b) =
        linearForm (fun j ↦ if j ∈ s r then b j else 0) := by
      rw [linearSubst_apply_linearForm]
      congr 1
      ext j
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single j]
      · by_cases hj : j ∈ s r <;> simp [hj]
      · intro i _ hij; simp [hij]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    rw [hlin] at happ
    exact happ.symm
  have hb_ex : ∀ r : Fin 2, ∃ j ∈ s r, b j ≠ 0 := by
    intro r
    by_contra! hall
    have hlin0 : linearForm (fun j ↦ if j ∈ s r then b j else 0) = 0 := by
      rw [linearForm_eq_zero_iff]
      ext j
      split_ifs with hj
      · exact hall j hj
      · rfl
    have hgr0 : g' r = 0 := by
      rw [hproj r, hlin0, zero_pow (by omega), mul_zero]
    exact hg'_ne r hgr0
  obtain ⟨j₀, hj₀, hbj₀⟩ := hb_ex 0
  obtain ⟨j₁, hj₁, hbj₁⟩ := hb_ex 1
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ Finset.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
    hj₀ (h ▸ hj₁)
  let evalPt : σ → Polynomial k :=
    fun j ↦ if j = j₀ then Polynomial.X else if j = j₁ then 1 else 0
  have heval_lin : aeval evalPt (linearForm b) =
      Polynomial.C (b j₀) * Polynomial.X + Polynomial.C (b j₁) := by
    rw [linearForm_def, map_sum]
    have hsub2 : ({j₀, j₁} : Finset σ) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub2, Finset.sum_pair hj₀₁]
    · simp [evalPt, Ne.symm hj₀₁]
    · intro j _ hjmem
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hjmem
      simp [evalPt, hjmem.1, hjmem.2]
  have heval0 : aeval evalPt (g' 0) =
      Polynomial.C (c * b j₀ ^ d) * Polynomial.X ^ d := by
    rw [hproj 0, map_mul, map_pow, aeval_C, linearForm_def, map_sum,
      Finset.sum_eq_single j₀]
    · simp only [hj₀, ↓reduceIte, map_mul, aeval_C, aeval_X, evalPt, Polynomial.algebraMap_eq]
      rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    · intro j _ hjj₀
      by_cases hj_sr : j ∈ s 0
      · have hne1 : j ≠ j₁ := fun h ↦ Finset.disjoint_left.mp
          (hdisj (by decide : (0 : Fin 2) ≠ 1)) hj_sr (h ▸ hj₁)
        simp [evalPt, hjj₀, hne1]
      · simp [hj_sr]
    · exact fun h ↦ False.elim (h (Finset.mem_univ j₀))
  have heval1 : aeval evalPt (g' 1) = Polynomial.C (c * b j₁ ^ d) := by
    rw [hproj 1, map_mul, map_pow, aeval_C, linearForm_def, map_sum,
      Finset.sum_eq_single j₁]
    · simp only [hj₁, ↓reduceIte, map_mul, aeval_C, aeval_X, evalPt, hj₀₁.symm,
        Polynomial.algebraMap_eq, mul_one]
      rw [← Polynomial.C_pow, ← Polynomial.C_mul]
    · intro j _ hjj₁
      by_cases hj_sr : j ∈ s 1
      · have hne0 : j ≠ j₀ := fun h ↦ Finset.disjoint_left.mp
          (hdisj (by decide : (1 : Fin 2) ≠ 0)) hj_sr (h ▸ hj₀)
        simp [evalPt, hjj₁, hne0]
      · simp [hj_sr]
    · exact fun h ↦ False.elim (h (Finset.mem_univ j₁))
  have hpoly := congrArg (aeval evalPt) hsub_eq
  rw [map_mul, map_pow, aeval_C, heval_lin, map_add, heval0, heval1,
    Polynomial.algebraMap_eq] at hpoly
  have hcoeff1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) hpoly
  have hlhs1 :
      (Polynomial.C c * (Polynomial.C (b j₀) * Polynomial.X + Polynomial.C (b j₁)) ^ d).coeff 1 =
        c * (b j₀ * b j₁ ^ (d - 1) * (d : k)) := by
    rw [Polynomial.coeff_C_mul, add_pow, ← Polynomial.lcoeff_apply, map_sum,
      Finset.sum_eq_single 1]
    · simp only [Polynomial.lcoeff_apply, pow_one, Nat.choose_one_right]
      have hterm :
          Polynomial.C (b j₀) * Polynomial.X * Polynomial.C (b j₁) ^ (d - 1) *
              (d : Polynomial k) =
            Polynomial.C (b j₀ * b j₁ ^ (d - 1) * (d : k)) * Polynomial.X ^ 1 := by
        rw [pow_one, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, map_mul, map_mul]
        ring
      rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro m _ hm1
      simp only [Polynomial.lcoeff_apply]
      have hterm :
          (Polynomial.C (b j₀) * Polynomial.X) ^ m * Polynomial.C (b j₁) ^ (d - m) *
              (d.choose m : Polynomial k) =
            Polynomial.C (b j₀ ^ m * b j₁ ^ (d - m) * (d.choose m : k)) * Polynomial.X ^ m := by
        rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
          map_mul, map_mul]
        ring
      rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_right hm1.symm]
    · exact fun h1 ↦ False.elim (h1 (Finset.mem_range.mpr (by omega)))
  have hrhs1 :
      (Polynomial.C (c * b j₀ ^ d) * Polynomial.X ^ d + Polynomial.C (c * b j₁ ^ d)).coeff 1 =
        0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : 1 ≠ d),
      Polynomial.coeff_C, ite_eq_right one_ne_zero, add_zero]
  rw [hlhs1, hrhs1] at hcoeff1
  have hd_ne : (d : k) ≠ 0 := by
    intro hd0
    have hdvd : ringChar k ∣ d := (CharP.cast_eq_zero_iff k (ringChar k) d).mp hd0
    rcases hchar with h0 | hlt
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · have hle : ringChar k ≤ d := Nat.le_of_dvd (by omega) hdvd; omega
  exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero hbj₀ (pow_ne_zero (d - 1) hbj₁)) hd_ne) hcoeff1

/-- Any coordinate power `X i ^ d` (`2 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) is
indecomposable (`IsIndecomposableForm d`). -/
theorem isIndecomposableForm_X_pow {d : ℕ} (hd : 2 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) (i : σ) :
    (X i ^ d : MvPolynomial σ k).IsIndecomposableForm d := by
  have hpi : linearForm (Pi.single i (1 : k)) = X i := by
    rw [linearForm_def, Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Pi.single_eq_of_ne hij]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have heq : (X i ^ d : MvPolynomial σ k) = C 1 * linearForm (Pi.single i (1 : k)) ^ d := by
    rw [hpi, map_one, one_mul]
  rw [heq]
  exact isIndecomposableForm_C_mul_linearForm_pow hd hchar one_ne_zero
    (fun h0 ↦ (one_ne_zero' k) (by simpa using congrFun h0 i))

/-- **Primitivity--indecomposability correspondence**: for a nondegenerate degree-`d` form `f`
(`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) and a nonzero idempotent `E ∈ Z(f)`, the summand
`linearSubst E.val f` is indecomposable if and only if `E` is primitive in `Z(f)`. -/
theorem isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm)
    {E : harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf}
    (hE : IsIdempotentElem E) (hE0 : E ≠ 0) :
    (linearSubst E.val f).IsIndecomposableForm d ↔ TauCeti.IsPrimitiveIdempotent E := by
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  let _ : CommRing (harrisonCenter hd hu hf) := harrisonCenterCommRing hd hchar hf hnd
  let fE : MvPolynomial σ k := linearSubst E.val f
  have hfE_ne : fE ≠ 0 := fun h0 ↦
    hE0 ((linearSubst_eq_zero_iff_of_isIdempotentElem hd hchar hf hnd hE).mp h0)
  have hfE_hom : fE.IsHomogeneous d := hf.linearSubst E.val
  rw [isIndecomposableForm_iff_not_isDecomposableForm hfE_ne hfE_hom]
  refine ⟨fun hind ↦ ?_, fun hprim hdec ↦ ?_⟩
  · by_contra hnot
    rw [TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq] at hnot
    push Not at hnot
    obtain ⟨F, hF_idem, hEF, hFE_mul, hF0, hFE⟩ := hnot hE hE0
    let E₁ := F
    let E₂ := E - F
    have hE₁_idem : IsIdempotentElem E₁ := hF_idem
    have hE₂_idem : IsIdempotentElem E₂ := hF_idem.sub hE hFE_mul hEF
    have hE₁₂ : E₁ * E₂ = 0 := by
      dsimp [E₁, E₂]
      rw [mul_sub, hFE_mul, hF_idem.eq, sub_self]
    have hE₂₁ : E₂ * E₁ = 0 := by
      dsimp [E₁, E₂]
      rw [sub_mul, hEF, hF_idem.eq, sub_self]
    have hE₁_ne : E₁ ≠ 0 := hF0
    have hE₂_ne : E₂ ≠ 0 := fun h0 ↦ hFE (sub_eq_zero.mp h0).symm
    have hsum_pol : linearSubst E₁.val f + linearSubst E₂.val f = fE := by
      refine eq_of_polarForm_eq hu ((hf.linearSubst E₁.val).add (hf.linearSubst E₂.val)) hfE_hom ?_
      ext v
      rw [polarForm_add, add_apply,
        polarForm_linearSubst_idempotent_eq_update hd hu hf hE₁_idem,
        polarForm_linearSubst_idempotent_eq_update hd hu hf hE₂_idem,
        polarForm_linearSubst_idempotent_eq_update hd hu hf hE,
        ← MultilinearMap.map_update_add]
      congr 2
      rw [← LinearMap.add_apply, ← map_add, ← Subalgebra.coe_add, add_sub_cancel]
    have hcomp3 : CompleteOrthogonalIdempotents ![E₁, E₂, 1 - E] := by
      refine ⟨⟨fun t ↦ ?_, fun {a b} hab ↦ ?_⟩, ?_⟩
      · fin_cases t
        · exact hE₁_idem
        · exact hE₂_idem
        · exact hE.one_sub
      · have hE_1E : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
        have hE₁_1E : E₁ * (1 - E) = 0 := by
          calc E₁ * (1 - E) = (E₁ * E) * (1 - E) := by rw [hFE_mul]
            _ = E₁ * (E * (1 - E)) := by rw [mul_assoc]
            _ = 0 := by rw [hE_1E, mul_zero]
        have hE₂_1E : E₂ * (1 - E) = 0 := by
          dsimp [E₂]
          rw [sub_mul, hE_1E, hE₁_1E, sub_zero]
        fin_cases a <;> fin_cases b <;> dsimp only
        · exact absurd rfl hab
        · exact hE₁₂
        · exact hE₁_1E
        · exact hE₂₁
        · exact absurd rfl hab
        · exact hE₂_1E
        · rw [mul_comm]; exact hE₁_1E
        · rw [mul_comm]; exact hE₂_1E
        · exact absurd rfl hab
      · simp [Fin.sum_univ_three, E₁, E₂]
    obtain ⟨Q, s, hdisj, huniv, _, hvars⟩ :=
      exists_gl_partition_of_completeOrthogonalIdempotents hd hchar hf hcomp3
    have hf₁_ne : linearSubst E₁.val f ≠ 0 := fun h0 ↦
      hE₁_ne ((linearSubst_eq_zero_iff_of_isIdempotentElem hd hchar hf hnd hE₁_idem).mp h0)
    have hf₂_ne : linearSubst E₂.val f ≠ 0 := fun h0 ↦
      hE₂_ne ((linearSubst_eq_zero_iff_of_isIdempotentElem hd hchar hf hnd hE₂_idem).mp h0)
    refine hind ⟨![linearSubst E₁.val f, linearSubst E₂.val f], ?_, ?_, ?_, Q,
        ![s 0, s 1 ∪ s 2], ?_, ?_, ?_⟩
    · intro r; fin_cases r <;> assumption
    · intro r; fin_cases r <;> exact hf.linearSubst _
    · simpa [Fin.sum_univ_two] using hsum_pol
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact Finset.disjoint_union_right.mpr
          ⟨hdisj (by decide : (0 : Fin 3) ≠ 1), hdisj (by decide : (0 : Fin 3) ≠ 2)⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨hdisj (by decide : (1 : Fin 3) ≠ 0), hdisj (by decide : (2 : Fin 3) ≠ 0)⟩
      · exact absurd rfl hab
    · have hun : (Finset.univ.biUnion ![s 0, s 1 ∪ s 2] : Finset σ) =
          s 0 ∪ (s 1 ∪ s 2) := by
        ext i; simp [Fin.exists_fin_two]
      rw [hun, ← huniv]
      ext i
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨t, ht⟩ ↦ ?_⟩
      · rintro (h | h | h)
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
      · fin_cases t
        exacts [Or.inl ht, Or.inr (Or.inl ht), Or.inr (Or.inr ht)]
    · intro r
      fin_cases r
      · exact hvars 0
      · exact (hvars 1).trans Finset.subset_union_left
  · obtain ⟨g, hg_ne, hg_hom, hg_sum, Q, τ, hdisj, huniv, hvars⟩ := hdec
    let fE' : MvPolynomial σ k := linearSubst Q.val fE
    have hfE'_eq : ∑ r : Fin 2, linearSubst Q.val (g r) = fE' := by
      simp only [fE', ← map_sum, hg_sum]
    have hmem_F : ∀ r : Fin 2,
        projDiagMatrix k (τ r) ∈ harrisonCenter hd hu (hfE_hom.linearSubst Q.val) := fun r ↦
      linearSubst_projDiagMatrix_mem_harrisonCenter hd hu τ hdisj
        (fun a ↦ hvars a) hfE'_eq (hfE_hom.linearSubst Q.val) r
    let eqvQ := harrisonCenterLinearSubstGLEquiv hd hu Q hfE_hom
    let F : Fin 2 → harrisonCenter hd hu hfE_hom :=
      fun r ↦ eqvQ.symm ⟨projDiagMatrix k (τ r), hmem_F r⟩
    have hF_comp : CompleteOrthogonalIdempotents F :=
      (⟨⟨fun r ↦ Subtype.ext (projDiagMatrix_isIdempotentElem (τ r)),
        fun {a b} hab ↦ Subtype.ext (projDiagMatrix_mul_of_disjoint (hdisj hab))⟩,
        Subtype.ext (sum_projDiagMatrix_eq_one (R := k) hdisj huniv)⟩ :
          CompleteOrthogonalIdempotents (fun r ↦
            (⟨projDiagMatrix k (τ r), hmem_F r⟩ :
              harrisonCenter hd hu (hfE_hom.linearSubst Q.val)))).map eqvQ.symm.toRingHom
    have hF_sub : ∀ r : Fin 2, linearSubst (F r).val fE = g r := by
      intro r
      apply (linearSubstGLEquiv Q).injective
      have he_mat : (F r).val = Q.val * projDiagMatrix k (τ r) * (Q⁻¹).val := rfl
      have hJ_sub : linearSubst (projDiagMatrix k (τ r)) fE' = linearSubst Q.val (g r) := by
        calc linearSubst (projDiagMatrix k (τ r)) fE'
            = linearSubst (projDiagMatrix k (τ r)) (∑ b : Fin 2, linearSubst Q.val (g b)) :=
                congrArg (linearSubst (projDiagMatrix k (τ r))) hfE'_eq.symm
          _ = ∑ b : Fin 2, linearSubst (projDiagMatrix k (τ r)) (linearSubst Q.val (g b)) :=
                map_sum _ _ _
          _ = linearSubst Q.val (g r) := by
                rw [Finset.sum_eq_single r]
                · exact (vars_subset_iff_linearSubst_projDiagMatrix_eq (τ r)
                    (linearSubst Q.val (g r))).mp (hvars r)
                · intro b _ hbr
                  exact linearSubst_projDiagMatrix_eq_zero_of_disjoint (by omega)
                    ((hg_hom b).linearSubst Q.val) (Disjoint.mono_left (hvars b) (hdisj hbr))
                · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))
      calc linearSubstGLEquiv Q (linearSubst (F r).val fE)
          = linearSubst ((F r).val * Q.val) fE := (linearSubst_mul_apply _ _ _).symm
        _ = linearSubst (Q.val * projDiagMatrix k (τ r)) fE := by
              rw [he_mat, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, Matrix.mul_one]
        _ = linearSubst (projDiagMatrix k (τ r)) fE' := linearSubst_mul_apply _ _ _
        _ = linearSubstGLEquiv Q (g r) := hJ_sub
    let Θf := polarForm d hu f
    let ΘfE := polarForm d hu fE
    have hΘfE_upd : ∀ (s₀ : Fin d) (v : Fin d → (σ → k)),
        ΘfE v = Θf (Function.update v s₀ (Matrix.mulVecLin E.val (v s₀))) := by
      intro s₀ v
      let hsymm_f := isSymmetric_polarForm d hu f
      let eAlg : Θf.harrisonCenter hd hsymm_f := harrisonCenterAlgEquiv hd hu hf E
      have heAlg : IsIdempotentElem eAlg := hE.map (harrisonCenterAlgEquiv hd hu hf).toRingHom
      rw [show ΘfE = polarForm d hu (linearSubst E.val f) from rfl,
        polarForm_linearSubst, MultilinearMap.compLinearMap_apply]
      exact MultilinearMap.apply_comp_idempotent_eq_update_slot heAlg s₀ v
    have hE_rel : ∀ r : Fin 2, E.val * (F r).val * (1 - E.val) = 0 := by
      intro r
      apply Matrix.mulVecLin_injective
      refine LinearMap.ext fun x ↦ ?_
      have hrad :
          Matrix.mulVecLin (E.val * (F r).val * (1 - E.val)) x ∈ Θf.slotRadical ⟨0, by omega⟩ := by
        rw [MultilinearMap.mem_slotRadical_iff_update]
        intro w
        have hF_mem : Matrix.mulVecLin (F r).val ∈
            ΘfE.harrisonCenter hd (isSymmetric_polarForm d hu fE) :=
          (mem_harrisonCenter_polarForm_iff hd hu hfE_hom (F r).val).mp (F r).property
        have hmove := (MultilinearMap.mem_harrisonCenter_iff.mp hF_mem)
          (Function.update w ⟨0, by omega⟩ (Matrix.mulVecLin (1 - E.val) x))
        have hs01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
        have hlhs :
            Function.update (Function.update w ⟨0, by omega⟩ (Matrix.mulVecLin (1 - E.val) x))
                ⟨0, by omega⟩
                (Matrix.mulVecLin (F r).val
                  (Function.update w ⟨0, by omega⟩ (Matrix.mulVecLin (1 - E.val) x)
                    ⟨0, by omega⟩)) =
              Function.update w ⟨0, by omega⟩ (Matrix.mulVecLin ((F r).val * (1 - E.val)) x) := by
          simp [Matrix.mulVecLin_mul]
        have hrhs :
            Function.update (Function.update w ⟨0, by omega⟩ (Matrix.mulVecLin (1 - E.val) x))
                ⟨1, by omega⟩
                (Matrix.mulVecLin (F r).val
                  (Function.update w ⟨0, by omega⟩ (Matrix.mulVecLin (1 - E.val) x)
                    ⟨1, by omega⟩)) =
              Function.update
                (Function.update w ⟨1, by omega⟩ (Matrix.mulVecLin (F r).val (w ⟨1, by omega⟩)))
                ⟨0, by omega⟩ (Matrix.mulVecLin (1 - E.val) x) := by
          rw [Function.update_of_ne hs01.symm, Function.update_comm hs01]
        have hmove2 :
            ΘfE (Function.update w ⟨0, by omega⟩
              (Matrix.mulVecLin ((F r).val * (1 - E.val)) x)) = 0 := by
          rw [← hlhs, hmove, hrhs, hΘfE_upd ⟨0, by omega⟩]
          have hlin0 : Matrix.mulVecLin E.val
              (Function.update
                (Function.update w ⟨1, by omega⟩ (Matrix.mulVecLin (F r).val (w ⟨1, by omega⟩)))
                ⟨0, by omega⟩ (Matrix.mulVecLin (1 - E.val) x) ⟨0, by omega⟩) = 0 := by
            rw [Function.update_self, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, mul_sub,
              mul_one, show E.val * E.val = E.val from congrArg Subtype.val hE.eq, sub_self,
              Matrix.mulVecLin_zero, LinearMap.zero_apply]
          rw [hlin0, Function.update_idem]
          exact Θf.map_coord_zero ⟨0, by omega⟩ (Function.update_self _ _ _)
        rw [← hmove2, hΘfE_upd ⟨0, by omega⟩]
        simp [Matrix.mulVecLin_mul, Matrix.mul_assoc]
      have hnd_pol := (isNondegenerateForm_iff_polarForm_isNondegenerate (by omega) hchar hf).mp hnd
      simpa using hnd_pol.eq_zero_of_mem_slotRadical hrad
    have hE_mul_F : ∀ r : Fin 2, E.val * (F r).val = E.val * (F r).val * E.val := fun r ↦ by
      have h := hE_rel r
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
      exact h
    have hmem_E' : ∀ r : Fin 2, E.val * (F r).val ∈ harrisonCenter hd hu hf := by
      intro r
      rw [mem_harrisonCenter_iff, mem_harrisonCenter_polarForm_iff hd hu hf,
        MultilinearMap.mem_harrisonCenter_iff]
      intro v
      have hF_mem : Matrix.mulVecLin (F r).val ∈
          ΘfE.harrisonCenter hd (isSymmetric_polarForm d hu fE) :=
        (mem_harrisonCenter_polarForm_iff hd hu hfE_hom (F r).val).mp (F r).property
      have hE_mem : Matrix.mulVecLin E.val ∈ Θf.harrisonCenter hd (isSymmetric_polarForm d hu f) :=
        (mem_harrisonCenter_polarForm_iff hd hu hf E.val).mp E.property
      have h1 :
          Θf (Function.update v ⟨0, by omega⟩
              (Matrix.mulVecLin (E.val * (F r).val) (v ⟨0, by omega⟩))) =
            ΘfE (Function.update v ⟨0, by omega⟩
              (Matrix.mulVecLin (F r).val (Matrix.mulVecLin E.val (v ⟨0, by omega⟩)))) := by
        rw [hΘfE_upd ⟨0, by omega⟩, Function.update_self, Function.update_idem]
        congr 1; ext s; by_cases hs : s = ⟨0, by omega⟩
        · subst hs
          simp only [Function.update_self, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul]
          rw [hE_mul_F r, Matrix.mul_assoc]
        · simp [hs]
      have h2 :
          ΘfE (Function.update v ⟨0, by omega⟩
              (Matrix.mulVecLin (F r).val (Matrix.mulVecLin E.val (v ⟨0, by omega⟩)))) =
            ΘfE (Function.update
              (Function.update v ⟨0, by omega⟩ (Matrix.mulVecLin E.val (v ⟨0, by omega⟩)))
              ⟨1, by omega⟩ (Matrix.mulVecLin (F r).val (v ⟨1, by omega⟩))) := by
        have hm := (MultilinearMap.mem_harrisonCenter_iff.mp hF_mem)
          (Function.update v ⟨0, by omega⟩ (Matrix.mulVecLin E.val (v ⟨0, by omega⟩)))
        have hs01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
        simpa [Function.update_self, Function.update_idem, Function.update_of_ne hs01.symm] using hm
      have h3 :
          ΘfE (Function.update
              (Function.update v ⟨0, by omega⟩ (Matrix.mulVecLin E.val (v ⟨0, by omega⟩)))
              ⟨1, by omega⟩ (Matrix.mulVecLin (F r).val (v ⟨1, by omega⟩))) =
            Θf (Function.update v ⟨1, by omega⟩
              (Matrix.mulVecLin (E.val * (F r).val) (v ⟨1, by omega⟩))) := by
        have hs01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
        rw [hΘfE_upd ⟨0, by omega⟩, Function.update_of_ne hs01, Function.update_self]
        have hE2 : Matrix.mulVecLin E.val (Matrix.mulVecLin E.val (v ⟨0, by omega⟩)) =
            Matrix.mulVecLin E.val (v ⟨0, by omega⟩) := by
          rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
            show E.val * E.val = E.val from congrArg Subtype.val hE.eq]
        rw [hE2, Function.update_comm hs01.symm, Function.update_idem]
        have hmoveE :=
          MultilinearMap.apply_update_eq_apply_update hE_mem ⟨0, by omega⟩ ⟨1, by omega⟩
            (Function.update v ⟨1, by omega⟩ (Matrix.mulVecLin (F r).val (v ⟨1, by omega⟩)))
        simpa [Function.update_idem, Function.update_of_ne hs01, Function.update_comm hs01,
          Matrix.mulVecLin_mul] using hmoveE
      exact h1.trans (h2.trans h3)
    let E' : Fin 2 → harrisonCenter hd hu hf := fun r ↦ ⟨E.val * (F r).val, hmem_E' r⟩
    have hE'_idem : ∀ r : Fin 2, IsIdempotentElem (E' r) := fun r ↦ Subtype.ext <| by
      change (E.val * (F r).val) * (E.val * (F r).val) = E.val * (F r).val
      calc (E.val * (F r).val) * (E.val * (F r).val)
          = ((E.val * (F r).val) * E.val) * (F r).val := (Matrix.mul_assoc _ _ _).symm
        _ = (E.val * (F r).val) * (F r).val := by rw [← hE_mul_F r]
        _ = E.val * ((F r).val * (F r).val) := Matrix.mul_assoc _ _ _
        _ = E.val * (F r).val := by
            rw [show (F r).val * (F r).val = (F r).val from
              congrArg Subtype.val (hF_comp.idem r).eq]
    have hE'01 : E' 0 * E' 1 = 0 := Subtype.ext <| by
      change (E.val * (F 0).val) * (E.val * (F 1).val) = 0
      calc (E.val * (F 0).val) * (E.val * (F 1).val)
          = ((E.val * (F 0).val) * E.val) * (F 1).val := (Matrix.mul_assoc _ _ _).symm
        _ = E.val * ((F 0).val * (F 1).val) := by rw [← hE_mul_F 0, Matrix.mul_assoc]
        _ = 0 := by
          have ho : (F 0).val * (F 1).val = 0 := congrArg Subtype.val (hF_comp.ortho (by decide))
          rw [ho, Matrix.mul_zero]
    have hE'10 : E' 1 * E' 0 = 0 := Subtype.ext <| by
      change (E.val * (F 1).val) * (E.val * (F 0).val) = 0
      calc (E.val * (F 1).val) * (E.val * (F 0).val)
          = ((E.val * (F 1).val) * E.val) * (F 0).val := (Matrix.mul_assoc _ _ _).symm
        _ = E.val * ((F 1).val * (F 0).val) := by rw [← hE_mul_F 1, Matrix.mul_assoc]
        _ = 0 := by
          have ho : (F 1).val * (F 0).val = 0 := congrArg Subtype.val (hF_comp.ortho (by decide))
          rw [ho, Matrix.mul_zero]
    have hE'_sum : E' 0 + E' 1 = E := Subtype.ext <| by
      change E.val * (F 0).val + E.val * (F 1).val = E.val
      have hc : (F 0).val + (F 1).val = 1 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hF_comp.complete
      rw [← Matrix.mul_add, hc, Matrix.mul_one]
    have hE'_ne : ∀ r : Fin 2, E' r ≠ 0 := fun r hr0 ↦ by
      have hsub := hF_sub r
      rw [← linearSubst_mul_apply, show E.val * (F r).val = (E' r).val from rfl, hr0] at hsub
      have hz : linearSubst (0 : Matrix σ σ k) f = 0 := by
        rw [linearSubst_zero]
        change C (constantCoeff f) = 0
        rw [hf.constantCoeff_eq_zero (by omega), map_zero]
      exact hg_ne r (hsub.symm.trans hz)
    have hsplit := hprim.eq_zero_or_eq_zero_of_add (hE'_idem 0) (hE'_idem 1) hE'01 hE'10 hE'_sum
    rcases hsplit with h0 | h0
    · exact hE'_ne 0 h0
    · exact hE'_ne 1 h0

/-- **Existence of an indecomposable direct sum decomposition**: every nondegenerate degree-`d`
form `f` (`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) admits a finite direct sum decomposition
into indecomposable forms. -/
theorem exists_isDirectSumDecomp_isIndecomposableForm {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) :
    ∃ (m : ℕ) (g : Fin m → MvPolynomial σ k),
      f.IsDirectSumDecomp d g ∧ ∀ i : Fin m, (g i).IsIndecomposableForm d := by
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  let S := harrisonCenter hd hu hf
  let _ : CommRing S := harrisonCenterCommRing hd hchar hf hnd
  have _ : Module.Finite k (Matrix σ σ k) :=
    Module.Finite.of_basis (Pi.basis fun _ ↦ Pi.basisFun k σ)
  have _ : Module.Finite k S :=
    Module.Finite.of_injective S.val.toLinearMap Subtype.val_injective
  have _ : IsArtinianRing S := IsArtinianRing.of_finite k S
  obtain ⟨m, e, he_comp, he_prim⟩ :=
    TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent S
  have he_ne : ∀ i : Fin m, e i ≠ 0 := fun i ↦ (he_prim i).ne_zero
  let eqv := directSumDecompEquivCompleteOrthogonalIdempotents (Fin m) hd hchar hf hnd
  let g := eqv ⟨e, he_comp, he_ne⟩
  refine ⟨m, g.val, g.property, fun i ↦ ?_⟩
  rw [show (g.val : Fin m → MvPolynomial σ k) i = linearSubst (e i).val f from
    congrFun (coe_directSumDecompEquivCompleteOrthogonalIdempotents_apply (Fin m) hd hchar hf hnd
      ⟨e, he_comp, he_ne⟩) i]
  exact (isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent hd hchar hf hnd
    (he_comp.idem i) (he_ne i)).mpr (he_prim i)

private lemma exists_bij_of_completeOrthogonalIdempotents_primitive {S : Type*} [CommRing S]
    {A₁ A₂ : Type*} [Fintype A₁] [Fintype A₂] {e₁ : A₁ → S} {e₂ : A₂ → S}
    (hc₁ : CompleteOrthogonalIdempotents e₁) (hc₂ : CompleteOrthogonalIdempotents e₂)
    (hp₁ : ∀ a, TauCeti.IsPrimitiveIdempotent (e₁ a))
    (hp₂ : ∀ b, TauCeti.IsPrimitiveIdempotent (e₂ b)) :
    ∃ π : A₁ ≃ A₂, ∀ a, e₂ (π a) = e₁ a := by
  classical
  have hpair : ∀ a : A₁, ∃! b : A₂, e₁ a = e₂ b := by
    intro a
    have hsum : ∑ b : A₂, e₁ a * e₂ b = e₁ a := by
      rw [← Finset.mul_sum, hc₂.complete, mul_one]
    have hex : ∃ b : A₂, e₁ a * e₂ b ≠ 0 := by
      by_contra! hall
      rw [Finset.sum_eq_zero fun b _ ↦ hall b] at hsum
      exact (hp₁ a).ne_zero hsum.symm
    obtain ⟨b₀, hb₀⟩ := hex
    have hprod_idem : IsIdempotentElem (e₁ a * e₂ b₀) :=
      (hc₁.idem a).mul_of_commute (mul_comm _ _) (hc₂.idem b₀)
    have he1_eq : e₁ a * (e₁ a * e₂ b₀) = e₁ a * e₂ b₀ := by
      rw [← mul_assoc, (hc₁.idem a).eq]
    have he2_eq : e₂ b₀ * (e₁ a * e₂ b₀) = e₁ a * e₂ b₀ := by
      rw [mul_left_comm, (hc₂.idem b₀).eq]
    have h1 : e₁ a * e₂ b₀ = 0 ∨ e₁ a * e₂ b₀ = e₁ a :=
      (hp₁ a).eq_zero_or_eq hprod_idem he1_eq (by rw [mul_comm, he1_eq])
    have h2 : e₁ a * e₂ b₀ = 0 ∨ e₁ a * e₂ b₀ = e₂ b₀ :=
      (hp₂ b₀).eq_zero_or_eq hprod_idem he2_eq (by rw [mul_comm, he2_eq])
    have heq : e₁ a = e₂ b₀ := (h1.resolve_left hb₀).symm.trans (h2.resolve_left hb₀)
    refine ⟨b₀, heq, fun b hb ↦ ?_⟩
    by_contra hne
    have hmul : e₁ a * e₁ a = 0 := by
      calc e₁ a * e₁ a = e₂ b * e₂ b₀ := congrArg₂ (· * ·) hb heq
        _ = 0 := hc₂.ortho hne
    rw [(hc₁.idem a).eq] at hmul
    exact (hp₁ a).ne_zero hmul
  choose f hf_eq hf_uniq using hpair
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ hfeq
    by_contra hne
    have hmul : e₁ a₁ * e₁ a₁ = 0 := by
      calc e₁ a₁ * e₁ a₁ = e₁ a₁ * e₂ (f a₁) := by rw [hf_eq a₁]
        _ = e₁ a₁ * e₂ (f a₂) := by rw [hfeq]
        _ = e₁ a₁ * e₁ a₂ := by rw [← hf_eq a₂]
        _ = 0 := hc₁.ortho hne
    rw [(hc₁.idem a₁).eq] at hmul
    exact (hp₁ a₁).ne_zero hmul
  have hf_surj : Function.Surjective f := by
    intro b
    have hsum : ∑ a : A₁, e₁ a * e₂ b = e₂ b := by
      rw [← Finset.sum_mul, hc₁.complete, one_mul]
    have hex : ∃ a : A₁, e₁ a * e₂ b ≠ 0 := by
      by_contra! hall
      rw [Finset.sum_eq_zero fun a _ ↦ hall a] at hsum
      exact (hp₂ b).ne_zero hsum.symm
    obtain ⟨a, ha⟩ := hex
    have hprod_idem : IsIdempotentElem (e₁ a * e₂ b) :=
      (hc₁.idem a).mul_of_commute (mul_comm _ _) (hc₂.idem b)
    have he1_eq : e₁ a * (e₁ a * e₂ b) = e₁ a * e₂ b := by
      rw [← mul_assoc, (hc₁.idem a).eq]
    have he2_eq : e₂ b * (e₁ a * e₂ b) = e₁ a * e₂ b := by
      rw [mul_left_comm, (hc₂.idem b).eq]
    have h1 := (hp₁ a).eq_zero_or_eq hprod_idem he1_eq (by rw [mul_comm, he1_eq])
    have h2 := (hp₂ b).eq_zero_or_eq hprod_idem he2_eq (by rw [mul_comm, he2_eq])
    have heq : e₁ a = e₂ b := (h1.resolve_left ha).symm.trans (h2.resolve_left ha)
    exact ⟨a, (hf_uniq a b heq).symm⟩
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun a ↦ (hf_eq a).symm⟩

/-- **Uniqueness of indecomposable direct sum decompositions**: any two direct sum
decompositions of a nondegenerate degree-`d` form `f` into indecomposable summands are equal up
to a bijection of their index sets. -/
theorem directSumDecomp_unique_of_indecomposable {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) {A₁ A₂ : Type*} [Fintype A₁] [Fintype A₂]
    {g : A₁ → MvPolynomial σ k} {h : A₂ → MvPolynomial σ k}
    (hg : f.IsDirectSumDecomp d g) (hh : f.IsDirectSumDecomp d h)
    (hg_ind : ∀ a, (g a).IsIndecomposableForm d) (hh_ind : ∀ b, (h b).IsIndecomposableForm d) :
    ∃ π : A₁ ≃ A₂, ∀ a : A₁, h (π a) = g a := by
  let hu := isUnit_factorial_iff_ringChar.mpr hchar
  let _ : CommRing (harrisonCenter hd hu hf) := harrisonCenterCommRing hd hchar hf hnd
  obtain ⟨e₁, he₁_comp, he₁_ne, he₁_sub⟩ :=
    exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf hg
  obtain ⟨e₂, he₂_comp, he₂_ne, he₂_sub⟩ :=
    exists_completeOrthogonalIdempotents_of_isDirectSumDecomp hd hchar hf hh
  have hp₁ : ∀ a, TauCeti.IsPrimitiveIdempotent (e₁ a) := fun a ↦
    (isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent hd hchar hf hnd
      (he₁_comp.idem a) (he₁_ne a)).mp (by rw [he₁_sub a]; exact hg_ind a)
  have hp₂ : ∀ b, TauCeti.IsPrimitiveIdempotent (e₂ b) := fun b ↦
    (isIndecomposableForm_linearSubst_iff_isPrimitiveIdempotent hd hchar hf hnd
      (he₂_comp.idem b) (he₂_ne b)).mp (by rw [he₂_sub b]; exact hh_ind b)
  obtain ⟨π, hπ⟩ := exists_bij_of_completeOrthogonalIdempotents_primitive he₁_comp he₂_comp hp₁ hp₂
  refine ⟨π, fun a ↦ ?_⟩
  rw [← he₂_sub (π a), ← he₁_sub a, hπ a]

/-- `Fin`-indexed specialization of uniqueness of indecomposable direct sum decompositions (`s = t`
and matching up to `Equiv (Fin s) (Fin t)`). -/
theorem directSumDecomp_unique_of_indecomposable_fin {d s t : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) {g : Fin s → MvPolynomial σ k} {h : Fin t → MvPolynomial σ k}
    (hg : f.IsDirectSumDecomp d g) (hh : f.IsDirectSumDecomp d h)
    (hg_ind : ∀ i, (g i).IsIndecomposableForm d) (hh_ind : ∀ j, (h j).IsIndecomposableForm d) :
    s = t ∧ ∃ π : Fin s ≃ Fin t, ∀ i, h (π i) = g i := by
  obtain ⟨π, hπ⟩ := directSumDecomp_unique_of_indecomposable hd hchar hf hnd hg hh hg_ind hh_ind
  exact ⟨by simpa using Fintype.card_congr π, π, hπ⟩

end MvPolynomial
