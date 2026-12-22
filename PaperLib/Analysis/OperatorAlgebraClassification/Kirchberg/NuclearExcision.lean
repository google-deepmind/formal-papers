module

public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.PureStateExcision
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear

import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Nuclear Excision and Exact Intertwining Isometries for Kirchberg Algebras

Combines nuclear CPAP factorization (`IsNuclearCStarAlgebra.approx_cpap`), Choi matrix
factorization, matrix stabilization
(`isPurelyInfiniteSimple_cstarMatrix_of_isPurelyInfiniteSimple`),
and exact state excision (`exists_isometry_excise_state`) to construct exact orthogonal
intertwining isometries between unital $*$-homomorphisms `φ, ψ : A →⋆ₐ[ℂ] B` from a unital
nuclear purely infinite simple $C^*$-algebra `A` into a unital purely infinite simple
$C^*$-algebra `B`, together with sequence-algebra lifts and central orthogonal isometries.

## Main declarations
- `CStarAlgebra.Kirchberg.exists_orthogonal_isometries_intertwine`: two exact orthogonal
  isometries approximately intertwining any two unital $*$-homomorphisms `φ, ψ : A →⋆ₐ[ℂ] B`.
- `CStarAlgebra.Kirchberg.exists_approxCentral_ortho_isometries`: approximately central pairs of
  orthogonal isometries in any unital nuclear purely infinite simple $C^*$-algebra.
- `CStarAlgebra.Kirchberg.exists_seqAlg_intertwining_isometry`: exact intertwining isometry in
  `CStarSequenceAlgebra B` for unital $*$-homomorphisms from a unital Kirchberg algebra `A`.
- `CStarAlgebra.Kirchberg.exists_ortho_isometries_comm_seqIota_and_fin`: exact orthogonal
  isometries in `CStarSequenceAlgebra B` commuting with all of `seqIota B B` and any finite
  family of elements of `CStarSequenceAlgebra B`.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace CStarAlgebra.Kirchberg

section AlgebraicHelpers

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

lemma entryMat_star {k : ℕ} (r s : Fin k) (a : A) :
    star (entryMat r s a) = entryMat s r (star a) := by
  ext i j
  rw [CStarMatrix.star_apply, entryMat_apply, entryMat_apply]
  by_cases h1 : i = s <;> by_cases h2 : j = r <;> simp [h1, h2]

lemma cstarMatrix_eq_sum_entryMat {k : ℕ} (X : CStarMatrix (Fin k) (Fin k) ℂ) :
    X = ∑ i : Fin k, ∑ j : Fin k, (X i j) • entryMat i j (1 : ℂ) := by
  ext r s
  have hsum : (∑ i : Fin k, ∑ j : Fin k, (X i j) • entryMat i j (1 : ℂ)) r s =
      ∑ i : Fin k, ∑ j : Fin k, X i j * entryMat i j (1 : ℂ) r s := by
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  rw [hsum, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [entryMat_apply]
    · intro j _ hjs; simp [entryMat_apply, Ne.symm hjs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro i _ hir
    exact Finset.sum_eq_zero fun j _ ↦ by simp [entryMat_apply, Ne.symm hir]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- C*-bimodule inequality: if `star v * ψ x * v` approximates `φ x` at `1`, `a`, and `star a * a`
within `η ≥ 0`, then `‖ψ a * v - v * φ a‖ ≤ √η * (1 + ‖a‖)`. -/
lemma norm_intertwine_of_approx_star_mul (φ ψ : A →⋆ₐ[ℂ] B) (v : B) (a : A) {η : ℝ}
    (hη : 0 ≤ η) (h1 : ‖star v * v - 1‖ ≤ η) (ha : ‖star v * ψ a * v - φ a‖ ≤ η)
    (haa : ‖star v * ψ (star a * a) * v - φ (star a * a)‖ ≤ η) :
    ‖ψ a * v - v * φ a‖ ≤ Real.sqrt η * (1 + ‖a‖) := by
  let x : B := ψ a * v - v * φ a
  have hstar_a : ‖star v * ψ (star a) * v - φ (star a)‖ ≤ η := by
    have heq : star v * ψ (star a) * v - φ (star a) = star (star v * ψ a * v - φ a) := by
      simp only [star_sub, star_mul, star_star, map_star, mul_assoc]
    rw [heq, norm_star]
    exact ha
  have hid : star x * x =
      (star v * ψ (star a * a) * v - φ (star a * a)) -
      (star v * ψ (star a) * v - φ (star a)) * φ a -
      φ (star a) * (star v * ψ a * v - φ a) +
      φ (star a) * (star v * v - 1) * φ a := by
    have h1' : star x = star v * ψ (star a) - φ (star a) * star v := by
      simp only [x, star_sub, star_mul, map_star]
    rw [h1']
    simp only [x, map_mul]
    noncomm_ring
  have hφa : ‖φ a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom a
  have hφsa : ‖φ (star a)‖ ≤ ‖a‖ := by
    rw [map_star, norm_star]; exact hφa
  have hsq : ‖x‖ ^ 2 ≤ η * (1 + ‖a‖) ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hid]
    have ht1 : ‖(star v * ψ (star a * a) * v - φ (star a * a)) -
        (star v * ψ (star a) * v - φ (star a)) * φ a -
        φ (star a) * (star v * ψ a * v - φ a) +
        φ (star a) * (star v * v - 1) * φ a‖ ≤
        ‖star v * ψ (star a * a) * v - φ (star a * a)‖ +
        ‖(star v * ψ (star a) * v - φ (star a)) * φ a‖ +
        ‖φ (star a) * (star v * ψ a * v - φ a)‖ +
        ‖φ (star a) * (star v * v - 1) * φ a‖ := by
      calc _ ≤ ‖(star v * ψ (star a * a) * v - φ (star a * a)) -
                (star v * ψ (star a) * v - φ (star a)) * φ a -
                φ (star a) * (star v * ψ a * v - φ a)‖ +
                ‖φ (star a) * (star v * v - 1) * φ a‖ := norm_add_le _ _
        _ ≤ (‖(star v * ψ (star a * a) * v - φ (star a * a)) -
                (star v * ψ (star a) * v - φ (star a)) * φ a‖ +
                ‖φ (star a) * (star v * ψ a * v - φ a)‖) +
                ‖φ (star a) * (star v * v - 1) * φ a‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ _ := by
              have hsub := norm_sub_le (star v * ψ (star a * a) * v - φ (star a * a))
                ((star v * ψ (star a) * v - φ (star a)) * φ a)
              linarith
    have hb2 : ‖(star v * ψ (star a) * v - φ (star a)) * φ a‖ ≤ η * ‖a‖ :=
      (norm_mul_le _ _).trans (mul_le_mul hstar_a hφa (norm_nonneg _) hη)
    have hb3 : ‖φ (star a) * (star v * ψ a * v - φ a)‖ ≤ ‖a‖ * η :=
      (norm_mul_le _ _).trans (mul_le_mul hφsa ha (norm_nonneg _) (norm_nonneg _))
    have hb4 : ‖φ (star a) * (star v * v - 1) * φ a‖ ≤ ‖a‖ * η * ‖a‖ := by
      calc ‖φ (star a) * (star v * v - 1) * φ a‖
          ≤ ‖φ (star a) * (star v * v - 1)‖ * ‖φ a‖ := norm_mul_le _ _
        _ ≤ (‖φ (star a)‖ * ‖star v * v - 1‖) * ‖φ a‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖a‖ * η) * ‖a‖ :=
            mul_le_mul (mul_le_mul hφsa h1 (norm_nonneg _) (norm_nonneg _))
              hφa (norm_nonneg _) (mul_nonneg (norm_nonneg _) hη)
    calc _ ≤ η + η * ‖a‖ + ‖a‖ * η + ‖a‖ * η * ‖a‖ := by linarith
      _ = η * (1 + ‖a‖) ^ 2 := by ring
  have h1a : 0 ≤ 1 + ‖a‖ := by positivity
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (η * (1 + ‖a‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt η * Real.sqrt ((1 + ‖a‖) ^ 2) := Real.sqrt_mul hη _
    _ = Real.sqrt η * (1 + ‖a‖) := by rw [Real.sqrt_sq h1a]

end AlgebraicHelpers

section ChoiAndState

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Choi factorization of a completely positive map `β : M_k(ℂ) →CP A` (`k ≥ 1`). -/
lemma choi_factorization {k : ℕ} (hk : 1 ≤ k) (β : CStarMatrix (Fin k) (Fin k) ℂ →CP A) :
    ∃ D : CStarMatrix (Fin k) (Fin k) A,
      ∀ X : CStarMatrix (Fin k) (Fin k) ℂ,
        β X = ∑ l : Fin k, ∑ p : Fin k, ∑ q : Fin k, (X p q) • (star (D l p) * D l q) := by
  let z0 : Fin k := ⟨0, hk⟩
  let E : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin k) (Fin k) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ entryMat i j (1 : ℂ))
  let R : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin k) (Fin k) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.of fun r s ↦ if r = z0 then entryMat z0 s (1 : ℂ) else 0)
  have hER : E = star R * R := by
    ext i j
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single z0]
    · simp only [E, R, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        ↓reduceIte, entryMat_star, star_one, entryMat_mul_entryMat, mul_one]
    · intro l _ hlz
      simp [R, hlz]
    · intro hz; exact absurd (Finset.mem_univ z0) hz
  have hE_nn : 0 ≤ E := hER ▸ star_mul_self_nonneg R
  have hβE_nn : 0 ≤ E.map β := β.map_cstarMatrix_nonneg' k E hE_nn
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hβE_nn
  refine ⟨D, fun X ↦ ?_⟩
  have hunit (p q : Fin k) : β (entryMat p q (1 : ℂ)) = ∑ l : Fin k, star (D l p) * D l q := by
    have hEq := congrArg (fun M : CStarMatrix (Fin k) (Fin k) A ↦ M p q) hD
    change β (E p q) = (star D * D) p q at hEq
    rw [CStarMatrix.mul_apply] at hEq
    simpa only [E, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply] using hEq
  calc β X
      = β (∑ p : Fin k, ∑ q : Fin k, (X p q) • entryMat p q (1 : ℂ)) := by
          rw [← cstarMatrix_eq_sum_entryMat X]
    _ = ∑ p : Fin k, ∑ q : Fin k, (X p q) • β (entryMat p q (1 : ℂ)) := by
          simp only [map_sum, map_smul]
    _ = ∑ p : Fin k, ∑ q : Fin k, ∑ l : Fin k, (X p q) • (star (D l p) * D l q) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hunit p q, Finset.smul_sum]
    _ = ∑ l : Fin k, ∑ p : Fin k, ∑ q : Fin k, (X p q) • (star (D l p) * D l q) := by
          trans (∑ p : Fin k, ∑ l : Fin k, ∑ q : Fin k, (X p q) • (star (D l p) * D l q))
          · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
          · exact Finset.sum_comm

/-- Given a nonzero completely positive map `α : A →CP M_k(ℂ)` with `α 1 ≠ 0` (`k ≥ 1`), builds
a state `σ` on `M_k(A)` and positive scalar `c_lam > 0` such that
`(c_lam : ℂ) * σ (entryMat p q a) = (α a) p q` for all `p, q : Fin k` and `a : A`. -/
lemma exists_state_for_cp_to_matrix {k : ℕ} (hk : 1 ≤ k)
    (α : A →CP CStarMatrix (Fin k) (Fin k) ℂ) (hα1_ne : α 1 ≠ 0) :
    ∃ (c_lam : ℝ) (σ : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ),
      0 < c_lam ∧ σ 1 = 1 ∧
      ∀ (p q : Fin k) (a : A), (c_lam : ℂ) * σ (entryMat p q a) = (α a) p q := by
  let z0 : Fin k := ⟨0, hk⟩
  let f0 : CStarMatrix (Fin k) (Fin k) A →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ ∑ i : Fin k, ∑ j : Fin k, (α (X i j)) i j
      map_add' := fun X Y ↦ by
        simp only [CStarMatrix.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [CStarMatrix.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum] }
  have hf0_nonneg : ∀ X : CStarMatrix (Fin k) (Fin k) A, 0 ≤ X → 0 ≤ f0 X := by
    intro X hX
    have hmap : 0 ≤ X.map α := α.map_cstarMatrix_nonneg' k X hX
    have hquad := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hmap
      (fun j : Fin k ↦ entryMat j z0 (1 : ℂ))
    have hsum_eq : (∑ i : Fin k, ∑ j : Fin k,
        star (entryMat i z0 (1 : ℂ)) * (X.map α i j) * entryMat j z0 (1 : ℂ)) =
        entryMat z0 z0 (f0 X) := by
      have hterm (i j : Fin k) :
          star (entryMat i z0 (1 : ℂ)) * (X.map α i j) * entryMat j z0 (1 : ℂ) =
          entryMat z0 z0 ((α (X i j)) i j) := by
        rw [entryMat_star, star_one]
        exact entryMat_mul_mat_mul_entryMat z0 i j z0 (α (X i j))
      simp_rw [hterm]
      ext r s
      have heval : (∑ i : Fin k, ∑ j : Fin k, entryMat z0 z0 ((α (X i j)) i j)) r s =
          ∑ i : Fin k, ∑ j : Fin k, entryMat z0 z0 ((α (X i j)) i j) r s := by
        simp only [CStarMatrix.sum_apply]
      rw [heval, entryMat_apply]
      by_cases hrs : r = z0 ∧ s = z0
      · simp only [hrs, and_self, ↓reduceIte, entryMat_apply]; rfl
      · simp [entryMat_apply, hrs]
    rw [hsum_eq] at hquad
    have hquad0 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hquad
      (fun r : Fin k ↦ if r = z0 then (1 : ℂ) else 0)
    have hcollapse : (∑ i : Fin k, ∑ j : Fin k,
        star (if i = z0 then (1 : ℂ) else 0) * entryMat z0 z0 (f0 X) i j *
          (if j = z0 then (1 : ℂ) else 0)) = f0 X := by
      rw [Finset.sum_eq_single z0]
      · rw [Finset.sum_eq_single z0]
        · simp [entryMat_apply]
        · intro j _ hj; simp [hj]
        · intro hz; exact absurd (Finset.mem_univ z0) hz
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · intro hz; exact absurd (Finset.mem_univ z0) hz
    rwa [hcollapse] at hquad0
  have hα1_nn : 0 ≤ α 1 := by
    let M1 : CStarMatrix (Fin 1) (Fin 1) A := 1
    have hm_nn : 0 ≤ M1.map α := α.map_cstarMatrix_nonneg' 1 M1 zero_le_one
    have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hm_nn
      (fun _ : Fin 1 ↦ (1 : CStarMatrix (Fin k) (Fin k) ℂ))
    have hM100 : M1 0 0 = 1 := by simp [M1]
    have heq : (∑ i : Fin 1, ∑ j : Fin 1,
        star (1 : CStarMatrix (Fin k) (Fin k) ℂ) * (M1.map α i j) * 1) = α 1 := by
      simp [Finset.univ_unique, hM100]
    rwa [heq] at hq
  have hf0_1 : f0 1 = ∑ i : Fin k, (α 1) i i := by
    change ∑ i : Fin k, ∑ j : Fin k, (α ((1 : CStarMatrix (Fin k) (Fin k) A) i j)) i j = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hf0_1_nn : 0 ≤ f0 1 := hf0_nonneg 1 zero_le_one
  have hf0_1_im : (f0 1).im = 0 := (Complex.nonneg_iff.mp hf0_1_nn).2.symm
  have hdiag_nn (i : Fin k) : 0 ≤ (α 1) i i := by
    obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hα1_nn
    rw [hQ, CStarMatrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ by rw [CStarMatrix.star_apply]; exact star_mul_self_nonneg _
  obtain ⟨i₀, hi₀_nn, hi₀_ne⟩ := exists_diag_nonneg_ne_zero hα1_nn hα1_ne
  have hi₀_re_pos : 0 < ((α 1) i₀ i₀).re := by
    have hpair := Complex.nonneg_iff.mp hi₀_nn
    rcases eq_or_lt_of_le hpair.1 with hre0 | hpos
    · exact absurd (Complex.ext hre0.symm hpair.2.symm) hi₀_ne
    · exact hpos
  let c_lam : ℝ := (f0 1).re
  have hc_pos : 0 < c_lam := by
    change 0 < (f0 1).re
    rw [hf0_1, Complex.re_sum]
    have hle : ((α 1) i₀ i₀).re ≤ ∑ i : Fin k, ((α 1) i i).re :=
      Finset.single_le_sum (fun i _ ↦ (Complex.nonneg_iff.mp (hdiag_nn i)).1) (Finset.mem_univ i₀)
    linarith
  have hf0_1_eq : f0 1 = (c_lam : ℂ) := Complex.ext rfl hf0_1_im
  let σ : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ :=
    { toFun := fun X ↦ ((c_lam⁻¹ : ℝ) : ℂ) * f0 X
      map_add' := fun X Y ↦ by rw [map_add, mul_add]
      map_smul' := fun c X ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring
      monotone' := fun X Y hXY ↦ by
        have hdiff : 0 ≤ f0 (Y - X) := hf0_nonneg (Y - X) (sub_nonneg.mpr hXY)
        have hpair := Complex.nonneg_iff.mp hdiff
        have hsub : 0 ≤ ((c_lam⁻¹ : ℝ) : ℂ) * f0 Y - ((c_lam⁻¹ : ℝ) : ℂ) * f0 X := by
          rw [← mul_sub, ← map_sub, Complex.nonneg_iff]
          refine ⟨?_, ?_⟩
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_nonneg (inv_nonneg.mpr hc_pos.le) hpair.1
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              ← hpair.2, mul_zero]
        exact sub_nonneg.mp hsub }
  refine ⟨c_lam, σ, hc_pos, ?_, fun p q a ↦ ?_⟩
  · change ((c_lam⁻¹ : ℝ) : ℂ) * f0 1 = 1
    rw [hf0_1_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]
  · change (c_lam : ℂ) * (((c_lam⁻¹ : ℝ) : ℂ) * f0 (entryMat p q a)) = (α a) p q
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
    change ∑ i : Fin k, ∑ j : Fin k, (α (entryMat p q a i j)) i j = (α a) p q
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp [entryMat_apply]
      · intro j _ hjq; simp [entryMat_apply, hjq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro i _ hip
      exact Finset.sum_eq_zero fun j _ ↦ by simp [entryMat_apply, hip]
    · intro hp; exact absurd (Finset.mem_univ p) hp

end ChoiAndState

section IntertwiningIsometries

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Near-isometric orthogonal intertwiners from nuclear CPAP + Choi factorization + state
excision on `M_k(A)`. -/
private lemma exists_approx_ortho_isometries_intertwine
    (hA_nuc : IsNuclearCStarAlgebra A) (hA_pi : IsPurelyInfiniteSimple A)
    (hB_pi : IsPurelyInfiniteSimple B) (φ ψ : A →⋆ₐ[ℂ] B)
    (F₁ : Finset A) (h1F₁ : (1 : A) ∈ F₁) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ v₁ v₂ : B,
      (∀ x ∈ F₁, ‖star v₁ * ψ x * v₁ - φ x‖ < δ) ∧
      (∀ x ∈ F₁, ‖star v₂ * ψ x * v₂ - φ x‖ < δ) ∧
      ‖star v₁ * v₂‖ < δ := by
  classical
  have _ : Nontrivial A := hA_pi.1.1
  obtain ⟨k, α, β, _, _, hcpap⟩ := hA_nuc.approx_cpap F₁ (half_pos hδ)
  have hα1_ne : α 1 ≠ 0 := by
    intro h0
    have hlt := hcpap 1 h1F₁
    rw [h0, map_zero, zero_sub, norm_neg, norm_one] at hlt
    linarith
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact hα1_ne (CStarMatrix.ext fun i _ ↦ i.elim0)
  let z0 : Fin k := ⟨0, hk⟩
  obtain ⟨D, hD⟩ := choi_factorization hk β
  obtain ⟨c_lam, σ, hc_pos, hσ1, hσ_entry⟩ := exists_state_for_cp_to_matrix hk α hα1_ne
  let MD : ℝ := 1 + ∑ l : Fin k, ∑ p : Fin k, ‖D l p‖
  have hsumD_nn : 0 ≤ ∑ l : Fin k, ∑ p : Fin k, ‖D l p‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hMD_pos : 0 < MD := by linarith
  let η : ℝ := δ / (2 * MD ^ 2 * c_lam)
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  let G : Finset (CStarMatrix (Fin k) (Fin k) A) :=
    (Finset.univ ×ˢ Finset.univ ×ˢ F₁).image
      (fun t : Fin k × Fin k × A ↦ entryMat t.1 t.2.1 t.2.2)
  have hMk_pi : IsPurelyInfiniteSimple (CStarMatrix (Fin k) (Fin k) A) :=
    isPurelyInfiniteSimple_cstarMatrix_of_isPurelyInfiniteSimple hA_pi hk
  obtain ⟨W, _, hW_exc⟩ := exists_isometry_excise_state hMk_pi σ hσ1 G hη_pos
  let w : Fin k → A := fun p ↦ Real.sqrt c_lam • W p z0
  have hw_exc (p q : Fin k) (x : A) (hx : x ∈ F₁) :
      ‖star (w p) * x * w q - ((α x) p q) • (1 : A)‖ < c_lam * η := by
    have hmem : entryMat p q x ∈ G :=
      Finset.mem_image.mpr ⟨(p, q, x), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩⟩, rfl⟩
    have hmat_lt := hW_exc (entryMat p q x) hmem
    have hentry_eq : (star W * entryMat p q x * W - σ (entryMat p q x) • 1) z0 z0 =
        star (W p z0) * x * W q z0 - σ (entryMat p q x) • (1 : A) := by
      rw [CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply]
      simp only [↓reduceIte, CStarMatrix.mul_apply]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp [CStarMatrix.star_apply, entryMat_apply]
        · intro i _ hip; simp [entryMat_apply, hip]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · intro j _ hjq
        have hzero : ∑ i : Fin k, (star W) z0 i * entryMat p q x i j = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [entryMat_apply, hjq]
        rw [hzero, zero_mul]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    have h00_lt : ‖star (W p z0) * x * W q z0 - σ (entryMat p q x) • (1 : A)‖ < η := by
      rw [← hentry_eq]
      exact (CStarMatrix.norm_entry_le_norm (i := z0) (j := z0)).trans_lt hmat_lt
    have hscale : star (w p) * x * w q - ((α x) p q) • (1 : A) =
        c_lam • (star (W p z0) * x * W q z0 - σ (entryMat p q x) • (1 : A)) := by
      rw [smul_sub]
      congr 1
      · simp only [w, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
          Real.mul_self_sqrt hc_pos.le]
      · rw [← Complex.coe_smul, smul_smul, hσ_entry p q x]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_lt_mul_of_pos_left h00_lt hc_pos
  obtain ⟨t, ht⟩ := exists_orthogonal_isometries hB_pi (2 * k)
  let t₁ : Fin k → B := fun l ↦ t ⟨l.val, by omega⟩
  let t₂ : Fin k → B := fun l ↦ t ⟨k + l.val, by omega⟩
  have ht₁_orth (l m : Fin k) : star (t₁ l) * t₁ m = if l = m then 1 else 0 := by
    dsimp only [t₁]
    rw [ht ⟨l.val, by omega⟩ ⟨m.val, by omega⟩]
    by_cases hlm : l = m
    · subst hlm; simp
    · have hne : (⟨l.val, by omega⟩ : Fin (2 * k)) ≠ ⟨m.val, by omega⟩ := fun h ↦ by
        have hv : l.val = m.val := congrArg (fun x : Fin (2 * k) ↦ x.val) h
        exact hlm (Fin.ext hv)
      simp [hlm, hne]
  have ht₂_orth (l m : Fin k) : star (t₂ l) * t₂ m = if l = m then 1 else 0 := by
    dsimp only [t₂]
    rw [ht ⟨k + l.val, by omega⟩ ⟨k + m.val, by omega⟩]
    by_cases hlm : l = m
    · subst hlm; simp
    · have hne : (⟨k + l.val, by omega⟩ : Fin (2 * k)) ≠ ⟨k + m.val, by omega⟩ := fun h ↦ by
        have hv : k + l.val = k + m.val := congrArg (fun x : Fin (2 * k) ↦ x.val) h
        exact hlm (Fin.ext (by omega))
      simp [hlm, hne]
  have ht₁₂_orth (l m : Fin k) : star (t₁ l) * t₂ m = 0 := by
    dsimp only [t₁, t₂]
    rw [ht ⟨l.val, by omega⟩ ⟨k + m.val, by omega⟩]
    have hne : (⟨l.val, by omega⟩ : Fin (2 * k)) ≠ ⟨k + m.val, by omega⟩ := fun h ↦ by
      have hv : l.val = k + m.val := congrArg (fun x : Fin (2 * k) ↦ x.val) h
      omega
    simp [hne]
  let v₁ : B := ∑ l : Fin k, ∑ p : Fin k, ψ (w p) * t₁ l * φ (D l p)
  let v₂ : B := ∑ l : Fin k, ∑ p : Fin k, ψ (w p) * t₂ l * φ (D l p)
  let Err : A → Fin k → Fin k → B := fun x p q ↦
    ψ (star (w p) * x * w q) - ((α x) p q) • (1 : B)
  have hErr_lt (x : A) (hx : x ∈ F₁) (p q : Fin k) : ‖Err x p q‖ < c_lam * η := by
    have heq : Err x p q = ψ (star (w p) * x * w q - ((α x) p q) • (1 : A)) := by
      simp only [Err, map_sub, map_smul, map_one]
    rw [heq]
    exact (NonUnitalStarAlgHom.norm_apply_le ψ.toNonUnitalStarAlgHom _).trans_lt
      (hw_exc p q x hx)
  have hquad_bound (s₁ s₂ : Fin k → B)
      (hs₁ : ∀ l, ‖s₁ l‖ ≤ 1) (hs₂ : ∀ l, ‖s₂ l‖ ≤ 1) (x : A) (hx : x ∈ F₁) :
      ‖∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
          star (φ (D l p)) * star (s₁ l) * Err x p q * s₂ m * φ (D m q)‖ < δ / 2 := by
    have hterm_le (l p m q : Fin k) :
        ‖star (φ (D l p)) * star (s₁ l) * Err x p q * s₂ m * φ (D m q)‖ ≤
          ‖D l p‖ * (c_lam * η) * ‖D m q‖ := by
      have h1 : ‖star (φ (D l p))‖ ≤ ‖D l p‖ := by
        rw [norm_star]; exact NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _
      have h2 : ‖star (s₁ l)‖ ≤ 1 := by rw [norm_star]; exact hs₁ l
      have h3 : ‖Err x p q‖ ≤ c_lam * η := (hErr_lt x hx p q).le
      have h4 : ‖s₂ m‖ ≤ 1 := hs₂ m
      have h5 : ‖φ (D m q)‖ ≤ ‖D m q‖ :=
        NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _
      have ha1 : ‖star (φ (D l p)) * star (s₁ l)‖ ≤ ‖D l p‖ := by
        calc ‖star (φ (D l p)) * star (s₁ l)‖ ≤ ‖star (φ (D l p))‖ * ‖star (s₁ l)‖ :=
              norm_mul_le _ _
          _ ≤ ‖D l p‖ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
          _ = ‖D l p‖ := mul_one _
      have ha2 : ‖star (φ (D l p)) * star (s₁ l) * Err x p q‖ ≤ ‖D l p‖ * (c_lam * η) :=
        (norm_mul_le _ _).trans (mul_le_mul ha1 h3 (norm_nonneg _) (norm_nonneg _))
      have ha3 : ‖star (φ (D l p)) * star (s₁ l) * Err x p q * s₂ m‖ ≤
          ‖D l p‖ * (c_lam * η) := by
        calc _ ≤ ‖star (φ (D l p)) * star (s₁ l) * Err x p q‖ * ‖s₂ m‖ := norm_mul_le _ _
          _ ≤ (‖D l p‖ * (c_lam * η)) * 1 := mul_le_mul ha2 h4 (norm_nonneg _) (by positivity)
          _ = ‖D l p‖ * (c_lam * η) := mul_one _
      exact (norm_mul_le _ _).trans (mul_le_mul ha3 h5 (norm_nonneg _) (by positivity))
    have hnorm_sum :
        ‖∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
            star (φ (D l p)) * star (s₁ l) * Err x p q * s₂ m * φ (D m q)‖ ≤
          ∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
            ‖D l p‖ * (c_lam * η) * ‖D m q‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ hterm_le l p m q)
    have hfact :
        (∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
          ‖D l p‖ * (c_lam * η) * ‖D m q‖) =
        (c_lam * η) * (∑ l : Fin k, ∑ p : Fin k, ‖D l p‖) ^ 2 := by
      have hinner (l p : Fin k) :
          (∑ m : Fin k, ∑ q : Fin k, ‖D l p‖ * (c_lam * η) * ‖D m q‖) =
          (‖D l p‖ * (c_lam * η)) * (∑ m : Fin k, ∑ q : Fin k, ‖D m q‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
      simp_rw [hinner]
      have houter :
          (∑ l : Fin k, ∑ p : Fin k,
            (‖D l p‖ * (c_lam * η)) * (∑ m : Fin k, ∑ q : Fin k, ‖D m q‖)) =
          (c_lam * η) * (∑ l : Fin k, ∑ p : Fin k, ‖D l p‖) *
            (∑ m : Fin k, ∑ q : Fin k, ‖D m q‖) := by
        set S : ℝ := ∑ m : Fin k, ∑ q : Fin k, ‖D m q‖
        calc ∑ l : Fin k, ∑ p : Fin k, (‖D l p‖ * (c_lam * η)) * S
            = ∑ l : Fin k, (∑ p : Fin k, ‖D l p‖ * (c_lam * η)) * S :=
                Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
          _ = (∑ l : Fin k, ∑ p : Fin k, ‖D l p‖ * (c_lam * η)) * S :=
                (Finset.sum_mul _ _ _).symm
          _ = ((c_lam * η) * ∑ l : Fin k, ∑ p : Fin k, ‖D l p‖) * S := by
                congr 1; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [houter, sq, mul_assoc]
    have hlt_sq : (∑ l : Fin k, ∑ p : Fin k, ‖D l p‖) ^ 2 < MD ^ 2 := by
      have hlt : ∑ l : Fin k, ∑ p : Fin k, ‖D l p‖ < MD := by dsimp [MD]; linarith
      nlinarith
    have hprod_eq : (c_lam * η) * MD ^ 2 = δ / 2 := by
      dsimp only [η]; field_simp [hMD_pos.ne', hc_pos.ne']
    calc _ ≤ (c_lam * η) * (∑ l : Fin k, ∑ p : Fin k, ‖D l p‖) ^ 2 := hfact ▸ hnorm_sum
      _ < (c_lam * η) * MD ^ 2 := mul_lt_mul_of_pos_left hlt_sq (mul_pos hc_pos hη_pos)
      _ = δ / 2 := hprod_eq
  have hdiag_approx (s : Fin k → B)
      (hs_orth : ∀ l m : Fin k, star (s l) * s m = if l = m then 1 else 0) :
      let v : B := ∑ l : Fin k, ∑ p : Fin k, ψ (w p) * s l * φ (D l p)
      ∀ x ∈ F₁, ‖star v * ψ x * v - φ x‖ < δ := by
    intro v x hx
    have hs_norm (l : Fin k) : ‖s l‖ ≤ 1 := norm_le_one_of_isometry (by simpa using hs_orth l l)
    have hexpand : star v * ψ x * v =
        ∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
          star (φ (D l p)) * star (s l) * ψ (star (w p) * x * w q) * s m * φ (D m q) := by
      dsimp only [v]
      simp only [star_sum]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [star_mul, map_mul, map_star, mul_assoc]
    have hmain_eq : φ (β (α x)) =
        ∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
          star (φ (D l p)) * star (s l) * (((α x) p q) • (1 : B)) * s m * φ (D m q) := by
      rw [hD (α x)]
      simp only [map_sum, map_smul, map_mul, map_star]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single l]
      · simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
        have hl : star (s l) * s l = 1 := by simpa using hs_orth l l
        congr 1
        calc star (φ (D l p)) * φ (D l q)
            = star (φ (D l p)) * 1 * φ (D l q) := by rw [mul_one]
          _ = star (φ (D l p)) * (star (s l) * s l) * φ (D l q) := by rw [hl]
          _ = star (φ (D l p)) * star (s l) * s l * φ (D l q) := by simp only [mul_assoc]
      · intro m _ hml
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
        have h0 : star (s l) * s m = 0 := by simpa [Ne.symm hml] using hs_orth l m
        calc ((α x) p q) • (star (φ (D l p)) * star (s l) * s m * φ (D m q))
            = ((α x) p q) • (star (φ (D l p)) * (star (s l) * s m) * φ (D m q)) := by
                simp only [mul_assoc]
          _ = 0 := by rw [h0, mul_zero, zero_mul, smul_zero]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hdiff_eq : star v * ψ x * v - φ (β (α x)) =
        ∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
          star (φ (D l p)) * star (s l) * Err x p q * s m * φ (D m q) := by
      rw [hexpand, hmain_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [Err]
      noncomm_ring
    have h1 : ‖star v * ψ x * v - φ (β (α x))‖ < δ / 2 := by
      rw [hdiff_eq]; exact hquad_bound s s hs_norm hs_norm x hx
    have h2 : ‖φ (β (α x)) - φ x‖ < δ / 2 := by
      rw [← map_sub]
      exact (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom _).trans_lt (hcpap x hx)
    have hsplit : star v * ψ x * v - φ x =
        (star v * ψ x * v - φ (β (α x))) + (φ (β (α x)) - φ x) := by abel
    rw [hsplit]
    calc _ ≤ ‖star v * ψ x * v - φ (β (α x))‖ + ‖φ (β (α x)) - φ x‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  refine ⟨v₁, v₂, hdiag_approx t₁ ht₁_orth, hdiag_approx t₂ ht₂_orth, ?_⟩
  have hcross_eq : star v₁ * v₂ =
      ∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
        star (φ (D l p)) * star (t₁ l) * Err 1 p q * t₂ m * φ (D m q) := by
    have h1 : star v₁ * v₂ =
        ∑ l : Fin k, ∑ p : Fin k, ∑ m : Fin k, ∑ q : Fin k,
          star (φ (D l p)) * star (t₁ l) * ψ (star (w p) * 1 * w q) * t₂ m * φ (D m q) := by
      dsimp only [v₁, v₂]
      simp only [star_sum]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [star_mul, mul_one, map_mul, map_star, mul_assoc]
    rw [h1]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [Err]
    have h0 : star (φ (D l p)) * star (t₁ l) * (((α 1) p q) • (1 : B)) * t₂ m * φ (D m q) = 0 := by
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
      calc ((α 1) p q) • (star (φ (D l p)) * star (t₁ l) * t₂ m * φ (D m q))
          = ((α 1) p q) • (star (φ (D l p)) * (star (t₁ l) * t₂ m) * φ (D m q)) := by
              simp only [mul_assoc]
        _ = 0 := by rw [ht₁₂_orth l m, mul_zero, zero_mul, smul_zero]
    have hsub : star (φ (D l p)) * star (t₁ l) *
        (ψ (star (w p) * 1 * w q) - ((α 1) p q) • (1 : B)) * t₂ m * φ (D m q) =
        star (φ (D l p)) * star (t₁ l) * ψ (star (w p) * 1 * w q) * t₂ m * φ (D m q) -
        star (φ (D l p)) * star (t₁ l) * (((α 1) p q) • (1 : B)) * t₂ m * φ (D m q) := by
      noncomm_ring
    rw [hsub, h0, sub_zero]
  rw [hcross_eq]
  have ht₁_n (l : Fin k) : ‖t₁ l‖ ≤ 1 := norm_le_one_of_isometry (by simpa using ht₁_orth l l)
  have ht₂_n (l : Fin k) : ‖t₂ l‖ ≤ 1 := norm_le_one_of_isometry (by simpa using ht₂_orth l l)
  have hlt := hquad_bound t₁ t₂ ht₁_n ht₂_n 1 h1F₁
  linarith

omit [PartialOrder B] [StarOrderedRing B] in
/-- Two-step Gram–Schmidt polar orthogonalization turning near-orthogonal near-isometries
`v₁, v₂` into exact orthogonal isometries `s₁, s₂` close to `v₁, v₂`. -/
private lemma gram_schmidt_ortho_isometries {v₁ v₂ : B} {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ 1 / 40) (hv₁ : ‖star v₁ * v₁ - 1‖ < δ) (hv₂ : ‖star v₂ * v₂ - 1‖ < δ)
    (hv₁₂ : ‖star v₁ * v₂‖ < δ) :
    ∃ s₁ s₂ : B, star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ star s₁ * s₂ = 0 ∧
      ‖s₁ - v₁‖ ≤ 4 * δ ∧ ‖s₂ - v₂‖ ≤ 69 * δ := by
  have hnorm1 : ‖(1 : B)‖ ≤ 1 := norm_le_one_of_isometry (by simp)
  have hv₁_norm : ‖v₁‖ ≤ 2 := by
    have hsq : ‖v₁‖ ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      have htri : ‖star v₁ * v₁‖ ≤ ‖star v₁ * v₁ - 1‖ + ‖(1 : B)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (star v₁ * v₁ - 1) 1
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hv₂_norm : ‖v₂‖ ≤ 2 := by
    have hsq : ‖v₂‖ ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      have htri : ‖star v₂ * v₂‖ ≤ ‖star v₂ * v₂ - 1‖ + ‖(1 : B)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (star v₂ * v₂ - 1) 1
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hv₁_half : ‖star v₁ * v₁ - 1‖ < 1 / 2 := by linarith
  let s₁ : B := polarIsometry v₁
  have hs₁ : star s₁ * s₁ = 1 := star_polarIsometry_mul_self hv₁_half
  have hs₁_norm : ‖s₁‖ ≤ 1 := norm_le_one_of_isometry hs₁
  have hs₁_close : ‖s₁ - v₁‖ ≤ 4 * δ := by
    calc ‖s₁ - v₁‖ ≤ 2 * ‖v₁‖ * ‖star v₁ * v₁ - 1‖ := norm_polarIsometry_sub_le hv₁_half
      _ ≤ 2 * 2 * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv₁_norm zero_le_two) hv₁.le (norm_nonneg _)
            (by positivity)
      _ = 4 * δ := by ring
  let c : B := star s₁ * v₂
  have hc_le : ‖c‖ ≤ 9 * δ := by
    have hsplit : c = star (s₁ - v₁) * v₂ + star v₁ * v₂ := by
      dsimp only [c]; rw [star_sub, sub_mul, sub_add_cancel]
    rw [hsplit]
    calc ‖star (s₁ - v₁) * v₂ + star v₁ * v₂‖
        ≤ ‖star (s₁ - v₁) * v₂‖ + ‖star v₁ * v₂‖ := norm_add_le _ _
      _ ≤ ‖star (s₁ - v₁)‖ * ‖v₂‖ + δ := add_le_add (norm_mul_le _ _) hv₁₂.le
      _ = ‖s₁ - v₁‖ * ‖v₂‖ + δ := by rw [norm_star]
      _ ≤ (4 * δ) * 2 + δ :=
          add_le_add (mul_le_mul hs₁_close hv₂_norm (norm_nonneg _) (by positivity)) le_rfl
      _ = 9 * δ := by ring
  let v₂' : B := v₂ - s₁ * c
  have hs₁_v₂' : star s₁ * v₂' = 0 := by
    dsimp only [v₂', c]
    rw [mul_sub, ← mul_assoc, hs₁, one_mul, sub_self]
  have hv₂'_diff : ‖v₂' - v₂‖ ≤ 9 * δ := by
    have heq : v₂' - v₂ = -(s₁ * c) := by dsimp only [v₂']; abel
    rw [heq, norm_neg]
    calc ‖s₁ * c‖ ≤ ‖s₁‖ * ‖c‖ := norm_mul_le _ _
      _ ≤ 1 * (9 * δ) := mul_le_mul hs₁_norm hc_le (norm_nonneg _) zero_le_one
      _ = 9 * δ := one_mul _
  have hv₂'_norm : ‖v₂'‖ ≤ 3 := by
    have htri : ‖v₂'‖ ≤ ‖v₂' - v₂‖ + ‖v₂‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v₂' - v₂) v₂
    linarith
  have hv₂'_iso : ‖star v₂' * v₂' - 1‖ ≤ 10 * δ := by
    have hpyth : star v₂' * v₂' = star v₂ * v₂ - star c * c := by
      have hcstar : star v₂ * s₁ = star c := by dsimp only [c]; simp [star_mul]
      dsimp only [v₂']
      calc star (v₂ - s₁ * c) * (v₂ - s₁ * c)
          = (star v₂ - star c * star s₁) * (v₂ - s₁ * c) := by rw [star_sub, star_mul]
        _ = star v₂ * v₂ - star v₂ * (s₁ * c) - star c * (star s₁ * v₂) +
              star c * ((star s₁ * s₁) * c) := by noncomm_ring
        _ = star v₂ * v₂ - (star v₂ * s₁) * c - star c * c + star c * c := by
              rw [hs₁, one_mul, mul_assoc]
        _ = star v₂ * v₂ - star c * c := by rw [hcstar]; abel
    rw [hpyth]
    have hrew : star v₂ * v₂ - star c * c - 1 = (star v₂ * v₂ - 1) - star c * c := by abel
    rw [hrew]
    have hcc : ‖star c * c‖ ≤ 9 * δ := by
      rw [CStarRing.norm_star_mul_self]
      have h9 : 9 * δ ≤ 1 := by linarith
      calc ‖c‖ * ‖c‖ ≤ (9 * δ) * (9 * δ) :=
            mul_le_mul hc_le hc_le (norm_nonneg _) (by positivity)
        _ ≤ (9 * δ) * 1 := mul_le_mul_of_nonneg_left h9 (by positivity)
        _ = 9 * δ := mul_one _
    calc ‖(star v₂ * v₂ - 1) - star c * c‖
        ≤ ‖star v₂ * v₂ - 1‖ + ‖star c * c‖ := norm_sub_le _ _
      _ ≤ δ + 9 * δ := add_le_add hv₂.le hcc
      _ = 10 * δ := by ring
  have hv₂'_half : ‖star v₂' * v₂' - 1‖ < 1 / 2 := by linarith
  let s₂ : B := polarIsometry v₂'
  have hs₂ : star s₂ * s₂ = 1 := star_polarIsometry_mul_self hv₂'_half
  have hs₁₂ : star s₁ * s₂ = 0 := by
    change star s₁ * (v₂' * polarInvSqrt (star v₂' * v₂')) = 0
    rw [← mul_assoc, hs₁_v₂', zero_mul]
  have hs₂_close : ‖s₂ - v₂‖ ≤ 69 * δ := by
    have h1 : ‖s₂ - v₂'‖ ≤ 60 * δ := by
      calc ‖s₂ - v₂'‖ ≤ 2 * ‖v₂'‖ * ‖star v₂' * v₂' - 1‖ := norm_polarIsometry_sub_le hv₂'_half
        _ ≤ 2 * 3 * (10 * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv₂'_norm zero_le_two) hv₂'_iso (norm_nonneg _)
              (by positivity)
        _ = 60 * δ := by ring
    have hsplit : s₂ - v₂ = (s₂ - v₂') + (v₂' - v₂) := by abel
    rw [hsplit]
    calc ‖(s₂ - v₂') + (v₂' - v₂)‖ ≤ ‖s₂ - v₂'‖ + ‖v₂' - v₂‖ := norm_add_le _ _
      _ ≤ 60 * δ + 9 * δ := add_le_add h1 hv₂'_diff
      _ = 69 * δ := by ring
  exact ⟨s₁, s₂, hs₁, hs₂, hs₁₂, hs₁_close, hs₂_close⟩

/-- **Nuclear Purely Infinite Intertwining**: For any two unital $*$-homomorphisms
`φ, ψ : A →⋆ₐ[ℂ] B` from a unital nuclear purely infinite simple $C^*$-algebra `A` into a unital
purely infinite simple $C^*$-algebra `B`, any finite subset `F ⊆ A`, and any `ε > 0`, there exist
two exact orthogonal isometries `s₁, s₂ ∈ B` intertwining `φ` and `ψ` within `ε` on `F`. -/
theorem exists_orthogonal_isometries_intertwine
    (hA_nuc : IsNuclearCStarAlgebra A) (hA_pi : IsPurelyInfiniteSimple A)
    (hB_pi : IsPurelyInfiniteSimple B) (φ ψ : A →⋆ₐ[ℂ] B)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁ s₂ : B, star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ star s₁ * s₂ = 0 ∧
      ∀ a ∈ F, ‖ψ a * s₁ - s₁ * φ a‖ < ε ∧ ‖ψ a * s₂ - s₂ * φ a‖ < ε := by
  classical
  let F₁ : Finset A := insert 1 (F ∪ F.image fun a ↦ star a * a)
  have h1F₁ : (1 : A) ∈ F₁ := Finset.mem_insert_self 1 _
  let M : ℝ := 2 + ∑ a ∈ F, ‖a‖
  have hM_ge : 2 ≤ M := by
    have : 0 ≤ ∑ a ∈ F, ‖a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hM_pos : 0 < M := by linarith
  have h1a_le (a : A) (ha : a ∈ F) : 1 + ‖a‖ ≤ M := by
    have hle : ‖a‖ ≤ ∑ x ∈ F, ‖x‖ :=
      Finset.single_le_sum (f := fun x : A ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) ha
    linarith
  let δ : ℝ := min (1 / 40) ((ε / (200 * M)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hε (by positivity)))
  have hδ_le40 : δ ≤ 1 / 40 := min_le_left _ _
  have hδ_le1 : δ ≤ 1 := by linarith
  have hsqrt_δ : Real.sqrt δ ≤ ε / (200 * M) := by
    have h1 : δ ≤ (ε / (200 * M)) ^ 2 := min_le_right _ _
    calc Real.sqrt δ ≤ Real.sqrt ((ε / (200 * M)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ε / (200 * M) := Real.sqrt_sq (by positivity)
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    have hsq : δ ^ 2 ≤ δ := by nlinarith
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_pos.le).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsq
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₁₂⟩ :=
    exists_approx_ortho_isometries_intertwine hA_nuc hA_pi hB_pi φ ψ F₁ h1F₁ hδ_pos hδ_le1
  have hv₁_1 : ‖star v₁ * v₁ - 1‖ < δ := by
    simpa only [map_one, mul_one] using hv₁ 1 h1F₁
  have hv₂_1 : ‖star v₂ * v₂ - 1‖ < δ := by
    simpa only [map_one, mul_one] using hv₂ 1 h1F₁
  obtain ⟨s₁, s₂, hs₁, hs₂, hs₁₂, hs₁_close, hs₂_close⟩ :=
    gram_schmidt_ortho_isometries hδ_pos hδ_le40 hv₁_1 hv₂_1 hv₁₂
  refine ⟨s₁, s₂, hs₁, hs₂, hs₁₂, fun a ha ↦ ?_⟩
  have haF₁ : a ∈ F₁ := Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
  have haaF₁ : star a * a ∈ F₁ :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have hstep (s v : B) (hv : ∀ x ∈ F₁, ‖star v * ψ x * v - φ x‖ < δ) (hsv : ‖s - v‖ ≤ 69 * δ) :
      ‖ψ a * s - s * φ a‖ < ε := by
    have hv_1 : ‖star v * v - 1‖ ≤ δ := by
      simpa only [map_one, mul_one] using (hv 1 h1F₁).le
    have hinter_v : ‖ψ a * v - v * φ a‖ ≤ Real.sqrt δ * M :=
      (norm_intertwine_of_approx_star_mul φ ψ v a hδ_pos.le hv_1 (hv a haF₁).le
        (hv (star a * a) haaF₁).le).trans
        (mul_le_mul_of_nonneg_left (h1a_le a ha) (Real.sqrt_nonneg _))
    have hsplit : ψ a * s - s * φ a =
        (ψ a * v - v * φ a) + ψ a * (s - v) - (s - v) * φ a := by noncomm_ring
    rw [hsplit]
    have hψa : ‖ψ a‖ ≤ M :=
      (NonUnitalStarAlgHom.norm_apply_le ψ.toNonUnitalStarAlgHom a).trans
        (by linarith [h1a_le a ha])
    have hφa : ‖φ a‖ ≤ M :=
      (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom a).trans
        (by linarith [h1a_le a ha])
    have hb1 : ‖ψ a * (s - v)‖ ≤ M * (69 * δ) :=
      (norm_mul_le _ _).trans (mul_le_mul hψa hsv (norm_nonneg _) hM_pos.le)
    have hb2 : ‖(s - v) * φ a‖ ≤ (69 * δ) * M :=
      (norm_mul_le _ _).trans (mul_le_mul hsv hφa (norm_nonneg _) (by positivity))
    have htri : ‖(ψ a * v - v * φ a) + ψ a * (s - v) - (s - v) * φ a‖ ≤
        ‖ψ a * v - v * φ a‖ + ‖ψ a * (s - v)‖ + ‖(s - v) * φ a‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hM_mul : 139 * M * Real.sqrt δ ≤ 139 / 200 * ε := by
      calc 139 * M * Real.sqrt δ ≤ 139 * M * (ε / (200 * M)) :=
            mul_le_mul_of_nonneg_left hsqrt_δ (by positivity)
        _ = 139 / 200 * ε := by field_simp [hM_pos.ne']
    have hδ_term : 138 * M * δ ≤ 138 * M * Real.sqrt δ :=
      mul_le_mul_of_nonneg_left hδ_le_sqrt (by positivity)
    linarith
  exact ⟨hstep s₁ v₁ hv₁ (hs₁_close.trans (by linarith)), hstep s₂ v₂ hv₂ hs₂_close⟩

/-- Every unital nuclear purely infinite simple $C^*$-algebra admits approximately central pairs
of exact orthogonal isometries on every finite subset. -/
theorem exists_approxCentral_ortho_isometries
    (hB_nuc : IsNuclearCStarAlgebra B) (hB_pi : IsPurelyInfiniteSimple B)
    (E : Finset B) (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ s₁ : B, star s₀ * s₀ = 1 ∧ star s₁ * s₁ = 1 ∧ star s₀ * s₁ = 0 ∧
      ∀ b ∈ E, ‖s₀ * b - b * s₀‖ < ε ∧ ‖s₁ * b - b * s₁‖ < ε := by
  obtain ⟨s₀, s₁, hs₀, hs₁, hs₀₁, hE⟩ :=
    exists_orthogonal_isometries_intertwine hB_nuc hB_pi hB_pi
      (StarAlgHom.id ℂ B) (StarAlgHom.id ℂ B) E hε
  refine ⟨s₀, s₁, hs₀, hs₁, hs₀₁, fun b hb ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hE b hb
  exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩

end IntertwiningIsometries

section SequenceAlgebraLifts

private lemma continuous_starAlgHom {X Y : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    (f : X →⋆ₐ[ℂ] Y) : Continuous f :=
  (AddMonoidHomClass.lipschitz_of_bound f 1 fun x ↦ by
    simpa using NonUnitalStarAlgHom.norm_apply_le f.toNonUnitalStarAlgHom x).continuous

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Exact Sequence-Algebra Intertwining Isometry**: for any unital $*$-homomorphisms
`φ, ψ : A →⋆ₐ[ℂ] B` from a unital Kirchberg algebra `A` into a unital purely infinite simple
$C^*$-algebra `B`, there exists an exact isometry `V : CStarSequenceAlgebra B` such that
`V * seqIota B (φ a) = seqIota B (ψ a) * V` for every `a : A`. -/
theorem exists_seqAlg_intertwining_isometry
    (hA : IsKirchbergAlgebra A) (hB_pi : IsPurelyInfiniteSimple B) (φ ψ : A →⋆ₐ[ℂ] B) :
    ∃ V : CStarSequenceAlgebra B, star V * V = 1 ∧
      ∀ a : A, V * seqIota B (φ a) = seqIota B (ψ a) * V := by
  classical
  have _ : TopologicalSpace.SeparableSpace A := hA.1
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq A
  have hstep : ∀ n : ℕ, ∃ v : B, star v * v = 1 ∧
      ∀ k ≤ n, ‖ψ (d k) * v - v * φ (d k)‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    let Fn : Finset A := (Finset.range (n + 1)).image d
    obtain ⟨s₁, _, hs₁, _, _, hFn⟩ :=
      exists_orthogonal_isometries_intertwine hA.2.1 hA.2.2 hB_pi φ ψ Fn
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    refine ⟨s₁, hs₁, fun k hk ↦ (hFn (d k) ?_).1⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  choose v hv_iso hv_inter using hstep
  let bv : BoundedContinuousFunction ℕ B :=
    seqOfFun v 1 fun n ↦ norm_le_one_of_isometry (hv_iso n)
  let V : CStarSequenceAlgebra B := seqQuot B bv
  have hV_iso : star V * V = 1 := by
    rw [← map_star, ← map_mul, ← map_one (seqQuot B)]
    congr 1; ext n; exact hv_iso n
  have hV_dense : ∀ k : ℕ, V * seqIota B (φ (d k)) = seqIota B (ψ (d k)) * V := by
    intro k
    symm
    rw [← sub_eq_zero, seqIota_apply, seqIota_apply, ← map_mul, ← map_mul, ← map_sub,
      seqQuot_eq_zero_iff]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨k, fun n hn ↦ (hv_inter n k hn).le⟩)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_cont : Continuous fun a : A ↦ V * seqIota B (φ a) :=
    continuous_const.mul ((continuous_starAlgHom (seqIota B)).comp (continuous_starAlgHom φ))
  have hψ_cont : Continuous fun a : A ↦ seqIota B (ψ a) * V :=
    ((continuous_starAlgHom (seqIota B)).comp (continuous_starAlgHom ψ)).mul continuous_const
  exact ⟨V, hV_iso, fun a ↦ congrFun (hd.equalizer hφ_cont hψ_cont (funext hV_dense)) a⟩

/-- **Exact Orthogonal Isometries Commuting with `seqIota B B` and a Finite Family**: in the
sequence algebra of a unital Kirchberg algebra `B`, any finite family `X : Fin m → E` admits
orthogonal isometries `S₀, S₁` commuting with `seqIota B b` for every `b : B` and with every
`X i` and `star (X i)`. -/
theorem exists_ortho_isometries_comm_seqIota_and_fin
    (hB : IsKirchbergAlgebra B) {m : ℕ} (X : Fin m → CStarSequenceAlgebra B) :
    ∃ S₀ S₁ : CStarSequenceAlgebra B,
      star S₀ * S₀ = 1 ∧ star S₁ * S₁ = 1 ∧ star S₀ * S₁ = 0 ∧
      (∀ b : B, Commute S₀ (seqIota B b) ∧ Commute S₁ (seqIota B b)) ∧
      (∀ i : Fin m, Commute S₀ (X i) ∧ Commute S₀ (star (X i)) ∧
        Commute S₁ (X i) ∧ Commute S₁ (star (X i))) := by
  have _ : TopologicalSpace.SeparableSpace B := hB.1
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq B
  let D : ℕ → CStarSequenceAlgebra B := fun n ↦
    if h : n < m then X ⟨n, h⟩ else seqIota B (d (n - m))
  obtain ⟨S₀, S₁, hS₀, hS₁, hS₀₁, hcomm⟩ :=
    exists_ortho_isometries_comm_countable
      (exists_approxCentral_ortho_isometries hB.2.1 hB.2.2) D
  have hcomm_fin (i : Fin m) :
      Commute S₀ (X i) ∧ Commute S₀ (star (X i)) ∧
      Commute S₁ (X i) ∧ Commute S₁ (star (X i)) := by
    have hDi : D i.val = X i := by simp [D, i.isLt]
    simpa only [hDi] using hcomm i.val
  have hcomm_dense0 (k : ℕ) : S₀ * seqIota B (d k) = seqIota B (d k) * S₀ := by
    have hDk : D (m + k) = seqIota B (d k) := by
      have hnot : ¬ (m + k < m) := by omega
      simp [D, hnot]
    have hc := (hcomm (m + k)).1
    rw [hDk] at hc
    exact hc
  have hcomm_dense1 (k : ℕ) : S₁ * seqIota B (d k) = seqIota B (d k) * S₁ := by
    have hDk : D (m + k) = seqIota B (d k) := by
      have hnot : ¬ (m + k < m) := by omega
      simp [D, hnot]
    have hc := (hcomm (m + k)).2.2.1
    rw [hDk] at hc
    exact hc
  have hiota_cont : Continuous (seqIota B) := continuous_starAlgHom (seqIota B)
  have hcomm_B0 : ∀ b : B, Commute S₀ (seqIota B b) := fun b ↦
    congrFun (hd.equalizer (continuous_const.mul hiota_cont)
      (hiota_cont.mul continuous_const) (funext hcomm_dense0)) b
  have hcomm_B1 : ∀ b : B, Commute S₁ (seqIota B b) := fun b ↦
    congrFun (hd.equalizer (continuous_const.mul hiota_cont)
      (hiota_cont.mul continuous_const) (funext hcomm_dense1)) b
  exact ⟨S₀, S₁, hS₀, hS₁, hS₀₁, fun b ↦ ⟨hcomm_B0 b, hcomm_B1 b⟩, hcomm_fin⟩

end SequenceAlgebraLifts

end CStarAlgebra.Kirchberg
