module

public import PaperLib.Analysis.OperatorSpace.Choi
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import Mathlib.Algebra.Order.Star.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Unital Completely Positive Lifts of Matrix Representations from $C^*$-Quotients

This module proves the matrix quotient unital completely positive (u.c.p.) lifting theorem
`CStarMatrix.exists_unital_completelyPositiveMap_lift_of_quotient`: for any nonempty finite index
type `n`, any unital complex $C^*$-algebra `A` with closed two-sided ideal `I`, and any unital
$\ast$-algebra homomorphism $\theta : M_n(\mathbb{C}) \to A / I$, there exists a unital completely
positive map $\Phi : M_n(\mathbb{C}) \to A$ lifting $\theta$ along the canonical quotient map
$A \to A / I$. We also provide a concrete nontrivial lifting witness on $M_2(\mathbb{C})$ and prove
that the nonemptiness hypothesis `[Nonempty n]` is sharp at `n = Fin 0`.

## Main declarations

- `CStarMatrix.exists_unital_completelyPositiveMap_lift_of_quotient`: every unital
  $\ast$-homomorphism $\theta : M_n(\mathbb{C}) \to A / I$ ($n$ nonempty finite, $I$ closed) lifts
  to a unital completely positive map $\Phi : M_n(\mathbb{C}) \to A$ satisfying $\Phi(1) = 1$ and
  $\pi_I(\Phi(M)) = \theta(M)$ for all $M \in M_n(\mathbb{C})$.
- `CStarMatrix.nontrivial_cstarMatrix_fin_two`,
  `CStarMatrix.exists_nontrivial_quotient_ucp_lift_fin_two`,
  `CStarMatrix.not_exists_unital_completelyPositiveMap_lift_fin_zero`: nontriviality of
  $M_2(\mathbb{C})$, concrete quotient u.c.p. lifting witness along the proper nonzero closed ideal
  $\{0\} \times \mathbb{C}$ of $M_2(\mathbb{C}) \times \mathbb{C}$, and sharpness of `[Nonempty n]`
  at $n = \mathrm{Fin}\,0$.

## References

* Laura Mančinska, Jitendra Prakash, Christopher Schafhauser, *Constant-sized robust self-tests
  for states and measurements of unbounded dimension*, arXiv:2103.01729 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open scoped CStarAlgebra ComplexOrder

namespace CStarMatrix

section QuotientLift

private lemma exists_cfc_rescale_of_quotient {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] (π : A →⋆ₐ[ℂ] B) {S : A}
    (hS_nonneg : 0 ≤ S) (hS_lift : π S = 1) :
    ∃ W : A, IsSelfAdjoint W ∧ π W = 1 ∧ W * S * W ≤ 1 := by
  have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS_nonneg
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt (max t 1))⁻¹
  have hf_cont : Continuous f :=
    Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_id.max continuous_const)) fun t ↦
      ne_of_gt <| Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
  refine ⟨cfc f S, by rw [IsSelfAdjoint, ← cfc_star f S]; simp, ?_, ?_⟩
  · have hmap : π (cfc f S) = cfc f (π S) :=
      π.map_cfc f S hf_cont.continuousOn (map_continuous π) hS_sa
        (by rw [hS_lift]; exact IsSelfAdjoint.one B)
    rw [hmap, hS_lift, cfc_apply_one, show f 1 = 1 by simp [f], map_one]
  · have heq : cfc f S * S * cfc f S = cfc (fun t : ℝ ↦ f t * t * f t) S := by
      have h1 : cfc f S * S = cfc (fun t : ℝ ↦ f t * t) S := by
        calc
          cfc f S * S = cfc f S * cfc (fun t : ℝ ↦ t) S := by rw [cfc_id' ℝ S hS_sa]
          _ = cfc (fun t : ℝ ↦ f t * t) S :=
            (cfc_mul f (fun t : ℝ ↦ t) S hf_cont.continuousOn continuous_id.continuousOn).symm
      rw [h1]
      exact (cfc_mul (fun t : ℝ ↦ f t * t) f S
        (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm
    rw [heq]
    refine cfc_le_one (fun t : ℝ ↦ f t * t * f t) S fun t _ ↦ ?_
    have hm_pos : 0 < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    have hsq : f t * f t = (max t 1)⁻¹ := by
      simp only [f, ← mul_inv, Real.mul_self_sqrt hm_pos.le]
    calc
      f t * t * f t = (f t * f t) * t := by ring
      _ = (max t 1)⁻¹ * t := by rw [hsq]
      _ ≤ (max t 1)⁻¹ * max t 1 :=
        mul_le_mul_of_nonneg_left (le_max_left t 1) (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'

/-- **Matrix Quotient UCP Lifting Theorem.** Let `n` be a nonempty finite type, `A` be a unital
complex $C^*$-algebra, `I` be a closed two-sided ideal of `A`, and
$\theta : M_n(\mathbb{C}) \to A / I$ be a unital $\ast$-algebra homomorphism. Then there exists a
unital completely positive map $\Phi : M_n(\mathbb{C}) \to A$ satisfying $\Phi(1) = 1$ and
$\pi_I(\Phi(M)) = \theta(M)$ for every $M \in M_n(\mathbb{C})$. -/
theorem exists_unital_completelyPositiveMap_lift_of_quotient
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
    (θ : CStarMatrix n n ℂ →⋆ₐ[ℂ] A ⧸ I) :
    ∃ Φ : CStarMatrix n n ℂ →CP A,
      Φ 1 = 1 ∧
      ∀ M : CStarMatrix n n ℂ, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (Φ M) = θ M := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  choose b hb using fun i : n ↦ TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I
    (θ (stdBasis i i₀))
  have hb' (i : n) : π (b i) = θ (stdBasis i i₀) := hb i
  let S : A := ∑ i : n, b i * star (b i)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_star_self_nonneg (b i)
  have hS_lift : π S = 1 := by
    calc
      π S = ∑ i : n, π (b i) * star (π (b i)) := by simp [S, map_sum, map_mul, map_star]
      _ = ∑ i : n, θ (stdBasis i i₀ * star (stdBasis i i₀)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hb' i, map_mul, map_star]
      _ = θ (∑ i : n, stdBasis i i) := by
          rw [← map_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_stdBasis, stdBasis_mul]
          simp
      _ = 1 := by rw [← one_eq_sum_stdBasis, map_one]
  obtain ⟨W, hW_sa, hW_lift, hWSW⟩ := exists_cfc_rescale_of_quotient π hS_nonneg hS_lift
  let a : n → A := fun i ↦ W * b i
  have ha_sum : ∑ i : n, a i * star (a i) = W * S * W := by
    have hterm (i : n) : a i * star (a i) = W * (b i * star (b i)) * W := by
      simp only [a, star_mul, hW_sa.star_eq]
      noncomm_ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have ha_lift (i j : n) : π (a i * star (a j)) = θ (stdBasis i j) := by
    have hai : π (a i) = θ (stdBasis i i₀) := by
      change π (W * b i) = θ (stdBasis i i₀)
      rw [map_mul, show π W = 1 from hW_lift, hb' i, one_mul]
    have haj : π (a j) = θ (stdBasis j i₀) := by
      change π (W * b j) = θ (stdBasis j i₀)
      rw [map_mul, show π W = 1 from hW_lift, hb' j, one_mul]
    rw [map_mul, map_star, hai, haj, ← map_star, ← map_mul, star_stdBasis, stdBasis_mul]
    simp
  let R : A := 1 - ∑ k : n, a k * star (a k)
  have hR_nonneg : 0 ≤ R := sub_nonneg.mpr (ha_sum ▸ hWSW)
  have hR_lift : π R = 0 := by
    change π (1 - ∑ k : n, a k * star (a k)) = 0
    rw [map_sub, map_one, map_sum]
    simp_rw [ha_lift]
    rw [← map_sum, ← one_eq_sum_stdBasis, map_one, sub_self]
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR_nonneg
  let c : ℂ := ((Real.sqrt (Fintype.card n : ℝ))⁻¹ : ℝ)
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hc_mul : star c * c = ((Fintype.card n : ℂ)⁻¹) := by
    have hreal : (Real.sqrt (Fintype.card n : ℝ))⁻¹ * (Real.sqrt (Fintype.card n : ℝ))⁻¹ =
        (Fintype.card n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hcard_pos.le]
    simpa [c, Complex.ofReal_inv, Complex.ofReal_natCast] using congrArg Complex.ofReal hreal
  let C₁ : CStarMatrix n n A := ofMatrix (Matrix.of fun i j ↦ a i * star (a j))
  let C₂ : CStarMatrix n n A :=
    ofMatrix (Matrix.of fun i j ↦ if i = j then ((Fintype.card n : ℂ)⁻¹) • R else 0)
  let C : CStarMatrix n n A := C₁ + C₂
  let X : CStarMatrix n n A := ofMatrix (Matrix.of fun k j ↦ if k = i₀ then star (a j) else 0)
  have hC₁ : C₁ = star X * X := by
    ext i j
    simp only [C₁, mul_apply, star_apply, X]
    rw [Fintype.sum_eq_single i₀]
    · simp
    · intro k hk; simp [hk]
  let Y : CStarMatrix n n A := ofMatrix (Matrix.of fun k j ↦ if k = j then c • r else 0)
  have hC₂ : C₂ = star Y * Y := by
    ext i j
    simp only [C₂, mul_apply, star_apply, Y, ofMatrix_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [Fintype.sum_eq_single i]
      · simp only [↓reduceIte]
        rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← hr,
          show star c * c = ((Fintype.card n : ℂ)⁻¹) from hc_mul]
      · intro k hk; simp [hk]
    · split_ifs
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i <;> simp [*]
  have hC_nonneg : 0 ≤ C := by
    rw [show C = star X * X + star Y * Y from by rw [← hC₁, ← hC₂]]
    exact add_nonneg (star_mul_self_nonneg X) (star_mul_self_nonneg Y)
  have hchoi : choiMatrix (choiEquiv.symm C) = C := choiEquiv.apply_symm_apply C
  let Φ : CStarMatrix n n ℂ →CP A :=
    CompletelyPositiveMap.ofChoiNonneg (choiEquiv.symm C) (by rw [hchoi]; exact hC_nonneg)
  have hΦij (i j : n) : Φ (stdBasis i j) = C i j := by
    rw [CompletelyPositiveMap.ofChoiNonneg_apply, ← choiMatrix_apply, hchoi]
  refine ⟨Φ, ?_, fun M ↦ ?_⟩
  · have hcard_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      Φ 1 = Φ (∑ i : n, stdBasis i i) := by rw [one_eq_sum_stdBasis]
      _ = ∑ i : n, Φ (stdBasis i i) := map_sum Φ _ _
      _ = ∑ i : n, C i i := Finset.sum_congr rfl fun i _ ↦ hΦij i i
      _ = (∑ i : n, a i * star (a i)) + ∑ _i : n, ((Fintype.card n : ℂ)⁻¹) • R := by
          simp [C, C₁, C₂, Finset.sum_add_distrib]
      _ = (∑ i : n, a i * star (a i)) + R := by
          congr 1
          rw [Finset.sum_const, Finset.card_univ,
            ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card n), smul_smul,
            mul_inv_cancel₀ hcard_ne, one_smul]
      _ = 1 := by simp [R]
  · have hbasis (i j : n) : π (Φ (stdBasis i j)) = θ (stdBasis i j) := by
      rw [hΦij i j]
      change π (a i * star (a j) + if i = j then ((Fintype.card n : ℂ)⁻¹) • R else 0) =
        θ (stdBasis i j)
      rw [map_add, ha_lift i j]
      split_ifs with hij
      · rw [map_smul, show π R = 0 from hR_lift, Algebra.smul_def, mul_zero, add_zero]
      · rw [map_zero, add_zero]
    conv_lhs => rw [matrix_eq_sum_stdBasis M]
    conv_rhs => rw [matrix_eq_sum_stdBasis M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul, hbasis i j]

end QuotientLift

section NontrivialAndSharpness

/-- Nontriviality of the matrix $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem nontrivial_cstarMatrix_fin_two : Nontrivial (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨stdBasis 0 0, 0, fun h ↦ by simpa using congrArg (fun M ↦ M 0 0) h⟩⟩

/-- Concrete nontrivial witness of matrix quotient u.c.p. lifting on `CStarMatrix (Fin 2) (Fin 2) ℂ`
along the proper nonzero closed ideal `{0} × ℂ` of `CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ`. -/
theorem exists_nontrivial_quotient_ucp_lift_fin_two :
    ∃ (I : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ))
      (_ : IsClosed (I : Set (CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ)))
      (θ : CStarMatrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] (CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ) ⧸ I)
      (Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP (CStarMatrix (Fin 2) (Fin 2) ℂ × ℂ)),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ Φ 1 = 1 ∧
        ∀ M, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (Φ M) = θ M := by
  let B := CStarMatrix (Fin 2) (Fin 2) ℂ
  have : Nontrivial B := nontrivial_cstarMatrix_fin_two
  let A := B × ℂ
  let fstHom : A →⋆ₐ[ℂ] B :=
    { toFun := Prod.fst
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl
      map_star' _ := rfl }
  let I : TwoSidedIdeal A := TwoSidedIdeal.ker fstHom
  have hI_closed : IsClosed (I : Set A) := by
    have hset : (I : Set A) = Prod.fst ⁻¹' {(0 : B)} := by
      ext x
      exact TwoSidedIdeal.mem_ker fstHom
    rw [hset]
    exact isClosed_singleton.preimage continuous_fst
  let θ : B →⋆ₐ[ℂ] A ⧸ I :=
    { toFun M := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (M, 0)
      map_one' := by
        rw [← map_one (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I),
          TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
          TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.eq,
          TwoSidedIdeal.mem_ker, map_sub, map_one]
        exact sub_self 1
      map_mul' M N := by
        rw [← map_mul (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)]
        exact congrArg (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)
          (Prod.ext rfl (mul_zero 0).symm)
      map_zero' := by
        rw [← map_zero (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)]
        rfl
      map_add' M N := by
        rw [← map_add (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)]
        exact congrArg (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)
          (Prod.ext rfl (add_zero 0).symm)
      commutes' c := by
        rw [← (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I).toAlgHom.commutes c]
        change TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (algebraMap ℂ B c, (0 : ℂ)) =
          TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (algebraMap ℂ A c)
        rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply,
          TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.eq,
          TwoSidedIdeal.mem_ker, map_sub]
        exact sub_self (algebraMap ℂ B c)
      map_star' M := by
        rw [← map_star (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)]
        exact congrArg (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)
          (Prod.ext rfl (star_zero ℂ).symm) }
  obtain ⟨Φ, hΦ1, hΦ_lift⟩ := exists_unital_completelyPositiveMap_lift_of_quotient I θ
  refine ⟨I, hI_closed, θ, Φ, ?_, ?_, hΦ1, hΦ_lift⟩
  · intro hbot
    have hmem : ((0 : B), (1 : ℂ)) ∈ I := (TwoSidedIdeal.mem_ker fstHom).mpr rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)
  · intro htop
    have hmem : ((1 : B), (0 : ℂ)) ∈ I := htop ▸ TwoSidedIdeal.mem_top _
    have h01 : (1 : B) = 0 := (TwoSidedIdeal.mem_ker fstHom).mp hmem
    exact one_ne_zero h01

/-- Sharpness of `[Nonempty n]` in `exists_unital_completelyPositiveMap_lift_of_quotient`: when
`n = Fin 0`, the unique unital $\ast$-homomorphism from `CStarMatrix (Fin 0) (Fin 0) ℂ` into
`ℂ ⧸ (⊤ : TwoSidedIdeal ℂ)` admits no unital completely positive lift into `ℂ`. -/
theorem not_exists_unital_completelyPositiveMap_lift_fin_zero :
    ∃ (I : TwoSidedIdeal ℂ) (_ : IsClosed (I : Set ℂ))
      (θ : CStarMatrix (Fin 0) (Fin 0) ℂ →⋆ₐ[ℂ] ℂ ⧸ I),
      ¬ ∃ Φ : CStarMatrix (Fin 0) (Fin 0) ℂ →CP ℂ,
        Φ 1 = 1 ∧ ∀ M, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (Φ M) = θ M := by
  let I : TwoSidedIdeal ℂ := ⊤
  have hI_closed : IsClosed (I : Set ℂ) := by
    have hset : (I : Set ℂ) = Set.univ := Set.eq_univ_of_forall fun _ ↦ TwoSidedIdeal.mem_top _
    rw [hset]
    exact isClosed_univ
  have hquot_sub : Subsingleton (ℂ ⧸ I) :=
    ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I x
      obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I y
      exact TwoSidedIdeal.Quotient.eq.mpr (TwoSidedIdeal.mem_top _)⟩
  let θ : CStarMatrix (Fin 0) (Fin 0) ℂ →⋆ₐ[ℂ] ℂ ⧸ I :=
    { toFun _ := 0
      map_one' := Subsingleton.elim _ _
      map_mul' _ _ := Subsingleton.elim _ _
      map_zero' := rfl
      map_add' _ _ := Subsingleton.elim _ _
      commutes' _ := Subsingleton.elim _ _
      map_star' _ := Subsingleton.elim _ _ }
  refine ⟨I, hI_closed, θ, ?_⟩
  rintro ⟨Φ, hΦ1, -⟩
  have h10 : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := by
    ext i
    exact i.elim0
  rw [h10, map_zero] at hΦ1
  exact zero_ne_one hΦ1

end NontrivialAndSharpness

end CStarMatrix
