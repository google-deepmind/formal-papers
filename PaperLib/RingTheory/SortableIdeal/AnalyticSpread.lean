module

public import PaperLib.RingTheory.SortableIdeal.FiberCone
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Linear and Affine Rank Formulas for Graded Analytic Spread

For any equigenerated monomial ideal `I` of positive degree `1 ≤ d` in `MvPolynomial (Fin n) K`
over a field `K`, this module proves that the graded analytic spread `gradedAnalyticSpread I` equals
the rational linear rank `Module.finrank ℚ (Submodule.span ℚ (expToRat '' minExp(I)))` and, when
`minimalMonomialExponents I` is nonempty, `Module.finrank ℚ (vectorSpan ℚ (expToRat '' minExp(I)))
+ 1`, together with the upper bounds `gradedAnalyticSpread I ≤ monomialGenCount I` and
`(gradedAnalyticSpread I).choose 2 ≤ gradedAnalyticSpread I * monomialGenCount I`.

## Main declarations

- `MvPolynomial.gradedAnalyticSpread_eq_finrank_span_rat`: rational linear-rank formula
  `ℓ(I) = dim_ℚ span_ℚ(B)`.
- `MvPolynomial.gradedAnalyticSpread_le_monomialGenCount`: analytic spread bound `ℓ(I) ≤ μ(I)`.
- `MvPolynomial.choose_two_le_mul_monomialGenCount`: binomial bound `choose(ℓ(I), 2) ≤ ℓ(I) μ(I)`.
- `MvPolynomial.gradedAnalyticSpread_eq_finrank_vectorSpan_add_one`: rational affine-rank formula
  `ℓ(I) = 1 + aff.dim_ℚ(B)`.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial
open Finsupp

/-! ### 1. Linear and affine rank formulas for graded analytic spread -/

section LinearRankFormula
variable {K : Type*} [Field K]

private def expToRat {n : ℕ} (α : Fin n →₀ ℕ) : Fin n → ℚ := fun i ↦ (α i : ℚ)

private lemma expToRat_injective {n : ℕ} : Function.Injective (expToRat (n := n)) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

private lemma expToRat_linearCombination {n : ℕ} {ι : Type*} (B : ι → Fin n →₀ ℕ) (u : ι →₀ ℕ) :
    expToRat (Finsupp.linearCombination ℕ B u) =
      ∑ i ∈ u.support, (u i : ℚ) • expToRat (B i) := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  induction u.support using Finset.induction_on with
  | empty => ext i; simp [expToRat]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      show ∀ x y : Fin n →₀ ℕ, expToRat (x + y) = expToRat x + expToRat y from
        fun x y ↦ by ext i; simp [expToRat],
      show ∀ (m : ℕ) (x : Fin n →₀ ℕ), expToRat (m • x) = (m : ℚ) • expToRat x from
        fun m x ↦ by ext i; simp [expToRat], ih]

private lemma toricIdeal_eq_bot_of_linearIndependent {n : ℕ} {ι : Type*}
    {a : ι → Fin n →₀ ℕ} (ha : LinearIndependent ℚ (fun i ↦ expToRat (a i))) :
    TauCeti.toricIdeal K a = ⊥ := by
  rw [TauCeti.toricIdeal_eq_span, eq_bot_iff, Ideal.span_le]; rintro _ ⟨u, v, huv, rfl⟩
  have heq : ∑ i ∈ u.support, (u i : ℚ) • expToRat (a i) =
      ∑ i ∈ v.support, (v i : ℚ) • expToRat (a i) := by
    rw [← expToRat_linearCombination, ← expToRat_linearCombination, huv]
  have huv_eq : u = v := by
    let f : ι →₀ ℚ := Finsupp.mapRange Nat.cast Nat.cast_zero u -
      Finsupp.mapRange Nat.cast Nat.cast_zero v
    have hf0 : Finsupp.linearCombination ℚ (fun i ↦ expToRat (a i)) f = 0 := by
      rw [map_sub, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (fun _ ↦ by simp), Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      simp only [Finsupp.sum, heq, sub_self]
    ext i; have hfi := DFunLike.congr_fun ((linearIndependent_iff.mp ha) f hf0) i
    simp only [f, FunLike.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply, FunLike.coe_zero,
      Pi.zero_apply, sub_eq_zero] at hfi; exact Nat.cast_injective hfi
  rw [huv_eq, sub_self, SetLike.mem_coe]; exact Submodule.zero_mem _

private lemma exists_rat_combination_finset {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B₀ : Finset V) {β : V} (hβ : β ∈ Submodule.span ℚ (B₀ : Set V)) :
    ∃ (D : ℕ) (m : V → ℕ) (p : V → ℕ), 0 < D ∧
      (D : ℚ) • β + ∑ α ∈ B₀, (m α : ℚ) • α = ∑ α ∈ B₀, (p α : ℚ) • α := by
  classical
  rw [Submodule.mem_span_finset] at hβ; obtain ⟨c, _, hc⟩ := hβ
  let denom : ℕ := ∏ α ∈ B₀, (c α).den
  have hD : 0 < denom := Finset.prod_pos fun α _ ↦ (c α).den_pos
  have hint (α : V) (hα : α ∈ B₀) : ∃ z : ℤ, (denom : ℚ) * c α = (z : ℚ) := by
    let r := ∏ γ ∈ B₀.erase α, (c γ).den; have hd : (denom : ℚ) = (c α).den * r :=
      by exact_mod_cast (Finset.mul_prod_erase B₀ (fun γ ↦ (c γ).den) hα).symm
    refine ⟨(c α).num * r, ?_⟩
    rw [hd, mul_assoc, mul_comm (r : ℚ) (c α), ← mul_assoc, mul_comm ((c α).den : ℚ) (c α),
      Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
  choose z hz using fun α : ↥B₀ ↦ hint α.val α.property
  let m : V → ℕ := fun α ↦ if h : α ∈ B₀ then (-(z ⟨α, h⟩)).toNat else 0
  let p : V → ℕ := fun α ↦ if h : α ∈ B₀ then (z ⟨α, h⟩).toNat else 0; refine ⟨denom, m, p, hD, ?_⟩
  rw [← hc, Finset.smul_sum, ← Finset.sum_attach B₀, ← Finset.sum_attach B₀ (fun α ↦ (m α : ℚ) • α),
    ← Finset.sum_attach B₀ (fun α ↦ (p α : ℚ) • α), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_smul, hz α, ← add_smul]; congr 1; simp only [m, p, α.property, ↓reduceDIte]
  exact_mod_cast (by omega : z α + (-(z α)).toNat = (z α).toNat)

private lemma monomial_isAlgebraic_of_mem_span_rat {n : ℕ} (B₀ : Finset (Fin n →₀ ℕ))
    {β : Fin n →₀ ℕ} (hβ : expToRat β ∈ Submodule.span ℚ (expToRat '' (B₀ : Set (Fin n →₀ ℕ)))) :
    IsAlgebraic (Algebra.adjoin K ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
        (B₀ : Set (Fin n →₀ ℕ)))) (monomial β (1 : K)) := by
  classical
  obtain ⟨D, m, p, hD, heq⟩ := exists_rat_combination_finset (B₀.image expToRat)
    (by simpa [Finset.coe_image] using hβ)
  let m' := fun α ↦ m (expToRat α); let p' := fun α ↦ p (expToRat α)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ expToRat_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ expToRat_injective h)] at heq
  have h1 (x y : Fin n →₀ ℕ) : expToRat (x + y) = expToRat x + expToRat y := by
    ext; simp [expToRat]
  have h2 (k : ℕ) (x : Fin n →₀ ℕ) : expToRat (k • x) = (k : ℚ) • expToRat x := by
    ext; simp [expToRat]
  have hexp_eq : D • β + ∑ α ∈ B₀, m' α • α = ∑ α ∈ B₀, p' α • α := by
    apply expToRat_injective
    have hs_add (t : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → (Fin n →₀ ℕ)) :
        expToRat (∑ α ∈ t, f α) = ∑ α ∈ t, expToRat (f α) := by
      induction t using Finset.induction_on with
      | empty => ext i; simp [expToRat]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, ih]
    rw [h1, h2, hs_add, hs_add]; simpa only [h2] using heq
  let A₀ := Algebra.adjoin K ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) '' (B₀ : Set (Fin n →₀ ℕ)))
  have hpow_mon (m₀ : ℕ) (γ : Fin n →₀ ℕ) :
      (monomial γ (1 : K)) ^ m₀ = monomial (m₀ • γ) (1 : K) := by
    induction m₀ with
    | zero => simp [monomial_zero']
    | succ k ihk => rw [pow_succ, ihk, monomial_mul_monomial, one_mul, succ_nsmul, add_comm]
  have hmem_sum (f : (Fin n →₀ ℕ) → ℕ) : monomial (∑ α ∈ B₀, f α • α) (1 : K) ∈ A₀ := by
    suffices ∀ t : Finset (Fin n →₀ ℕ), ↑t ⊆ (B₀ : Set (Fin n →₀ ℕ)) →
        monomial (∑ α ∈ t, f α • α) (1 : K) ∈ A₀ from this B₀ Set.Subset.rfl
    intro t ht; induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, monomial_zero']; exact Subalgebra.one_mem _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← one_mul (1 : K), ← monomial_mul_monomial, ← hpow_mon]
      exact Subalgebra.mul_mem A₀
        (Subalgebra.pow_mem A₀ (Algebra.subset_adjoin ⟨a, ht (Finset.mem_insert_self a s), rfl⟩) _)
        (ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert a s)) ht))
  let c₁ : A₀ := ⟨monomial (∑ α ∈ B₀, m' α • α) (1 : K), hmem_sum m'⟩
  let c₂ : A₀ := ⟨monomial (∑ α ∈ B₀, p' α • α) (1 : K), hmem_sum p'⟩
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : MvPolynomial (Fin n) K ↦ q.coeff (∑ α ∈ B₀, m' α • α))
      (congrArg Subtype.val h0); simp [c₁] at hc
  refine ⟨Polynomial.C c₁ * Polynomial.X ^ D - Polynomial.C c₂, fun h0 ↦ by
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X_pow D c₁ hc₁_ne,
      Polynomial.natDegree_zero] at hdeg; omega, ?_⟩
  rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  change (c₁ : MvPolynomial (Fin n) K) * (monomial β (1 : K)) ^ D - (c₂ : MvPolynomial (Fin n) K)
    = 0
  rw [hpow_mon D β]; dsimp only [c₁, c₂]
  rw [monomial_mul_monomial, one_mul, add_comm, hexp_eq, sub_self]

/-- **Rational linear-rank formula for graded analytic spread.** Over a field `K` and `1 ≤ d`,
every equigenerated monomial ideal `I` of degree `d` in `MvPolynomial (Fin n) K` satisfies
`gradedAnalyticSpread I = Module.finrank ℚ (Submodule.span ℚ (expToRat '' minExp(I)))`. -/
theorem gradedAnalyticSpread_eq_finrank_span_rat {n d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsEquigeneratedOfDeg d I) :
    gradedAnalyticSpread I = Module.finrank ℚ (Submodule.span ℚ
        ((fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) '' minimalMonomialExponents I)) := by
  classical
  let B := minimalMonomialFinset I
  have hB_coe : (B : Set (Fin n →₀ ℕ)) = minimalMonomialExponents I := coe_minimalMonomialFinset I
  by_cases hB_empty : B = ∅
  · have hI_bot : I = ⊥ := by
      rw [hI.1.eq_span_minimalMonomialFinset]
      change Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) '' (B : Set _)) = ⊥
      rw [hB_empty, Finset.coe_empty, Set.image_empty, Ideal.span_empty]
    subst hI_bot; rw [gradedAnalyticSpread_bot, minimalMonomialExponents_bot, Set.image_empty,
      Submodule.span_empty, finrank_bot]
  · let A := Algebra.adjoin K ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
      minimalMonomialExponents I)
    have hfc_dim : (gradedAnalyticSpread I : WithBot ℕ∞) = ringKrullDim ↥A := by
      rw [coe_gradedAnalyticSpread]
      exact ringKrullDim_eq_of_ringEquiv (gradedFiberConeAlgEquivAdjoin hd hI).toRingEquiv
    let W := Submodule.span ℚ (expToRat '' (B : Set (Fin n →₀ ℕ)))
    rw [show Submodule.span ℚ ((fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) ''
        minimalMonomialExponents I) = W from by rw [← hB_coe]; rfl]
    let S₁ : Set (Fin n → ℚ) :=
      (linearIndepOn_empty ℚ id).extend (Set.empty_subset (expToRat '' (B : Set (Fin n →₀ ℕ))))
    have hS₁_sub : S₁ ⊆ _ := (linearIndepOn_empty ℚ id).extend_subset (Set.empty_subset _)
    have hS₁_li : LinearIndepOn ℚ id S₁ := (linearIndepOn_empty ℚ id).linearIndepOn_extend _
    have hS₁_span : Submodule.span ℚ S₁ = W := (linearIndepOn_empty ℚ id).span_extend_eq_span _
    have hS₁_fin : S₁.Finite := (Set.Finite.image expToRat B.finite_toSet).subset hS₁_sub
    let F₁ := hS₁_fin.toFinset; have hF₁_coe : (F₁ : Set (Fin n → ℚ)) = S₁ := hS₁_fin.coe_toFinset
    let B₀ := B.filter (fun α ↦ expToRat α ∈ F₁); have hB₀_img : B₀.image expToRat = F₁ := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, B₀]
      exact ⟨by rintro ⟨α, ⟨_, hv⟩, rfl⟩; exact hv, fun hv ↦ by
        obtain ⟨α, hαB, hαv⟩ := hS₁_sub (by rwa [← hF₁_coe]); exact ⟨α, ⟨hαB, hαv ▸ hv⟩, hαv⟩⟩
    have hB₀_li : LinearIndependent ℚ (fun α : ↥B₀ ↦ expToRat α.val) := by
      rw [← linearIndepOn_univ_iff]; refine (linearIndepOn_iff_image fun a _ b _ hab ↦
        Subtype.ext (expToRat_injective hab)).mpr ?_
      rwa [show (fun α : ↥B₀ ↦ expToRat α.val) '' Set.univ = S₁ from by
        rw [← hF₁_coe, ← hB₀_img, Finset.coe_image]; ext v; simp]
    let A₀ := Algebra.adjoin K ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) '' (B₀ : Set (Fin n →₀
      ℕ)))
    have hA₀_sub : A₀ ≤ A := Algebra.adjoin_mono (Set.image_mono (by
      rw [← hB_coe]; exact Finset.coe_subset.mpr (Finset.filter_subset _ B)))
    let _ : Algebra ↥A₀ ↥A := (Subalgebra.inclusion hA₀_sub).toRingHom.toAlgebra
    have _ : IsScalarTower K ↥A₀ ↥A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : FaithfulSMul ↥A₀ ↥A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective hA₀_sub)
    have _ : Algebra.FiniteType K ↥A₀ :=
      Algebra.FiniteType.adjoin_of_finite (Set.Finite.image _ B₀.finite_toSet)
    have _ := Algebra.FiniteType.equiv (instFiniteTypeGradedFiberCone I)
      (gradedFiberConeAlgEquivAdjoin hd hI)
    let hA₀_equiv := AlgEquiv.ofBijective (evalMonomialFinsetAlgHom (K := K) B₀)
      ⟨(RingHom.injective_iff_ker_eq_bot (evalMonomialFinsetAlgHom (K := K) B₀).toRingHom).mpr
        (by change RingHom.ker (evalMonomialFinsetAlgHom (K := K) B₀).toRingHom = ⊥
            rw [ker_evalMonomialFinsetAlgHom]
            exact toricIdeal_eq_bot_of_linearIndependent hB₀_li),
       evalMonomialFinsetAlgHom_surjective (K := K) B₀⟩
    have hA₀_dim : ringKrullDim ↥A₀ = (B₀.card : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv hA₀_equiv.symm.toRingEquiv,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add]; congr 2
      exact (Nat.card_coe_set_eq (B₀ : Set (Fin n →₀ ℕ))).trans (Set.ncard_coe_finset B₀)
    have hAlg : Algebra.IsAlgebraic ↥A₀ ↥A := by
      let S : Set ↥A := Subtype.val ⁻¹' ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
        (B : Set (Fin n →₀ ℕ)))
      have htop : Algebra.adjoin ↥A₀ S = (⊤ : Subalgebra ↥A₀ ↥A) := by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _; suffices ∀ (y : MvPolynomial (Fin n) K) (hy : y ∈ A),
            (⟨y, hy⟩ : ↥A) ∈ Algebra.adjoin ↥A₀ S from this x hx
        intro y hy; induction hy using Algebra.adjoin_induction with
        | mem _ hz =>
          obtain ⟨α, hα, rfl⟩ := hz; exact Algebra.subset_adjoin
            (⟨α, mem_minimalMonomialFinset_iff.mpr hα, rfl⟩ : (⟨monomial α (1 : K), _⟩ : ↥A) ∈ S)
        | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap K ↥A₀ c)
        | add _ _ _ _ ihy ihz => exact Subalgebra.add_mem _ ihy ihz
        | mul _ _ _ _ ihy ihz => exact Subalgebra.mul_mem _ ihy ihz
      rw [Algebra.isAlgebraic_iff, ← htop, Algebra.isAlgebraic_adjoin_iff]; rintro ⟨y, hy⟩ ⟨β,
        hβB, hy_eq⟩
      have hβ_span : expToRat β ∈ Submodule.span ℚ (expToRat '' (B₀ : Set (Fin n →₀ ℕ))) := by
        rw [show expToRat '' (B₀ : Set (Fin n →₀ ℕ)) = S₁ from by
          rw [← hF₁_coe, ← hB₀_img, Finset.coe_image], hS₁_span]; exact Submodule.subset_span ⟨β,
            hβB, rfl⟩
      rw [← isAlgebraic_algHom_iff ({ toRingHom := A.val.toRingHom, commutes' := fun _ ↦ rfl } :
        ↥A →ₐ[↥A₀] MvPolynomial (Fin n) K) Subtype.val_injective]
      change IsAlgebraic ↥A₀ y; rw [show y = monomial β (1 : K) from hy_eq.symm]
      exact monomial_isAlgebraic_of_mem_span_rat (K := K) B₀ hβ_span
    have hcard_eq : gradedAnalyticSpread I = F₁.card := by exact_mod_cast (by
      rw [hfc_dim, ← TauCeti.ringKrullDim_eq_of_isAlgebraic K ↥A₀ ↥A, hA₀_dim, ← hB₀_img,
        Finset.card_image_of_injective B₀ expToRat_injective] :
      (gradedAnalyticSpread I : WithBot ℕ∞) = (F₁.card : WithBot ℕ∞))
    rw [hcard_eq, ← hS₁_span, ← hF₁_coe, finrank_span_finset_eq_card (hF₁_coe.symm ▸ hS₁_li)]

/-- For any equigenerated monomial ideal `I` of positive degree `1 ≤ d` in `MvPolynomial (Fin n) K`,
`gradedAnalyticSpread I ≤ monomialGenCount I`. -/
theorem gradedAnalyticSpread_le_monomialGenCount {n d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsEquigeneratedOfDeg d I) :
    gradedAnalyticSpread I ≤ monomialGenCount I := by
  classical
  rw [gradedAnalyticSpread_eq_finrank_span_rat hd hI, monomialGenCount_def,
    ← coe_minimalMonomialFinset I, ← Finset.coe_image]
  exact le_trans (finrank_span_finset_le_card _) Finset.card_image_le

/-- For any equigenerated monomial ideal `I` of positive degree `1 ≤ d` in `MvPolynomial (Fin n) K`,
`(gradedAnalyticSpread I).choose 2 ≤ gradedAnalyticSpread I * monomialGenCount I`. -/
theorem choose_two_le_mul_monomialGenCount {n d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsEquigeneratedOfDeg d I) :
    (gradedAnalyticSpread I).choose 2 ≤ gradedAnalyticSpread I * monomialGenCount I := by
  have hle := gradedAnalyticSpread_le_monomialGenCount hd hI
  refine le_trans ?_ (Nat.mul_le_mul_left _ hle); rw [Nat.choose_two_right]
  exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))

/-- **Affine-rank formula for graded analytic spread.** Over a field `K` and `1 ≤ d`, if `I` is a
nonempty-basis equigenerated monomial ideal of degree `d` in `MvPolynomial (Fin n) K`, then
`gradedAnalyticSpread I = Module.finrank ℚ (vectorSpan ℚ (expToRat '' minExp(I))) + 1`. -/
theorem gradedAnalyticSpread_eq_finrank_vectorSpan_add_one {n d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsEquigeneratedOfDeg d I)
    (hne : (minimalMonomialExponents I).Nonempty) :
    gradedAnalyticSpread I = Module.finrank ℚ (vectorSpan ℚ
        ((fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) ''
          minimalMonomialExponents I)) + 1 := by
  classical
  rw [gradedAnalyticSpread_eq_finrank_span_rat hd hI]
  obtain ⟨α₀, hα₀⟩ := hne; let B := minimalMonomialFinset I; let A := B.image expToRat
  have hA_coe : (A : Set (Fin n → ℚ)) =
      (fun α : Fin n →₀ ℕ ↦ (fun i : Fin n ↦ (α i : ℚ))) '' minimalMonomialExponents I := by
    rw [← coe_minimalMonomialFinset I, Finset.coe_image]; rfl
  let x₀ := expToRat α₀
  have hx₀ : x₀ ∈ A := Finset.mem_image_of_mem _ (mem_minimalMonomialFinset_iff.mpr hα₀)
  let V_aff := vectorSpan ℚ (A : Set (Fin n → ℚ)); let W := Submodule.span ℚ (A : Set (Fin n → ℚ))
  have hW_eq : W = Submodule.span ℚ {x₀} ⊔ V_aff := le_antisymm
    (Submodule.span_le.mpr fun y hy ↦ by
      rw [← add_sub_cancel x₀ y]; exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.subset_span rfl))
        (Submodule.mem_sup_right (vsub_mem_vectorSpan ℚ hy (Finset.mem_coe.mpr hx₀))))
    (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (Finset.mem_coe.mpr hx₀)))) (by
      dsimp only [V_aff]; rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)))
  let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v ↦ ∑ i : Fin n, v i
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.mul_sum] }
  have hφ_exp (α : Fin n →₀ ℕ) (hα : α ∈ B) : φ (expToRat α) = (d : ℚ) := by
    have hdeg := hI.2 α (mem_minimalMonomialFinset_iff.mp hα)
    change (∑ i : Fin n, (α i : ℚ)) = d; rw [← Nat.cast_sum, ← hdeg, Finsupp.degree_apply]
    congr 1; exact (Finsupp.sum_fintype α (fun _ c ↦ c) (fun _ ↦ rfl)).symm
  have hφ_x₀ : φ x₀ = (d : ℚ) := hφ_exp α₀ (mem_minimalMonomialFinset_iff.mpr hα₀)
  have hφ_V : ∀ v ∈ V_aff, φ v = 0 := fun v hv ↦ by
    dsimp only [V_aff] at hv; rw [vectorSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ hz => obtain ⟨_, ha, _, hb, rfl⟩ := hz
                  obtain ⟨α, hαB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
                  obtain ⟨β, hβB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
                  change φ (expToRat α -ᵥ expToRat β) = 0
                  rw [vsub_eq_sub, map_sub, hφ_exp α hαB, hφ_exp β hβB, sub_self]
    | zero => exact map_zero φ
    | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [map_smul, hx, smul_zero]
  have hdisj : Disjoint (Submodule.span ℚ {x₀}) V_aff := by
    rw [Submodule.disjoint_def]; intro v hv₁ hv₂; obtain ⟨c, rfl⟩ :=
      Submodule.mem_span_singleton.mp hv₁
    have hcv : φ (c • x₀) = 0 := hφ_V _ hv₂; rw [map_smul, smul_eq_mul, hφ_x₀] at hcv
    simp [(mul_eq_zero.mp hcv).resolve_right (Nat.cast_ne_zero.mpr (by omega))]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ (Nat.cast_ne_zero.mpr (by omega) : (d : ℚ) ≠ 0)
    (by have h0' := congrArg φ h0; rwa [hφ_x₀, map_zero] at h0')
  have hrank_add := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℚ {x₀}) V_aff
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← hW_eq, finrank_span_singleton hx₀_ne,
    add_comm] at hrank_add; rw [← hA_coe]; exact hrank_add

end LinearRankFormula

end MvPolynomial
