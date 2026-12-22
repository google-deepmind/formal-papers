module

public import PaperLib.RingTheory.SortableIdeal.FiberCone
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import PaperLib.Combinatorics.Additive.FreimanStructure
import PaperLib.RingTheory.SortableIdeal.AnalyticSpread
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Freiman's Affine Inequality and Freiman Monomial Ideals

Proves Freiman's affine sumset inequality in `Fin n → ℚ` (`Finset.freiman_inequality_rat`),
defines Freiman monomial ideals (`MvPolynomial.IsFreimanIdeal`), proves the Herzog–Mohammadi
Saem–Zamani inequality
`gradedAnalyticSpread I * monomialGenCount I - (gradedAnalyticSpread I).choose 2 ≤`
`monomialGenCount (I ^ 2)` (`MvPolynomial.freiman_inequality`), and supplies positive and negative
`Fin 2` witnesses over `ℚ` (`MvPolynomial.isFreimanIdeal_witness`,
`MvPolynomial.not_isFreimanIdeal_witness`).

## Main declarations

- `Finset.freiman_inequality_rat`: Freiman's affine doubling bound in `Fin n → ℚ`.
- `MvPolynomial.IsFreimanIdeal`, `MvPolynomial.isFreimanIdeal_iff`: Freiman ideal predicate
  `IsEquigenerated I ∧ μ(I ^ 2) = ℓ(I) μ(I) - choose(ℓ(I), 2)`.
- `MvPolynomial.freiman_inequality`: universal lower bound on `μ(I ^ 2)` for equigenerated
  monomial ideals over a field.
- `MvPolynomial.isFreimanIdeal_witness`, `MvPolynomial.not_isFreimanIdeal_witness`: positive and
  negative witnesses in `ℚ[x₀, x₁]`.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Freiman's affine doubling inequality in `Fin n → ℚ` -/

namespace Finset
section FreimanRat

private lemma exists_strict_max_linearFunctional {n : ℕ} {A : Finset (Fin n → ℚ)}
    (hA : A.Nonempty) :
    ∃ (ℓ : (Fin n → ℚ) →ₗ[ℚ] ℚ) (x : Fin n → ℚ), x ∈ A ∧ ∀ y ∈ A.erase x, ℓ y < ℓ x := by
  classical
  let polyDiff (a b : Fin n → ℚ) : Polynomial ℚ :=
    ∑ i : Fin n, Polynomial.C (a i - b i) * Polynomial.X ^ i.val
  have hpoly_ne (a b : Fin n → ℚ) (hab : a ≠ b) : polyDiff a b ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := not_forall.mp fun h ↦ hab (funext h); intro h0
    have hc := congrArg (fun q : Polynomial ℚ ↦ q.coeff i₀.val) h0
    dsimp only [polyDiff] at hc; rw [← Polynomial.lcoeff_apply, map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ ite_eq_right fun hval ↦ hji (Fin.ext hval.symm))
      (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot), ite_eq_left rfl, Polynomial.coeff_zero] at hc
    exact hi₀ (sub_eq_zero.mp hc)
  let P := ∏ p ∈ (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2), polyDiff p.1 p.2
  have hP0 : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ hpoly_ne p.1 p.2 (Finset.mem_filter.mp hp).2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset; let ℓ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v ↦ ∑ i : Fin n, t ^ i.val * v i
      map_add' := fun u v ↦ by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_assoc, mul_comm _ c,
          mul_assoc, ← Finset.mul_sum] }
  have hℓ_inj : Set.InjOn ℓ (A : Set (Fin n → ℚ)) := fun a ha b hb hab ↦ by
    by_contra hne; apply ht; rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0,
      Polynomial.IsRoot.def]
    dsimp only [P]; rw [Polynomial.eval_prod]; refine Finset.prod_eq_zero (i := (a, b))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩) ?_
    dsimp only [polyDiff]; rw [← Polynomial.coe_evalRingHom, map_sum]
    simp_rw [Polynomial.coe_evalRingHom]
    have heq : ∑ i : Fin n, (Polynomial.C (a i - b i) * Polynomial.X ^ i.val).eval t =
        ℓ a - ℓ b := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ℓ, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, hab, sub_self]
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image A ℓ hA
  exact ⟨ℓ, x, hx, fun y hy ↦ lt_of_le_of_ne (hxmax y (Finset.mem_erase.mp hy).2)
    fun heq ↦ (Finset.mem_erase.mp hy).1 (hℓ_inj (Finset.mem_erase.mp hy).2 hx heq)⟩

private lemma exists_functional_vanishing_on_pos {n : ℕ} {A' : Finset (Fin n → ℚ)}
    (x : Fin n → ℚ) {S : Finset (Fin n → ℚ)}
    (hS : ∀ v ∈ S, v ∈ vectorSpan ℚ (insert x (A' : Set (Fin n → ℚ))))
    (hlt : Module.finrank ℚ (Submodule.span ℚ (S : Set (Fin n → ℚ))) <
      Module.finrank ℚ (vectorSpan ℚ (insert x (A' : Set (Fin n → ℚ))))) :
    ∃ η : (Fin n → ℚ) →ₗ[ℚ] ℚ, (∀ v ∈ S, η v = 0) ∧ ∃ y ∈ A', 0 < η (y - x) := by
  classical
  let W := Submodule.span ℚ (S : Set (Fin n → ℚ))
  let U := vectorSpan ℚ (insert x (A' : Set (Fin n → ℚ)))
  obtain ⟨u, huU, huW⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne (Submodule.span_le.mpr fun v hv ↦ hS v hv) fun heq ↦ by
      change Submodule.span ℚ (S : Set (Fin n → ℚ)) =
        vectorSpan ℚ (insert x (A' : Set (Fin n → ℚ))) at heq
      rw [heq] at hlt; exact lt_irrefl _ hlt)
  have hnot : ¬ (∀ φ : Module.Dual ℚ (Fin n → ℚ), φ ∈ W.dualAnnihilator → φ u = 0) := by
    rw [Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]; exact huW
  push Not at hnot; obtain ⟨φ, hφ_ann, hφ_u⟩ := hnot
  have hU_span : U = Submodule.span ℚ ((A'.image (· - x) : Finset (Fin n → ℚ)) :
      Set (Fin n → ℚ)) := le_antisymm (by
    dsimp only [U]; rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    change a -ᵥ b ∈ Submodule.span ℚ ((A'.image (· - x) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
    rw [vsub_eq_sub, show a - b = (a - x) - (b - x) from by abel]
    have hmem (z) (hz : z ∈ insert x (A' : Set (Fin n → ℚ))) : z - x ∈ Submodule.span ℚ
        ((A'.image (· - x) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)) := by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'; · rw [sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz'))
    exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)) (Submodule.span_le.mpr fun _ hw ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact vsub_mem_vectorSpan ℚ (Set.mem_insert_of_mem x ha) (Set.mem_insert x _))
  have hex_y : ∃ y ∈ A', φ (y - x) ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hφ_u
    suffices ∀ z ∈ Submodule.span ℚ ((A'.image (· - x) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)),
        φ z = 0 from this u (hU_span ▸ huU)
    intro z hz; induction hz using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw); exact hnone y hy
    | zero => exact map_zero φ
    | add _ _ _ _ hp hq => rw [map_add, hp, hq, add_zero]
    | smul _ _ _ hp => rw [map_smul, hp, smul_zero]
  obtain ⟨y, hy, hy_ne⟩ := hex_y; have hW_ann : ∀ v ∈ S, φ v = 0 := by
    rw [Submodule.mem_dualAnnihilator] at hφ_ann
    exact fun v hv ↦ hφ_ann v (Submodule.subset_span hv)
  rcases lt_or_gt_of_ne hy_ne with hneg | hpos
  · exact ⟨-φ, fun v hv ↦ by simp [hW_ann v hv], y, hy, by
      simp only [LinearMap.neg_apply, neg_pos]; exact hneg⟩
  · exact ⟨φ, hW_ann, y, hy, hpos⟩

private lemma freiman_inductive_step {n : ℕ} (A' : Finset (Fin n → ℚ)) (x : Fin n → ℚ)
    (hxA' : x ∉ A') (hℓ_max : ∃ ℓ : (Fin n → ℚ) →ₗ[ℚ] ℚ, ∀ y ∈ A', ℓ y < ℓ x)
    (r : ℕ) (hr : Module.finrank ℚ (vectorSpan ℚ (insert x (A' : Set (Fin n → ℚ)))) = r) :
    ∀ k ≤ r, ∃ (S : Finset (Fin n → ℚ)) (T : Finset (Fin n → ℚ)),
      T ⊆ A' ∧ T.card = k ∧ (∀ z ∈ T, x + z ∉ Finset.image₂ (· + ·) A' A') ∧
      S = T.image (· - x) ∧ Module.finrank ℚ (Submodule.span ℚ (S : Set (Fin n → ℚ))) = k := by
  classical
  obtain ⟨ℓ₁, hℓ₁⟩ := hℓ_max; intro k hk; induction k with
  | zero => exact ⟨∅, ∅, Finset.empty_subset _, rfl, fun _ hz ↦ by simp at hz, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S, T, hTA', hT_card, hT_prop, hS_eq, hS_rank⟩ := ih (Nat.le_of_succ_le hk)
    have hS_sub : ∀ v ∈ S, v ∈ vectorSpan ℚ (insert x (A' : Set (Fin n → ℚ))) := fun v hv ↦ by
      rw [hS_eq, Finset.mem_image] at hv; obtain ⟨z, hz, rfl⟩ := hv
      exact vsub_mem_vectorSpan ℚ (Set.mem_insert_of_mem x (hTA' hz)) (Set.mem_insert x _)
    obtain ⟨η, hη_S, y₀, hy₀A', hy₀_pos⟩ := exists_functional_vanishing_on_pos x hS_sub
      (by rw [hS_rank, hr]; exact hk)
    let C := A'.filter (fun y ↦ 0 < η (y - x)); let tFn (y : Fin n → ℚ) := (ℓ₁ x - ℓ₁ y) / η (y - x)
    obtain ⟨y₁, hy₁C, hy₁_min⟩ := Finset.exists_min_image C tFn
      ⟨y₀, Finset.mem_filter.mpr ⟨hy₀A', hy₀_pos⟩⟩
    let tmin := tFn y₁; have htmin_pos : 0 < tmin := div_pos
      (sub_pos.mpr (hℓ₁ y₁ (Finset.mem_filter.mp hy₁C).1)) (Finset.mem_filter.mp hy₁C).2
    obtain ⟨b, hbC₀, hb_min⟩ := Finset.exists_min_image (C.filter (fun y ↦ tFn y = tmin))
      (fun y ↦ η (y - x)) ⟨y₁, Finset.mem_filter.mpr ⟨hy₁C, rfl⟩⟩
    have hbC := Finset.mem_filter.mp hbC₀; have hbC' := Finset.mem_filter.mp hbC.1
    have hbA' := hbC'.1; have hηb_pos := hbC'.2; let ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ := ℓ₁ + tmin • η
    have hψ_diff (z : Fin n → ℚ) : ψ z - ψ x = (ℓ₁ z - ℓ₁ x) + tmin * η (z - x) := by
      dsimp only [ψ]; rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_sub η z x]; ring
    have hψ_b_eq : ψ b = ψ x := by linarith [hψ_diff b, (div_eq_iff hηb_pos.ne').mp hbC.2]
    have hψ_le : ∀ z ∈ insert x A', ψ z ≤ ψ x := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzA'; · exact le_rfl
      · have hd := hψ_diff z; by_cases hηz : 0 < η (z - x)
        · linarith [(le_div_iff₀ hηz).mp (hy₁_min z (Finset.mem_filter.mpr ⟨hzA', hηz⟩))]
        · push Not at hηz; linarith [hℓ₁ z hzA', mul_nonpos_of_nonneg_of_nonpos htmin_pos.le hηz]
    have hψ_eq_imp : ∀ z ∈ insert x A', ψ z = ψ x →
        z = x ∨ (z ∈ A' ∧ η (b - x) ≤ η (z - x)) := fun z hz hzeq ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzA'; · exact Or.inl rfl
      · right; refine ⟨hzA', ?_⟩; have hd := hψ_diff z
        have hηz_pos : 0 < η (z - x) := by
          by_contra hηz_le; push Not at hηz_le
          linarith [hℓ₁ z hzA', mul_nonpos_of_nonneg_of_nonpos htmin_pos.le hηz_le]
        exact hb_min z (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzA', hηz_pos⟩,
          by dsimp only [tFn]; rw [div_eq_iff hηz_pos.ne']; linarith⟩)
    have hxb_not : x + b ∉ Finset.image₂ (· + ·) A' A' := fun hmem ↦ by
      obtain ⟨c, hcA', d, hdA', hcd⟩ := Finset.mem_image₂.mp hmem
      have hψ_sum : ψ c + ψ d = ψ x + ψ b := by rw [← map_add, ← map_add, hcd]
      have hc_le := hψ_le c (Finset.mem_insert_of_mem hcA')
      have hd_le := hψ_le d (Finset.mem_insert_of_mem hdA'); rw [hψ_b_eq] at hψ_sum
      rcases hψ_eq_imp c (Finset.mem_insert_of_mem hcA') (by linarith) with rfl | ⟨_, hc_η⟩
      · exact hxA' hcA'
      · rcases hψ_eq_imp d (Finset.mem_insert_of_mem hdA') (by linarith) with rfl | ⟨_, hd_η⟩
        · exact hxA' hdA'
        · have hη_sum : η (c - x) + η (d - x) = η (b - x) := by
            rw [← map_add]; congr 1; ext i; have hi := congrFun hcd i
            simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
          linarith
    have hb_not_T : b ∉ T := fun hbT ↦ by
      linarith [hη_S (b - x) (hS_eq ▸ Finset.mem_image_of_mem _ hbT)]
    have hbx_not_span : b - x ∉ Submodule.span ℚ (S : Set (Fin n → ℚ)) := fun hmem ↦ by
      have hker : ∀ v ∈ Submodule.span ℚ (S : Set (Fin n → ℚ)), η v = 0 := fun v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem w hw => exact hη_S w hw
        | zero => exact map_zero η
        | add _ _ _ _ hp hq => rw [map_add, hp, hq, add_zero]
        | smul _ _ _ hp => rw [map_smul, hp, smul_zero]
      linarith [hker (b - x) hmem]
    refine ⟨insert (b - x) S, insert b T, Finset.insert_subset hbA' hTA',
      by rw [Finset.card_insert_of_notMem hb_not_T, hT_card], fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hzT; exacts [hxb_not, hT_prop z hzT],
      by rw [Finset.image_insert, hS_eq], by
        rw [Finset.coe_insert, Submodule.span_insert, sup_comm,
          Submodule.finrank_sup_span_singleton hbx_not_span, hS_rank]⟩

private lemma freiman_rat_aux (m : ℕ) :
    ∀ {n : ℕ} (A : Finset (Fin n → ℚ)), A.card = m → A.Nonempty →
      (Module.finrank ℚ (vectorSpan ℚ (A : Set (Fin n → ℚ))) + 1) * A.card -
          (Module.finrank ℚ (vectorSpan ℚ (A : Set (Fin n → ℚ))) + 1).choose 2 ≤
        (Finset.image₂ (· + ·) A A).card := by
  classical
  induction m with
  | zero => intro _ _ hm hne; simp [Finset.Nonempty.ne_empty hne] at hm
  | succ m ih =>
    intro n A hm hA; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hm; subst hx
      simp [show Module.finrank ℚ (vectorSpan ℚ (({x} : Finset (Fin n → ℚ)) :
        Set (Fin n → ℚ))) = 0 by rw [Finset.coe_singleton, vectorSpan_singleton, finrank_bot]]
    · obtain ⟨ℓ, x, hxA, hℓ⟩ := exists_strict_max_linearFunctional hA
      let A' := A.erase x
      have hA'_card : A'.card = m := by rw [Finset.card_erase_of_mem hxA, hm]; simp
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by rw [hA'_card]; exact hm_pos)
      have hxA' : x ∉ A' := Finset.notMem_erase x A
      have hA_eq : insert x A' = A := Finset.insert_erase hxA
      let r := Module.finrank ℚ (vectorSpan ℚ (A : Set (Fin n → ℚ)))
      let r' := Module.finrank ℚ (vectorSpan ℚ (A' : Set (Fin n → ℚ)))
      have hr'_le : r' ≤ r := Submodule.finrank_mono
        (vectorSpan_mono ℚ (Finset.coe_subset.mpr (Finset.erase_subset x A)))
      have hsum_sub : Finset.image₂ (· + ·) A' A' ⊆ Finset.image₂ (· + ·) A A :=
        Finset.image₂_subset (Finset.erase_subset x A) (Finset.erase_subset x A)
      have hih := ih A' hA'_card hA'_ne; by_cases hlt : r' < r
      · have hr_le : r ≤ r' + 1 := by
          have := finrank_vectorSpan_insert_le_set ℚ (A' : Set (Fin n → ℚ)) x
          change Module.finrank ℚ (vectorSpan ℚ (insert x (A' : Set (Fin n → ℚ)))) ≤ r' + 1 at this
          rwa [← Finset.coe_insert, hA_eq] at this
        have hr_eq : r = r' + 1 := by omega
        have hx_not_aff : x ∉ affineSpan ℚ (A' : Set (Fin n → ℚ)) := fun hx_aff ↦ by
          have heq : r = r' := by
            dsimp only [r, r']
            rw [← hA_eq, Finset.coe_insert, vectorSpan_insert_eq_vectorSpan hx_aff]
          omega
        let Xset := A.image (x + ·); have hdisj : Disjoint Xset (Finset.image₂ (· + ·) A' A') := by
          rw [Finset.disjoint_left]; intro z hzX hzS
          obtain ⟨a, haA, hxa⟩ := Finset.mem_image.mp hzX
          obtain ⟨b, hbA', c, hcA', hbc⟩ := Finset.mem_image₂.mp hzS
          apply hx_not_aff; rcases eq_or_ne x a with rfl | hxa_ne
          · rw [show x = AffineMap.lineMap b c (1 / 2 : ℚ) by
              simp only [AffineMap.lineMap_apply_module]; ext i
              have hi := congrFun (hxa.trans hbc.symm) i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith]
            exact AffineMap.lineMap_mem _ (subset_affineSpan ℚ _ hbA') (subset_affineSpan ℚ _ hcA')
          · have haA' := Finset.mem_erase.mpr ⟨hxa_ne.symm, haA⟩
            rw [show x = (b -ᵥ a) +ᵥ c by
              rw [vsub_eq_sub, vadd_eq_add]; ext i; have hi := congrFun (hxa.trans hbc.symm) i
              simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith]
            exact AffineSubspace.vadd_mem_of_mem_direction
              (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℚ hbA' haA')
              (subset_affineSpan ℚ _ hcA')
        have hcard_le : A.card + (Finset.image₂ (· + ·) A' A').card ≤
            (Finset.image₂ (· + ·) A A).card := by
          rw [← Finset.card_image_of_injective A (add_right_injective x),
            ← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset (fun z hz ↦ by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_image₂.mpr ⟨x, hxA, a, ha, rfl⟩)
            hsum_sub)
        have hr'_le_m : r' + 1 ≤ m := by
          have hle := Finset.ratAffineRank_le_card_sub_one hA'_ne
          rw [Finset.ratAffineRank_def, hA'_card] at hle; change r' ≤ m - 1 at hle; omega
        have hmul_le : (r' + 1).choose 2 ≤ (r' + 1) * m := by
          rw [Nat.choose_two_right]; exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _
            (by omega))
        have hch1 : (r + 1).choose 2 = (r' + 1).choose 2 + (r' + 1) := by
          rw [hr_eq, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hfin : (r' + 1 + 1) * (m + 1) = (r' + 1) * m + (m + 1) + (r' + 1) := by ring
        change (r + 1) * A.card - (r + 1).choose 2 ≤ (Finset.image₂ (· + ·) A A).card
        rw [hm] at hcard_le; have hih' : (r' + 1) * m - (r' + 1).choose 2 ≤
          (Finset.image₂ (· + ·) A' A').card := by rwa [hA'_card] at hih
        change (r + 1) * A.card - (r + 1).choose 2 ≤ _; rw [hm, hch1, hr_eq]; omega
      · have hr_eq : r' = r := le_antisymm hr'_le (not_lt.mp hlt)
        obtain ⟨_, T, hTA', hT_card, hT_prop, _, _⟩ := freiman_inductive_step A' x hxA' ⟨ℓ, hℓ⟩ r
          (by rw [← Finset.coe_insert, hA_eq]) r le_rfl
        let Xset := (insert x T).image (x + ·); have hdisj : Disjoint Xset (Finset.image₂ (· + ·)
          A' A') := by
          rw [Finset.disjoint_left]; intro z hzX hzS; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzX
          rcases Finset.mem_insert.mp ht with rfl | htT
          · obtain ⟨c, hcA', d, hdA', hcd⟩ := Finset.mem_image₂.mp hzS
            have hsum := congrArg ℓ hcd; rw [map_add, map_add] at hsum
            linarith [hℓ c hcA', hℓ d hdA']
          · exact hT_prop t htT hzS
        have hcard_le : (r + 1) + (Finset.image₂ (· + ·) A' A').card ≤
            (Finset.image₂ (· + ·) A A).card := by
          rw [← hT_card, ← Finset.card_insert_of_notMem (fun hxT ↦ hxA' (hTA' hxT)),
            ← Finset.card_image_of_injective _ (add_right_injective x),
            ← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset (fun z hz ↦ by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
            refine Finset.mem_image₂.mpr ⟨x, hxA, t, ?_, rfl⟩
            rcases Finset.mem_insert.mp ht with rfl | htT
            · exact hxA
            · exact Finset.erase_subset x A (hTA' htT)) hsum_sub)
        have hr_le_m : r ≤ m - 1 := by
          have hle := Finset.ratAffineRank_le_card_sub_one hA'_ne
          rw [Finset.ratAffineRank_def, hA'_card] at hle; exact hr_eq ▸ hle
        have hchoose_le : (r + 1).choose 2 ≤ (r + 1) * m := by
          rw [Nat.choose_two_right]; exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _
            (by omega))
        have hih' : (r + 1) * m - (r + 1).choose 2 ≤ (Finset.image₂ (· + ·) A' A').card := by
          change (r' + 1) * A'.card - (r' + 1).choose 2 ≤ _ at hih; rwa [hA'_card, hr_eq] at hih
        have hmul_eq : (r + 1) * (m + 1) = (r + 1) * m + (r + 1) := by ring
        change (r + 1) * A.card - (r + 1).choose 2 ≤ _; rw [hm]; omega

/-- **Freiman's inequality in `Fin n → ℚ`.** For every nonempty `A : Finset (Fin n → ℚ)` with
affine rank `r = Module.finrank ℚ (vectorSpan ℚ (A : Set (Fin n → ℚ)))`,
`(r + 1) * A.card - (r + 1).choose 2 ≤ (Finset.image₂ (· + ·) A A).card`. -/
theorem freiman_inequality_rat {n : ℕ} {A : Finset (Fin n → ℚ)} (hA : A.Nonempty) :
    (Module.finrank ℚ (vectorSpan ℚ (A : Set (Fin n → ℚ))) + 1) * A.card -
        (Module.finrank ℚ (vectorSpan ℚ (A : Set (Fin n → ℚ))) + 1).choose 2 ≤
      (Finset.image₂ (· + ·) A A).card := freiman_rat_aux A.card A rfl hA

end FreimanRat
end Finset

/-! ### 2. `MvPolynomial.IsFreimanIdeal`, Freiman's inequality, and `Fin 2` witnesses -/

namespace MvPolynomial
section FreimanIdeal
variable {σ K : Type*} [Field K]

/-- An equigenerated monomial ideal `I` of `MvPolynomial σ K` (`[Finite σ]`) is a *Freiman ideal*
when `monomialGenCount (I ^ 2) = ℓ(I) * μ(I) - ℓ(I).choose 2`. -/
def IsFreimanIdeal [Finite σ] (I : Ideal (MvPolynomial σ K)) : Prop := IsEquigenerated I ∧
    monomialGenCount (I ^ 2) =
      gradedAnalyticSpread I * monomialGenCount I - (gradedAnalyticSpread I).choose 2

lemma isFreimanIdeal_def [Finite σ] (I : Ideal (MvPolynomial σ K)) : IsFreimanIdeal I =
      (IsEquigenerated I ∧ monomialGenCount (I ^ 2) =
          gradedAnalyticSpread I * monomialGenCount I - (gradedAnalyticSpread I).choose 2) := rfl

@[simp, grind =] lemma isFreimanIdeal_iff [Finite σ] {I : Ideal (MvPolynomial σ K)} :
    IsFreimanIdeal I ↔ IsEquigenerated I ∧ monomialGenCount (I ^ 2) =
          gradedAnalyticSpread I * monomialGenCount I - (gradedAnalyticSpread I).choose 2 := Iff.rfl

/-- **Herzog–Mohammadi Saem–Zamani Freiman inequality.** Over any field `K`, every equigenerated
monomial ideal `I` of `MvPolynomial (Fin n) K` satisfies
`gradedAnalyticSpread I * monomialGenCount I - (gradedAnalyticSpread I).choose 2 ≤ μ(I ^ 2)`. -/
theorem freiman_inequality {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsEquigenerated I) :
    gradedAnalyticSpread I * monomialGenCount I - (gradedAnalyticSpread I).choose 2 ≤
      monomialGenCount (I ^ 2) := by
  classical
  obtain ⟨hmon, d, hdeg⟩ := hI; have hId : IsEquigeneratedOfDeg d I := ⟨hmon, hdeg⟩
  let B := minimalMonomialFinset I; by_cases hB_empty : B = ∅
  · have hI_bot : I = ⊥ := by
      rw [hmon.eq_span_minimalMonomialFinset]
      change Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) '' (B : Set _)) = ⊥
      rw [hB_empty, Finset.coe_empty, Set.image_empty, Ideal.span_empty]
    subst hI_bot; simp
  · obtain ⟨α₀, hα₀⟩ := Finset.ne_empty_iff_nonempty.mp hB_empty
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hα0_eq : α₀ = 0 := by
        ext i; have h0 := Finset.sum_eq_zero_iff.mp (hdeg α₀ (mem_minimalMonomialFinset_iff.mp hα₀))
        by_cases hi : i ∈ α₀.support; · exact absurd (h0 i hi) (Finsupp.mem_support_iff.mp hi)
        · exact Finsupp.notMem_support_iff.mp hi
      have hI_top : I = ⊤ := Ideal.eq_top_of_isUnit_mem I (by
        have hm0 : monomial α₀ (1 : K) ∈ I := minimalMonomialExponents_subset_monomialUpperSet I
          (mem_minimalMonomialFinset_iff.mp hα₀)
        rwa [hα0_eq, monomial_zero'] at hm0) isUnit_one
      subst hI_top; rw [show (⊤ : Ideal (MvPolynomial (Fin n) K)) ^ 2 = ⊤ by simp,
        monomialGenCount_top, gradedAnalyticSpread_top]; norm_num
    · let expRat : (Fin n →₀ ℕ) → (Fin n → ℚ) := fun α i ↦ (α i : ℚ)
      have hexp_inj : Function.Injective expRat := fun _ _ h ↦
        Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)
      let A := B.image expRat; have hA_ne : A.Nonempty := ⟨expRat α₀, Finset.mem_image_of_mem _ hα₀⟩
      have hA_card : A.card = monomialGenCount I := by
        rw [monomialGenCount_def]; exact Finset.card_image_of_injective B hexp_inj
      have hA_sumset : (Finset.image₂ (· + ·) A A).card = monomialGenCount (I ^ 2) := by
        rw [hId.monomialGenCount_sq, show Finset.image₂ (· + ·) A A =
          (Finset.image₂ (· + ·) B B).image expRat by
          ext v; simp only [Finset.mem_image₂, Finset.mem_image, A]; exact
            ⟨by rintro ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
                exact ⟨α + β, ⟨α, hα, β, hβ, rfl⟩, by ext i; simp [expRat]⟩,
             by rintro ⟨_, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
                exact ⟨expRat α, ⟨α, hα, rfl⟩, expRat β, ⟨β, hβ, rfl⟩, by ext i; simp [expRat]⟩⟩]
        convert (Finset.card_image_of_injective (Finset.image₂ (· + ·) B B) hexp_inj)
      have hspread : gradedAnalyticSpread I =
          Module.finrank ℚ (vectorSpan ℚ (A : Set (Fin n → ℚ))) + 1 := by
        rw [show (A : Set (Fin n → ℚ)) = expRat '' minimalMonomialExponents I by
          rw [Finset.coe_image, coe_minimalMonomialFinset]]
        exact gradedAnalyticSpread_eq_finrank_vectorSpan_add_one hd_pos hId
          ⟨α₀, mem_minimalMonomialFinset_iff.mp hα₀⟩
      have hfr := Finset.freiman_inequality_rat hA_ne; rwa [← hspread, hA_card, hA_sumset] at hfr

end FreimanIdeal

/-! ### 3. Domain-authentic positive and negative Freiman witnesses in `ℚ[x₀, x₁]` -/

section Witnesses

private def fin2ExpToPair (α : Fin 2 →₀ ℕ) : ℕ × ℕ := (α 0, α 1)

private lemma fin2ExpToPair_injective : Function.Injective fin2ExpToPair := by
  intro a b h; ext i; fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma fin2_three_gen_stats {d a : ℕ} (hd : 1 ≤ d) (ha : a + 1 = d)
    (P : Finset (ℕ × ℕ)) (hP : ({Finsupp.single (0 : Fin 2) d,
      Finsupp.single 0 a + Finsupp.single 1 1, Finsupp.single (1 : Fin 2) d} :
      Finset (Fin 2 →₀ ℕ)).image fin2ExpToPair = P) :
    let I := Ideal.span ({MvPolynomial.X 0 ^ d, MvPolynomial.X 0 ^ a * MvPolynomial.X 1,
      MvPolynomial.X 1 ^ d} : Set (MvPolynomial (Fin 2) ℚ))
    IsEquigenerated I ∧ gradedAnalyticSpread I = 2 ∧ monomialGenCount I = P.card ∧
      monomialGenCount (I ^ 2) = (Finset.image₂ (· + ·) P P).card := by
  classical
  let α₁ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 1
  let B : Finset (Fin 2 →₀ ℕ) := {Finsupp.single 0 d, α₁, Finsupp.single 1 d}
  have hI_eq : Ideal.span ({MvPolynomial.X 0 ^ d, MvPolynomial.X 0 ^ a * MvPolynomial.X 1,
      MvPolynomial.X 1 ^ d} : Set (MvPolynomial (Fin 2) ℚ)) =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) '' (B : Set (Fin 2 →₀ ℕ))) := by
    congr 1; simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, α₁, X, monomial_pow, monomial_mul_monomial, mul_one, one_pow,
      Finsupp.smul_single, smul_eq_mul]
  intro I; rw [show I = _ from hI_eq]
  have hdeg : ∀ α ∈ B, α.degree = d := fun α hα ↦ by
    rcases Finset.mem_insert.mp hα with rfl | h1
    · simp
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · simpa [α₁, map_add] using ha
      · rw [Finset.mem_singleton.mp h2]; simp
  have hId := isEquigeneratedOfDeg_span_of_degree_eq (R := ℚ) hdeg
  have hB_min := minimalMonomialFinset_span_eq_of_degree_eq (R := ℚ) hdeg
  have hμ : monomialGenCount (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      (B : Set (Fin 2 →₀ ℕ)))) = P.card := by
    rw [monomialGenCount_span_eq_of_degree_eq hdeg, ← Finset.card_image_of_injective B
      fin2ExpToPair_injective, hP]
  have hμ2 : monomialGenCount ((Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      (B : Set (Fin 2 →₀ ℕ)))) ^ 2) = (Finset.image₂ (· + ·) P P).card := by
    rw [monomialGenCount_span_sq_of_degree_eq hdeg, show Finset.image₂ (· + ·) P P =
      (Finset.image₂ (· + ·) B B).image fin2ExpToPair by
      rw [← hP]; ext ⟨x, y⟩; simp only [Finset.mem_image, Finset.mem_image₂, fin2ExpToPair]; exact
        ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h⟩
            exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by rw [← h]; ext <;> simp⟩,
         by rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, h⟩
            exact ⟨(u 0, u 1), ⟨u, hu, rfl⟩, (v 0, v 1), ⟨v, hv, rfl⟩, by rw [← h]; ext <;> simp⟩⟩]
    convert (Finset.card_image_of_injective _ fin2ExpToPair_injective).symm
  have hℓ : gradedAnalyticSpread (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      (B : Set (Fin 2 →₀ ℕ)))) = 2 := by
    rw [gradedAnalyticSpread_eq_finrank_span_rat hd hId]
    set W := Submodule.span ℚ ((fun α : Fin 2 →₀ ℕ ↦ (fun i : Fin 2 ↦ (α i : ℚ))) ''
      minimalMonomialExponents (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        (B : Set (Fin 2 →₀ ℕ)))))
    have hW : W = ⊤ := by
      rw [eq_top_iff]; intro v _; have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let e (j : Fin 2) : Fin 2 → ℚ := fun i ↦ if i = j then 1 else 0
      have he (j : Fin 2) (hj : Finsupp.single j d ∈ minimalMonomialExponents
          (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) '' (B : Set (Fin 2 →₀ ℕ))))) :
          e j ∈ W := by
        rw [show e j = (1 / (d : ℚ)) • (fun i : Fin 2 ↦ ((Finsupp.single j d) i : ℚ)) by
          ext i; fin_cases j <;> fin_cases i <;> simp [e, hdq]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Finsupp.single j d, hj, rfl⟩)
      rw [show v = v 0 • e 0 + v 1 • e 1 by ext i; fin_cases i <;> simp [e]]
      have hm0 : Finsupp.single (0 : Fin 2) d ∈ minimalMonomialExponents
          (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) '' (B : Set (Fin 2 →₀ ℕ)))) := by
        rw [← coe_minimalMonomialFinset, hB_min]; simp [B]
      have hm1 : Finsupp.single (1 : Fin 2) d ∈ minimalMonomialExponents
          (Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) '' (B : Set (Fin 2 →₀ ℕ)))) := by
        rw [← coe_minimalMonomialFinset, hB_min]; simp [B]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (he 0 hm0))
        (Submodule.smul_mem _ _ (he 1 hm1))
    rw [hW, finrank_top, Module.finrank_fin_fun]
  exact ⟨hId.isEquigenerated, hℓ, hμ, hμ2⟩

/-- Positive Freiman witness: `(X 0 ^ 2, X 0 * X 1, X 1 ^ 2)` in `ℚ[x₀, x₁]` has
`ℓ(I) = 2`, `μ(I) = 3`, `μ(I ^ 2) = 5 = 2 * 3 - 1`, hence `IsFreimanIdeal I`. -/
theorem isFreimanIdeal_witness : IsFreimanIdeal (Ideal.span
    ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))) := by
  have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 1 * MvPolynomial.X 1 =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by simp
  obtain ⟨hEq, hℓ, hμ, hμ2⟩ := fin2_three_gen_stats (d := 2) (a := 1) (by omega) rfl
    {(2, 0), (1, 1), (0, 2)} (by simp [fin2ExpToPair])
  rw [h1] at hEq hℓ hμ hμ2; refine ⟨hEq, ?_⟩; rw [hμ, hμ2, hℓ]; decide

/-- Negative non-Freiman witness: `(X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 3)` in `ℚ[x₀, x₁]` has
`ℓ(I) = 2`, `μ(I) = 3`, `μ(I ^ 2) = 6 > 2 * 3 - 1 = 5`, hence `¬ IsFreimanIdeal I`. -/
theorem not_isFreimanIdeal_witness : ¬ IsFreimanIdeal (Ideal.span
    ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1,
      MvPolynomial.X 1 ^ 3} : Set (MvPolynomial (Fin 2) ℚ))) := by
  obtain ⟨_, hℓ, hμ, hμ2⟩ := fin2_three_gen_stats (d := 3) (a := 2) (by omega) rfl
    {(3, 0), (2, 1), (0, 3)} (by simp [fin2ExpToPair])
  rintro ⟨_, heq⟩; rw [hμ, hμ2, hℓ] at heq; exact absurd heq (by decide)

end Witnesses
end MvPolynomial
