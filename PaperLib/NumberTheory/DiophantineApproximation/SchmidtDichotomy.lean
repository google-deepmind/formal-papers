/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.SchmidtMinima
public import Mathlib.NumberTheory.Height.NumberField

import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.LinearForm
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Local Cofactor Bounds and the Height Dichotomy (Bombieri–Gubler Lemma 7.5.21)

This file establishes local bounds on the dual coordinates of `cofactorVec` and proves
`NumberField.SchmidtDichotomy.height_dichotomy` (Bombieri–Gubler, Lemma 7.5.21): for weight-zero
exponent systems with `μ(Q, n - 2) ≤ Q ^ (-δ)`, either the hyperplane spanned by the first `n - 1`
realizing basis vectors lies in a fixed finite set `T₁` of proper subspaces, or its normal vector
satisfies `c_lo * log Q - C_lo ≤ logHeight M₀ ≤ C_hi * log Q + C₀`.
-/

public section

namespace NumberField.SchmidtDichotomy

open Finset Module NumberField NumberField.mixedEmbedding NumberField.SchmidtMinima Real
open TauCeti.NumberField
open scoped Matrix Pointwise

/-! ### Section 3: Local Bounds on Cofactors and BG Lemma 7.5.21 (Height Dichotomy) -/

section HeightDichotomy

variable {K : Type*} [Field K] [NumberField K]

/-- Clear denominators of a finite family of elements in a number field `K` using a single positive
natural number `q`. -/
private lemma exists_pos_natCast_mul_finitePlace_le_one {ι : Type*} [Finite ι] (f : ι → K) :
    ∃ q : ℕ, 0 < q ∧ ∀ i (v : FinitePlace K), v ((q : K) * f i) ≤ 1 := by
  classical
  let _ := Fintype.ofFinite ι
  have _ : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := K)).mpr inferInstance
  obtain ⟨r, hr, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image f)
  refine ⟨r.natAbs, Int.natAbs_pos.mpr hr, fun i v ↦ ?_⟩
  have hmem : IsIntegral ℤ (r • f i : K) := hint (f i) (mem_image_of_mem f (mem_univ i))
  have hle : v (r • f i) ≤ 1 := v.apply_le_one ⟨r • f i, hmem⟩
  rcases Int.natAbs_eq r with h | h
  · have hr_eq : ((r.natAbs : ℕ) : K) = (r : K) := by rw [← Int.cast_natCast, ← h]
    have heq : ((r.natAbs : ℕ) : K) * f i = r • f i := by rw [hr_eq, zsmul_eq_mul]
    rw [heq]; exact hle
  · have hr_eq : ((r.natAbs : ℕ) : K) = -(r : K) := by
      have h1 : (r : K) = -((r.natAbs : ℕ) : K) := by
        rw [← Int.cast_natCast, ← Int.cast_neg, ← h]
      rw [h1, neg_neg]
    have heq : ((r.natAbs : ℕ) : K) * f i = -(r • f i) := by
      rw [hr_eq, neg_mul, zsmul_eq_mul]
    change v.val (((r.natAbs : ℕ) : K) * f i) ≤ 1
    rw [heq, AbsoluteValue.map_neg]; exact hle

/-- Outside `S₀`, every coordinate of `cofactorVec Y` has `v (cofactorVec Y j) ≤ 1`. -/
theorem cofactorVec_finitePlace_le_one {n : ℕ}
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    {c : AbsoluteValue K ℝ → Fin n → ℝ} {Q : ℝ}
    {Y : Fin (n - 1) → Fin n → K} (hY : ∀ k, Y k ∈ approxModule S₀ L c Q)
    {v : FinitePlace K} (hv : v ∉ S₀) (j : Fin n) :
    v (cofactorVec Y j) ≤ 1 := by
  have hdet := Matrix.abv_det_le_prod_of_le (augMat Y (Pi.single j 1)) v.add_le
    (b := fun _ ↦ (1 : ℝ)) fun r t ↦ by
      rw [augMat_apply]
      split_ifs with hr
      · exact (mem_approxModule.mp (hY ⟨r.val, hr⟩)).2 v hv t
      · by_cases htj : t = j
        · subst htj; simp
        · simp [Pi.single_eq_of_ne htj]
  rw [prod_const_one] at hdet
  exact hdet

omit [NumberField K] in
/-- Local archimedean bound on the dual coordinates `β_v = (A_vᵀ)⁻¹ *ᵥ cofactorVec Y`. -/
theorem dualCoord_infinitePlace_le {n : ℕ} (hn : 2 ≤ n)
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    {c : AbsoluteValue K ℝ → Fin n → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {μ : Fin n → ℝ} (hμ : ∀ k, 0 < μ k)
    {Y : Fin (n - 1) → Fin n → K}
    (hY_body : ∀ k : Fin (n - 1),
      (fun j ↦ mixedEmbedding K (Y k j)) ∈ μ ⟨k.val, by omega⟩ • approxBody L c Q)
    (v : InfinitePlace K) (i : Fin n) :
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun a b ↦ L v.val a (Pi.single b 1)
    v ((Aᵀ⁻¹ *ᵥ cofactorVec Y) i) ≤
      ((n.factorial : ℝ) / v A.det) * (∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) *
        (∏ j ∈ univ.erase i, Q ^ c v.val j) := by
  classical
  intro A
  have hA : IsUnit A.det := isUnit_det_formMatrix (hLinf v)
  have hdv : 0 < v A.det := InfinitePlace.pos_iff.mpr hA.ne_zero
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hdv, mul_comm (v _), ← map_mul,
    det_mul_dualCoord_eq_augMat_det (by omega) (L v.val) hA Y i]
  let M : Matrix (Fin n) (Fin n) K := augMat (fun k j ↦ L v.val j (Y k)) (Pi.single i 1)
  let r₀ : Fin n := ⟨n - 1, by omega⟩
  have hperm (σ : Equiv.Perm (Fin n)) :
      ∏ t : Fin n, v (M (σ t) t) ≤
        (∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) * ∏ j ∈ univ.erase i, Q ^ c v.val j := by
    by_cases hσ : σ i = r₀
    · rw [← mul_prod_erase univ (fun t ↦ v (M (σ t) t)) (mem_univ i)]
      have hself : v (M (σ i) i) = 1 := by
        simp [M, hσ, r₀]
      rw [hself, one_mul]
      have hterm (t : Fin n) (ht : t ∈ univ.erase i) :
          v (M (σ t) t) ≤ μ (σ t) * Q ^ c v.val t := by
        have hne : σ t ≠ r₀ := fun h ↦ (mem_erase.mp ht).1 (σ.injective (h.trans hσ.symm))
        have hlt : (σ t).val < n - 1 := by
          have : (σ t).val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
          omega
        have hM : M (σ t) t = L v.val t (Y ⟨(σ t).val, hlt⟩) :=
          augMat_apply_lt _ _ hlt t
        rw [hM]
        have h := (SchmidtMinima.mixedEmbedding_mem_smul_approxBody_iff
          (hμ ⟨(σ t).val, by omega⟩)).mp (hY_body ⟨(σ t).val, hlt⟩) v t
        exact h
      calc ∏ t ∈ univ.erase i, v (M (σ t) t)
          ≤ ∏ t ∈ univ.erase i, (μ (σ t) * Q ^ c v.val t) :=
            prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) hterm
        _ = (∏ t ∈ univ.erase i, μ (σ t)) * ∏ t ∈ univ.erase i, Q ^ c v.val t := prod_mul_distrib
        _ = (∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) * ∏ j ∈ univ.erase i, Q ^ c v.val j := by
            congr 1
            refine prod_bij (fun t ht ↦ ⟨(σ t).val, ?_⟩)
              (fun _ _ ↦ mem_univ _) (fun t₁ _ t₂ _ h ↦ ?_) (fun k _ ↦ ?_) (fun _ _ ↦ rfl)
            · have hne : σ t ≠ r₀ := fun h ↦ (mem_erase.mp ht).1 (σ.injective (h.trans hσ.symm))
              have : (σ t).val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
              omega
            · exact σ.injective (Fin.ext (congrArg (Fin.val (n := n - 1)) h))
            · refine ⟨σ.symm ⟨k.val, by omega⟩, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
              · intro heq
                have := congrArg σ heq
                rw [Equiv.apply_symm_apply, hσ] at this
                have := congrArg Fin.val this
                simp only [r₀] at this
                omega
              · ext; simp
    · have hzero : v (M r₀ (σ.symm r₀)) = 0 := by
        have hne : σ.symm r₀ ≠ i := fun h ↦ hσ (by rw [← h, Equiv.apply_symm_apply])
        simp [M, r₀, Pi.single_eq_of_ne hne]
      have hprod0 : ∏ t : Fin n, v (M (σ t) t) = 0 :=
        prod_eq_zero (mem_univ (σ.symm r₀)) (by simpa only [Equiv.apply_symm_apply] using hzero)
      rw [hprod0]
      exact mul_nonneg (prod_nonneg fun k _ ↦ (hμ _).le)
        (prod_nonneg fun j _ ↦ (Real.rpow_pos_of_pos hQ _).le)
  have hle := Matrix.abv_det_le_factorial_mul_of_forall_perm M v.val hperm
  rw [Fintype.card_fin] at hle
  rw [mul_assoc]
  exact hle

/-- Local nonarchimedean bound on the dual coordinates `β_v = (A_vᵀ)⁻¹ *ᵥ cofactorVec Y` for
`v ∈ S₀`. -/
theorem dualCoord_finitePlace_le {n : ℕ} (hn : 2 ≤ n)
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    {c : AbsoluteValue K ℝ → Fin n → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {Y : Fin (n - 1) → Fin n → K} (hY : ∀ k, Y k ∈ approxModule S₀ L c Q)
    {v : FinitePlace K} (hv : v ∈ S₀) (i : Fin n) :
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun a b ↦ L v.val a (Pi.single b 1)
    v ((Aᵀ⁻¹ *ᵥ cofactorVec Y) i) ≤ (v A.det)⁻¹ * ∏ j ∈ univ.erase i, Q ^ c v.val j := by
  classical
  intro A
  have hA : IsUnit A.det := isUnit_det_formMatrix (hLfin v hv)
  have hdv : 0 < v A.det := FinitePlace.pos_iff.mpr hA.ne_zero
  rw [le_inv_mul_iff₀ hdv, ← map_mul,
    det_mul_dualCoord_eq_augMat_det (by omega) (L v.val) hA Y i]
  let M : Matrix (Fin n) (Fin n) K := augMat (fun k j ↦ L v.val j (Y k)) (Pi.single i 1)
  let r₀ : Fin n := ⟨n - 1, by omega⟩
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := IsNonarchimedean.finset_image_add_of_nonempty _ v.add_le
    (univ_nonempty (α := Equiv.Perm (Fin n)))
  refine hσ.trans ?_
  have hsm : v (Equiv.Perm.sign σ • ∏ t, M (σ t) t) = ∏ t, v (M (σ t) t) := by
    change v.val (Equiv.Perm.sign σ • ∏ t, M (σ t) t) = ∏ t, v.val (M (σ t) t)
    rw [v.val.map_units_int_smul, map_prod]
  rw [hsm]
  by_cases hσi : σ i = r₀
  · rw [← mul_prod_erase univ (fun t ↦ v (M (σ t) t)) (mem_univ i)]
    have hself : v (M (σ i) i) = 1 := by simp [M, hσi, r₀]
    rw [hself, one_mul]
    refine prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun t ht ↦ ?_
    have hne : σ t ≠ r₀ := fun h ↦ (mem_erase.mp ht).1 (σ.injective (h.trans hσi.symm))
    have hlt : (σ t).val < n - 1 := by
      have : (σ t).val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hM : M (σ t) t = L v.val t (Y ⟨(σ t).val, hlt⟩) := augMat_apply_lt _ _ hlt t
    rw [hM]
    have h := (mem_approxModule.mp (hY ⟨(σ t).val, hlt⟩)).1 v hv t
    rwa [abs_of_pos hQ] at h
  · have hzero : v (M r₀ (σ.symm r₀)) = 0 := by
      have hne : σ.symm r₀ ≠ i := fun h ↦ hσi (by rw [← h, Equiv.apply_symm_apply])
      simp [M, r₀, Pi.single_eq_of_ne hne]
    have hprod0 : ∏ t : Fin n, v (M (σ t) t) = 0 :=
      prod_eq_zero (mem_univ (σ.symm r₀)) (by simpa only [Equiv.apply_symm_apply] using hzero)
    rw [hprod0]
    exact prod_nonneg fun j _ ↦ (Real.rpow_pos_of_pos hQ _).le

/-- **Bombieri–Gubler Lemma 7.5.21 (Height Dichotomy)**.
Assume `2 ≤ n`, `approxWeight S₀ c = 0`, and `0 < δ`. Then there exist a threshold `Q₀ ≥ 1`, a
finite set `T₁` of proper subspaces of `Fin n → K`, and constants `c_lo > 0`, `C_lo`, `C_hi ≥ 0`,
`C₀` such that for every `Q ≥ Q₀` with `μ(Q, n - 2) ≤ Q ^ (-δ)` and every realizing basis `x` of
`(S₀, L, c, Q)`, setting `Y k = x k` (`k < n - 1`), `M₀ = cofactorVec Y`, and
`H = span (x '' {l | l < n - 1})`:
1. `H.relativeSubspaceLogHeight = Height.logHeight M₀ ≤ C_hi * Real.log Q + C₀`, and
2. either `H ∈ T₁` or `c_lo * Real.log Q - C_lo ≤ Height.logHeight M₀`. -/
theorem height_dichotomy {n : ℕ} (hn : 2 ≤ n)
    (S₀ : Finset (FinitePlace K))
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    {c : AbsoluteValue K ℝ → Fin n → ℝ} (hc0 : approxWeight S₀ c = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q₀ : ℝ) (T₁ : Finset (Submodule K (Fin n → K))) (c_lo C_lo C_hi C₀ : ℝ),
      1 ≤ Q₀ ∧
      (∀ W ∈ T₁, W ≠ ⊤) ∧
      0 < c_lo ∧ 0 ≤ C_hi ∧
      ∀ {Q : ℝ}, Q₀ ≤ Q →
        (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (n - 2) ≤ Q ^ (-δ) →
        ∀ {x : Fin n → Fin n → K},
          LinearIndependent K x →
          (∀ l, x l ∈ approxModule S₀ L c Q) →
          (∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈
            (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) →
          let Y : Fin (n - 1) → Fin n → K := fun k ↦ x ⟨k.val, by omega⟩
          let H : Submodule K (Fin n → K) := Submodule.span K (x '' {l : Fin n | l.val < n - 1})
          H.relativeSubspaceLogHeight = Height.logHeight (cofactorVec Y) ∧
          Height.logHeight (cofactorVec Y) ≤ C_hi * Real.log Q + C₀ ∧
          (H ∈ T₁ ∨ c_lo * Real.log Q - C_lo ≤ Height.logHeight (cofactorVec Y)) := by
  classical
  let D : ℕ := finrank ℚ K
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  -- Matrix of `L v` at each place.
  let A : AbsoluteValue K ℝ → Matrix (Fin n) (Fin n) K :=
    fun v ↦ Matrix.of fun a b ↦ L v a (Pi.single b 1)
  have hA_inf (v : InfinitePlace K) : IsUnit (A v.val).det := isUnit_det_formMatrix (hLinf v)
  have hA_fin (v : {v : FinitePlace K // v ∈ S₀}) : IsUnit (A v.val.val).det :=
    isUnit_det_formMatrix (hLfin v.val v.property)
  -- Support patterns `I` on `InfinitePlace K` and `S₀`.
  let Pattern := (InfinitePlace K → Finset (Fin n)) ×
    ({v : FinitePlace K // v ∈ S₀} → Finset (Fin n))
  let W_pat : Pattern → Submodule K (Fin n → K) := fun I ↦
    { carrier := {w | (∀ v : InfinitePlace K, ∀ i ∉ I.1 v, ((A v.val)ᵀ⁻¹ *ᵥ w) i = 0) ∧
        (∀ v : {v : FinitePlace K // v ∈ S₀}, ∀ i ∉ I.2 v, ((A v.val.val)ᵀ⁻¹ *ᵥ w) i = 0)}
      add_mem' := fun {u w} hu hw ↦
        ⟨fun v i hi ↦ by rw [Matrix.mulVec_add, Pi.add_apply, hu.1 v i hi, hw.1 v i hi, add_zero],
         fun v i hi ↦ by rw [Matrix.mulVec_add, Pi.add_apply, hu.2 v i hi, hw.2 v i hi, add_zero]⟩
      zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
      smul_mem' := fun a {w} hw ↦
        ⟨fun v i hi ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, hw.1 v i hi, smul_zero],
         fun v i hi ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, hw.2 v i hi, smul_zero]⟩ }
  -- Case 1 finite set of proper subspaces: all proper `W_pat(I).euclideanDual`.
  let T₁ : Finset (Submodule K (Fin n → K)) :=
    (Finset.univ.image fun I : Pattern ↦ (W_pat I).euclideanDual).filter (· ≠ ⊤)
  have hT₁_prop : ∀ W ∈ T₁, W ≠ ⊤ := fun _ hW ↦ (mem_filter.mp hW).2
  let supInf (I : Pattern) (v : InfinitePlace K) : ℝ :=
    if h : (I.1 v).Nonempty then (I.1 v).sup' h (fun i ↦ c v.val i) else 0
  let supFin (I : Pattern) (v : {v : FinitePlace K // v ∈ S₀}) : ℝ :=
    if h : (I.2 v).Nonempty then (I.2 v).sup' h (fun i ↦ c v.val.val i) else 0
  let S_max (I : Pattern) : ℝ :=
    (∑ v : InfinitePlace K, (v.mult : ℝ) * supInf I v) +
      ∑ v : {v : FinitePlace K // v ∈ S₀}, supFin I v
  have hcase1_I (I : Pattern) :
      ∃ Q_I : ℝ, 1 ≤ Q_I ∧
        ∀ {Q : ℝ}, Q_I ≤ Q →
          (∀ v : InfinitePlace K, (I.1 v).Nonempty) →
          (∀ v : {v : FinitePlace K // v ∈ S₀}, (I.2 v).Nonempty) →
          S_max I ≤ 0 →
          (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (n - 2) ≤ Q ^ (-δ) →
          ∀ {Y : Fin (n - 1) → Fin n → K},
            (∀ k, Y k ∈ approxModule S₀ L c Q) →
            (∀ k : Fin (n - 1), (fun j ↦ mixedEmbedding K (Y k j)) ∈
              (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) k.val •
                approxBody L c Q) →
            ∀ w ∈ W_pat I, ∀ k : Fin (n - 1), w ⬝ᵥ Y k = 0 := by
    let b := Module.finBasis K (W_pat I)
    obtain ⟨q, hq_pos, hq_le⟩ := exists_pos_natCast_mul_finitePlace_le_one
      (fun p : Fin (finrank K (W_pat I)) × Fin n ↦ (b p.1 : Fin n → K) p.2)
    let w_int : Fin (finrank K (W_pat I)) → Fin n → K :=
      fun t j ↦ (q : K) * (b t : Fin n → K) j
    have hw_mem (t : Fin (finrank K (W_pat I))) : w_int t ∈ W_pat I := by
      have : w_int t = (q : K) • (b t : Fin n → K) := by ext j; simp [w_int]
      rw [this]
      exact (W_pat I).smul_mem _ (b t).property
    let C_t : Fin (finrank K (W_pat I)) → ℝ := fun t ↦
      (∏ v : InfinitePlace K,
        (∑ i : Fin n, v (((A v.val)ᵀ⁻¹ *ᵥ w_int t) i)) ^ v.mult) *
      ∏ v : {v : FinitePlace K // v ∈ S₀},
        ∑ i : Fin n, v.val (((A v.val.val)ᵀ⁻¹ *ᵥ w_int t) i)
    let C_I : ℝ := 1 + ∑ t : Fin (finrank K (W_pat I)), C_t t
    have hCI_ge1 : 1 ≤ C_I := by
      have hnonneg : 0 ≤ ∑ t : Fin (finrank K (W_pat I)), C_t t :=
        sum_nonneg fun t _ ↦ mul_nonneg
          (prod_nonneg fun _ _ ↦ pow_nonneg (sum_nonneg fun _ _ ↦ apply_nonneg _ _) _)
          (prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _)
      linarith
    let Q_I : ℝ := max 1 ((C_I + 1) ^ ((1 : ℝ) / (D * δ)))
    refine ⟨Q_I, le_max_left _ _, fun {Q} hQI hne1 hne2 hSmax hμ_le {Y} hY_mod hY_body w hw k ↦ ?_⟩
    have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQI
    have hQ : 0 < Q := lt_of_lt_of_le one_pos hQ1
    have hQ_gt : C_I < Q ^ (D * δ) := by
      have h1 : (C_I + 1) ^ ((1 : ℝ) / (D * δ)) ≤ Q := (le_max_right _ _).trans hQI
      have h2 := Real.rpow_le_rpow (by positivity) h1 (mul_pos hD_pos hδ).le
      rw [← Real.rpow_mul (by positivity)] at h2
      have hcancel : (1 : ℝ) / (D * δ) * (D * δ) = 1 := by
        field_simp [(mul_pos hD_pos hδ).ne']
      rw [hcancel, Real.rpow_one] at h2
      linarith
    -- First show `w_int t ⬝ᵥ Y k = 0` for every basis index `t`.
    have hbasis_zero (t : Fin (finrank K (W_pat I))) : w_int t ⬝ᵥ Y k = 0 := by
      by_contra hne
      have hout (v : FinitePlace K) (hv : v ∉ S₀) : v (w_int t ⬝ᵥ Y k) ≤ 1 := by
        rw [dotProduct]
        obtain ⟨j, -, hj⟩ := IsNonarchimedean.finset_image_add_of_nonempty
          (fun j : Fin n ↦ w_int t j * Y k j) v.add_le ⟨⟨0, by omega⟩, mem_univ _⟩
        refine hj.trans ?_
        rw [map_mul]
        exact (mul_le_mul (hq_le (t, j) v) ((mem_approxModule.mp (hY_mod k)).2 v hv j)
          (apply_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
      have hone := NumberField.one_le_prod_apply_of_forall_le_one S₀ hne hout
      have hμk_pos : 0 < (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) k.val :=
        successiveMinimum_approx_pos hLinf hLfin c hQ (by omega)
      have hμk_le : (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) k.val ≤ Q ^ (-δ) :=
        (successiveMinimum_approx_mono hLinf hLfin c hQ (by omega) (by omega)).trans hμ_le
      have hinf_t (v : InfinitePlace K) :
          v (w_int t ⬝ᵥ Y k) ≤
            (∑ i : Fin n, v (((A v.val)ᵀ⁻¹ *ᵥ w_int t) i)) * Q ^ (-δ) * Q ^ supInf I v := by
        set γ := (A v.val)ᵀ⁻¹ *ᵥ w_int t
        have hAt : IsUnit (A v.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_inf v
        have hdot : w_int t ⬝ᵥ Y k = ∑ i ∈ I.1 v, γ i * L v.val i (Y k) := by
          have hw_eq : w_int t = (A v.val)ᵀ *ᵥ γ := by
            simp only [γ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
          have h1 : w_int t ⬝ᵥ Y k = γ ⬝ᵥ (A v.val *ᵥ Y k) := by
            rw [hw_eq, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
          rw [h1, dotProduct, ← sum_subset (subset_univ (I.1 v))]
          · refine sum_congr rfl fun i _ ↦ ?_
            congr 1
            have hY_exp : Y k = ∑ j : Fin n, Y k j • Pi.single j (1 : K) := by
              ext m; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hY_exp, map_sum]
            simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, map_smul, smul_eq_mul,
              mul_comm]
          · intro i _ hi
            rw [show γ i = 0 from (hw_mem t).1 v i hi, zero_mul]
        rw [hdot]
        calc v (∑ i ∈ I.1 v, γ i * L v.val i (Y k))
            ≤ ∑ i ∈ I.1 v, v (γ i) * v (L v.val i (Y k)) := by
              refine (v.val.sum_le _ _).trans_eq ?_
              exact sum_congr rfl fun i _ ↦ map_mul v _ _
          _ ≤ ∑ i ∈ I.1 v, v (γ i) * (Q ^ (-δ) * Q ^ supInf I v) := by
              refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
              have h1 := (SchmidtMinima.mixedEmbedding_mem_smul_approxBody_iff hμk_pos).mp
                (hY_body k) v i
              refine h1.trans (mul_le_mul hμk_le ?_ (Real.rpow_pos_of_pos hQ _).le
                (Real.rpow_pos_of_pos hQ _).le)
              refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
              simp only [supInf, hne1 v, ↓reduceDIte]
              exact Finset.le_sup' (fun i ↦ c v.val i) hi
          _ = (∑ i ∈ I.1 v, v (γ i)) * (Q ^ (-δ) * Q ^ supInf I v) := by rw [← sum_mul]
          _ ≤ (∑ i : Fin n, v (γ i)) * (Q ^ (-δ) * Q ^ supInf I v) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact sum_le_univ_sum_of_nonneg fun _ ↦ apply_nonneg _ _
          _ = (∑ i : Fin n, v (γ i)) * Q ^ (-δ) * Q ^ supInf I v := by ring
      have hfin_t (v : {v : FinitePlace K // v ∈ S₀}) :
          v.val (w_int t ⬝ᵥ Y k) ≤
            (∑ i : Fin n, v.val (((A v.val.val)ᵀ⁻¹ *ᵥ w_int t) i)) * Q ^ supFin I v := by
        set γ := (A v.val.val)ᵀ⁻¹ *ᵥ w_int t
        have hAt : IsUnit (A v.val.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_fin v
        have hdot : w_int t ⬝ᵥ Y k = ∑ i ∈ I.2 v, γ i * L v.val.val i (Y k) := by
          have hw_eq : w_int t = (A v.val.val)ᵀ *ᵥ γ := by
            simp only [γ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
          have h1 : w_int t ⬝ᵥ Y k = γ ⬝ᵥ (A v.val.val *ᵥ Y k) := by
            rw [hw_eq, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
          rw [h1, dotProduct, ← sum_subset (subset_univ (I.2 v))]
          · refine sum_congr rfl fun i _ ↦ ?_
            congr 1
            have hY_exp : Y k = ∑ j : Fin n, Y k j • Pi.single j (1 : K) := by
              ext m; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hY_exp, map_sum]
            simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, map_smul, smul_eq_mul,
              mul_comm]
          · intro i _ hi
            rw [show γ i = 0 from (hw_mem t).2 v i hi, zero_mul]
        rw [hdot]
        calc v.val (∑ i ∈ I.2 v, γ i * L v.val.val i (Y k))
            ≤ ∑ i ∈ I.2 v, v.val (γ i) * v.val (L v.val.val i (Y k)) := by
              refine (v.val.val.sum_le _ _).trans_eq ?_
              exact sum_congr rfl fun i _ ↦ map_mul v.val _ _
          _ ≤ ∑ i ∈ I.2 v, v.val (γ i) * Q ^ supFin I v := by
              refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
              have h1 := (mem_approxModule.mp (hY_mod k)).1 v.val v.property i
              rw [abs_of_pos hQ] at h1
              refine h1.trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_)
              simp only [supFin, hne2 v, ↓reduceDIte]
              exact Finset.le_sup' (fun i ↦ c v.val.val i) hi
          _ = (∑ i ∈ I.2 v, v.val (γ i)) * Q ^ supFin I v := by rw [← sum_mul]
          _ ≤ (∑ i : Fin n, v.val (γ i)) * Q ^ supFin I v := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact sum_le_univ_sum_of_nonneg fun _ ↦ apply_nonneg _ _
      have hprod_lt : (∏ v : InfinitePlace K, v (w_int t ⬝ᵥ Y k) ^ v.mult) *
          ∏ v ∈ S₀, v (w_int t ⬝ᵥ Y k) < 1 := by
        have h1 : ∏ v : InfinitePlace K, v (w_int t ⬝ᵥ Y k) ^ v.mult ≤
            ∏ v : InfinitePlace K,
              ((∑ i : Fin n, v (((A v.val)ᵀ⁻¹ *ᵥ w_int t) i)) * Q ^
                  (-δ) * Q ^ supInf I v) ^ v.mult :=
          prod_le_prod₀ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
            fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (hinf_t v) _
        have h2 : ∏ v ∈ S₀, v (w_int t ⬝ᵥ Y k) ≤
            ∏ v : {v : FinitePlace K // v ∈ S₀},
              ((∑ i : Fin n, v.val (((A v.val.val)ᵀ⁻¹ *ᵥ w_int t) i)) * Q ^ supFin I v) := by
          rw [← Finset.prod_coe_sort S₀]
          exact prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun v _ ↦ hfin_t v
        have hS_prod :
            (∏ v : InfinitePlace K, (Q ^ supInf I v) ^ v.mult) *
              ∏ v : {v : FinitePlace K // v ∈ S₀}, Q ^ supFin I v = Q ^ S_max I := by
          dsimp only [S_max]
          rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_sum_of_pos hQ]
          congr 1
          refine prod_congr rfl fun v _ ↦ ?_
          rw [← Real.rpow_natCast (Q ^ _) v.mult, ← Real.rpow_mul hQ.le, mul_comm]
        have hQ_neg : (Q ^ (-δ)) ^ D = (Q ^ (D * δ))⁻¹ := by
          rw [← Real.rpow_natCast (Q ^ _) D, ← Real.rpow_mul hQ.le, ← Real.rpow_neg hQ.le]
          congr 1; ring
        have hCt_le : C_t t ≤ C_I := by
          have hsum := single_le_sum (f := C_t) (fun s _ ↦ mul_nonneg
            (prod_nonneg fun _ _ ↦ pow_nonneg (sum_nonneg fun _ _ ↦ apply_nonneg _ _) _)
            (prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _)) (mem_univ t)
          linarith
        have hS_le1 : Q ^ S_max I ≤ 1 := by
          simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hQ1 hSmax
        calc (∏ v : InfinitePlace K, v (w_int t ⬝ᵥ Y k) ^ v.mult) *
                ∏ v ∈ S₀, v (w_int t ⬝ᵥ Y k)
            ≤ (∏ v : InfinitePlace K,
                  ((∑ i : Fin n, v (((A v.val)ᵀ⁻¹ *ᵥ w_int t) i)) * Q ^ (-δ) *
                    Q ^ supInf I v) ^ v.mult) *
                ∏ v : {v : FinitePlace K // v ∈ S₀},
                  ((∑ i : Fin n, v.val (((A v.val.val)ᵀ⁻¹ *ᵥ w_int t) i)) * Q ^ supFin I v) :=
              mul_le_mul h1 h2 (prod_nonneg fun _ _ ↦ apply_nonneg _ _)
                (prod_nonneg fun _ _ ↦ by positivity)
          _ = C_t t * (Q ^ (D * δ))⁻¹ * Q ^ S_max I := by
              simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
                C_t, D]
              rw [← hQ_neg, ← hS_prod]
              ring
          _ ≤ C_I * (Q ^ (D * δ))⁻¹ * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hCt_le (by positivity)) hS_le1
                (Real.rpow_pos_of_pos hQ _).le (by positivity)
          _ < 1 := by
              rw [mul_one, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hQ _)]
              exact hQ_gt
      linarith [hone, hprod_lt]
    -- Express `w ∈ W_pat I` in the basis `b` and conclude `w ⬝ᵥ Y k = 0`.
    have hw_exp : w = ∑ t, (b.repr ⟨w, hw⟩ t / (q : K)) • w_int t := by
      have h1 := b.sum_repr ⟨w, hw⟩
      have h2 : w = ∑ t, b.repr ⟨w, hw⟩ t • (b t : Fin n → K) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h1.symm
      refine h2.trans (sum_congr rfl fun t _ ↦ ?_)
      ext j
      have hq_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      simp only [Pi.smul_apply, smul_eq_mul, w_int]
      field_simp [hq_ne]
    rw [hw_exp, sum_dotProduct]
    exact sum_eq_zero fun t _ ↦ by rw [smul_dotProduct, hbasis_zero t, smul_zero]
  choose Q_pat hQ_pat1 hQ_pat using hcase1_I
  let Q₀ : ℝ := max 1 (∑ I : Pattern, Q_pat I)
  have hQ₀1 : 1 ≤ Q₀ := le_max_left _ _
  have hQ_pat_le (I : Pattern) : Q_pat I ≤ Q₀ :=
    (single_le_sum (f := Q_pat) (fun J _ ↦ zero_le_one.trans (hQ_pat1 J)) (mem_univ I)).trans
      (le_max_right _ _)
  -- Case 2 constants (from local Liouville + local dual bounds).
  let s_places : ℕ := Fintype.card (InfinitePlace K) + S₀.card
  have hs_pos : (0 : ℝ) < s_places := by
    have hinf_pos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    exact_mod_cast (by omega : 0 < s_places)
  let c_lo : ℝ := ((n - 1 : ℕ) : ℝ) * D * δ / s_places
  have hc_lo_pos : 0 < c_lo := div_pos (mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n - 1))
    hD_pos) hδ) hs_pos
  -- Row sup-norms and heights of `(A v)ᵀ⁻¹` at each place.
  have hrow_inf_pos (v : InfinitePlace K) (i : Fin n) :
      0 < ⨆ j : Fin n, v (((A v.val)ᵀ⁻¹) i j) := by
    have hAt : IsUnit (A v.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_inf v
    have hrow_ne : (fun j ↦ ((A v.val)ᵀ⁻¹) i j) ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (A v.val)ᵀ hAt) i) i
      simp [Matrix.mul_apply, h0] at h1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrow_ne
    exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
      (Finite.le_ciSup (fun j ↦ v (((A v.val)ᵀ⁻¹) i j)) j)
  have hrow_fin_pos (v : {v : FinitePlace K // v ∈ S₀}) (i : Fin n) :
      0 < ⨆ j : Fin n, v.val (((A v.val.val)ᵀ⁻¹) i j) := by
    have hAt : IsUnit (A v.val.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_fin v
    have hrow_ne : (fun j ↦ ((A v.val.val)ᵀ⁻¹) i j) ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (A v.val.val)ᵀ hAt) i) i
      simp [Matrix.mul_apply, h0] at h1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrow_ne
    exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
      (Finite.le_ciSup (fun j ↦ v.val (((A v.val.val)ᵀ⁻¹) i j)) j)
  let K_inf (v : InfinitePlace K) (i : Fin n) : ℝ :=
    ((n : ℝ) ^ D * Height.mulHeight (fun j ↦ ((A v.val)ᵀ⁻¹) i j) /
      (⨆ j : Fin n, v (((A v.val)ᵀ⁻¹) i j)) ^ v.mult) *
    ((n.factorial : ℝ) / v (A v.val).det) ^ v.mult
  let K_fin (v : {v : FinitePlace K // v ∈ S₀}) (i : Fin n) : ℝ :=
    ((n : ℝ) ^ D * Height.mulHeight (fun j ↦ ((A v.val.val)ᵀ⁻¹) i j) /
      ⨆ j : Fin n, v.val (((A v.val.val)ᵀ⁻¹) i j)) *
    (v.val (A v.val.val).det)⁻¹
  have hK_inf_pos (v : InfinitePlace K) (i : Fin n) : 0 < K_inf v i := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hdv : 0 < v (A v.val).det := InfinitePlace.pos_iff.mpr (hA_inf v).ne_zero
    exact mul_pos (div_pos (mul_pos (pow_pos hn_pos _) (Height.mulHeight_pos _))
      (pow_pos (hrow_inf_pos v i) _)) (pow_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      hdv) _)
  have hK_fin_pos (v : {v : FinitePlace K // v ∈ S₀}) (i : Fin n) : 0 < K_fin v i := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hdv : 0 < v.val (A v.val.val).det := FinitePlace.pos_iff.mpr (hA_fin v).ne_zero
    exact mul_pos (div_pos (mul_pos (pow_pos hn_pos _) (Height.mulHeight_pos _))
      (hrow_fin_pos v i)) (inv_pos.mpr hdv)
  let K_glob : ℝ :=
    (∏ v : InfinitePlace K, ∑ i : Fin n, K_inf v i) *
      ∏ v : {v : FinitePlace K // v ∈ S₀}, ∑ i : Fin n, K_fin v i
  have hK_glob_pos : 0 < K_glob :=
    mul_pos (prod_pos fun v _ ↦ sum_pos (fun i _ ↦ hK_inf_pos v i)
      ⟨⟨0, by omega⟩, mem_univ _⟩)
      (prod_pos fun v _ ↦ sum_pos (fun i _ ↦ hK_fin_pos v i) ⟨⟨0, by omega⟩, mem_univ _⟩)
  let C_lo : ℝ := Real.log K_glob / s_places
  -- Upper bound constants for `logHeight (cofactorVec Y)`.
  let U_inf (v : InfinitePlace K) : ℝ :=
    max 1 ((∑ j : Fin n, ∑ i : Fin n, v ((A v.val)ᵀ j i)) * ((n.factorial : ℝ) / v (A v.val).det))
  let U_fin (v : {v : FinitePlace K // v ∈ S₀}) : ℝ :=
    max 1 ((∑ j : Fin n, ∑ i : Fin n, v.val ((A v.val.val)ᵀ j i)) * (v.val (A v.val.val).det)⁻¹)
  have hU_inf_ge1 (v : InfinitePlace K) : 1 ≤ U_inf v := le_max_left _ _
  have hU_fin_ge1 (v : {v : FinitePlace K // v ∈ S₀}) : 1 ≤ U_fin v := le_max_left _ _
  let C_up : ℝ := (∏ v : InfinitePlace K, U_inf v ^ v.mult) *
    ∏ v : {v : FinitePlace K // v ∈ S₀}, U_fin v
  have hC_up_ge1 : 1 ≤ C_up :=
    one_le_mul_of_one_le_of_one_le
      (by simpa using prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun v _ ↦ one_le_pow₀ (hU_inf_ge1 v))
      (by simpa using prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun v _ ↦ hU_fin_ge1 v)
  let C_hi : ℝ := approxAbsWeight S₀ c
  let C₀ : ℝ := Real.log C_up
  refine ⟨Q₀, T₁, c_lo, C_lo, C_hi, C₀, hQ₀1, hT₁_prop, hc_lo_pos,
    approxAbsWeight_nonneg S₀ c, fun {Q} hQ0 hμ_le {x} hx_li hx_mod hx_body ↦ ?_⟩
  intro Y H
  have hQ1 : 1 ≤ Q := hQ₀1.trans hQ0
  have hQ : 0 < Q := lt_of_lt_of_le one_pos hQ1
  set μ : Fin n → ℝ := fun k ↦
    (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) k
  have hμ_pos (k : Fin n) : 0 < μ k := successiveMinimum_approx_pos hLinf hLfin c hQ k.isLt
  have hY_mod (k : Fin (n - 1)) : Y k ∈ approxModule S₀ L c Q := hx_mod ⟨k.val, by omega⟩
  have hY_body (k : Fin (n - 1)) :
      (fun j ↦ mixedEmbedding K (Y k j)) ∈ μ ⟨k.val, by omega⟩ • approxBody L c Q :=
    hx_body ⟨k.val, by omega⟩
  set M₀ : Fin n → K := cofactorVec Y
  have hM₀_ne : M₀ ≠ 0 := cofactorVec_ne_zero (by omega) hx_li
  have hdual : H.euclideanDual = K ∙ M₀ := euclideanDual_span_init_eq hn hx_li
  have hH_ht : H.relativeSubspaceLogHeight = Height.logHeight M₀ := by
    rw [← Submodule.relativeSubspaceLogHeight_euclideanDual, hdual,
      Submodule.relativeSubspaceLogHeight_span_singleton]
  have hμ_k_le (k : Fin (n - 1)) : μ ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ ≤
      Q ^ (-δ) := by
    dsimp only [μ]
    have hk := k.isLt
    exact (successiveMinimum_approx_mono hLinf hLfin c hQ (show k.val ≤ n - 2 by omega)
      (by omega)).trans hμ_le
  have hμ_prod_le : ∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩ ≤ Q ^ (-((n - 1 : ℕ) : ℝ) * δ) := by
    calc ∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩
        ≤ ∏ _k : Fin (n - 1), Q ^ (-δ) :=
          prod_le_prod₀ (fun k _ ↦ (hμ_pos _).le) fun k _ ↦ hμ_k_le k
      _ = (Q ^ (-δ)) ^ (n - 1) := by simp
      _ = Q ^ (-((n - 1 : ℕ) : ℝ) * δ) := by
          rw [← Real.rpow_natCast (Q ^ _) (n - 1), ← Real.rpow_mul hQ.le]
          congr 1; ring
  have hμ_prod_le1 : ∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩ ≤ 1 := by
    refine hμ_prod_le.trans ?_
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hQ1
      (show -((n - 1 : ℕ) : ℝ) * δ ≤ 0 by
        nlinarith [show (0 : ℝ) ≤ (n - 1 : ℕ) from Nat.cast_nonneg _, hδ])
  -- Part A: Upper bound `Height.logHeight M₀ ≤ C_hi * Real.log Q + C₀`.
  have hM₀_upper : Height.logHeight M₀ ≤ C_hi * Real.log Q + C₀ := by
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hmul_le : Height.mulHeight M₀ ≤ C_up * Q ^ approxAbsWeight S₀ c := by
      rw [NumberField.mulHeight_eq hM₀_ne]
      have hinf_sup (v : InfinitePlace K) :
          ⨆ j : Fin n, v (M₀ j) ≤ U_inf v * Q ^ (∑ k : Fin n, |c v.val k|) := by
        refine ciSup_le fun j ↦ ?_
        have hAt : IsUnit (A v.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_inf v
        have hMj : M₀ j = ∑ i : Fin n, (A v.val)ᵀ j i * ((A v.val)ᵀ⁻¹ *ᵥ M₀) i := by
          have := congrFun (show (A v.val)ᵀ *ᵥ ((A v.val)ᵀ⁻¹ *ᵥ M₀) = M₀ by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]) j
          simpa [Matrix.mulVec, dotProduct] using this.symm
        rw [hMj]
        calc v (∑ i : Fin n, (A v.val)ᵀ j i * ((A v.val)ᵀ⁻¹ *ᵥ M₀) i)
            ≤ ∑ i : Fin n, v ((A v.val)ᵀ j i) * v (((A v.val)ᵀ⁻¹ *ᵥ M₀) i) := by
              refine (v.val.sum_le _ _).trans_eq ?_
              exact sum_congr rfl fun i _ ↦ map_mul v _ _
          _ ≤ ∑ i : Fin n, v ((A v.val)ᵀ j i) *
                (((n.factorial : ℝ) / v (A v.val).det) * Q ^ (∑ k : Fin n, |c v.val k|)) := by
              refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
              have hdb := dualCoord_infinitePlace_le hn hLinf hQ hμ_pos hY_body v i
              dsimp only at hdb
              refine hdb.trans ?_
              have hprod_erase :
                  ∏ t ∈ univ.erase i, Q ^ c v.val t ≤ Q ^ (∑ k : Fin n, |c v.val k|) := by
                rw [← Real.rpow_sum_of_pos hQ]
                refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
                calc ∑ t ∈ univ.erase i, c v.val t
                    ≤ ∑ t ∈ univ.erase i, |c v.val t| := sum_le_sum fun _ _ ↦ le_abs_self _
                  _ ≤ ∑ k : Fin n, |c v.val k| := sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
              calc ((n.factorial : ℝ) / v (A v.val).det) * (∏ k : Fin (n -
                  1), μ ⟨k.val, by omega⟩) *
                      ∏ t ∈ univ.erase i, Q ^ c v.val t
                  ≤ ((n.factorial : ℝ) / v (A v.val).det) * 1 * Q ^ (∑ k : Fin n, |c v.val k|) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left hμ_prod_le1 (by positivity))
                      hprod_erase (prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hQ _).le)
                      (by positivity)
                _ = ((n.factorial : ℝ) / v (A v.val).det) * Q ^ (∑ k : Fin n, |c v.val k|) := by
                    ring
          _ = (∑ i : Fin n, v ((A v.val)ᵀ j i)) *
                ((n.factorial : ℝ) / v (A v.val).det) * Q ^ (∑ k : Fin n, |c v.val k|) := by
              rw [← sum_mul, mul_assoc]
          _ ≤ U_inf v * Q ^ (∑ k : Fin n, |c v.val k|) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hQ _).le
              refine le_trans ?_ (le_max_right 1 _)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact single_le_sum (f := fun j' ↦ ∑ i, v ((A v.val)ᵀ j' i))
                (fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _) (mem_univ j)
      have hfin_sup (v : {v : FinitePlace K // v ∈ S₀}) :
          ⨆ j : Fin n, v.val (M₀ j) ≤ U_fin v * Q ^ (∑ k : Fin n, |c v.val.val k|) := by
        refine ciSup_le fun j ↦ ?_
        have hAt : IsUnit (A v.val.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_fin v
        have hMj : M₀ j = ∑ i : Fin n, (A v.val.val)ᵀ j i * ((A v.val.val)ᵀ⁻¹ *ᵥ M₀) i := by
          have := congrFun (show (A v.val.val)ᵀ *ᵥ ((A v.val.val)ᵀ⁻¹ *ᵥ M₀) = M₀ by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]) j
          simpa [Matrix.mulVec, dotProduct] using this.symm
        rw [hMj]
        calc v.val (∑ i : Fin n, (A v.val.val)ᵀ j i * ((A v.val.val)ᵀ⁻¹ *ᵥ M₀) i)
            ≤ ∑ i : Fin n, v.val ((A v.val.val)ᵀ j i) * v.val (((A v.val.val)ᵀ⁻¹ *ᵥ M₀) i) := by
              refine (v.val.val.sum_le _ _).trans_eq ?_
              exact sum_congr rfl fun i _ ↦ map_mul v.val _ _
          _ ≤ ∑ i : Fin n, v.val ((A v.val.val)ᵀ j i) *
                ((v.val (A v.val.val).det)⁻¹ * Q ^ (∑ k : Fin n, |c v.val.val k|)) := by
              refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _)
              have hdb := dualCoord_finitePlace_le hn hLfin hQ hY_mod v.property i
              dsimp only at hdb
              refine hdb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              rw [← Real.rpow_sum_of_pos hQ]
              refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
              calc ∑ t ∈ univ.erase i, c v.val.val t
                  ≤ ∑ t ∈ univ.erase i, |c v.val.val t| := sum_le_sum fun _ _ ↦ le_abs_self _
                _ ≤ ∑ k : Fin n, |c v.val.val k| := sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
          _ = (∑ i : Fin n, v.val ((A v.val.val)ᵀ j i)) * (v.val (A v.val.val).det)⁻¹ *
                Q ^ (∑ k : Fin n, |c v.val.val k|) := by rw [← sum_mul, mul_assoc]
          _ ≤ U_fin v * Q ^ (∑ k : Fin n, |c v.val.val k|) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hQ _).le
              refine le_trans ?_ (le_max_right 1 _)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact single_le_sum (f := fun j' ↦ ∑ i, v.val ((A v.val.val)ᵀ j' i))
                (fun _ _ ↦ sum_nonneg fun _ _ ↦ apply_nonneg _ _) (mem_univ j)
      have hfin_out (v : FinitePlace K) (hv : v ∉ S₀) : ⨆ j : Fin n, v (M₀ j) ≤ 1 :=
        ciSup_le fun j ↦ cofactorVec_finitePlace_le_one hY_mod hv j
      have hfin_prod_le :
          ∏ᶠ v : FinitePlace K, (⨆ j : Fin n, v (M₀ j)) ≤
            ∏ v : {v : FinitePlace K // v ∈ S₀}, (U_fin v * Q ^
                (∑ k : Fin n, |c v.val.val k|)) := by
        have hsupp : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ j : Fin n, v (M₀ j)) :=
          NumberField.FinitePlace.hasFiniteMulSupport_iSup hM₀_ne
        let S₁ : Finset (FinitePlace K) := S₀ ∪ hsupp.toFinset
        have hfp : ∏ᶠ v : FinitePlace K, (⨆ j : Fin n, v (M₀ j)) =
            ∏ v ∈ S₁, ⨆ j : Fin n, v (M₀ j) :=
          finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
            exact mem_union_right S₀ (hsupp.mem_toFinset.mpr hv)
        rw [hfp, ← Finset.prod_sdiff (subset_union_left (s₁ := S₀) (s₂ := hsupp.toFinset))]
        calc (∏ v ∈ S₁ \ S₀, ⨆ j : Fin n, v (M₀ j)) * ∏ v ∈ S₀, ⨆ j : Fin n, v (M₀ j)
            ≤ 1 * ∏ v ∈ S₀, ⨆ j : Fin n, v (M₀ j) := mul_le_mul_of_nonneg_right
              ((prod_le_prod₀ (fun v _ ↦ Real.iSup_nonneg fun j ↦ apply_nonneg v (M₀ j))
                fun v hv ↦ hfin_out v (mem_sdiff.mp hv).2).trans_eq prod_const_one)
              (prod_nonneg fun v _ ↦ Real.iSup_nonneg fun j ↦ apply_nonneg v (M₀ j))
          _ = ∏ v : {v : FinitePlace K // v ∈ S₀}, ⨆ j : Fin n, v.val (M₀ j) := by
              rw [one_mul, ← Finset.prod_coe_sort S₀]
          _ ≤ _ := prod_le_prod₀ (fun v _ ↦ Real.iSup_nonneg fun j ↦ apply_nonneg v.val (M₀ j))
              fun v _ ↦ hfin_sup v
      have hinf_prod_le :
          ∏ v : InfinitePlace K, (⨆ j : Fin n, v (M₀ j)) ^ v.mult ≤
            ∏ v : InfinitePlace K, (U_inf v * Q ^ (∑ k : Fin n, |c v.val k|)) ^ v.mult :=
        prod_le_prod₀ (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun j ↦ apply_nonneg v (M₀ j)) _)
          fun v _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg fun j ↦ apply_nonneg v (M₀ j))
            (hinf_sup v) _
      refine (mul_le_mul hinf_prod_le hfin_prod_le
        (finprod_nonneg fun v ↦ Real.iSup_nonneg fun j ↦ apply_nonneg v (M₀ j))
        (prod_nonneg fun _ _ ↦ by positivity)).trans_eq ?_
      have hrpow_abs :
          (∏ v : InfinitePlace K, (Q ^ (∑ k : Fin n, |c v.val k|)) ^ v.mult) *
            ∏ v : {v : FinitePlace K // v ∈ S₀}, Q ^ (∑ k : Fin n, |c v.val.val k|) =
          Q ^ approxAbsWeight S₀ c := by
        rw [approxAbsWeight_eq_approxWeight_abs, rpow_approxWeight S₀ _ hQ,
          ← Finset.prod_coe_sort S₀]
        congr 1
        · exact prod_congr rfl fun v _ ↦ by rw [Real.rpow_sum_of_pos hQ]
        · exact prod_congr rfl fun v _ ↦ by rw [Real.rpow_sum_of_pos hQ]
      simp only [mul_pow, prod_mul_distrib, C_up]
      calc (∏ v : InfinitePlace K, U_inf v ^ v.mult) *
              (∏ v : InfinitePlace K, (Q ^ ∑ k : Fin n, |c v.val k|) ^ v.mult) *
              ((∏ v : {v // v ∈ S₀}, U_fin v) *
                ∏ v : {v // v ∈ S₀}, Q ^ ∑ k : Fin n, |c v.val.val k|)
          = ((∏ v : InfinitePlace K, U_inf v ^ v.mult) * ∏ v : {v // v ∈ S₀}, U_fin v) *
              ((∏ v : InfinitePlace K, (Q ^ ∑ k : Fin n, |c v.val k|) ^ v.mult) *
                ∏ v : {v // v ∈ S₀}, Q ^ ∑ k : Fin n, |c v.val.val k|) := by ring
        _ = _ := by rw [hrpow_abs]
    rw [Height.logHeight_eq_log_mulHeight]
    calc Real.log (Height.mulHeight M₀)
        ≤ Real.log (C_up * Q ^ approxAbsWeight S₀ c) :=
          Real.log_le_log (Height.mulHeight_pos M₀) hmul_le
      _ = C_hi * Real.log Q + C₀ := by
          rw [Real.log_mul (lt_of_lt_of_le one_pos hC_up_ge1).ne' (Real.rpow_pos_of_pos hQ _).ne',
            Real.log_rpow hQ]
          ring
  refine ⟨hH_ht, hM₀_upper, ?_⟩
  -- Part B: Dichotomy according to the sign of `S_max I` for the support pattern `I` of `M₀`.
  let I : Pattern :=
    (fun v ↦ univ.filter fun i ↦ ((A v.val)ᵀ⁻¹ *ᵥ M₀) i ≠ 0,
     fun v ↦ univ.filter fun i ↦ ((A v.val.val)ᵀ⁻¹ *ᵥ M₀) i ≠ 0)
  have hM₀_mem_WI : M₀ ∈ W_pat I := by
    refine ⟨fun v i hi ↦ ?_, fun v i hi ↦ ?_⟩
    · simpa [I] using hi
    · simpa [I] using hi
  have hne1 (v : InfinitePlace K) : (I.1 v).Nonempty := by
    have hAt : IsUnit (A v.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_inf v
    have hβ_ne : (A v.val)ᵀ⁻¹ *ᵥ M₀ ≠ 0 := fun h0 ↦ hM₀_ne <| by
      calc M₀ = (A v.val)ᵀ *ᵥ ((A v.val)ᵀ⁻¹ *ᵥ M₀) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ_ne
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hne2 (v : {v : FinitePlace K // v ∈ S₀}) : (I.2 v).Nonempty := by
    have hAt : IsUnit (A v.val.val)ᵀ.det := by simpa only [Matrix.det_transpose] using hA_fin v
    have hβ_ne : (A v.val.val)ᵀ⁻¹ *ᵥ M₀ ≠ 0 := fun h0 ↦ hM₀_ne <| by
      calc M₀ = (A v.val.val)ᵀ *ᵥ ((A v.val.val)ᵀ⁻¹ *ᵥ M₀) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ_ne
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  by_cases hS : S_max I ≤ 0
  · -- Case 1: `S_max I ≤ 0`, so `W_pat I = H.euclideanDual`, hence `H ∈ T₁`.
    left
    have hWI_le : W_pat I ≤ H.euclideanDual := by
      intro w hw
      rw [Submodule.mem_euclideanDual_span]
      rintro _ ⟨l, hl, rfl⟩
      rw [dotProduct_comm]
      exact hQ_pat I ((hQ_pat_le I).trans hQ0) hne1 hne2 hS hμ_le hY_mod hY_body w hw ⟨l.val, hl⟩
    have hWI_ge : H.euclideanDual ≤ W_pat I := by
      rw [hdual, Submodule.span_singleton_le_iff_mem]
      exact hM₀_mem_WI
    have hWI_eq : W_pat I = H.euclideanDual := le_antisymm hWI_le hWI_ge
    have hH_eq : H = (W_pat I).euclideanDual := by
      rw [hWI_eq, Submodule.euclideanDual_euclideanDual]
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hbot : H.euclideanDual = ⊥ := by rw [htop, Submodule.euclideanDual_top_eq_bot]
      rw [hdual] at hbot
      exact hM₀_ne (Submodule.span_singleton_eq_bot.mp hbot)
    rw [hH_eq] at hH_ne_top ⊢
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ I), hH_ne_top⟩
  · -- Case 2: `0 < S_max I`, apply Local Liouville at the maximizing indices `i_v`.
    right
    push Not at hS
    have hex_inf (v : InfinitePlace K) : ∃ i ∈ I.1 v, c v.val i = supInf I v := by
      obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup' (hne1 v) (fun i ↦ c v.val i)
      exact ⟨i, hi, by simp only [supInf, hne1 v, ↓reduceDIte, hmax]⟩
    have hex_fin (v : {v : FinitePlace K // v ∈ S₀}) : ∃ i ∈ I.2 v, c v.val.val i = supFin I v := by
      obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup' (hne2 v) (fun i ↦ c v.val.val i)
      exact ⟨i, hi, by simp only [supFin, hne2 v, ↓reduceDIte, hmax]⟩
    choose iInf hiInf_mem hiInf_eq using hex_inf
    choose iFin hiFin_mem hiFin_eq using hex_fin
    -- Local Liouville at each infinite place.
    have hliou_inf (v : InfinitePlace K) :
        (⨆ j : Fin n, v (M₀ j)) ^ v.mult ≤
          (∑ i : Fin n, K_inf v i) * Height.mulHeight M₀ *
            ((∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) *
              ∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult := by
      have hnz : ∑ j : Fin n, ((A v.val)ᵀ⁻¹) (iInf v) j * M₀ j ≠ 0 := by
        simpa [I, Matrix.mulVec, dotProduct] using (mem_filter.mp (hiInf_mem v)).2
      have hL := NumberField.InfinitePlace.iSup_mul_iSup_pow_mult_le v
        (fun j ↦ ((A v.val)ᵀ⁻¹) (iInf v) j) M₀ hnz
      rw [mul_pow, Fintype.card_fin] at hL
      have hden_pos : 0 < (⨆ j : Fin n, v (((A v.val)ᵀ⁻¹) (iInf v) j)) ^ v.mult :=
        pow_pos (hrow_inf_pos v (iInf v)) _
      have h1 : (⨆ j : Fin n, v (M₀ j)) ^ v.mult ≤
          ((n : ℝ) ^ D * Height.mulHeight (fun j ↦ ((A v.val)ᵀ⁻¹) (iInf v) j) /
            (⨆ j : Fin n, v (((A v.val)ᵀ⁻¹) (iInf v) j)) ^ v.mult) * Height.mulHeight M₀ *
            v (((A v.val)ᵀ⁻¹ *ᵥ M₀) (iInf v)) ^ v.mult := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have hsum_eq : ∑ j : Fin n, ((A v.val)ᵀ⁻¹) (iInf v) j * M₀ j =
            ((A v.val)ᵀ⁻¹ *ᵥ M₀) (iInf v) := rfl
        rw [hsum_eq] at hL
        linarith
      have hdb := dualCoord_infinitePlace_le hn hLinf hQ hμ_pos hY_body v (iInf v)
      dsimp only at hdb
      have hdb_pow : v (((A v.val)ᵀ⁻¹ *ᵥ M₀) (iInf v)) ^ v.mult ≤
          ((n.factorial : ℝ) / v (A v.val).det) ^ v.mult *
            ((∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) *
              ∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (by simpa only [mul_assoc] using hdb) _
      calc (⨆ j : Fin n, v (M₀ j)) ^ v.mult
          ≤ K_inf v (iInf v) * Height.mulHeight M₀ *
              ((∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) *
                ∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult := by
            refine h1.trans ?_
            refine (mul_le_mul_of_nonneg_left hdb_pow
              (mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) D)
                (Height.mulHeight_pos _).le) hden_pos.le) (Height.mulHeight_pos _).le)).trans_eq ?_
            dsimp only [K_inf]; ring
        _ ≤ (∑ i : Fin n, K_inf v i) * Height.mulHeight M₀ *
              ((∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) *
                ∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (Height.mulHeight_pos _).le) (pow_nonneg (mul_nonneg
                (prod_nonneg fun _ _ ↦ (hμ_pos _).le)
                (prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hQ _).le)) _)
            exact single_le_sum (f := K_inf v) (fun i _ ↦ (hK_inf_pos v i).le) (mem_univ _)
    -- Local Liouville at each finite place `v ∈ S₀`.
    have hliou_fin (v : {v : FinitePlace K // v ∈ S₀}) :
        ⨆ j : Fin n, v.val (M₀ j) ≤
          (∑ i : Fin n, K_fin v i) * Height.mulHeight M₀ *
            ∏ j ∈ univ.erase (iFin v), Q ^ c v.val.val j := by
      have hnz : ∑ j : Fin n, ((A v.val.val)ᵀ⁻¹) (iFin v) j * M₀ j ≠ 0 := by
        simpa [I, Matrix.mulVec, dotProduct] using (mem_filter.mp (hiFin_mem v)).2
      have hL := NumberField.FinitePlace.iSup_mul_iSup_le v.val
        (fun j ↦ ((A v.val.val)ᵀ⁻¹) (iFin v) j) M₀ hnz
      rw [Fintype.card_fin] at hL
      have hden_pos : 0 < ⨆ j : Fin n, v.val (((A v.val.val)ᵀ⁻¹) (iFin v) j) :=
        hrow_fin_pos v (iFin v)
      have h1 : ⨆ j : Fin n, v.val (M₀ j) ≤
          ((n : ℝ) ^ D * Height.mulHeight (fun j ↦ ((A v.val.val)ᵀ⁻¹) (iFin v) j) /
            ⨆ j : Fin n, v.val (((A v.val.val)ᵀ⁻¹) (iFin v) j)) * Height.mulHeight M₀ *
            v.val (((A v.val.val)ᵀ⁻¹ *ᵥ M₀) (iFin v)) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        have hsum_eq : ∑ j : Fin n, ((A v.val.val)ᵀ⁻¹) (iFin v) j * M₀ j =
            ((A v.val.val)ᵀ⁻¹ *ᵥ M₀) (iFin v) := rfl
        rw [hsum_eq] at hL
        linarith
      have hdb := dualCoord_finitePlace_le hn hLfin hQ hY_mod v.property (iFin v)
      dsimp only at hdb
      calc ⨆ j : Fin n, v.val (M₀ j)
          ≤ K_fin v (iFin v) * Height.mulHeight M₀ *
              ∏ j ∈ univ.erase (iFin v), Q ^ c v.val.val j := by
            refine h1.trans ?_
            have hcoef_nn :
                0 ≤ ((n : ℝ) ^ D * Height.mulHeight (fun j ↦ ((A v.val.val)ᵀ⁻¹) (iFin v) j) /
                  ⨆ j : Fin n, v.val (((A v.val.val)ᵀ⁻¹) (iFin v) j)) * Height.mulHeight M₀ :=
              mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) D)
                (Height.mulHeight_pos _).le) hden_pos.le) (Height.mulHeight_pos _).le
            have hmul := mul_le_mul_of_nonneg_left hdb hcoef_nn
            refine hmul.trans_eq ?_
            dsimp only [K_fin]
            ring
        _ ≤ (∑ i : Fin n, K_fin v i) * Height.mulHeight M₀ *
              ∏ j ∈ univ.erase (iFin v), Q ^ c v.val.val j := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (Height.mulHeight_pos _).le) (prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hQ _).le)
            exact single_le_sum (f := K_fin v) (fun i _ ↦ (hK_fin_pos v i).le) (mem_univ _)
    -- Multiply over all places and compare with `1 ≤ ∏_v v(M₀ j₀)`.
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hM₀_ne
    have hone_M₀ : 1 ≤ (∏ v : InfinitePlace K, (⨆ j : Fin n, v (M₀ j)) ^ v.mult) *
        ∏ v : {v : FinitePlace K // v ∈ S₀}, ⨆ j : Fin n, v.val (M₀ j) := by
      have h1 := NumberField.one_le_prod_apply_of_forall_le_one S₀ hj₀
        fun v hv ↦ cofactorVec_finitePlace_le_one hY_mod hv j₀
      rw [← Finset.prod_coe_sort S₀] at h1
      refine h1.trans (mul_le_mul ?_ ?_ (prod_nonneg fun _ _ ↦ apply_nonneg _ _)
        (prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun j ↦ apply_nonneg v (M₀ j)) _))
      · exact prod_le_prod₀ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
          fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (Finite.le_ciSup (fun j ↦ v (M₀ j)) j₀) _
      · exact prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _)
          fun v _ ↦ Finite.le_ciSup (fun j ↦ v.val (M₀ j)) j₀
    have herase_prod :
        (∏ v : InfinitePlace K, (∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult) *
          ∏ v : {v : FinitePlace K // v ∈ S₀}, ∏ j ∈ univ.erase (iFin v), Q ^ c v.val.val j =
        Q ^ (-S_max I) := by
      have hinf_e (v : InfinitePlace K) :
          ∏ j ∈ univ.erase (iInf v), Q ^ c v.val j =
            (∏ j : Fin n, Q ^ c v.val j) * Q ^ (-supInf I v) := by
        rw [← mul_prod_erase univ (fun j ↦ Q ^ c v.val j) (mem_univ (iInf v)), hiInf_eq v,
          Real.rpow_neg hQ.le]
        field_simp [(Real.rpow_pos_of_pos hQ _).ne']
      have hfin_e (v : {v : FinitePlace K // v ∈ S₀}) :
          ∏ j ∈ univ.erase (iFin v), Q ^ c v.val.val j =
            (∏ j : Fin n, Q ^ c v.val.val j) * Q ^ (-supFin I v) := by
        rw [← mul_prod_erase univ (fun j ↦ Q ^ c v.val.val j) (mem_univ (iFin v)), hiFin_eq v,
          Real.rpow_neg hQ.le]
        field_simp [(Real.rpow_pos_of_pos hQ _).ne']
      simp_rw [hinf_e, hfin_e, mul_pow, prod_mul_distrib]
      have hw0 : (∏ v : InfinitePlace K, (∏ j : Fin n, Q ^ c v.val j) ^ v.mult) *
          ∏ v : {v : FinitePlace K // v ∈ S₀}, ∏ j : Fin n, Q ^ c v.val.val j = 1 := by
        have hcoe : ∏ v : {v : FinitePlace K // v ∈ S₀}, ∏ j : Fin n, Q ^ c v.val.val j =
            ∏ v ∈ S₀, ∏ j : Fin n, Q ^ c v.val j :=
          Finset.prod_coe_sort S₀ (fun v ↦ ∏ j : Fin n, Q ^ c v.val j)
        rw [hcoe, ← rpow_approxWeight S₀ c hQ, hc0, Real.rpow_zero]
      have hS_neg : (∏ v : InfinitePlace K, (Q ^ (-supInf I v)) ^ v.mult) *
          ∏ v : {v : FinitePlace K // v ∈ S₀}, Q ^ (-supFin I v) = Q ^ (-S_max I) := by
        dsimp only [S_max]
        rw [neg_add, Real.rpow_add hQ, ← sum_neg_distrib, ← sum_neg_distrib,
          Real.rpow_sum_of_pos hQ, Real.rpow_sum_of_pos hQ]
        congr 1
        refine prod_congr rfl fun v _ ↦ ?_
        rw [← Real.rpow_natCast (Q ^ _) v.mult, ← Real.rpow_mul hQ.le]
        congr 1; ring
      calc (∏ v : InfinitePlace K, (∏ j : Fin n, Q ^ c v.val j) ^ v.mult) *
              (∏ v : InfinitePlace K, (Q ^ (-supInf I v)) ^ v.mult) *
              ((∏ v : {v // v ∈ S₀}, ∏ j : Fin n, Q ^ c v.val.val j) *
                ∏ v : {v // v ∈ S₀}, Q ^ (-supFin I v))
          = ((∏ v : InfinitePlace K, (∏ j : Fin n, Q ^ c v.val j) ^ v.mult) *
                ∏ v : {v // v ∈ S₀}, ∏ j : Fin n, Q ^ c v.val.val j) *
              ((∏ v : InfinitePlace K, (Q ^ (-supInf I v)) ^ v.mult) *
                ∏ v : {v // v ∈ S₀}, Q ^ (-supFin I v)) := by ring
        _ = 1 * Q ^ (-S_max I) := by rw [hw0, hS_neg]
        _ = Q ^ (-S_max I) := one_mul _
    have hmul_global :
        1 ≤ K_glob * Height.mulHeight M₀ ^ s_places * Q ^ (-((n - 1 : ℕ) : ℝ) * D * δ) := by
      have h1 : ∏ v : InfinitePlace K, (⨆ j : Fin n, v (M₀ j)) ^ v.mult ≤
          ∏ v : InfinitePlace K,
            ((∑ i : Fin n, K_inf v i) * Height.mulHeight M₀ *
              ((∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) *
                ∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult) :=
        prod_le_prod₀ (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun j ↦ apply_nonneg v (M₀ j)) _)
          fun v _ ↦ hliou_inf v
      have h2 : ∏ v : {v : FinitePlace K // v ∈ S₀}, (⨆ j : Fin n, v.val (M₀ j)) ≤
          ∏ v : {v : FinitePlace K // v ∈ S₀},
            ((∑ i : Fin n, K_fin v i) * Height.mulHeight M₀ *
              ∏ j ∈ univ.erase (iFin v), Q ^ c v.val.val j) :=
        prod_le_prod₀ (fun v _ ↦ Real.iSup_nonneg fun j ↦ apply_nonneg v.val (M₀ j))
          fun v _ ↦ hliou_fin v
      have hS_le1 : Q ^ (-S_max I) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hQ1 (show -S_max I ≤ 0 by linarith)
      have hμ_D : (∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) ^ D ≤
          Q ^ (-((n - 1 : ℕ) : ℝ) * D * δ) := by
        calc (∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) ^ D
            ≤ (Q ^ (-((n - 1 : ℕ) : ℝ) * δ)) ^ D :=
              pow_le_pow_left₀ (prod_nonneg fun k _ ↦ (hμ_pos _).le) hμ_prod_le D
          _ = Q ^ (-((n - 1 : ℕ) : ℝ) * D * δ) := by
              rw [← Real.rpow_natCast (Q ^ _) D, ← Real.rpow_mul hQ.le]
              congr 1; ring
      have hcard_s : Height.mulHeight M₀ ^ Fintype.card (InfinitePlace K) *
          Height.mulHeight M₀ ^ Fintype.card {v : FinitePlace K // v ∈ S₀} =
          Height.mulHeight M₀ ^ s_places := by
        rw [← pow_add, Fintype.card_coe]
      have hinf_rhs_nn : 0 ≤ ∏ v : InfinitePlace K,
          ((∑ i : Fin n, K_inf v i) * Height.mulHeight M₀ *
            ((∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) *
              ∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult) :=
        prod_nonneg fun v _ ↦ mul_nonneg (mul_nonneg (sum_nonneg fun i _ ↦ (hK_inf_pos v i).le)
          (Height.mulHeight_pos _).le) (pow_nonneg (mul_nonneg
            (prod_nonneg fun _ _ ↦ (hμ_pos _).le)
            (prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hQ _).le)) _)
      refine hone_M₀.trans ((mul_le_mul h1 h2
        (prod_nonneg fun v _ ↦ Real.iSup_nonneg fun j ↦ apply_nonneg v.val (M₀ j))
        hinf_rhs_nn).trans ?_)
      simp only [mul_pow, prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]
      calc (∏ v : InfinitePlace K, ∑ i : Fin n, K_inf v i) *
              Height.mulHeight M₀ ^ Fintype.card (InfinitePlace K) *
              ((∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) ^ finrank ℚ K *
                ∏ v : InfinitePlace K, (∏ j ∈ univ.erase (iInf v), Q ^ c v.val j) ^ v.mult) *
              ((∏ v : {v // v ∈ S₀}, ∑ i : Fin n, K_fin v i) *
                Height.mulHeight M₀ ^ Fintype.card {v // v ∈ S₀} *
                ∏ v : {v // v ∈ S₀}, ∏ j ∈ univ.erase (iFin v), Q ^ c v.val.val j)
          = K_glob * Height.mulHeight M₀ ^ s_places *
              (∏ k : Fin (n - 1), μ ⟨k.val, by omega⟩) ^ D * Q ^ (-S_max I) := by
            rw [← hcard_s, ← herase_prod]
            dsimp only [K_glob, D]
            ring
        _ ≤ K_glob * Height.mulHeight M₀ ^ s_places *
              Q ^ (-((n - 1 : ℕ) : ℝ) * D * δ) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hμ_D
              (mul_nonneg hK_glob_pos.le (pow_nonneg (Height.mulHeight_pos _).le _))) hS_le1
              (Real.rpow_pos_of_pos hQ _).le (mul_nonneg (mul_nonneg hK_glob_pos.le
                (pow_nonneg (Height.mulHeight_pos _).le _)) (Real.rpow_pos_of_pos hQ _).le)
        _ = K_glob * Height.mulHeight M₀ ^ s_places * Q ^ (-((n - 1 : ℕ) : ℝ) * D * δ) := mul_one _
    -- Take `log` of `hmul_global` and divide by `s_places`.
    have hlog := Real.log_le_log zero_lt_one hmul_global
    rw [Real.log_one, Real.log_mul (mul_pos hK_glob_pos (pow_pos (Height.mulHeight_pos M₀) _)).ne'
      (Real.rpow_pos_of_pos hQ _).ne',
      Real.log_mul hK_glob_pos.ne' (pow_pos (Height.mulHeight_pos M₀) _).ne',
      Real.log_pow, Real.log_rpow hQ, ← Height.logHeight_eq_log_mulHeight] at hlog
    have hmul_s : c_lo * Real.log Q - C_lo ≤ Height.logHeight M₀ := by
      dsimp only [c_lo, C_lo]
      have hdiv : (((n - 1 : ℕ) : ℝ) * D * δ * Real.log Q - Real.log K_glob) / s_places ≤
          Height.logHeight M₀ := by
        rw [div_le_iff₀ hs_pos]
        linarith
      simpa only [sub_div, mul_div_right_comm] using hdiv
    exact hmul_s

end HeightDichotomy

end NumberField.SchmidtDichotomy
