module

public import PaperLib.Algebra.Vertex.GradingRestricted
public import PaperLib.Algebra.Vertex.Module.Submodule
import PaperLib.Algebra.Vertex.Affine
import PaperLib.Algebra.Vertex.Borcherds.Basic

/-!
# Li's Local-System Commutator, Vacuum-Like Vectors, $\mathbb{N}$-Gradable Modules, and Rationality
Operator-algebraic and representation-theoretic foundations for formal vertex algebras and their
modules (`VertexAlgebra`):
1. **Li's local-system commutator** (`VertexOperator.nonnegResidueProduct_normalOrder_eq`).
2. **Vacuum-like vectors & DLM Lemma 9.6** (`VertexAlgebra.IsVacuumLike`, `toHom`,
   `toHom_injective`, `comp_toHom_eq_id`).
3. **Generated submodules, $\mathbb{N}$-gradable modules, CFT-type, holomorphic, & rational VOAs**:
   `generatedSubmodule`, `IsNatGradable`, `Submodule.IsGradedSubmodule`, `IsCftType`,
   `IsHolomorphic`, `IsDirectSumOfCopies`, `IsCompletelyReducible`, `IsRationalIn`, `IsRational`.
4. **Non-vacuity & separation witnesses** on $(\mathbb{C}, 0)$, $(\mathbb{C}[X], 0)$, & Heisenberg.

## Main declarations
- `VertexOperator.nonnegResidueProduct_normalOrder_eq`: Li's local-system commutator identity.
- `VertexAlgebra.IsVacuumLike`, `IsVacuumLike.ncoeff_apply_eq_zero_of_nonneg`, `IsVacuumLike.toHom`,
  `IsVacuumLike.toHom_injective`, `IsVacuumLike.comp_toHom_eq_id`: DLM Lemma 9.6.
- `VertexAlgebra.generatedSubmodule`, `VertexAlgebra.generatedSubmodule_eq_span_ncoeff`,
  `VertexAlgebra.IsNatGradable`, `Submodule.IsGradedSubmodule`,
  `IsNatGradable.{submodule,quotient,shift,shiftDown,isGradedSubmodule_generatedSubmodule}`,
  `IsNatGradable.{isGradedSubmodule_ker,isGradedSubmodule_of_eigenspace}`.
- `VertexAlgebra.IsCftType`, `VertexAlgebra.IsHolomorphic`, `VertexAlgebra.IsDirectSumOfCopies`,
  `VertexAlgebra.IsCompletelyReducible`, `VertexAlgebra.IsRationalIn`, `VertexAlgebra.IsRational`,
  `VertexAlgebra.isDirectSumOfCopies_of_isHolomorphic_of_isCompletelyReducible`.
- Positive & negative witnesses on `(ℂ, 0)`, `(ℂ[X], 0)`, and the rank-$1$ Heisenberg VOA.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Finset
open scoped DirectSum VertexOperator

/-! ### 1. Li's Local-System Commutator Identity -/
namespace VertexOperator
section LocalSystemCommutator
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
private lemma sum_neg_one_pow_mul_choose_range_succ (k u : ℕ) :
    ∑ r ∈ range (u + 1), (-1 : ℤ) ^ r * ((k + 1).choose r : ℤ) =
      (-1 : ℤ) ^ u * (k.choose u : ℤ) := by
  induction u with
  | zero => simp
  | succ u ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring

private lemma sum_neg_one_pow_mul_choose_full (k : ℕ) :
    ∑ r ∈ range (k + 2), (-1 : ℤ) ^ r * ((k + 1).choose r : ℤ) = 0 := by
  rw [sum_neg_one_pow_mul_choose_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp

private lemma sum_neg_one_pow_mul_choose_tail (k t : ℕ) (ht : t ≤ k) :
    ∑ r ∈ (range (k + 2)).filter (fun r ↦ k + 1 ≤ t + r),
      (-1 : ℤ) ^ r * ((k + 1).choose r : ℤ) = -((-1 : ℤ) ^ (k - t) * (k.choose t : ℤ)) := by
  have hfull := sum_neg_one_pow_mul_choose_full k
  rw [← sum_filter_add_sum_filter_not (range (k + 2)) (fun r ↦ k + 1 ≤ t + r),
    show (range (k + 2)).filter (fun r ↦ ¬ k + 1 ≤ t + r) = range (k - t + 1) by
      ext r; simp only [mem_filter, mem_range]; omega,
    sum_neg_one_pow_mul_choose_range_succ, Nat.choose_symm ht] at hfull; linarith

private lemma ncoeff_nonnegResidueProduct_range (j : ℕ) (X Y : VertexOperator R M) (m : ℤ)
    (v : M) :
    ((nonnegResidueProduct j X Y)[[m]]) v =
      ∑ r ∈ range (j + 1), j.choose r • (-1 : ℤ) ^ r •
        ((X[[((j - r : ℕ) : ℤ)]]) ((Y[[m + r]]) v) -
          (Y[[m + r]]) ((X[[((j - r : ℕ) : ℤ)]]) v)) := by
  rw [ncoeff_nonnegResidueProduct, LinearMap.sum_apply, ← Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r p ↦ (j.choose p • (-1 : ℤ) ^ r •
      (X[[(p : ℤ)]] * Y[[m + r]] - Y[[m + r]] * X[[(p : ℤ)]])) v)]
  exact sum_congr rfl fun r hr ↦ by
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hr))]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]

private lemma comm_ncoeff_natCast_apply {C A : VertexOperator R M} {N : ℕ}
    (hCA : C.IsLocalOfOrder A N) (p : ℕ) (u : ℤ) (w : M) :
    (C[[(p : ℤ)]]) ((A[[u]]) w) - (A[[u]]) ((C[[(p : ℤ)]]) w) =
      ∑ i ∈ range (p + 1), p.choose i •
        ((nonnegResidueProduct i C A)[[(p : ℤ) + u - i]]) w := by
  have hb := VertexOperator.borcherds_identity hCA w (p : ℤ) u 0
  have hlhs : (∑ᶠ i : ℕ, Ring.choose (p : ℤ) i •
        ((PaperLib.Algebra.Vertex.VertexOperator.nthProduct (0 + i) C A)[[(p : ℤ) + u - i]]) w) =
      ∑ i ∈ range (p + 1), p.choose i • ((nonnegResidueProduct i C A)[[(p : ℤ) + u - i]]) w := by
    rw [finsum_eq_sum_of_support_subset _ (s := range (p + 1)) fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hge,
        Nat.cast_zero, zero_smul])]
    exact sum_congr rfl fun _ _ ↦ by
      rw [zero_add, PaperLib.Algebra.Vertex.VertexOperator.nthProduct_natCast,
        Ring.choose_natCast, natCast_zsmul]
  have hzero (f : ℕ → M) : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (0 : ℤ) i • f i) = f 0 := by
    rw [finsum_eq_single _ 0]
    · simp
    · intro i hi; obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Ring.choose_natCast, Nat.choose_zero_succ,
        Nat.cast_zero, zero_smul, smul_zero]
  rw [hlhs, hzero (fun i ↦ (C[[(p : ℤ) + 0 - i]]) ((A[[u + i]]) w)),
    hzero (fun i ↦ ((0 : ℤ).negOnePow : ℤ) • (A[[u + 0 - i]]) ((C[[(p : ℤ) + i]]) w))] at hb
  simpa using hb.symm

private lemma localSystem_inner_succ (D B : VertexOperator R M) (k P Q : ℕ) (m : ℤ) (v : M)
    (hkP : k + 1 ≤ P) (hkQ : k + 1 ≤ Q) (hB : ∀ t : ℕ, P ≤ t → (B[[m + t]]) v = 0)
    (hD : ∀ t : ℕ, Q ≤ t → (D[[(t : ℤ)]]) v = 0) :
    (∑ r ∈ range (k + 2), (k + 1).choose r • (-1 : ℤ) ^ r •
        ∑ s ∈ range P, (D[[((k + 1 : ℕ) : ℤ) - r - s - 1]]) ((B[[m + r + s]]) v)) +
      (∑ r ∈ range (k + 2), (k + 1).choose r • (-1 : ℤ) ^ r •
        ∑ s ∈ range Q, (B[[m + r - s - 1]]) ((D[[((k + 1 : ℕ) : ℤ) - r + s]]) v)) =
      ((nonnegResidueProduct k D B)[[m]]) v := by
  have h1 : (∑ r ∈ range (k + 2), (k + 1).choose r • (-1 : ℤ) ^ r •
        ∑ s ∈ range P, (D[[((k + 1 : ℕ) : ℤ) - r - s - 1]]) ((B[[m + r + s]]) v)) =
      ∑ u ∈ range (k + 1), k.choose u • (-1 : ℤ) ^ u •
        (D[[((k - u : ℕ) : ℤ)]]) ((B[[m + u]]) v) := by
    have hflat : (∑ r ∈ range (k + 2), (k + 1).choose r • (-1 : ℤ) ^ r •
          ∑ s ∈ range P, (D[[((k + 1 : ℕ) : ℤ) - r - s - 1]]) ((B[[m + r + s]]) v)) =
        ∑ p ∈ range (k + 2) ×ˢ range P,
          ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
            (D[[(k : ℤ) - ↑(p.1 + p.2)]]) ((B[[m + ↑(p.1 + p.2)]]) v) := by
      rw [sum_product]; refine sum_congr rfl fun r _ ↦ ?_; rw [smul_sum, smul_sum]
      exact sum_congr rfl fun s _ ↦ by
        rw [← natCast_zsmul (G := M), smul_smul, mul_comm (((k + 1).choose r : ℤ)),
          show ((k + 1 : ℕ) : ℤ) - r - s - 1 = (k : ℤ) - ↑(r + s) by omega,
          show m + (r : ℤ) + s = m + ↑(r + s) by omega]
    rw [hflat, ← sum_fiberwise_of_maps_to (t := range (P + (k + 2)))
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (fun p hp ↦ by
        rw [mem_product, mem_range, mem_range] at hp; rw [mem_range]; omega)]
    have hdrop : ∑ u ∈ range (P + (k + 2)),
          ∑ p ∈ (range (k + 2) ×ˢ range P).filter (fun p ↦ p.1 + p.2 = u),
            ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
              (D[[(k : ℤ) - (u : ℤ)]]) ((B[[m + (u : ℤ)]]) v) =
        ∑ u ∈ range P, ∑ p ∈ (range (k + 2) ×ˢ range P).filter (fun p ↦ p.1 + p.2 = u),
            ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
              (D[[(k : ℤ) - (u : ℤ)]]) ((B[[m + (u : ℤ)]]) v) :=
      (sum_subset (range_mono (Nat.le_add_right P (k + 2))) fun u _ hu ↦
        sum_eq_zero fun _ _ ↦ by
          rw [mem_range, not_lt] at hu; rw [hB u hu, map_zero, smul_zero]).symm
    rw [sum_congr rfl (fun _ _ ↦ sum_congr rfl fun _ hp ↦ by rw [(mem_filter.mp hp).2]), hdrop]
    have hfiber : ∀ u ∈ range P,
        (∑ p ∈ (range (k + 2) ×ˢ range P).filter (fun p ↦ p.1 + p.2 = u),
          ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
            (D[[(k : ℤ) - (u : ℤ)]]) ((B[[m + (u : ℤ)]]) v)) =
        (∑ r ∈ range (min u (k + 1) + 1), (-1 : ℤ) ^ r * ((k + 1).choose r : ℤ)) •
          (D[[(k : ℤ) - (u : ℤ)]]) ((B[[m + (u : ℤ)]]) v) := by
      intro u hu; have huP : u < P := mem_range.mp hu; rw [sum_smul]; exact sum_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          obtain ⟨hpr, _⟩ := mem_filter.mp hp
          rw [mem_product, mem_range, mem_range] at hpr; rw [mem_range]; omega)
        (fun p₁ hp₁ p₂ hp₂ hfst ↦
          Prod.ext hfst (by have := (mem_filter.mp hp₁).2; have := (mem_filter.mp hp₂).2; omega))
        (fun r hr ↦ ⟨(r, u - r), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr
          (by rw [mem_range] at hr; omega), mem_range.mpr (by rw [mem_range] at hr; omega)⟩,
          by rw [mem_range] at hr; omega⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [sum_congr rfl hfiber]
    refine (sum_subset (range_mono hkP) fun u hu hnu ↦ ?_).symm.trans (sum_congr rfl fun u hu ↦ ?_)
    · rw [mem_range] at hu; rw [mem_range, not_lt] at hnu
      rw [show min u (k + 1) = k + 1 by omega, sum_neg_one_pow_mul_choose_full, zero_smul]
    · have huk : u ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hu)
      rw [show min u (k + 1) = u by omega, sum_neg_one_pow_mul_choose_range_succ,
        show (k : ℤ) - (u : ℤ) = ((k - u : ℕ) : ℤ) by omega,
        ← natCast_zsmul (G := M), smul_smul, mul_comm ((k.choose u : ℤ))]
  have h2 : (∑ r ∈ range (k + 2), (k + 1).choose r • (-1 : ℤ) ^ r •
        ∑ s ∈ range Q, (B[[m + r - s - 1]]) ((D[[((k + 1 : ℕ) : ℤ) - r + s]]) v)) =
      -(∑ t ∈ range (k + 1), k.choose t • (-1 : ℤ) ^ (k - t) •
        (B[[m + ((k - t : ℕ) : ℤ)]]) ((D[[(t : ℤ)]]) v)) := by
    have hflat : (∑ r ∈ range (k + 2), (k + 1).choose r • (-1 : ℤ) ^ r •
          ∑ s ∈ range Q, (B[[m + r - s - 1]]) ((D[[((k + 1 : ℕ) : ℤ) - r + s]]) v)) =
        ∑ p ∈ range (k + 2) ×ˢ range Q,
          ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
            (B[[m + (k : ℤ) - ↑(k + 1 - p.1 + p.2)]])
              ((D[[((k + 1 - p.1 + p.2 : ℕ) : ℤ)]]) v) := by
      rw [sum_product]; refine sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hr); rw [smul_sum, smul_sum]
      exact sum_congr rfl fun s _ ↦ by
        rw [← natCast_zsmul (G := M), smul_smul, mul_comm (((k + 1).choose r : ℤ)),
          show m + (r : ℤ) - s - 1 = m + (k : ℤ) - ↑(k + 1 - r + s) by omega,
          show ((k + 1 : ℕ) : ℤ) - r + s = ((k + 1 - r + s : ℕ) : ℤ) by omega]
    rw [hflat, ← sum_fiberwise_of_maps_to (t := range (Q + (k + 2)))
      (g := fun p : ℕ × ℕ ↦ k + 1 - p.1 + p.2) (fun p hp ↦ by
        rw [mem_product, mem_range, mem_range] at hp; rw [mem_range]; omega)]
    have hdrop : ∑ t ∈ range (Q + (k + 2)),
          ∑ p ∈ (range (k + 2) ×ˢ range Q).filter (fun p ↦ k + 1 - p.1 + p.2 = t),
            ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
              (B[[m + (k : ℤ) - (t : ℤ)]]) ((D[[(t : ℤ)]]) v) =
        ∑ t ∈ range Q,
          ∑ p ∈ (range (k + 2) ×ˢ range Q).filter (fun p ↦ k + 1 - p.1 + p.2 = t),
            ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
              (B[[m + (k : ℤ) - (t : ℤ)]]) ((D[[(t : ℤ)]]) v) :=
      (sum_subset (range_mono (Nat.le_add_right Q (k + 2))) fun t _ ht ↦
        sum_eq_zero fun _ _ ↦ by
          rw [mem_range, not_lt] at ht; rw [hD t ht, map_zero, smul_zero]).symm
    rw [sum_congr rfl (fun _ _ ↦ sum_congr rfl fun _ hp ↦ by rw [(mem_filter.mp hp).2]), hdrop]
    have hfiber : ∀ t ∈ range Q,
        (∑ p ∈ (range (k + 2) ×ˢ range Q).filter (fun p ↦ k + 1 - p.1 + p.2 = t),
          ((-1 : ℤ) ^ p.1 * ((k + 1).choose p.1 : ℤ)) •
            (B[[m + (k : ℤ) - (t : ℤ)]]) ((D[[(t : ℤ)]]) v)) =
        (∑ r ∈ (range (k + 2)).filter (fun r ↦ k + 1 ≤ t + r),
          (-1 : ℤ) ^ r * ((k + 1).choose r : ℤ)) •
          (B[[m + (k : ℤ) - (t : ℤ)]]) ((D[[(t : ℤ)]]) v) := by
      intro t ht; have htQ : t < Q := mem_range.mp ht; rw [sum_smul]
      refine sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hfst ↦ ?_)
        (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨hpr, hpt⟩ := mem_filter.mp hp
        rw [mem_product, mem_range, mem_range] at hpr
        exact mem_filter.mpr ⟨mem_range.mpr hpr.1, by omega⟩
      · have h1' := (mem_filter.mp hp₁).2; have h2' := (mem_filter.mp hp₂).2
        have hr1 : p₁.1 < k + 2 := mem_range.mp (mem_product.mp (mem_filter.mp hp₁).1).1
        exact Prod.ext hfst (by omega)
      · obtain ⟨hrk, htr⟩ := mem_filter.mp hr; rw [mem_range] at hrk
        exact ⟨(r, t + r - (k + 1)), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hrk,
          mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
    rw [sum_congr rfl hfiber, ← sum_neg_distrib]
    refine (sum_subset (range_mono hkQ) fun t ht hnt ↦ ?_).symm.trans (sum_congr rfl fun t ht ↦ ?_)
    · rw [mem_range] at ht; rw [mem_range, not_lt] at hnt
      have hall : (range (k + 2)).filter (fun r ↦ k + 1 ≤ t + r) = range (k + 2) :=
        filter_true_of_mem fun r _ ↦ by omega
      rw [hall, sum_neg_one_pow_mul_choose_full, zero_smul]
    · have htk : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [sum_neg_one_pow_mul_choose_tail k t htk, neg_smul,
        show m + (k : ℤ) - (t : ℤ) = m + ((k - t : ℕ) : ℤ) by omega,
        ← natCast_zsmul (G := M), smul_smul, mul_comm ((k.choose t : ℤ))]
  rw [h1, h2, ncoeff_nonnegResidueProduct_range, ← sub_eq_add_neg]
  have h2' : ∑ t ∈ range (k + 1), k.choose t • (-1 : ℤ) ^ (k - t) •
        (B[[m + ((k - t : ℕ) : ℤ)]]) ((D[[(t : ℤ)]]) v) =
      ∑ u ∈ range (k + 1), k.choose u • (-1 : ℤ) ^ u •
        (B[[m + (u : ℤ)]]) ((D[[((k - u : ℕ) : ℤ)]]) v) :=
    sum_bij (fun t _ ↦ k - t) (fun t ht ↦ by rw [mem_range] at ht ⊢; omega)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [mem_range] at ht₁ ht₂; omega)
      (fun u hu ↦ by rw [mem_range] at hu; exact ⟨k - u, mem_range.mpr (by omega), by omega⟩)
      fun t ht ↦ by
        have htk : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
        rw [Nat.choose_symm htk, Nat.sub_sub_self htk]
  rw [h2', ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by rw [smul_sub, smul_sub]

/-- **Li's Local-System Commutator Identity**: over any commutative ring `R`, if `C` and `A` are
mutually local vertex operators of order `N`, then for any vertex operator `B` and `j : ℕ`,
`nonnegResidueProduct j C (normalOrder A B) = normalOrder A (nonnegResidueProduct j C B) +
∑ i ∈ range (j + 1), j.choose i •
  PaperLib.Algebra.Vertex.VertexOperator.nthProduct (-1 + j - i) (nonnegResidueProduct i C A) B`.
-/
theorem nonnegResidueProduct_normalOrder_eq {C A B : VertexOperator R M} {N : ℕ}
    (hCA : C.IsLocalOfOrder A N) (j : ℕ) :
    nonnegResidueProduct j C (normalOrder A B) =
      normalOrder A (nonnegResidueProduct j C B) +
        ∑ i ∈ range (j + 1), j.choose i •
          PaperLib.Algebra.Vertex.VertexOperator.nthProduct
            (-1 + (j : ℤ) - i) (nonnegResidueProduct i C A) B := by
  refine ext_ncoeff fun m ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨P₀, hP₀⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q₀, hQ₀⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  choose PC hPC using fun a : ℕ ↦ B.exists_forall_ncoeff_apply_eq_zero ((C[[(a : ℤ)]]) v)
  choose QC hQC using fun a : ℕ ↦ A.exists_forall_ncoeff_apply_eq_zero ((C[[(a : ℤ)]]) v)
  let P := max P₀ (∑ a ∈ range (j + 1), PC a) + m.natAbs + j + 1
  let Q := max Q₀ (∑ a ∈ range (j + 1), QC a) + j + 1
  have hB_v (t : ℤ) (ht : m + (P : ℤ) ≤ t) : (B[[t]]) v = 0 := hP₀ t (by omega)
  have hA_v (t : ℤ) (ht : (Q : ℤ) ≤ t) : (A[[t]]) v = 0 := hQ₀ t (by omega)
  have hB_Cv (a : ℕ) (ha : a ≤ j) (t : ℤ) (ht : m + (P : ℤ) ≤ t) :
      (B[[t]]) ((C[[(a : ℤ)]]) v) = 0 := by
    have hle : PC a ≤ ∑ x ∈ range (j + 1), PC x :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le ha))
    exact hPC a t (by omega)
  have hA_Cv (a : ℕ) (ha : a ≤ j) (t : ℤ) (ht : (Q : ℤ) ≤ t) :
      (A[[t]]) ((C[[(a : ℤ)]]) v) = 0 := by
    have hle : QC a ≤ ∑ x ∈ range (j + 1), QC x :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le ha))
    exact hQC a t (by omega)
  have hD_cut (i : ℕ) (hi : i ≤ j) (t : ℕ) (ht : Q ≤ t) :
      ((nonnegResidueProduct i C A)[[(t : ℤ)]]) v = 0 := by
    rw [ncoeff_nonnegResidueProduct_range]; refine sum_eq_zero fun r hr ↦ ?_
    have hri : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [hA_v _ (by omega), hA_Cv (i - r) (by omega) _ (by omega), map_zero, sub_self, smul_zero,
      smul_zero]
  have hCB_cut (s : ℕ) (hs : P ≤ s) : ((nonnegResidueProduct j C B)[[m + s]]) v = 0 := by
    rw [ncoeff_nonnegResidueProduct_range]; refine sum_eq_zero fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [hB_v _ (by omega), hB_Cv (j - r) (by omega) _ (by omega), map_zero, sub_self, smul_zero,
      smul_zero]
  -- Expand LHS and split each commutator `[C[[j - r]], X Y]`.
  rw [ncoeff_nonnegResidueProduct_range]
  have hsplit : ∀ r ∈ range (j + 1),
      ((C[[((j - r : ℕ) : ℤ)]]) (((normalOrder A B)[[m + r]]) v) -
        ((normalOrder A B)[[m + r]]) ((C[[((j - r : ℕ) : ℤ)]]) v)) =
      ((∑ s ∈ range P, (A[[-(s : ℤ) - 1]])
          ((C[[((j - r : ℕ) : ℤ)]]) ((B[[m + r + s]]) v) -
            (B[[m + r + s]]) ((C[[((j - r : ℕ) : ℤ)]]) v))) +
        ∑ s ∈ range Q,
          ((C[[((j - r : ℕ) : ℤ)]]) ((B[[m + r - s - 1]]) ((A[[(s : ℤ)]]) v)) -
            (B[[m + r - s - 1]]) ((C[[((j - r : ℕ) : ℤ)]]) ((A[[(s : ℤ)]]) v)))) +
      ((∑ s ∈ range P,
          ((C[[((j - r : ℕ) : ℤ)]]) ((A[[-(s : ℤ) - 1]]) ((B[[m + r + s]]) v)) -
            (A[[-(s : ℤ) - 1]]) ((C[[((j - r : ℕ) : ℤ)]]) ((B[[m + r + s]]) v)))) +
        ∑ s ∈ range Q, (B[[m + r - s - 1]])
          ((C[[((j - r : ℕ) : ℤ)]]) ((A[[(s : ℤ)]]) v) -
            (A[[(s : ℤ)]]) ((C[[((j - r : ℕ) : ℤ)]]) v))) := by
    intro r hr; have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [ncoeff_normalOrder,
      normalOrderCoeff_eq_sum A B (m + r) v (P := P) (Q := Q)
        (fun s hs ↦ hB_v _ (by omega)) (fun s hs ↦ hA_v _ (by omega)),
      normalOrderCoeff_eq_sum A B (m + r) ((C[[((j - r : ℕ) : ℤ)]]) v) (P := P) (Q := Q)
        (fun s hs ↦ hB_Cv (j - r) (by omega) _ (by omega))
        (fun s hs ↦ hA_Cv (j - r) (by omega) _ (by omega)),
      map_add, map_sum, map_sum]
    simp only [map_sub, sum_sub_distrib]; abel
  rw [sum_congr rfl (fun r hr ↦ by rw [hsplit r hr, smul_add, smul_add]), sum_add_distrib]
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, map_sum, Finset.sum_apply,
    LinearMap.sum_apply, map_nsmul, Pi.smul_apply, LinearMap.smul_apply]
  congr 1
  · -- First half: `B`-commutators reassemble into `normalOrder A (nonnegResidueProduct j C B)`.
    rw [ncoeff_normalOrder, normalOrderCoeff_eq_sum A (nonnegResidueProduct j C B) m v
      (P := P) (Q := Q) hCB_cut (fun s hs ↦ hA_v _ (by omega))]
    simp only [smul_add, sum_add_distrib]; congr 1
    · simp only [smul_sum, ← map_zsmul, ← map_nsmul]; rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_; rw [← map_sum, ncoeff_nonnegResidueProduct_range]; congr 1
      exact sum_congr rfl fun r _ ↦ by rw [show m + (r : ℤ) + s = m + s + r by omega]
    · simp only [smul_sum]; rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_; rw [ncoeff_nonnegResidueProduct_range]
      exact sum_congr rfl fun r _ ↦ by rw [show m + (r : ℤ) - s - 1 = m - s - 1 + r by omega]
  · -- Second half: `A`-commutators expand and collapse via `localSystem_inner_succ`.
    have hAexp : ∀ r ∈ range (j + 1),
        (∑ s ∈ range P, ((C[[((j - r : ℕ) : ℤ)]]) ((A[[-(s : ℤ) - 1]]) ((B[[m + r + s]]) v)) -
            (A[[-(s : ℤ) - 1]]) ((C[[((j - r : ℕ) : ℤ)]]) ((B[[m + r + s]]) v)))) +
          (∑ s ∈ range Q, (B[[m + r - s - 1]]) ((C[[((j - r : ℕ) : ℤ)]]) ((A[[(s : ℤ)]]) v) -
            (A[[(s : ℤ)]]) ((C[[((j - r : ℕ) : ℤ)]]) v))) =
        ∑ i ∈ range (j - r + 1), (j - r).choose i •
          ((∑ s ∈ range P, ((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) - s - 1 - i)]])
              ((B[[m + r + s]]) v)) +
            ∑ s ∈ range Q, (B[[m + r - s - 1]])
              (((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) + s - i)]]) v)) := by
      intro r _
      have h1' : ∑ s ∈ range P,
            ((C[[((j - r : ℕ) : ℤ)]]) ((A[[-(s : ℤ) - 1]]) ((B[[m + r + s]]) v)) -
              (A[[-(s : ℤ) - 1]]) ((C[[((j - r : ℕ) : ℤ)]]) ((B[[m + r + s]]) v))) =
          ∑ i ∈ range (j - r + 1), (j - r).choose i •
            ∑ s ∈ range P, ((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) - s - 1 - i)]])
              ((B[[m + r + s]]) v) := by
        calc _ = ∑ s ∈ range P, ∑ i ∈ range (j - r + 1), (j - r).choose i •
                ((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) + (-(s : ℤ) - 1) - i)]])
                  ((B[[m + r + s]]) v) :=
              sum_congr rfl fun s _ ↦ comm_ncoeff_natCast_apply hCA (j - r) (-(s : ℤ) - 1) _
          _ = _ := by
            rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_; rw [smul_sum]
            exact sum_congr rfl fun s _ ↦ by
              rw [show ((j - r : ℕ) : ℤ) + (-(s : ℤ) - 1) - i = ((j - r : ℕ) : ℤ) - s - 1 - i by
                omega]
      have h2' : ∑ s ∈ range Q, (B[[m + r - s - 1]])
            ((C[[((j - r : ℕ) : ℤ)]]) ((A[[(s : ℤ)]]) v) -
              (A[[(s : ℤ)]]) ((C[[((j - r : ℕ) : ℤ)]]) v)) =
          ∑ i ∈ range (j - r + 1), (j - r).choose i •
            ∑ s ∈ range Q, (B[[m + r - s - 1]])
              (((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) + s - i)]]) v) := by
        calc _ = ∑ s ∈ range Q, ∑ i ∈ range (j - r + 1), (j - r).choose i •
                (B[[m + r - s - 1]])
                  (((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) + s - i)]]) v) :=
              sum_congr rfl fun s _ ↦ by
                rw [comm_ncoeff_natCast_apply hCA (j - r) (s : ℤ) v, map_sum]
                exact sum_congr rfl fun _ _ ↦ map_nsmul _ _ _
          _ = _ := by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ smul_sum.symm
      rw [h1', h2', ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ (smul_add _ _ _).symm
    rw [sum_congr rfl fun r hr ↦ by rw [hAexp r hr, smul_sum, smul_sum] ]
    have htri : ∀ f : ℕ → ℕ → M,
        ∑ r ∈ range (j + 1), ∑ i ∈ range (j - r + 1), f r i =
          ∑ i ∈ range (j + 1), ∑ r ∈ range (j - i + 1), f r i := fun f ↦ by
      have hpad : ∀ a ≤ j, ∑ b ∈ range (j - a + 1), f a b =
          ∑ b ∈ range (j + 1), if a + b ≤ j then f a b else 0 := fun a ha ↦ by
        rw [← sum_filter]; congr 1; ext b; simp only [mem_filter, mem_range]; omega
      have hpad' : ∀ b ≤ j, ∑ a ∈ range (j - b + 1), f a b =
          ∑ a ∈ range (j + 1), if a + b ≤ j then f a b else 0 := fun b hb ↦ by
        rw [← sum_filter]; congr 1; ext a; simp only [mem_filter, mem_range]; omega
      rw [sum_congr rfl fun r hr ↦ hpad r (Nat.lt_succ_iff.mp (mem_range.mp hr)),
        sum_congr rfl fun i hi ↦ hpad' i (Nat.lt_succ_iff.mp (mem_range.mp hi)), sum_comm]
    rw [htri]; refine sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcoeff : ∀ r ∈ range (j - i + 1),
        j.choose r • (-1 : ℤ) ^ r • (j - r).choose i •
          ((∑ s ∈ range P, ((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) - s - 1 - i)]])
              ((B[[m + r + s]]) v)) +
            ∑ s ∈ range Q, (B[[m + r - s - 1]])
              (((nonnegResidueProduct i C A)[[(((j - r : ℕ) : ℤ) + s - i)]]) v)) =
        j.choose i • (j - i).choose r • (-1 : ℤ) ^ r •
          ((∑ s ∈ range P, ((nonnegResidueProduct i C A)[[(((j - i : ℕ) : ℤ) - r - s - 1)]])
              ((B[[m + r + s]]) v)) +
            ∑ s ∈ range Q, (B[[m + r - s - 1]])
              (((nonnegResidueProduct i C A)[[(((j - i : ℕ) : ℤ) - r + s)]]) v)) := by
      intro r hr; have hri : r + i ≤ j := by rw [mem_range] at hr; omega
      have hbin : j.choose r * (j - r).choose i = j.choose i * (j - i).choose r := by
        have hmul := Nat.choose_mul (n := j) (k := j - r) (s := i) (by omega)
        rw [Nat.choose_symm (by omega : r ≤ j)] at hmul
        rwa [← Nat.choose_symm (by omega : r ≤ j - i), show j - i - r = j - r - i by omega]
      rw [smul_comm ((-1 : ℤ) ^ r) ((j - r).choose i), ← mul_smul, hbin, mul_smul]
      have hidx1 : ∀ s : ℕ, ((j - r : ℕ) : ℤ) - s - 1 - i = ((j - i : ℕ) : ℤ) - r - s - 1 :=
        fun _ ↦ by omega
      have hidx2 : ∀ s : ℕ, ((j - r : ℕ) : ℤ) + s - i = ((j - i : ℕ) : ℤ) - r + s :=
        fun _ ↦ by omega
      simp_rw [hidx1, hidx2]
    rw [sum_congr rfl hcoeff, ← smul_sum]; congr 1
    set k := j - i; set D := nonnegResidueProduct i C A
    cases hk : k with
    | zero =>
      rw [show -1 + (j : ℤ) - i = -1 by omega,
        PaperLib.Algebra.Vertex.VertexOperator.nthProduct_neg_one, ncoeff_normalOrder,
        normalOrderCoeff_eq_sum D B m v (P := P) (Q := Q)
          (fun s hs ↦ hB_v _ (by omega)) (fun s hs ↦ hD_cut i hij s hs)]; simp
    | succ k' =>
      rw [show -1 + (j : ℤ) - i = (k' : ℤ) by omega,
        PaperLib.Algebra.Vertex.VertexOperator.nthProduct_natCast]
      simp only [smul_add, sum_add_distrib]
      exact localSystem_inner_succ D B k' P Q m v (by omega) (by omega)
        (fun t ht ↦ hB_v _ (by omega)) (fun t ht ↦ hD_cut i hij t ht)
end LocalSystemCommutator
end VertexOperator
/-! ### 2. Vacuum-Like Vectors and DLM Lemma 9.6 -/
namespace VertexAlgebra
open PaperLib.Algebra.Vertex TauCeti
section VacuumLikeBasic
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
/-- A vector `ρ : M` in a formal vertex module `W` is **vacuum-like** with respect to `ω : V` if
the `0`-mode of `ω` annihilates `ρ`: `((W.field ω)[[0]]) ρ = 0`. -/
def IsVacuumLike (W : FormalVertexModule A M) (ω : V) (ρ : M) : Prop := ((W.field ω)[[0]]) ρ = 0

/-- Definitional unfolding of `VertexAlgebra.IsVacuumLike`. -/
lemma isVacuumLike_def (W : FormalVertexModule A M) (ω : V) (ρ : M) :
    IsVacuumLike W ω ρ = (((W.field ω)[[0]]) ρ = 0) := by rfl

/-- Characterization of `VertexAlgebra.IsVacuumLike`: `((W.field ω)[[0]]) ρ = 0`. -/
@[simp, grind =] theorem isVacuumLike_iff {W : FormalVertexModule A M} {ω : V} {ρ : M} :
    IsVacuumLike W ω ρ ↔ ((W.field ω)[[0]]) ρ = 0 := Iff.rfl

/-- The zero vector is vacuum-like for every `ω : V`. -/
theorem isVacuumLike_zero (W : FormalVertexModule A M) (ω : V) : IsVacuumLike W ω 0 := by simp
namespace IsVacuumLike
variable {W : FormalVertexModule A M} {W₂ : FormalVertexModule A N} {ω : V} {ρ ρ₁ ρ₂ : M}
/-- Closure of `IsVacuumLike` under addition. -/
theorem add (h₁ : IsVacuumLike W ω ρ₁) (h₂ : IsVacuumLike W ω ρ₂) :
    IsVacuumLike W ω (ρ₁ + ρ₂) := by rw [isVacuumLike_iff, map_add, h₁, h₂, add_zero]

/-- Closure of `IsVacuumLike` under negation. -/
theorem neg (h : IsVacuumLike W ω ρ) : IsVacuumLike W ω (-ρ) := by
  rw [isVacuumLike_iff, map_neg, h, neg_zero]

/-- Closure of `IsVacuumLike` under subtraction. -/
theorem sub (h₁ : IsVacuumLike W ω ρ₁) (h₂ : IsVacuumLike W ω ρ₂) :
    IsVacuumLike W ω (ρ₁ - ρ₂) := by rw [isVacuumLike_iff, map_sub, h₁, h₂, sub_zero]

/-- Closure of `IsVacuumLike` under scalar multiplication. -/
theorem smul (h : IsVacuumLike W ω ρ) (r : R) : IsVacuumLike W ω (r • ρ) := by
  rw [isVacuumLike_iff, map_smul, h, smul_zero]

/-- Module homomorphisms preserve vacuum-like vectors. -/
theorem map (h : IsVacuumLike W ω ρ) (f : FormalVertexModuleHom W W₂) :
    IsVacuumLike W₂ ω (f ρ) := by rw [isVacuumLike_iff, ← f.map_ncoeff, h, map_zero]
end IsVacuumLike
end VacuumLikeBasic
section VacuumLikeRat
variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M]
namespace IsVacuumLike
variable {W : FormalVertexModule A M} {ω : V} {c : R} {ρ : M}
/-- **DLM Lemma 9.6 (part 1)**: over a $\mathbb{Q}$-algebra `R`, if `ω` is a conformal vector of
`A` and `ρ` is vacuum-like in `W`, then every nonnegative mode `v^M_{(n)}` (`n ≥ 0`) annihilates
`ρ`. -/
theorem ncoeff_apply_eq_zero_of_nonneg (hω : A.IsConformalVector ω c) (hρ : IsVacuumLike W ω ρ)
    (v : V) (n : ℤ) (hn : 0 ≤ n) : ((W.field v)[[n]]) ρ = 0 := by
  obtain ⟨K, hK⟩ := (W.field v).exists_forall_ncoeff_apply_eq_zero ρ
  have hstep : ∀ m : ℤ, ((W.field ω)[[0]]) (((W.field v)[[m]]) ρ) =
      (-m) • ((W.field v)[[m - 1]]) ρ := fun m ↦ by
    rw [W.ncoeff_zero_ncoeff_apply ω v ρ m, hω.ncoeff_zero_eq_translation,
      W.ncoeff_field_translation, hρ, map_zero, add_zero, LinearMap.smul_apply]
  have hdown : ∀ d k : ℕ, K ≤ k + d → ((W.field v)[[(k : ℤ)]]) ρ = 0 := by
    intro d; induction d with
    | zero => intro k hk; exact hK k (by omega)
    | succ d ih =>
      intro k hk; have h0 := hstep ((k + 1 : ℕ) : ℤ)
      rw [ih (k + 1) (by omega), map_zero, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at h0
      have hmul : ((k + 1 : ℕ) : ℤ) • ((W.field v)[[(k : ℤ)]]) ρ = 0 := by
        rw [← neg_eq_zero, ← neg_smul]; exact h0.symm
      rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ R)] at hmul
      have hinv := congrArg (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ • ·) hmul
      rwa [smul_smul, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
        map_one, one_smul, smul_zero] at hinv
  lift n to ℕ using hn; exact hdown K n (by omega)

/-- **DLM Lemma 9.6 (part 2)**: over a $\mathbb{Q}$-algebra `R`, a vacuum-like vector `ρ` for a
conformal vector `ω` induces a canonical module homomorphism `A.selfModule → W` sending
`v ↦ ((W.field v)[[-1]]) ρ`. -/
def toHom (hω : A.IsConformalVector ω c) (hρ : IsVacuumLike W ω ρ) :
    FormalVertexModuleHom (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) W where
  toLinearMap :=
    { toFun := fun v ↦ ((W.field v)[[-1]]) ρ
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  map_ncoeff' a n b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk,
      PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field, W.field_ncoeff_apply]
    exact PaperLib.Algebra.Vertex.VertexOperator.ncoeff_neg_one_nthProduct_apply_of_nonneg
      (hρ.ncoeff_apply_eq_zero_of_nonneg hω a) (hρ.ncoeff_apply_eq_zero_of_nonneg hω b) n

/-- Definitional formula for `IsVacuumLike.toHom`. -/
lemma toHom_def (hω : A.IsConformalVector ω c) (hρ : IsVacuumLike W ω ρ) (v : V) :
    hρ.toHom hω v = ((W.field v)[[-1]]) ρ := by rfl

/-- Evaluating `IsVacuumLike.toHom` on `v : V` yields `((W.field v)[[-1]]) ρ`. -/
@[simp, grind =] theorem toHom_apply (hω : A.IsConformalVector ω c) (hρ : IsVacuumLike W ω ρ)
    (v : V) : hρ.toHom hω v = ((W.field v)[[-1]]) ρ := by rfl

/-- `IsVacuumLike.toHom` maps the vacuum vector `A.vacuum` to `ρ`. -/
theorem toHom_vacuum (hω : A.IsConformalVector ω c) (hρ : IsVacuumLike W ω ρ) :
    hρ.toHom hω A.vacuum = ρ := by simp [toHom_apply]

/-- If `A.selfModule` is irreducible and `ρ ≠ 0`, then `hρ.toHom hω` is injective. -/
theorem toHom_injective (hω : A.IsConformalVector ω c) (hρ : IsVacuumLike W ω ρ)
    (hIrr : (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).IsIrreducible)
    (hρ0 : ρ ≠ 0) : Function.Injective (hρ.toHom hω) :=
  (hρ.toHom hω).injective_of_isIrreducible hIrr fun h0 ↦
    hρ0 (by simpa [h0] using (hρ.toHom_vacuum hω).symm)

/-- Any module homomorphism `ψ : W → A.selfModule` mapping `ρ ↦ A.vacuum` splits `hρ.toHom hω`
on the left: `ψ.comp (hρ.toHom hω) = FormalVertexModuleHom.id A.selfModule`. -/
theorem comp_toHom_eq_id (hω : A.IsConformalVector ω c) (hρ : IsVacuumLike W ω ρ)
    (ψ : FormalVertexModuleHom W (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A))
    (hψ : ψ ρ = A.vacuum) :
    ψ.comp (hρ.toHom hω) =
      FormalVertexModuleHom.id (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) := by
  ext v; simp [hψ]
end IsVacuumLike
end VacuumLikeRat
/-! ### 3. Generated Submodules, $\mathbb{N}$-Gradable Modules, CFT-Type, & Rationality -/
section GeneratedSubmodule
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
/-- The smallest vertex submodule of `W` containing a subset `S ⊆ M`. -/
def generatedSubmodule (W : FormalVertexModule A M) (S : Set M) : Submodule R M :=
  sInf {U : Submodule R M | W.IsSubmodule U ∧ S ⊆ (U : Set M)}

/-- Definitional equation for `VertexAlgebra.generatedSubmodule`. -/
lemma generatedSubmodule_def (W : FormalVertexModule A M) (S : Set M) :
    generatedSubmodule W S = sInf {U : Submodule R M | W.IsSubmodule U ∧ S ⊆ (U : Set M)} := by rfl

/-- `generatedSubmodule W S` is a vertex submodule of `W`. -/
theorem isSubmodule_generatedSubmodule (W : FormalVertexModule A M) (S : Set M) :
    W.IsSubmodule (generatedSubmodule W S) :=
  FormalVertexModule.isSubmodule_sInf fun _ hU ↦ hU.1

/-- The generating set `S` is contained in `generatedSubmodule W S`. -/
theorem subset_generatedSubmodule (W : FormalVertexModule A M) (S : Set M) :
    S ⊆ (generatedSubmodule W S : Set M) := fun _ hx ↦ by
  change _ ∈ generatedSubmodule W S; rw [generatedSubmodule_def, Submodule.mem_sInf]
  exact fun _ hU ↦ hU.2 hx

/-- Universal property of `generatedSubmodule W S`: `generatedSubmodule W S ≤ U` iff `S ⊆ U` for
any vertex submodule `U`. -/
theorem generatedSubmodule_le_iff {W : FormalVertexModule A M} {S : Set M} {U : Submodule R M}
    (hU : W.IsSubmodule U) : generatedSubmodule W S ≤ U ↔ S ⊆ (U : Set M) :=
  ⟨fun hle ↦ (subset_generatedSubmodule W S).trans hle, fun hSU ↦ sInf_le ⟨hU, hSU⟩⟩

/-- Monotonicity of `generatedSubmodule W` in the generating subset `S`. -/
theorem generatedSubmodule_mono (W : FormalVertexModule A M) {S₁ S₂ : Set M} (h : S₁ ⊆ S₂) :
    generatedSubmodule W S₁ ≤ generatedSubmodule W S₂ :=
  (generatedSubmodule_le_iff (isSubmodule_generatedSubmodule W S₂)).mpr
    (h.trans (subset_generatedSubmodule W S₂))

/-- Module homomorphisms map generated submodules onto the submodule generated by the image. -/
theorem map_generatedSubmodule {W₁ : FormalVertexModule A M} {W₂ : FormalVertexModule A N}
    (f : FormalVertexModuleHom W₁ W₂) (S : Set M) :
    (generatedSubmodule W₁ S).map f.toLinearMap = generatedSubmodule W₂ (f '' S) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap,
      generatedSubmodule_le_iff (f.isSubmodule_comap (isSubmodule_generatedSubmodule W₂ (f '' S)))]
    exact fun x hx ↦ subset_generatedSubmodule W₂ (f '' S) ⟨x, hx, rfl⟩
  · rw [generatedSubmodule_le_iff (f.isSubmodule_map (isSubmodule_generatedSubmodule W₁ S))]
    rintro _ ⟨x, hx, rfl⟩; exact Submodule.mem_map_of_mem (subset_generatedSubmodule W₁ S hx)

/-- **Spanning characterization of generated submodules** (valid over any commutative ring `R`,
hence in particular over any `ℚ`-algebra): `generatedSubmodule W S` equals the `R`-linear span of
all single-mode vectors `((W.field v)[[n]]) s` with `v : V`, `n : ℤ`, `s ∈ S`. -/
theorem generatedSubmodule_eq_span_ncoeff (W : FormalVertexModule A M) (S : Set M) :
    generatedSubmodule W S =
      Submodule.span R {x : M | ∃ (v : V) (n : ℤ) (s : M), s ∈ S ∧ x = ((W.field v)[[n]]) s} := by
  set U := Submodule.span R {x : M | ∃ (v : V) (n : ℤ) (s : M), s ∈ S ∧ x = ((W.field v)[[n]]) s}
  have hmem : ∀ (v : V) (n : ℤ) {s : M}, s ∈ S → ((W.field v)[[n]]) s ∈ U :=
    fun v n {s} hs ↦ Submodule.subset_span ⟨v, n, s, hs, rfl⟩
  have hSU : S ⊆ (U : Set M) := fun s hs ↦ by simpa using hmem A.vacuum (-1) hs
  have hUsub : W.IsSubmodule U := by
    rw [FormalVertexModule.isSubmodule_iff]; intro a x hx m
    refine Submodule.span_induction (p := fun x _ ↦ ((W.field a)[[m]]) x ∈ U) ?_
      (by rw [map_zero]; exact U.zero_mem)
      (fun _ _ _ _ hxU hyU ↦ by rw [map_add]; exact U.add_mem hxU hyU)
      (fun r _ _ hxU ↦ by rw [map_smul]; exact U.smul_mem r hxU) hx
    rintro _ ⟨v, n, s, hs, rfl⟩; obtain ⟨N, hN⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero s
    obtain ⟨M₀, hM₀⟩ := (W.field v).exists_forall_ncoeff_apply_eq_zero s
    have hstep : ∀ d : ℕ, ∀ (m' n' : ℤ), (M₀ : ℤ) ≤ n' + d →
        ((W.field a)[[m']]) (((W.field v)[[n']]) s) ∈ U := by
      intro d; induction d with
      | zero => intro m' n' hn'; rw [hM₀ n' (by omega), map_zero]; exact U.zero_mem
      | succ d ih =>
        intro m' n' hn'; let K : ℕ := N + m'.natAbs
        have hb := W.borcherds_identity a v s (m' + K) n' (-(K : ℤ))
        have hrhs2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-(K : ℤ)) i •
              ((-(K : ℤ)).negOnePow : ℤ) •
                ((W.field v)[[n' + -(K : ℤ) - i]]) (((W.field a)[[m' + K + i]]) s)) = 0 :=
          finsum_eq_zero_of_forall_eq_zero fun i ↦ by
            rw [hN _ (by omega), map_zero, smul_zero, smul_zero, smul_zero]
        rw [hrhs2, sub_zero] at hb
        have hlhs_mem : (∑ᶠ i : ℕ, Ring.choose (m' + K) i •
              ((W.field (((A.field a)[[-(K : ℤ) + i]]) v))[[m' + K + n' - i]]) s) ∈ U := by
          obtain ⟨L, hL⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero v
          rw [finsum_eq_sum_of_support_subset _ (s := range (L + K)) fun i hi ↦ by
            rw [mem_coe, mem_range]; by_contra! hge
            exact hi (by dsimp only; rw [hL _ (by omega), map_zero, map_zero, Pi.zero_apply,
              LinearMap.zero_apply, smul_zero])]
          exact U.sum_mem fun _ _ ↦ zsmul_mem (hmem _ _ hs) _
        obtain ⟨P, hP⟩ : ∃ P : ℕ, ∀ i : ℕ, P ≤ i → ((W.field v)[[n' + i]]) s = 0 :=
          ⟨M₀ + n'.natAbs + 1, fun i hi ↦ hM₀ _ (by omega)⟩
        have hrhs1 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-(K : ℤ)) i •
              ((W.field a)[[m' + K + -(K : ℤ) - i]]) (((W.field v)[[n' + i]]) s)) =
            ((W.field a)[[m']]) (((W.field v)[[n']]) s) +
              ∑ i ∈ range P, (-1 : ℤ) ^ (i + 1) • Ring.choose (-(K : ℤ)) (i + 1) •
                ((W.field a)[[m' - (i + 1 : ℕ)]]) (((W.field v)[[n' + (i + 1 : ℕ)]]) s) := by
          rw [finsum_eq_sum_of_support_subset _ (s := range (P + 1)) fun i hi ↦ by
              rw [mem_coe, mem_range]; by_contra! hge
              exact hi (by dsimp only; rw [hP i (by omega), map_zero, smul_zero, smul_zero]),
            sum_range_succ']
          simp only [pow_zero, Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, sub_zero,
            add_neg_cancel_right]
          rw [add_comm]
        rw [hrhs1] at hb
        have htail : (∑ i ∈ range P, (-1 : ℤ) ^ (i + 1) • Ring.choose (-(K : ℤ)) (i + 1) •
              ((W.field a)[[m' - (i + 1 : ℕ)]]) (((W.field v)[[n' + (i + 1 : ℕ)]]) s)) ∈ U :=
          U.sum_mem fun i _ ↦
            zsmul_mem (zsmul_mem (ih (m' - (i + 1 : ℕ)) (n' + (i + 1 : ℕ)) (by omega)) _) _
        rw [eq_sub_of_add_eq hb.symm]; exact U.sub_mem hlhs_mem htail
    exact hstep (M₀ + n.natAbs) m n (by omega)
  refine le_antisymm ((generatedSubmodule_le_iff hUsub).mpr hSU) ?_
  rw [Submodule.span_le]; rintro _ ⟨v, n, s, hs, rfl⟩
  exact (isSubmodule_generatedSubmodule W S).ncoeff_mem v (subset_generatedSubmodule W S hs) n
end GeneratedSubmodule
section NatGradable
variable {K V M N : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
/-- An **$\mathbb{N}$-gradable** (`ℕ`-graded) formal vertex module `W` over `A` with respect to a
`ℤ`-grading `weight` on `V` and an `ℕ`-grading `grad` on `M`. -/
structure IsNatGradable (W : FormalVertexModule A M) (weight : ℤ → Submodule K V)
    (grad : ℕ → Submodule K M) : Prop where
  /-- `M` decomposes as the internal direct sum `⨁ n : ℕ, grad n`. -/
  isInternal : DirectSum.IsInternal grad
  /-- Homogeneous mode grading shift with lower truncation below `0`. -/
  ncoeff_mem : ∀ {k : ℤ} {a : V}, a ∈ weight k → ∀ {n : ℕ} {u : M}, u ∈ grad n → ∀ m : ℤ,
    (k + (n : ℤ) - m - 1 < 0 → ((W.field a)[[m]]) u = 0) ∧
    (∀ r : ℕ, (r : ℤ) = k + (n : ℤ) - m - 1 → ((W.field a)[[m]]) u ∈ grad r)

/-- Explicit characterization of `VertexAlgebra.IsNatGradable`. -/
theorem isNatGradable_iff {W : FormalVertexModule A M} {weight : ℤ → Submodule K V}
    {grad : ℕ → Submodule K M} :
    IsNatGradable W weight grad ↔ DirectSum.IsInternal grad ∧
      (∀ {k : ℤ} {a : V}, a ∈ weight k → ∀ {n : ℕ} {u : M}, u ∈ grad n → ∀ m : ℤ,
        (k + (n : ℤ) - m - 1 < 0 → ((W.field a)[[m]]) u = 0) ∧
        (∀ r : ℕ, (r : ℤ) = k + (n : ℤ) - m - 1 → ((W.field a)[[m]]) u ∈ grad r)) :=
  ⟨fun h ↦ ⟨h.isInternal, h.ncoeff_mem⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
end NatGradable
end VertexAlgebra
section GradedSubmodule
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
namespace Submodule
/-- A submodule `U ≤ M` is **graded** with respect to `grad` if `U ≤ ⨆ n, U ⊓ grad n`. -/
def IsGradedSubmodule (grad : ℕ → Submodule K M) (U : Submodule K M) : Prop :=
  U ≤ ⨆ n : ℕ, U ⊓ grad n

/-- Definitional unfolding of `Submodule.IsGradedSubmodule`. -/
lemma isGradedSubmodule_def (grad : ℕ → Submodule K M) (U : Submodule K M) :
    IsGradedSubmodule grad U = (U ≤ ⨆ n : ℕ, U ⊓ grad n) := by rfl

/-- Characterization of `Submodule.IsGradedSubmodule`: `U = ⨆ n, U ⊓ grad n`. -/
theorem isGradedSubmodule_iff_eq_iSup {grad : ℕ → Submodule K M} {U : Submodule K M} :
    IsGradedSubmodule grad U ↔ U = ⨆ n : ℕ, U ⊓ grad n :=
  ⟨fun h ↦ le_antisymm h (iSup_le fun _ ↦ inf_le_left), fun h ↦ h.le⟩

/-- Equivalence of `Submodule.IsGradedSubmodule` with componentwise closure under
`DirectSum.decomposeLinearEquiv grad`. -/
theorem isGradedSubmodule_iff_decomposeLinearEquiv {grad : ℕ → Submodule K M}
    [DirectSum.Decomposition grad] {U : Submodule K M} :
    IsGradedSubmodule grad U ↔
      ∀ x ∈ U, ∀ n : ℕ, ((DirectSum.decomposeLinearEquiv grad x n : grad n) : M) ∈ U := by
  refine ⟨fun hU x hx n ↦ ?_, fun hcomp x hx ↦ ?_⟩
  · refine Submodule.iSup_induction (p := fun i ↦ U ⊓ grad i) (motive := fun y ↦
      ((DirectSum.decomposeLinearEquiv grad y n : grad n) : M) ∈ U) (hU hx) ?_ (by simp)
      fun _ _ hy hz ↦ by rw [map_add, DirectSum.add_apply, Submodule.coe_add]; exact U.add_mem hy hz
    intro i y hy; rw [DirectSum.decomposeLinearEquiv_apply_coe grad i ⟨y, hy.2⟩]
    by_cases hin : i = n
    · subst hin; rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]; exact hy.1
    · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hin)]; exact U.zero_mem
  · classical
    have hsum : x = ∑ i ∈ (DirectSum.decomposeLinearEquiv grad x).support,
        ((DirectSum.decomposeLinearEquiv grad x i : grad i) : M) := by
      have hcoe := (DirectSum.decomposeLinearEquiv grad).symm_apply_apply x
      rw [DirectSum.decomposeLinearEquiv_symm_apply] at hcoe
      change DirectSum.coeAddMonoidHom grad (DirectSum.decomposeLinearEquiv grad x) = x at hcoe
      conv_lhs => rw [← hcoe]; rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i ⟨hcomp x hx i, (DirectSum.decomposeLinearEquiv grad x i).property⟩

/-- Equivalence of `Submodule.IsGradedSubmodule` with
`DirectSum.IsInternal (fun n ↦ (U ⊓ grad n).comap U.subtype)` when `DirectSum.IsInternal grad`. -/
theorem isGradedSubmodule_iff_isInternal {grad : ℕ → Submodule K M}
    (hgrad : DirectSum.IsInternal grad) {U : Submodule K M} :
    IsGradedSubmodule grad U ↔
      DirectSum.IsInternal (fun n : ℕ ↦ (U ⊓ grad n).comap U.subtype) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hind : iSupIndep (fun n : ℕ ↦ (U ⊓ grad n).comap U.subtype) := by
    have hind' := hgrad.submodule_iSupIndep.mono (fun _ ↦ inf_le_right : ∀ n, U ⊓ grad n ≤ grad n)
    rw [iSupIndep_def] at hind' ⊢; intro i; rw [Submodule.disjoint_def]; intro x hx₁ hx₂
    have hle : (⨆ (j : ℕ) (_ : j ≠ i), (U ⊓ grad j).comap U.subtype) ≤
        (⨆ (j : ℕ) (_ : j ≠ i), U ⊓ grad j).comap U.subtype :=
      iSup₂_le fun j hj ↦
        Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ U ⊓ grad j) j hj)
    exact Subtype.ext (Submodule.disjoint_def.mp (hind' i) x.val hx₁ (hle hx₂))
  refine ⟨fun hU ↦ ⟨hind, eq_top_iff.mpr fun x _ ↦ ?_⟩, fun ⟨_, htop⟩ x hx ↦ ?_⟩
  · have hx' : (x : M) ∈ ⨆ n : ℕ, U ⊓ grad n := hU x.property
    have hmap : (⨆ n : ℕ, (U ⊓ grad n).comap U.subtype).map U.subtype = ⨆ n : ℕ, U ⊓ grad n := by
      rw [Submodule.map_iSup]; refine iSup_congr fun n ↦ ?_
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    rw [← hmap, Submodule.mem_map] at hx'; obtain ⟨y, hy, hyx⟩ := hx'; exact Subtype.ext hyx ▸ hy
  · have hxtop : (⟨x, hx⟩ : U) ∈ ⨆ n : ℕ, (U ⊓ grad n).comap U.subtype := by rw [htop]; trivial
    have hle : (⨆ n : ℕ, (U ⊓ grad n).comap U.subtype).map U.subtype ≤ ⨆ n : ℕ, U ⊓ grad n := by
      rw [Submodule.map_iSup]; exact iSup_mono fun n ↦ Submodule.map_comap_le U.subtype (U ⊓ grad n)
    exact hle ⟨⟨x, hx⟩, hxtop, rfl⟩

/-- `⊥` is a graded submodule for any `ℕ`-grading. -/
@[simp] theorem isGradedSubmodule_bot (grad : ℕ → Submodule K M) :
    IsGradedSubmodule grad (⊥ : Submodule K M) := bot_le

/-- `⊤` is a graded submodule whenever `DirectSum.IsInternal grad` holds. -/
theorem isGradedSubmodule_top {grad : ℕ → Submodule K M} (hgrad : DirectSum.IsInternal grad) :
    IsGradedSubmodule grad (⊤ : Submodule K M) := by
  rw [isGradedSubmodule_def]; simpa using hgrad.submodule_iSup_eq_top.ge
end Submodule
end GradedSubmodule
namespace VertexAlgebra
open PaperLib.Algebra.Vertex TauCeti
section NatGradable
variable {K V M N : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
namespace IsNatGradable
variable {W : FormalVertexModule A M} {W₂ : FormalVertexModule A N}
  {weight : ℤ → Submodule K V} {grad : ℕ → Submodule K M} {grad₂ : ℕ → Submodule K N}
/-- Restriction of an `ℕ`-grading on `W` to a graded vertex submodule `U`. -/
theorem submodule (hW : IsNatGradable W weight grad) {U : Submodule K M}
    (hUsub : W.IsSubmodule U) (hUgr : Submodule.IsGradedSubmodule grad U) :
    IsNatGradable hUsub.submodule weight (fun n ↦ (U ⊓ grad n).comap U.subtype) := by
  refine ⟨(Submodule.isGradedSubmodule_iff_isInternal hW.isInternal).mp hUgr,
    fun {k a} ha {n u} hu m ↦ ?_⟩
  obtain ⟨hneg, hpos⟩ := hW.ncoeff_mem ha hu.2 m
  exact ⟨fun hlt ↦ Subtype.ext (by simpa using hneg hlt),
    fun r hr ↦ ⟨by simpa using hUsub.ncoeff_mem a u.property m, by simpa using hpos r hr⟩⟩

/-- Induced `ℕ`-grading on `hUsub.quotient` modulo a graded vertex submodule `U`. -/
theorem quotient (hW : IsNatGradable W weight grad) {U : Submodule K M}
    (hUsub : W.IsSubmodule U) (hUgr : Submodule.IsGradedSubmodule grad U) :
    IsNatGradable hUsub.quotient weight (fun n ↦ (grad n).map U.mkQ) := by
  refine ⟨?_, fun {k a} ha {n q} hq m ↦ ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun q hq₁ hq₂ ↦ ?_, by
      rw [← Submodule.map_iSup, hW.isInternal.submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective U)]⟩
    let _ : DirectSum.Decomposition grad := hW.isInternal.chooseDecomposition
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hq₁
    have hsup : (⨆ (j : ℕ) (_ : j ≠ i), (grad j).map U.mkQ) =
        (⨆ (j : ℕ) (_ : j ≠ i), grad j).map U.mkQ := by simp_rw [Submodule.map_iSup]
    rw [hsup, Submodule.mem_map] at hq₂; obtain ⟨y, hy, hyx⟩ := hq₂
    have hcomp := Submodule.isGradedSubmodule_iff_decomposeLinearEquiv.mp hUgr (x - y)
      ((Submodule.Quotient.eq U).mp hyx.symm) i
    have hx_dec : ((DirectSum.decomposeLinearEquiv grad x i : grad i) : M) = x := by
      rw [DirectSum.decomposeLinearEquiv_apply_coe grad i ⟨x, hx⟩, DirectSum.lof_eq_of,
        DirectSum.of_eq_same]
    have hy_dec : ((DirectSum.decomposeLinearEquiv grad y i : grad i) : M) = 0 := by
      refine Submodule.iSup_induction (p := fun j ↦ ⨆ (_ : j ≠ i), grad j)
        (motive := fun z ↦ ((DirectSum.decomposeLinearEquiv grad z i : grad i) : M) = 0)
        hy ?_ (by simp) fun _ _ hz₁ hz₂ ↦ by simp [hz₁, hz₂]
      intro j z hz; by_cases hji : j = i
      · subst hji; simp at hz; simp [hz]
      · rw [DirectSum.decomposeLinearEquiv_apply_coe grad j ⟨z, by simpa [hji] using hz⟩,
          DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji), Submodule.coe_zero]
    rw [map_sub, DirectSum.sub_apply, Submodule.coe_sub, hx_dec, hy_dec, sub_zero] at hcomp
    exact (Submodule.Quotient.mk_eq_zero U).mpr hcomp
  · obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hq
    obtain ⟨hneg, hpos⟩ := hW.ncoeff_mem ha hu m; refine ⟨fun hlt ↦ ?_, fun r hr ↦ ?_⟩
    · change ((hUsub.quotient.field a)[[m]]) (Submodule.Quotient.mk u) = 0
      rw [hUsub.ncoeff_quotient_field_mk, hneg hlt, Submodule.Quotient.mk_zero]
    · change ((hUsub.quotient.field a)[[m]]) (Submodule.Quotient.mk u) ∈ (grad r).map U.mkQ
      rw [hUsub.ncoeff_quotient_field_mk]; exact Submodule.mem_map_of_mem (hpos r hr)

/-- Shifting an `ℕ`-grading upward by `d : ℕ` (`n ↦ if d ≤ n then grad (n - d) else ⊥`) preserves
`IsNatGradable`. -/
theorem shift (hW : IsNatGradable W weight grad) (d : ℕ) :
    IsNatGradable W weight (fun n ↦ if d ≤ n then grad (n - d) else ⊥) := by
  let grad' : ℕ → Submodule K M := fun n ↦ if d ≤ n then grad (n - d) else ⊥
  refine ⟨?_, fun {k a} ha {n u} hu m ↦ ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · by_cases hi : d ≤ i
      · have hle : (⨆ (j : ℕ) (_ : j ≠ i), grad' j) ≤ ⨆ (t : ℕ) (_ : t ≠ i - d), grad t :=
          iSup₂_le fun j hji ↦ by
            by_cases hj : d ≤ j
            · simp only [grad', hj, ↓reduceIte]
              exact le_iSup₂ (f := fun t (_ : t ≠ i - d) ↦ grad t) (j - d) (by omega)
            · simp [grad', hj]
        simpa [grad', hi] using
          (iSupIndep_def.mp hW.isInternal.submodule_iSupIndep (i - d)).mono_right hle
      · simp [hi]
    · have htop : x ∈ ⨆ t : ℕ, grad t := by rw [hW.isInternal.submodule_iSup_eq_top]; trivial
      have hle : (⨆ t : ℕ, grad t) ≤ ⨆ n : ℕ, grad' n := iSup_le fun t ↦
        (show grad t = grad' (t + d) by simp [grad']) ▸ le_iSup grad' (t + d)
      exact hle htop
  · by_cases hdn : d ≤ n
    · simp only [hdn, ↓reduceIte] at hu; obtain ⟨hneg, hpos⟩ := hW.ncoeff_mem ha hu m
      refine ⟨fun hlt ↦ hneg (by omega), fun r hr ↦ ?_⟩; by_cases hdr : d ≤ r
      · simp only [hdr, ↓reduceIte]; exact hpos (r - d) (by omega)
      · rw [hneg (by omega)]; exact Submodule.zero_mem _
    · simp only [hdn, ↓reduceIte, Submodule.mem_bot] at hu; subst hu
      exact ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Shifting an `ℕ`-grading downward by `d : ℕ` when `grad n = ⊥` for all `n < d` preserves
`IsNatGradable`. -/
theorem shiftDown (hW : IsNatGradable W weight grad) (d : ℕ)
    (hbot : ∀ n : ℕ, n < d → grad n = ⊥) : IsNatGradable W weight (fun n ↦ grad (n + d)) := by
  refine ⟨?_, fun {k a} ha {n u} hu m ↦ ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · have hle : (⨆ (j : ℕ) (_ : j ≠ i), grad (j + d)) ≤ ⨆ (t : ℕ) (_ : t ≠ i + d), grad t :=
        iSup₂_le fun j hji ↦ le_iSup₂ (f := fun t (_ : t ≠ i + d) ↦ grad t) (j + d) (by omega)
      exact (iSupIndep_def.mp hW.isInternal.submodule_iSupIndep (i + d)).mono_right hle
    · have htop : x ∈ ⨆ t : ℕ, grad t := by rw [hW.isInternal.submodule_iSup_eq_top]; trivial
      have hle : (⨆ t : ℕ, grad t) ≤ ⨆ n : ℕ, grad (n + d) := iSup_le fun t ↦ by
        by_cases htd : t < d
        · rw [hbot t htd]; exact bot_le
        · rw [show grad t = grad ((t - d) + d) by congr 1; omega]
          exact le_iSup (fun n ↦ grad (n + d)) (t - d)
      exact hle htop
  · obtain ⟨hneg, hpos⟩ := hW.ncoeff_mem ha hu m
    refine ⟨fun hlt ↦ ?_, fun r hr ↦ hpos (r + d) (by omega)⟩
    by_cases hneg' : k + ((n + d : ℕ) : ℤ) - m - 1 < 0
    · exact hneg hneg'
    · set r := (k + ((n + d : ℕ) : ℤ) - m - 1).toNat
      have hmem := hpos r (by omega); rwa [hbot r (by omega), Submodule.mem_bot] at hmem

/-- If `S ⊆ M` consists of homogeneous elements and `V = ⨁ k, weight k`, then
`generatedSubmodule W S` is a graded submodule of `W`. -/
theorem isGradedSubmodule_generatedSubmodule (hW : IsNatGradable W weight grad)
    (hV : DirectSum.IsInternal weight) {S : Set M} (hS : ∀ s ∈ S, ∃ n : ℕ, s ∈ grad n) :
    Submodule.IsGradedSubmodule grad (generatedSubmodule W S) := by
  rw [generatedSubmodule_eq_span_ncoeff]; refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, m, s, hs, rfl⟩; obtain ⟨n, hsn⟩ := hS s hs
  have hvtop : v ∈ ⨆ k : ℤ, weight k := by rw [hV.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (p := weight) (motive := fun a ↦ ((W.field a)[[m]]) s ∈
      ⨆ r : ℕ, Submodule.span K {x : M | ∃ (v : V) (n : ℤ) (s : M), s ∈ S ∧
        x = ((W.field v)[[n]]) s} ⊓ grad r) hvtop ?_ (by simp)
    fun _ _ ha₁ ha₂ ↦ by simp [Submodule.add_mem _ ha₁ ha₂]
  intro k a ha; obtain ⟨hneg, hpos⟩ := hW.ncoeff_mem ha hsn m
  by_cases hlt : k + (n : ℤ) - m - 1 < 0
  · rw [hneg hlt]; exact Submodule.zero_mem _
  · set r := (k + (n : ℤ) - m - 1).toNat
    exact Submodule.mem_iSup_of_mem r ⟨Submodule.subset_span ⟨a, m, s, hs, rfl⟩, hpos r (by omega)⟩

/-- The kernel of a degree-preserving module homomorphism between `ℕ`-gradable modules is a graded
submodule. -/
theorem isGradedSubmodule_ker (hW : IsNatGradable W weight grad)
    (hW₂ : IsNatGradable W₂ weight grad₂) (f : FormalVertexModuleHom W W₂)
    (hf : ∀ (n : ℕ) {x : M}, x ∈ grad n → f x ∈ grad₂ n) :
    Submodule.IsGradedSubmodule grad (LinearMap.ker f.toLinearMap) := by
  let _ : DirectSum.Decomposition grad := hW.isInternal.chooseDecomposition
  let _ : DirectSum.Decomposition grad₂ := hW₂.isInternal.chooseDecomposition
  rw [Submodule.isGradedSubmodule_iff_decomposeLinearEquiv]; intro x hx n
  rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap] at hx ⊢
  have hmap_dec : ∀ y : M, DirectSum.decomposeLinearEquiv grad₂ (f y) n =
      ⟨f ((DirectSum.decomposeLinearEquiv grad y n : grad n) : M),
        hf n (DirectSum.decomposeLinearEquiv grad y n).property⟩ := fun y ↦
    DirectSum.Decomposition.inductionOn (ℳ := grad) (motive := fun z ↦
      DirectSum.decomposeLinearEquiv grad₂ (f z) n =
        ⟨f ((DirectSum.decomposeLinearEquiv grad z n : grad n) : M),
          hf n (DirectSum.decomposeLinearEquiv grad z n).property⟩) (Subtype.ext (by simp))
      (fun {i} z ↦ Subtype.ext <| by
        rw [DirectSum.decomposeLinearEquiv_apply_coe grad i z,
          DirectSum.decomposeLinearEquiv_apply_coe grad₂ i ⟨f z.val, hf i z.property⟩]
        by_cases hin : i = n
        · subst hin; rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same,
            DirectSum.of_eq_same]
        · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hin), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hin)]
          simp)
      (fun _ _ hz₁ hz₂ ↦ Subtype.ext <| by
        simp [map_add, congrArg Subtype.val hz₁, congrArg Subtype.val hz₂]) y
  have h0 := congrArg Subtype.val (hmap_dec x)
  rw [hx, map_zero, DirectSum.zero_apply, Submodule.coe_zero] at h0; exact h0.symm

/-- In characteristic zero, if a linear operator `T` acts on each graded piece `grad n` as scalar
multiplication by `c₀ + n`, then every `T`-invariant submodule `U` is a graded submodule. -/
theorem isGradedSubmodule_of_eigenspace [CharZero K] (hW : IsNatGradable W weight grad)
    (T : M →ₗ[K] M) (c₀ : K) (hT : ∀ (n : ℕ) {u : M}, u ∈ grad n → T u = (c₀ + (n : K)) • u)
    {U : Submodule K M} (hUT : ∀ u ∈ U, T u ∈ U) : Submodule.IsGradedSubmodule grad U := by
  classical
  let _ : DirectSum.Decomposition grad := hW.isInternal.chooseDecomposition
  rw [Submodule.isGradedSubmodule_iff_decomposeLinearEquiv]
  have hTdec : ∀ (y : M) (j : ℕ), ((DirectSum.decomposeLinearEquiv grad (T y) j : grad j) : M) =
      (c₀ + (j : K)) • ((DirectSum.decomposeLinearEquiv grad y j : grad j) : M) := fun y j ↦
    DirectSum.Decomposition.inductionOn (ℳ := grad) (motive := fun z ↦
      ((DirectSum.decomposeLinearEquiv grad (T z) j : grad j) : M) =
        (c₀ + (j : K)) • ((DirectSum.decomposeLinearEquiv grad z j : grad j) : M)) (by simp)
      (fun {i} z ↦ by
        rw [hT i z.property, map_smul, DirectSum.decomposeLinearEquiv_apply_coe grad i z]
        by_cases hij : i = j
        · subst hij; rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
            Submodule.coe_smul]
        · rw [DirectSum.smul_apply, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), smul_zero, Submodule.coe_zero, smul_zero])
      (fun _ _ hz₁ hz₂ ↦ by simp [map_add, hz₁, hz₂, smul_add]) y
  have hind : ∀ k : ℕ, ∀ x ∈ U, (DirectSum.decomposeLinearEquiv grad x).support.card ≤ k →
      ∀ n : ℕ, ((DirectSum.decomposeLinearEquiv grad x n : grad n) : M) ∈ U := by
    intro k; induction k with
    | zero =>
      intro x _ hcard n
      have hsupp : (DirectSum.decomposeLinearEquiv grad x).support = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have h0 : DirectSum.decomposeLinearEquiv grad x n = 0 := by
        by_contra hne; exact Finset.notMem_empty n (hsupp ▸ DFinsupp.mem_support_iff.mpr hne)
      rw [h0, Submodule.coe_zero]; exact U.zero_mem
    | succ k ih =>
      intro x hx hcard n; by_cases hne : (DirectSum.decomposeLinearEquiv grad x).support.Nonempty
      · obtain ⟨i, hi⟩ := hne
        let y : M := T x - (c₀ + (i : K)) • x
        have hyU : y ∈ U := U.sub_mem (hUT x hx) (U.smul_mem _ hx)
        have hy_comp : ∀ j : ℕ, ((DirectSum.decomposeLinearEquiv grad y j : grad j) : M) =
            ((j : K) - (i : K)) • ((DirectSum.decomposeLinearEquiv grad x j : grad j) : M) := by
          intro j; rw [map_sub, map_smul, DirectSum.sub_apply, DirectSum.smul_apply,
            Submodule.coe_sub, Submodule.coe_smul, hTdec x j, ← sub_smul]; congr 1; ring
        have hysupp : (DirectSum.decomposeLinearEquiv grad y).support ⊆
            (DirectSum.decomposeLinearEquiv grad x).support.erase i := fun j hj ↦ by
          rw [DFinsupp.mem_support_iff] at hj
          refine Finset.mem_erase.mpr ⟨fun hji ↦ hj (Subtype.ext ?_),
            DFinsupp.mem_support_iff.mpr fun hx0 ↦
              hj (Subtype.ext (by rw [hy_comp j, hx0, Submodule.coe_zero, smul_zero]))⟩
          rw [hy_comp j, hji, sub_self, zero_smul]; rfl
        have hycard : (DirectSum.decomposeLinearEquiv grad y).support.card ≤ k := by
          have h1 := Finset.card_le_card hysupp; rw [Finset.card_erase_of_mem hi] at h1; omega
        have hother : ∀ j : ℕ, j ≠ i →
            ((DirectSum.decomposeLinearEquiv grad x j : grad j) : M) ∈ U := fun j hji ↦ by
          have hjy := ih y hyU hycard j; rw [hy_comp j] at hjy
          have hsc : ((j : K) - (i : K)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hji)
          simpa [inv_smul_smul₀ hsc] using U.smul_mem ((j : K) - (i : K))⁻¹ hjy
        by_cases hni : n = i
        · subst hni
          have hsum : x = ∑ j ∈ (DirectSum.decomposeLinearEquiv grad x).support,
              ((DirectSum.decomposeLinearEquiv grad x j : grad j) : M) := by
            have hcoe := (DirectSum.decomposeLinearEquiv grad).symm_apply_apply x
            rw [DirectSum.decomposeLinearEquiv_symm_apply] at hcoe
            change DirectSum.coeAddMonoidHom grad
              (DirectSum.decomposeLinearEquiv grad x) = x at hcoe
            conv_lhs => rw [← hcoe, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]; rw [DFinsupp.sum]
          rw [← Finset.add_sum_erase _ _ hi] at hsum; rw [eq_sub_of_add_eq hsum.symm]
          exact U.sub_mem hx (U.sum_mem fun j hj ↦ hother j (Finset.mem_erase.mp hj).1)
        · exact hother n hni
      · exact ih x hx (by rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega) n
  exact fun x hx n ↦ hind _ x hx le_rfl n
end IsNatGradable
end NatGradable
section CompleteReducibility
/-- A module `W` over `A` is a **direct sum of copies** of `W₀` if `M` decomposes internally as a
direct sum of vertex submodules each isomorphic to `W₀`. -/
def IsDirectSumOfCopies.{u, v, uK, uV} {K : Type uK} {V : Type uV} {M : Type u} {N : Type v}
    [Field K] [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] (W : FormalVertexModule A M)
    (W₀ : FormalVertexModule A N) : Prop :=
  ∃ (ι : Type u) (_ : DecidableEq ι) (U : ι → Submodule K M) (hU : ∀ i, W.IsSubmodule (U i)),
    DirectSum.IsInternal U ∧ ∀ i, Nonempty (FormalVertexModuleEquiv (hU i).submodule W₀)

/-- Definitional unfolding of `VertexAlgebra.IsDirectSumOfCopies`. -/
lemma isDirectSumOfCopies_def.{u, v, uK, uV} {K : Type uK} {V : Type uV} {M : Type u} {N : Type v}
    [Field K] [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] (W : FormalVertexModule A M)
    (W₀ : FormalVertexModule A N) : IsDirectSumOfCopies W W₀ =
      ∃ (ι : Type u) (_ : DecidableEq ι) (U : ι → Submodule K M) (hU : ∀ i, W.IsSubmodule (U i)),
        DirectSum.IsInternal U ∧ ∀ i, Nonempty (FormalVertexModuleEquiv (hU i).submodule W₀) := by
  rfl

/-- Characterization of `VertexAlgebra.IsDirectSumOfCopies`. -/
@[simp, grind =] theorem isDirectSumOfCopies_iff.{u, v, uK, uV} {K : Type uK} {V : Type uV}
    {M : Type u} {N : Type v} [Field K] [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {W : FormalVertexModule A M}
    {W₀ : FormalVertexModule A N} : IsDirectSumOfCopies W W₀ ↔
      ∃ (ι : Type u) (_ : DecidableEq ι) (U : ι → Submodule K M) (hU : ∀ i, W.IsSubmodule (U i)),
        DirectSum.IsInternal U ∧ ∀ i, Nonempty (FormalVertexModuleEquiv (hU i).submodule W₀) :=
  Iff.rfl

/-- A module `W` over `A` is **completely reducible** (semisimple) if `M` decomposes internally as
a direct sum of irreducible vertex submodules. -/
def IsCompletelyReducible.{u, uK, uV} {K : Type uK} {V : Type uV} {M : Type u} [Field K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M]
    (W : FormalVertexModule A M) : Prop :=
  ∃ (ι : Type u) (_ : DecidableEq ι) (U : ι → Submodule K M) (hU : ∀ i, W.IsSubmodule (U i)),
    DirectSum.IsInternal U ∧ ∀ i, (hU i).submodule.IsIrreducible

/-- Definitional unfolding of `VertexAlgebra.IsCompletelyReducible`. -/
lemma isCompletelyReducible_def.{u, uK, uV} {K : Type uK} {V : Type uV} {M : Type u} [Field K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M]
    (W : FormalVertexModule A M) : IsCompletelyReducible W =
      ∃ (ι : Type u) (_ : DecidableEq ι) (U : ι → Submodule K M) (hU : ∀ i, W.IsSubmodule (U i)),
        DirectSum.IsInternal U ∧ ∀ i, (hU i).submodule.IsIrreducible := by rfl

/-- Characterization of `VertexAlgebra.IsCompletelyReducible`. -/
@[simp, grind =] theorem isCompletelyReducible_iff.{u, uK, uV} {K : Type uK} {V : Type uV}
    {M : Type u} [Field K] [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V}
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} : IsCompletelyReducible W ↔
      ∃ (ι : Type u) (_ : DecidableEq ι) (U : ι → Submodule K M) (hU : ∀ i, W.IsSubmodule (U i)),
        DirectSum.IsInternal U ∧ ∀ i, (hU i).submodule.IsIrreducible := Iff.rfl

/-- Every irreducible vertex module is completely reducible. -/
theorem isCompletelyReducible_of_isIrreducible.{u, uK, uV} {K : Type uK} {V : Type uV}
    {M : Type u} [Field K] [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V}
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} (hIrr : W.IsIrreducible) :
    IsCompletelyReducible W := by
  refine ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ ⊤, fun _ ↦ W.isSubmodule_top, ?_, fun _ ↦ ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨iSupIndep_def.mpr fun _ ↦ by simp, by simp⟩
  · exact (⟨Submodule.topEquiv, fun _ _ _ ↦ by
      simp [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply]⟩ :
      FormalVertexModuleEquiv W.isSubmodule_top.submodule W).isIrreducible_iff.mpr hIrr
end CompleteReducibility
section CftHolomorphicRational
/-- A formal vertex algebra `A` with `ℤ`-grading `weight` is of **CFT type** if `A.vacuum ≠ 0`,
`weight n = ⊥` for all `n < 0`, and `weight 0 = Submodule.span K {A.vacuum}`. -/
def IsCftType {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A : FormalVertexAxioms K V)
    (weight : ℤ → Submodule K V) : Prop :=
  A.vacuum ≠ 0 ∧ (∀ n : ℤ, n < 0 → weight n = ⊥) ∧ weight 0 = Submodule.span K {A.vacuum}

/-- Definitional unfolding of `VertexAlgebra.IsCftType`. -/
lemma isCftType_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (weight : ℤ → Submodule K V) : IsCftType A weight =
      (A.vacuum ≠ 0 ∧ (∀ n : ℤ, n < 0 → weight n = ⊥) ∧
        weight 0 = Submodule.span K {A.vacuum}) := by rfl

/-- Characterization of `VertexAlgebra.IsCftType`. -/
@[simp, grind =] theorem isCftType_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V} : IsCftType A weight ↔
      A.vacuum ≠ 0 ∧ (∀ n : ℤ, n < 0 → weight n = ⊥) ∧
        weight 0 = Submodule.span K {A.vacuum} := Iff.rfl

/-- Every CFT-type formal vertex algebra has a nontrivial underlying vector space. -/
theorem IsCftType.nontrivial {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V} (h : IsCftType A weight) :
    Nontrivial V := ⟨⟨A.vacuum, 0, h.1⟩⟩

/-- Every grading-restricted CFT-type formal vertex algebra over a characteristic-zero field has an
`ℕ`-gradable adjoint module `A.selfModule` with grading `n ↦ weight (n : ℤ)`. -/
theorem IsCftType.selfModule_isNatGradable {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V}
    {weight : ℤ → Submodule K V} (hcft : IsCftType A weight)
    (hgr : A.IsGradingRestricted L0 weight) :
    IsNatGradable (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) weight
      (fun n : ℕ ↦ weight (n : ℤ)) := by
  refine ⟨?_, fun {k a} ha {n u} hu m ↦ ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · have hle : (⨆ (j : ℕ) (_ : j ≠ i), weight (j : ℤ)) ≤
          ⨆ (z : ℤ) (_ : z ≠ (i : ℤ)), weight z :=
        iSup₂_le fun j hji ↦
          le_iSup₂ (f := fun z (_ : z ≠ (i : ℤ)) ↦ weight z) (j : ℤ) (Nat.cast_injective.ne hji)
      exact (iSupIndep_def.mp hgr.isInternal.submodule_iSupIndep (i : ℤ)).mono_right hle
    · have htop : x ∈ ⨆ z : ℤ, weight z := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
      have hle : (⨆ z : ℤ, weight z) ≤ ⨆ n : ℕ, weight (n : ℤ) :=
        iSup_le fun z ↦ by
          rcases lt_or_ge z 0 with hz | hz
          · rw [hcft.2.1 z hz]; exact bot_le
          · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hz
            exact le_iSup (fun n : ℕ ↦ weight (n : ℤ)) r
      exact hle htop
  · have hmem :
        (((PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).field a)[[m]]) u ∈
          weight (k + (n : ℤ) - m - 1) := by
      simpa using hgr.ncoeff_mem m ha hu
    refine ⟨fun hlt ↦ ?_, fun r hr ↦ hr ▸ hmem⟩; rwa [hcft.2.1 _ hlt, Submodule.mem_bot] at hmem

/-- A formal vertex algebra `A` over a characteristic-zero field `K` (carrier `V : Type u`) with
`ℤ`-grading `weight` is **holomorphic** if `A.selfModule` is irreducible and every `ℕ`-gradable
irreducible `A`-module in `Type u` is isomorphic to `A.selfModule`. -/
def IsHolomorphic.{u, uK} {K : Type uK} {V : Type u} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (A : FormalVertexAxioms K V) (weight : ℤ → Submodule K V) : Prop :=
  (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).IsIrreducible ∧
    ∀ (M : Type u) [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
      (grad : ℕ → Submodule K M), IsNatGradable W weight grad → W.IsIrreducible →
        Nonempty (FormalVertexModuleEquiv W
          (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A))

/-- Definitional unfolding of `VertexAlgebra.IsHolomorphic`. -/
lemma isHolomorphic_def.{u, uK} {K : Type uK} {V : Type u} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (A : FormalVertexAxioms K V) (weight : ℤ → Submodule K V) :
    IsHolomorphic A weight =
      ((PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).IsIrreducible ∧
        ∀ (M : Type u) [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
          (grad : ℕ → Submodule K M), IsNatGradable W weight grad → W.IsIrreducible →
            Nonempty (FormalVertexModuleEquiv W
              (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A))) := by rfl

/-- Characterization of `VertexAlgebra.IsHolomorphic`. -/
@[simp, grind =] theorem isHolomorphic_iff.{u, uK} {K : Type uK} {V : Type u} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V} :
    IsHolomorphic A weight ↔
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).IsIrreducible ∧
        ∀ (M : Type u) [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
          (grad : ℕ → Submodule K M), IsNatGradable W weight grad → W.IsIrreducible →
            Nonempty (FormalVertexModuleEquiv W
              (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A)) := Iff.rfl

/-- A formal vertex algebra `A` with `ℤ`-grading `weight` is **rational in universe `v`** if every
`ℕ`-gradable `A`-module on a carrier `M : Type v` is completely reducible. -/
def IsRationalIn.{v, uK, uV} {K : Type uK} {V : Type uV} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (weight : ℤ → Submodule K V) : Prop :=
  ∀ (M : Type v) [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
    (grad : ℕ → Submodule K M), IsNatGradable W weight grad → IsCompletelyReducible W

/-- Definitional unfolding of `VertexAlgebra.IsRationalIn`. -/
lemma isRationalIn_def.{v, uK, uV} {K : Type uK} {V : Type uV} [Field K] [AddCommGroup V]
    [Module K V] (A : FormalVertexAxioms K V) (weight : ℤ → Submodule K V) :
    IsRationalIn.{v} A weight = ∀ (M : Type v) [AddCommGroup M] [Module K M]
      (W : FormalVertexModule A M) (grad : ℕ → Submodule K M),
      IsNatGradable W weight grad → IsCompletelyReducible W := by rfl

/-- Characterization of `VertexAlgebra.IsRationalIn`. -/
@[simp, grind =] theorem isRationalIn_iff.{v, uK, uV} {K : Type uK} {V : Type uV} [Field K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V} :
    IsRationalIn.{v} A weight ↔ ∀ (M : Type v) [AddCommGroup M] [Module K M]
      (W : FormalVertexModule A M) (grad : ℕ → Submodule K M),
      IsNatGradable W weight grad → IsCompletelyReducible W := Iff.rfl

/-- A formal vertex algebra `A` (carrier `V : Type u`) with `ℤ`-grading `weight` is **rational** if
every `ℕ`-gradable `A`-module in `Type u` is completely reducible (`IsRationalIn.{u}`). -/
def IsRational.{u, uK} {K : Type uK} {V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (weight : ℤ → Submodule K V) : Prop := IsRationalIn.{u} A weight

/-- Definitional unfolding of `VertexAlgebra.IsRational`. -/
lemma isRational_def.{u, uK} {K : Type uK} {V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (weight : ℤ → Submodule K V) :
    IsRational A weight = IsRationalIn.{u} A weight := by rfl

/-- Characterization of `VertexAlgebra.IsRational`. -/
@[simp, grind =] theorem isRational_iff.{u, uK} {K : Type uK} {V : Type u} [Field K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V} :
    IsRational A weight ↔ IsRationalIn.{u} A weight := Iff.rfl
end CftHolomorphicRational
section HolomorphicDecomposition
/-- Over a holomorphic vertex algebra `A`, any completely reducible `ℕ`-gradable module `W` whose
vertex submodules are graded decomposes as a direct sum of copies of `A.selfModule`. -/
theorem isDirectSumOfCopies_of_isHolomorphic_of_isCompletelyReducible.{u, uK}
    {K : Type uK} {V M : Type u} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M] {W : FormalVertexModule A M}
    {weight : ℤ → Submodule K V} {grad : ℕ → Submodule K M} (hHol : IsHolomorphic A weight)
    (hW : IsNatGradable W weight grad)
    (hgr : ∀ U : Submodule K M, W.IsSubmodule U → Submodule.IsGradedSubmodule grad U)
    (hCR : IsCompletelyReducible W) :
    IsDirectSumOfCopies W (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) := by
  obtain ⟨ι, hdec, U, hU, hInt, hIrr⟩ := hCR
  exact ⟨ι, hdec, U, hU, hInt, fun i ↦
    hHol.2 (U i) (hU i).submodule (fun n ↦ (U i ⊓ grad n).comap (U i).subtype)
      (hW.submodule (hU i) (hgr (U i) (hU i))) (hIrr i)⟩

/-- Over a holomorphic vertex algebra `A`, any completely reducible `ℕ`-gradable module `W` whose
grading `grad n` consists of `(c₀ + n)`-eigenvectors of `(W.field ω)[[1]]` decomposes as a direct
sum of copies of `A.selfModule`. -/
theorem isDirectSumOfCopies_of_isHolomorphic_of_eigenspace.{u, uK}
    {K : Type uK} {V M : Type u} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M] {W : FormalVertexModule A M}
    {weight : ℤ → Submodule K V} {grad : ℕ → Submodule K M} (hHol : IsHolomorphic A weight)
    (hW : IsNatGradable W weight grad) (ω : V) (c₀ : K)
    (hL0 : ∀ (n : ℕ) {u : M}, u ∈ grad n → ((W.field ω)[[1]]) u = (c₀ + (n : K)) • u)
    (hCR : IsCompletelyReducible W) :
    IsDirectSumOfCopies W (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) :=
  isDirectSumOfCopies_of_isHolomorphic_of_isCompletelyReducible hHol hW
    (fun _ hU ↦ hW.isGradedSubmodule_of_eigenspace ((W.field ω)[[1]]) c₀ hL0
      fun _ hu ↦ hU.ncoeff_mem ω hu 1) hCR
end HolomorphicDecomposition
/-! ### 4. Non-Vacuity and Separation Witnesses -/
section Witnesses
private lemma ncoeff_module_zero_derivation_complex {M : Type*} [AddCommGroup M] [Module ℂ M]
    (W : FormalVertexModule (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms M) (a : ℂ) (n : ℤ) (u : M) :
    ((W.field a)[[n]]) u = if n = -1 then a • u else 0 := by
  have ha : a = a • (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms.vacuum := by simp
  rw [ha, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, W.ncoeff_field_vacuum]
  split_ifs <;> simp

private lemma isSubmodule_of_zero_derivation_complex {M : Type*} [AddCommGroup M] [Module ℂ M]
    (W : FormalVertexModule (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms M) (U : Submodule ℂ M) :
    W.IsSubmodule U := by
  rw [FormalVertexModule.isSubmodule_iff]; intro a u hu n
  rw [ncoeff_module_zero_derivation_complex]; split_ifs <;> simp [U.smul_mem a hu]

/-- **Positive witness (CFT-type)**: `(ℂ, 0)` with weight concentrated in degree `0` is of CFT
type. -/
theorem isCftType_zero_derivation_complex : IsCftType ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms)
    (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := by
  refine ⟨by simp, fun n hn ↦ by simp [hn.ne], ?_⟩
  simp only [↓reduceIte, Derivation.formalVertexAxioms_vacuum]
  exact (eq_top_iff.mpr fun c _ ↦ Submodule.mem_span_singleton.mpr ⟨c, by simp⟩).symm

/-- **Positive witness (holomorphic)**: `(ℂ, 0)` with weight concentrated in degree `0` is
holomorphic. -/
theorem isHolomorphic_zero_derivation_complex :
    IsHolomorphic ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms)
      (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := by
  refine ⟨FormalVertexModule.isIrreducible_selfModule_derivation_field (0 : Derivation ℂ ℂ ℂ),
    fun M _ _ W _ _ hIrr ↦ ?_⟩
  have : Nontrivial M := hIrr.nontrivial; obtain ⟨u, hu⟩ := exists_ne (0 : M)
  have hspan : Submodule.span ℂ ({u} : Set M) = ⊤ :=
    (hIrr.eq_bot_or_eq_top (isSubmodule_of_zero_derivation_complex W _)).resolve_left fun hbot ↦
      hu (by simpa [hbot] using Submodule.subset_span (R := ℂ) (Set.mem_singleton u))
  let f : ℂ →ₗ[ℂ] M :=
    { toFun := fun c ↦ c • u, map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ u,
      map_smul' := fun r c ↦ by simp [mul_smul] }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, sub_eq_zero]; exact h)).resolve_right hu), fun x ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by rw [hspan]; trivial : x ∈ _)
    exact ⟨c, rfl⟩
  exact ⟨(⟨LinearEquiv.ofBijective f hf_bij, fun a n c ↦ by
    simp only [LinearEquiv.ofBijective_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ncoeff_module_zero_derivation_complex, ncoeff_module_zero_derivation_complex]
    split_ifs <;> simp [mul_smul]⟩ :
      FormalVertexModuleEquiv
        (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule
          (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms) W).symm⟩

/-- **Positive witness (rational in any universe `v`)**: `(ℂ, 0)` with weight concentrated in
degree `0` is rational in every universe `v`. -/
theorem isRationalIn_zero_derivation_complex.{v} :
    IsRationalIn.{v} ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms)
      (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := by
  classical
  intro M _ _ W _ _
  let b := Module.Basis.ofVectorSpace ℂ M; let ι := Module.Basis.ofVectorSpaceIndex ℂ M
  let U : ι → Submodule ℂ M := fun i ↦ Submodule.span ℂ {b i}
  refine ⟨ι, inferInstance, U, fun i ↦ isSubmodule_of_zero_derivation_complex W (U i), ?_,
    fun i ↦ ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨b.linearIndependent.iSupIndep_span_singleton,
      by rw [Submodule.iSup_span, ← Set.range_eq_iUnion, b.span_eq]⟩
  · rw [FormalVertexModule.isIrreducible_iff]
    refine ⟨⟨⟨0, Submodule.zero_mem _⟩, ⟨b i, Submodule.subset_span rfl⟩,
        fun h ↦ b.ne_zero i (congrArg Subtype.val h).symm⟩, fun S _ ↦ or_iff_not_imp_left.mpr
        fun hbot ↦ ?_⟩
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
    have hc0 : c ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by rw [← hc, h0, zero_smul]; rfl))
    have hbi : (⟨b i, Submodule.subset_span rfl⟩ : U i) ∈ S := by
      convert S.smul_mem c⁻¹ hxS using 1; apply Subtype.ext; simp [← hc, inv_smul_smul₀ hc0]
    exact eq_top_iff.mpr fun y _ ↦ by
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp y.property
      convert S.smul_mem d hbi using 1; exact Subtype.ext hd.symm

/-- **Positive witness (rational)**: `(ℂ, 0)` with weight concentrated in degree `0` is rational. -/
theorem isRational_zero_derivation_complex : IsRational ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms)
    (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := isRationalIn_zero_derivation_complex

private lemma isSubmodule_ideal_poly_complex (I : Ideal (Polynomial ℂ)) :
    (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule
      (0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms).IsSubmodule
      (I.restrictScalars ℂ) := by
  rw [FormalVertexModule.isSubmodule_iff]; intro a p hp n
  rw [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field]
  rcases le_or_gt 0 n with hn | hn
  · rw [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ hn, LinearMap.zero_apply]
    exact I.zero_mem
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [Derivation.ncoeff_formalVertexAxioms_field_neg, LinearMap.mulLeft_apply]
    exact Ideal.mul_mem_left _ _ hp

/-- **Positive witness (CFT-type on `ℂ[X]`)**: `(ℂ[X], 0)` with `eulerWeightComplex` is CFT-type. -/
theorem isCftType_euler_polynomial_complex :
    IsCftType ((0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms)
      TauCeti.FormalVertexAxioms.eulerWeightComplex := by
  refine ⟨by simp, fun n hn ↦ TauCeti.FormalVertexAxioms.eulerWeightComplex_of_neg hn, ?_⟩
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, TauCeti.FormalVertexAxioms.eulerWeightComplex_natCast,
    pow_zero, Derivation.formalVertexAxioms_vacuum]

/-- **Negative witness (non-holomorphic CFT-type VOA)**: `(ℂ[X], 0)` with `eulerWeightComplex` is
not holomorphic because `(X)` is a proper nonzero submodule of its adjoint module. -/
theorem not_isHolomorphic_euler_polynomial_complex :
    ¬ IsHolomorphic ((0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms)
      TauCeti.FormalVertexAxioms.eulerWeightComplex := by
  intro hHol; let I := Ideal.span ({Polynomial.X} : Set (Polynomial ℂ))
  rcases hHol.1.eq_bot_or_eq_top (isSubmodule_ideal_poly_complex I) with hbot | htop
  · have hX : (Polynomial.X : Polynomial ℂ) ∈ I.restrictScalars ℂ :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hX; exact Polynomial.X_ne_zero hX
  · have h1 : (1 : Polynomial ℂ) ∈ I.restrictScalars ℂ := by rw [htop]; trivial
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (by exact h1)
    have hev := congrArg (Polynomial.eval 0) hq; simp at hev

/-- **Negative witness (non-rational CFT-type VOA)**: `(ℂ[X], 0)` with `eulerWeightComplex` is not
rational because its `ℕ`-gradable adjoint module contains no irreducible submodule. -/
theorem not_isRational_euler_polynomial_complex :
    ¬ IsRational ((0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms)
      TauCeti.FormalVertexAxioms.eulerWeightComplex := by
  intro hRat; let A := (0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms
  have hgrad := isCftType_euler_polynomial_complex.selfModule_isNatGradable
    TauCeti.FormalVertexAxioms.isGradingRestricted_euler_polynomial_complex.1
  obtain ⟨ι, _, U, hU, hInt, hIrr⟩ :=
    hRat (Polynomial ℂ) (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) _ hgrad
  have hne : Nonempty ι := by
    by_contra hempty; have _ : IsEmpty ι := not_nonempty_iff.mp hempty
    have h1 : (1 : Polynomial ℂ) ∈ ⨆ i : ι, U i := by rw [hInt.submodule_iSup_eq_top]; trivial
    rw [iSup_of_empty, Submodule.mem_bot] at h1; exact one_ne_zero h1
  obtain ⟨i⟩ := hne; have : Nontrivial (U i) := (hIrr i).nontrivial
  obtain ⟨p, hp0⟩ := exists_ne (0 : U i); have hp1 : p.val ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
  let I := Ideal.span ({Polynomial.X * p.val} : Set (Polynomial ℂ))
  let S : Submodule ℂ (U i) := (I.restrictScalars ℂ).comap (U i).subtype
  have hSsub : (hU i).submodule.IsSubmodule S := by
    rw [FormalVertexModule.isSubmodule_iff]; intro a q hq n
    change ((((hU i).submodule.field a)[[n]]) q : Polynomial ℂ) ∈ I.restrictScalars ℂ
    rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply]
    exact (isSubmodule_ideal_poly_complex I).ncoeff_mem a hq n
  rcases (hIrr i).eq_bot_or_eq_top hSsub with hbot | htop
  · have hXp_mem : Polynomial.X * p.val ∈ U i := by
      simpa [A] using (hU i).ncoeff_mem Polynomial.X p.property (-1)
    have hmem : (⟨Polynomial.X * p.val, hXp_mem⟩ : U i) ∈ S :=
        Ideal.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact mul_ne_zero Polynomial.X_ne_zero hp1 (congrArg Subtype.val hmem)
  · have hmem : p.val ∈ I := by change p ∈ S; rw [htop]; trivial
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hq0 : q ≠ 0 := fun h0 ↦ hp1 (by simpa [h0] using hq)
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero hp1) hq0,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hp1, Polynomial.natDegree_X] at hdeg; omega
end Witnesses
section VacuumLikeWitnesses
/-- **Positive witness (vacuum-like vector)**: on `(ℂ, 0).selfModule`, `ω = 0` is a conformal
vector of central charge `0` and `1 : ℂ` is a nonzero vacuum-like vector. -/
theorem isVacuumLike_zero_derivation_complex :
    ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).IsConformalVector 0 0 ∧
      IsVacuumLike
        (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule
          (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms) 0 (1 : ℂ) ∧
      (1 : ℂ) ≠ 0 := by
  rw [FormalVertexAxioms.isConformalVector_iff]
  refine ⟨⟨by simp, by simp, by simp, by simp, fun j _ ↦ by simp⟩, by simp, one_ne_zero⟩

/-- Any state `v` with `A.translation v ≠ 0` is not vacuum-like with respect to a conformal vector
`ω` in `A.selfModule`. -/
theorem not_isVacuumLike_of_translation_ne_zero {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    (hω : A.IsConformalVector ω c) {v : V} (hv : A.translation v ≠ 0) :
    ¬ IsVacuumLike (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) ω v := fun hvac ↦
  hv (by simpa [IsVacuumLike, PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field,
    hω.ncoeff_zero_eq_translation] using hvac)

private lemma exists_not_isVacuumLike_of_two_mode {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (A : FormalVertexAxioms K V) (ω v : V) (c : K)
    (hω : A.IsConformalVector ω c) (hv2 : ((A.field v)[[2]]) v = 0)
    (hv1 : ((A.field v)[[1]]) v = A.vacuum) (hvac : A.vacuum ≠ 0) :
    ¬ IsVacuumLike (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) ω v := by
  refine not_isVacuumLike_of_translation_ne_zero hω fun hTv ↦ hvac ?_
  have hcov := A.translation_ncoeff_apply v v 2
  rw [hv2, map_zero, A.ncoeff_field_translation, show (2 : ℤ) - 1 = 1 by omega,
    LinearMap.smul_apply, hv1, hTv, map_zero, add_zero] at hcov
  exact (smul_eq_zero.mp (by simpa [← Int.cast_smul_eq_zsmul K] using hcov.symm :
    (-2 : K) • A.vacuum = 0)).resolve_left (by norm_num)
section
open TauCeti.CurrentAlgebra
/-- **Negative witness (non-vacuum-like vector for a genuine conformal vector)**: there exists a
nontrivial formal vertex algebra `A` over `ℚ` with a conformal vector `ω` of central charge `1`
and a state `v` that is not vacuum-like (`¬ IsVacuumLike A.selfModule ω v`), realized by the
rank-$1$ rational Heisenberg vertex algebra. -/
theorem exists_not_isVacuumLike_conformal :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (A : FormalVertexAxioms ℚ V)
      (ω v : V), Nontrivial V ∧ A.IsConformalVector ω 1 ∧
        ¬ IsVacuumLike (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) ω v := by
  let Φ := ratHeisenbergBilin 1; let hΦ := lieInvariant_of_isLieAbelian Φ
  let hΦs := ratHeisenbergBilin_isSymm 1; let A := affineVertexAlgebra Φ hΦ hΦs (-1 : ℚ)
  let ω := ratHeisenbergConformalVector 1
  let v := affineStateEmbedding Φ hΦ hΦs (-1 : ℚ) (ratHeisenbergGen 1 0)
  have hω : A.IsConformalVector ω 1 := (isConformalVector_ratHeisenbergConformalVector 1).1
  have hv2 : ((A.field v)[[2]]) v = 0 := ncoeff_affineStateEmbedding_eq_zero_of_two_le
    Φ hΦ hΦs (-1 : ℚ) (ratHeisenbergGen 1 0) (ratHeisenbergGen 1 0) (le_refl 2)
  have hv1 : ((A.field v)[[1]]) v = A.vacuum := by
    rw [ncoeff_one_affineStateEmbedding, ratHeisenbergGen_norm (d := 1) 0, one_smul]
    exact (affineVertexAlgebra_vacuum Φ hΦ hΦs (-1 : ℚ)).symm
  have hvac : A.vacuum ≠ 0 := by
    rw [affineVertexAlgebra_vacuum Φ hΦ hΦs (-1 : ℚ)]
    exact vacuum_ne_zero (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := (-1 : ℚ))
  exact ⟨VacuumModule Φ hΦ hΦs (-1 : ℚ), inferInstance, inferInstance, A, ω, v,
    ⟨⟨A.vacuum, 0, hvac⟩⟩, hω, exists_not_isVacuumLike_of_two_mode A ω v 1 hω hv2 hv1 hvac⟩
end
end VacuumLikeWitnesses
end VertexAlgebra

namespace TauCeti.FormalVertexModule
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (IsVacuumLike isVacuumLike_def isVacuumLike_iff isVacuumLike_zero
  generatedSubmodule generatedSubmodule_def isSubmodule_generatedSubmodule
  subset_generatedSubmodule generatedSubmodule_le_iff generatedSubmodule_mono
  map_generatedSubmodule generatedSubmodule_eq_span_ncoeff IsNatGradable isNatGradable_iff
  IsDirectSumOfCopies isDirectSumOfCopies_def isDirectSumOfCopies_iff IsCompletelyReducible
  isCompletelyReducible_def isCompletelyReducible_iff
  isDirectSumOfCopies_of_isHolomorphic_of_isCompletelyReducible
  isDirectSumOfCopies_of_isHolomorphic_of_eigenspace isVacuumLike_zero_derivation_complex
  not_isVacuumLike_of_translation_ne_zero exists_not_isVacuumLike_conformal)
namespace IsVacuumLike
export VertexAlgebra.IsVacuumLike (add neg sub smul map ncoeff_apply_eq_zero_of_nonneg
  toHom toHom_def toHom_apply toHom_vacuum toHom_injective comp_toHom_eq_id)
end IsVacuumLike
namespace IsNatGradable
export VertexAlgebra.IsNatGradable (mk isInternal ncoeff_mem submodule quotient shift shiftDown
  isGradedSubmodule_generatedSubmodule isGradedSubmodule_ker isGradedSubmodule_of_eigenspace)
end IsNatGradable
alias IsIrreducible.isCompletelyReducible := VertexAlgebra.isCompletelyReducible_of_isIrreducible
end TauCeti.FormalVertexModule

namespace TauCeti.FormalVertexAxioms
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (IsCftType isCftType_def isCftType_iff IsHolomorphic isHolomorphic_def
  isHolomorphic_iff IsRationalIn isRationalIn_def isRationalIn_iff IsRational isRational_def
  isRational_iff isCftType_zero_derivation_complex isHolomorphic_zero_derivation_complex
  isRationalIn_zero_derivation_complex isRational_zero_derivation_complex
  isCftType_euler_polynomial_complex not_isHolomorphic_euler_polynomial_complex
  not_isRational_euler_polynomial_complex)
namespace IsCftType
export VertexAlgebra.IsCftType (nontrivial selfModule_isNatGradable)
end IsCftType
end TauCeti.FormalVertexAxioms
