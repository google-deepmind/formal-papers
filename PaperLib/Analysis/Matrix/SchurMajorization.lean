module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
public import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits

import PaperLib.Analysis.Matrix.TridiagonalSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Schur's Diagonal Majorization, Kronecker-Sum Spectra, and Adjugate Trace Identities

For finite Hermitian matrices over `[RCLike 𝕜]` (`ℝ` and `ℂ`), this module develops three
spectral and majorization results building on `PaperLib.Analysis.Convex.Majorization`,
`PaperLib.Analysis.Matrix.BhatiaDavis`, `PaperLib.Analysis.Matrix.Interlacing`,
`PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier`,
`PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits`, and
`PaperLib.Analysis.Matrix.TridiagonalSpectrum`:

1. **Schur's diagonal majorization inequality**: for any Hermitian matrix `A : Matrix V V 𝕜` and
   indexing equivalence `e : Fin (Fintype.card V) ≃ V`, the real diagonal vector
   `i ↦ RCLike.re (A (e i) (e i))` is majorized (`TauCeti.MajorizedBy`) by both the descending
   eigenvalue enumeration `hA.eigenvalues₀` and the ascending enumeration `hA.eigenvaluesInc`,
   together with real and `Fin n` specializations and explicit `TauCeti.prefixSum` bounds.
2. **Hermitian Kronecker-sum characteristic polynomial and spectrum**: reusing
   `Matrix.IsHermitian.kroneckerSum`, the characteristic polynomial `(A.kroneckerSum B).charpoly`
   factors over `[RCLike 𝕜]` as `∏ v, ∏ w, (X - C ((hA.eigenvalues v + hB.eigenvalues w : ℝ) :
   𝕜))`, its real root multiset equals the multiset of pairwise eigenvalue sums, and the
   eigenvalues of `A.kroneckerSum B` match `hA.eigenvalues v + hB.eigenvalues w` up to a
   permutation of `V × W`.
3. **Adjugate trace, singular PSD cofactor product, and Frobenius squared eigenvalues**: for real
   Hermitian `A : Matrix V V ℝ`, `A.adjugate.trace` equals the sum over `i` of the products of the
   remaining `|V| - 1` eigenvalues (`eigenvalues₀` and `eigenvaluesInc`); when `A` is singular
   positive semidefinite on a nonempty index type (`A.PosSemidef`, `A.det = 0`),
   `A.adjugate.trace` equals the product of the top `|V| - 1` ascending eigenvalues; and the
   squared ascending eigenvalues sum to `(A * A).trace`.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses for strict Schur
   majorization and singular PSD cofactor product, Kronecker-sum eigenvalue addition, and
   necessity of the `det A = 0` hypothesis in the adjugate cofactor-product identity.

## Main declarations

- `Matrix.IsHermitian.sum_decSort_re_diag_prefix_le_sum_eigenvalues₀`,
  `Matrix.IsHermitian.re_diag_majorizedBy_eigenvalues₀`,
  `Matrix.IsHermitian.re_diag_majorizedBy_eigenvaluesInc`,
  `Matrix.IsHermitian.sum_eigenvaluesInc_prefix_le_sum_incSort_re_diag`,
  `Matrix.IsHermitian.diag_majorizedBy_eigenvalues₀`,
  `Matrix.IsHermitian.diag_majorizedBy_eigenvaluesInc`,
  `Matrix.IsHermitian.diag_majorizedBy_eigenvalues₀_fin`,
  `Matrix.IsHermitian.diag_majorizedBy_eigenvaluesInc_fin`.
- `Matrix.IsHermitian.charpoly_kroneckerSum_eq_prod`,
  `Matrix.IsHermitian.roots_charpoly_kroneckerSum`,
  `Matrix.IsHermitian.exists_equiv_eigenvalues_kroneckerSum`.
- `Matrix.IsHermitian.adjugate_trace_eq_sum_prod_erase`,
  `Matrix.IsHermitian.adjugate_trace_eq_sum_prod_erase_eigenvaluesInc`,
  `Matrix.IsHermitian.adjugate_trace_eq_prod_of_eigenvaluesInc_zero`,
  `Matrix.PosSemidef.adjugate_trace_eq_prod_of_det_eq_zero`,
  `Matrix.IsHermitian.sum_sq_eigenvaluesInc_eq_trace_mul_self`.
- `Matrix.exists_schurMajorization_strict_witness_fin_two`,
  `Matrix.kroneckerSum_eigenvalues_fin_two_witness`,
  `Matrix.adjugate_trace_prod_det_ne_zero_sharpness_fin_two`.

## References

* K. V. Chelpanov, *Alternative proof of upper bound for spanning trees in a graph*,
  arXiv:2103.00310 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Polynomial

/-! ### 1. Schur's Diagonal Majorization Inequality -/

section SchurDiagonalMajorization

private lemma majorizedBy_comp_equiv {m n : ℕ} {x y : Fin n → ℝ}
    (h : TauCeti.MajorizedBy x y) (e : Fin m ≃ Fin n) :
    TauCeti.MajorizedBy (x ∘ e) (y ∘ e) := by
  have hmn : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst hmn
  exact (h.comp_perm_left e).comp_perm_right e

section RCLike

variable {𝕜 V : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]

/-- **Schur majorization decreasing prefix inequality**: for any Hermitian matrix
`A : Matrix V V 𝕜`, indexing equivalence `e : Fin (Fintype.card V) ≃ V`, and `k : ℕ`, the sum of
the `k` largest diagonal real parts is at most the sum of the `k` largest eigenvalues. -/
theorem IsHermitian.sum_decSort_re_diag_prefix_le_sum_eigenvalues₀ {A : Matrix V V 𝕜}
    (hA : A.IsHermitian) (e : Fin (Fintype.card V) ≃ V) (k : ℕ) :
    TauCeti.prefixSum k (TauCeti.decSort (fun i ↦ RCLike.re (A (e i) (e i)))) ≤
      TauCeti.prefixSum k hA.eigenvalues₀ := by
  let d : Fin (Fintype.card V) → ℝ := fun i ↦ RCLike.re (A (e i) (e i))
  rw [← TauCeti.prefixSum_min k (TauCeti.decSort d), ← TauCeti.prefixSum_min k hA.eigenvalues₀]
  set m := min k (Fintype.card V)
  have hm : m ≤ Fintype.card V := min_le_right k (Fintype.card V)
  let f : Fin m → V := fun j ↦ e (Tuple.sortDesc d (Fin.castLE hm j))
  have hf : Function.Injective f := by
    intro a b hab
    exact Fin.castLE_injective hm ((Tuple.sortDesc d).injective (e.injective hab))
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective Finset.univ hf, Finset.card_fin]
  have hsumS : ∑ i ∈ S, RCLike.re (A i i) = TauCeti.prefixSum m (TauCeti.decSort d) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab), TauCeti.prefixSum_eq_sum_castLE hm,
      TauCeti.decSort_eq_comp_sortDesc]
    rfl
  have hsub := hA.sum_diag_le_sum_eigenvalues₀_of_finset S
  have heig : ∑ j : Fin S.card, hA.eigenvalues₀ (Fin.castLE (Finset.card_le_univ S) j) =
      TauCeti.prefixSum m hA.eigenvalues₀ := by
    rw [TauCeti.prefixSum_eq_sum_castLE hm]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hScard j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective hScard h)
      (fun b _ ↦ ⟨Fin.cast hScard.symm b, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ by congr 1
  linarith

/-- **Schur's diagonal majorization inequality** (descending eigenvalue enumeration): for any
Hermitian matrix `A : Matrix V V 𝕜` and equivalence `e : Fin (Fintype.card V) ≃ V`, the real
diagonal tuple `i ↦ RCLike.re (A (e i) (e i))` is majorized by `hA.eigenvalues₀`. -/
theorem IsHermitian.re_diag_majorizedBy_eigenvalues₀ {A : Matrix V V 𝕜} (hA : A.IsHermitian)
    (e : Fin (Fintype.card V) ≃ V) :
    TauCeti.MajorizedBy (fun i ↦ RCLike.re (A (e i) (e i))) hA.eigenvalues₀ := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
  · rw [TauCeti.decSort_eq_self_of_antitone hA.eigenvalues₀_antitone]
    exact hA.sum_decSort_re_diag_prefix_le_sum_eigenvalues₀ e k
  · rw [e.sum_comp (fun v ↦ RCLike.re (A v v)), hA.sum_eigenvalues₀_eq_re_trace,
      Matrix.trace, map_sum]
    rfl

/-- **Schur's diagonal majorization inequality** (ascending eigenvalue enumeration): for any
Hermitian matrix `A : Matrix V V 𝕜` and equivalence `e : Fin (Fintype.card V) ≃ V`, the real
diagonal tuple `i ↦ RCLike.re (A (e i) (e i))` is majorized by `hA.eigenvaluesInc`. -/
theorem IsHermitian.re_diag_majorizedBy_eigenvaluesInc {A : Matrix V V 𝕜} (hA : A.IsHermitian)
    (e : Fin (Fintype.card V) ≃ V) :
    TauCeti.MajorizedBy (fun i ↦ RCLike.re (A (e i) (e i))) hA.eigenvaluesInc := by
  have heq : hA.eigenvaluesInc = hA.eigenvalues₀ ∘ Fin.revPerm := by
    ext i
    simp [IsHermitian.eigenvaluesInc_def]
  rw [heq]
  exact (hA.re_diag_majorizedBy_eigenvalues₀ e).comp_perm_right Fin.revPerm

/-- **Schur majorization ascending prefix inequality**: for any Hermitian matrix
`A : Matrix V V 𝕜`, equivalence `e : Fin (Fintype.card V) ≃ V`, and `k : ℕ`, the sum of the `k`
smallest eigenvalues is at most the sum of the `k` smallest diagonal real parts. -/
theorem IsHermitian.sum_eigenvaluesInc_prefix_le_sum_incSort_re_diag {A : Matrix V V 𝕜}
    (hA : A.IsHermitian) (e : Fin (Fintype.card V) ≃ V) (k : ℕ) :
    TauCeti.prefixSum k hA.eigenvaluesInc ≤
      TauCeti.prefixSum k (TauCeti.incSort (fun i ↦ RCLike.re (A (e i) (e i)))) := by
  have hsup := (hA.re_diag_majorizedBy_eigenvaluesInc e).weaklySupermajorizedBy
  have h := TauCeti.weaklySupermajorizedBy_def.mp hsup k
  rwa [TauCeti.incSort_eq_self_of_monotone hA.eigenvaluesInc_mono] at h

end RCLike

section Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Schur's diagonal majorization inequality (real symmetric form, descending eigenvalues)**:
the diagonal of a real symmetric matrix `A : Matrix V V ℝ` is majorized by `hA.eigenvalues₀`. -/
theorem IsHermitian.diag_majorizedBy_eigenvalues₀ {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (e : Fin (Fintype.card V) ≃ V) :
    TauCeti.MajorizedBy (fun i ↦ A (e i) (e i)) hA.eigenvalues₀ := by
  simpa only [RCLike.re_to_real] using hA.re_diag_majorizedBy_eigenvalues₀ e

/-- **Schur's diagonal majorization inequality (real symmetric form, ascending eigenvalues)**:
the diagonal of a real symmetric matrix `A : Matrix V V ℝ` is majorized by `hA.eigenvaluesInc`. -/
theorem IsHermitian.diag_majorizedBy_eigenvaluesInc {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (e : Fin (Fintype.card V) ≃ V) :
    TauCeti.MajorizedBy (fun i ↦ A (e i) (e i)) hA.eigenvaluesInc := by
  simpa only [RCLike.re_to_real] using hA.re_diag_majorizedBy_eigenvaluesInc e

/-- **Schur's diagonal majorization inequality (`Fin n` form, descending eigenvalues)**: for real
symmetric `A : Matrix (Fin n) (Fin n) ℝ`, `fun i ↦ A i i` is majorized by
`hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm`. -/
theorem IsHermitian.diag_majorizedBy_eigenvalues₀_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    TauCeti.MajorizedBy (fun i ↦ A i i) (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) := by
  have h := majorizedBy_comp_equiv
    (hA.diag_majorizedBy_eigenvalues₀ (finCongr (Fintype.card_fin n)))
    (finCongr (Fintype.card_fin n).symm)
  simpa only [Function.comp_def, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] using h

/-- **Schur's diagonal majorization inequality (`Fin n` form, ascending eigenvalues)**: for real
symmetric `A : Matrix (Fin n) (Fin n) ℝ`, `fun i ↦ A i i` is majorized by
`hA.eigenvaluesInc ∘ finCongr (Fintype.card_fin n).symm`. -/
theorem IsHermitian.diag_majorizedBy_eigenvaluesInc_fin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    TauCeti.MajorizedBy (fun i ↦ A i i)
      (hA.eigenvaluesInc ∘ finCongr (Fintype.card_fin n).symm) := by
  have h := majorizedBy_comp_equiv
    (hA.diag_majorizedBy_eigenvaluesInc (finCongr (Fintype.card_fin n)))
    (finCongr (Fintype.card_fin n).symm)
  simpa only [Function.comp_def, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] using h

end Real

end SchurDiagonalMajorization

/-! ### 2. Hermitian Kronecker-Sum Characteristic Polynomial and Spectrum -/

section KroneckerSumSpectrum

private lemma exists_perm_of_map_univ_eq {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ σ : Equiv.Perm α, ∀ x : α, f (σ x) = g x := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let f' : Fin (Fintype.card α) → ℝ := f ∘ e
  let g' : Fin (Fintype.card α) → ℝ := g ∘ e
  have hmap : Multiset.map f' Finset.univ.val = Multiset.map g' Finset.univ.val := by
    have huniv : Finset.univ.val.map e = (Finset.univ : Finset α).val := by
      have : Finset.univ.map e.toEmbedding = (Finset.univ : Finset α) := by
        ext x
        simp
      exact congrArg Finset.val this
    simp only [f', g', ← Multiset.map_map, huniv, h]
  have hsort_eq : ∀ u : Fin (Fintype.card α) → ℝ,
      List.ofFn (TauCeti.incSort u) = (Finset.univ.val.map u).sort (· ≤ ·) := by
    intro u
    have hperm : (List.ofFn (TauCeti.incSort u)).Perm
        ((Finset.univ.val.map u).sort (· ≤ ·)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      have hfin : (List.ofFn (TauCeti.incSort u) : Multiset ℝ) =
          Multiset.map (TauCeti.incSort u) Finset.univ.val := by
        rw [Fin.univ_val_map, Multiset.coe_eq_coe]
      rw [hfin]
      obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_incSort u
      rw [hτ, ← Multiset.map_map]
      have hperm_univ : (Finset.univ.map τ.toEmbedding : Finset (Fin (Fintype.card α))) =
          Finset.univ := by
        ext i
        simp
      rw [show Finset.univ.val.map (τ : Fin (Fintype.card α) → Fin (Fintype.card α)) =
        Finset.univ.val from congrArg Finset.val hperm_univ]
    exact hperm.eq_of_pairwise' (r := (· ≤ ·))
      (TauCeti.incSort_monotone u).sortedLE_ofFn.pairwise
      ((Finset.univ.val.map u).pairwise_sort (· ≤ ·))
  have hinc : TauCeti.incSort f' = TauCeti.incSort g' := by
    rw [← List.ofFn_inj, hsort_eq f', hsort_eq g', hmap]
  obtain ⟨τ, hτ⟩ := TauCeti.incSort_eq_iff_exists_perm.mp hinc
  refine ⟨e.symm.trans (τ⁻¹.trans e), fun x ↦ ?_⟩
  have hx := congrFun hτ (τ⁻¹ (e.symm x))
  simp only [Function.comp_apply] at hx
  simpa [f', g', Equiv.trans_apply] using hx

/-- **Hermitian Kronecker-sum characteristic polynomial**: over `[RCLike 𝕜]`,
`(A.kroneckerSum B).charpoly` factors as
`∏ v : V, ∏ w : W, (X - C ((hA.eigenvalues v + hB.eigenvalues w : ℝ) : 𝕜))`. -/
theorem IsHermitian.charpoly_kroneckerSum_eq_prod {𝕜 V W : Type*} [RCLike 𝕜]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Matrix V V 𝕜} {B : Matrix W W 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A.kroneckerSum B).charpoly =
      ∏ v : V, ∏ w : W,
        (X - C ((hA.eigenvalues v + hB.eigenvalues w : ℝ) : 𝕜)) := by
  rw [Matrix.charpoly_kroneckerSum_of_splits hA.splits_charpoly hB.splits_charpoly,
    hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues,
    Multiset.prod_map_product_eq_prod_prod]
  simp only [Multiset.map_map, Function.comp_apply, ← RCLike.ofReal_add]
  simp_rw [← Finset.prod_eq_multiset_prod]

/-- **Real symmetric Kronecker-sum characteristic roots**: over `ℝ`, the roots of
`(A.kroneckerSum B).charpoly` form the multiset of all pairwise eigenvalue sums
`hA.eigenvalues v + hB.eigenvalues w`. -/
theorem IsHermitian.roots_charpoly_kroneckerSum {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {A : Matrix V V ℝ} {B : Matrix W W ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A.kroneckerSum B).charpoly.roots =
      Multiset.map (fun vw : V × W ↦ hA.eigenvalues vw.1 + hB.eigenvalues vw.2)
        Finset.univ.val := by
  have hcp := hA.charpoly_kroneckerSum_eq_prod hB
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hcp
  have hprod :
      (∏ v : V, ∏ w : W, (X - C (hA.eigenvalues v + hB.eigenvalues w))) =
        ((Finset.univ.val.map fun vw : V × W ↦ hA.eigenvalues vw.1 + hB.eigenvalues vw.2).map
          fun a ↦ X - C a).prod := by
    rw [← Fintype.prod_prod_type', Multiset.map_map]
    rfl
  rw [hcp, hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Eigenvalue permutation identity for Hermitian Kronecker sums**: over `[RCLike 𝕜]`, there is
a permutation `σ : Equiv.Perm (V × W)` such that
`(hA.kroneckerSum hB).eigenvalues (σ vw) = hA.eigenvalues vw.1 + hB.eigenvalues vw.2`
for all `vw : V × W`. -/
theorem IsHermitian.exists_equiv_eigenvalues_kroneckerSum {𝕜 V W : Type*} [RCLike 𝕜]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {A : Matrix V V 𝕜} {B : Matrix W W 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ σ : Equiv.Perm (V × W), ∀ vw : V × W,
      (hA.kroneckerSum hB).eigenvalues (σ vw) = hA.eigenvalues vw.1 + hB.eigenvalues vw.2 := by
  have hroots :
      (A.kroneckerSum B).charpoly.roots =
        Multiset.map (fun vw : V × W ↦ ((hA.eigenvalues vw.1 + hB.eigenvalues vw.2 : ℝ) : 𝕜))
          Finset.univ.val := by
    rw [hA.charpoly_kroneckerSum_eq_prod hB]
    have hprod :
        (∏ v : V, ∏ w : W,
            (X - C ((hA.eigenvalues v + hB.eigenvalues w : ℝ) : 𝕜))) =
          ((Finset.univ.val.map fun vw : V × W ↦
              ((hA.eigenvalues vw.1 + hB.eigenvalues vw.2 : ℝ) : 𝕜)).map
            fun a ↦ X - C a).prod := by
      rw [← Fintype.prod_prod_type', Multiset.map_map]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have hmult :
      Multiset.map (fun vw : V × W ↦ ((hA.kroneckerSum hB).eigenvalues vw : 𝕜))
          Finset.univ.val =
        Multiset.map (fun vw : V × W ↦ ((hA.eigenvalues vw.1 + hB.eigenvalues vw.2 : ℝ) : 𝕜))
          Finset.univ.val := by
    simpa only [Function.comp_def] using
      (hA.kroneckerSum hB).roots_charpoly_eq_eigenvalues.symm.trans hroots
  have hre := congrArg (Multiset.map RCLike.re) hmult
  simp only [Multiset.map_map, Function.comp_apply, RCLike.ofReal_re] at hre
  exact exists_perm_of_map_univ_eq hre

end KroneckerSumSpectrum

/-! ### 3. Adjugate Trace, Singular PSD Cofactor Product, and Frobenius Squared Trace -/

section AdjugateTraceSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Adjugate trace as sum of codimension-one eigenvalue products** (`eigenvalues₀` form):
for a real Hermitian matrix `A : Matrix V V ℝ`,
`A.adjugate.trace = ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvalues₀ j`. -/
theorem IsHermitian.adjugate_trace_eq_sum_prod_erase {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.adjugate.trace =
      ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvalues₀ j := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Matrix.trace]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
    have hcoeff := A.coeff_charpoly_one_of_card_eq_succ hm.symm
    have hcp : A.charpoly = ∏ j : Fin (Fintype.card V), (X - C (hA.eigenvalues₀ j)) := by
      rw [hA.charpoly_eq, ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [hA.eigenvalues_apply_equivOfCardEq]
    have hderiv_eval : A.charpoly.coeff 1 = A.charpoly.derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
    have hderiv : A.charpoly.derivative =
        ∑ i : Fin (Fintype.card V),
          ∏ j ∈ Finset.univ.erase i, (X - C (hA.eigenvalues₀ j)) := by
      rw [hcp, Polynomial.derivative_prod_finset]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have heval0 : A.charpoly.derivative.eval 0 =
        (-1 : ℝ) ^ m *
          ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvalues₀ j := by
      rw [hderiv, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_prod]
      have hcard_erase : (Finset.univ.erase i).card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      have hneg : (∏ j ∈ Finset.univ.erase i, (X - C (hA.eigenvalues₀ j)).eval 0) =
          ∏ j ∈ Finset.univ.erase i, (-hA.eigenvalues₀ j) := by
        refine Finset.prod_congr rfl fun j _ ↦ by simp
      rw [hneg, Finset.prod_neg, hcard_erase]
    have hmul : (-1 : ℝ) ^ m * A.adjugate.trace =
        (-1 : ℝ) ^ m *
          ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvalues₀ j :=
      hcoeff.symm.trans (hderiv_eval.trans heval0)
    have hsign_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc A.adjugate.trace
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * A.adjugate.trace := by rw [hsign_sq, one_mul]
      _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * A.adjugate.trace) := by ring
      _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m *
            ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvalues₀ j) := by
          rw [hmul]
      _ = ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvalues₀ j := by
          rw [← mul_assoc, hsign_sq, one_mul]

/-- **Adjugate trace as sum of codimension-one eigenvalue products** (`eigenvaluesInc` form):
for a real Hermitian matrix `A : Matrix V V ℝ`,
`A.adjugate.trace = ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvaluesInc j`.
-/
theorem IsHermitian.adjugate_trace_eq_sum_prod_erase_eigenvaluesInc {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    A.adjugate.trace =
      ∑ i : Fin (Fintype.card V), ∏ j ∈ Finset.univ.erase i, hA.eigenvaluesInc j := by
  rw [hA.adjugate_trace_eq_sum_prod_erase]
  refine Finset.sum_bij (fun i _ ↦ i.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun b _ ↦ ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩) fun i _ ↦ ?_
  refine Finset.prod_bij (fun j _ ↦ j.rev) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun b hb ↦ ⟨b.rev, ?_, Fin.rev_rev b⟩)
    fun j _ ↦ by simp [IsHermitian.eigenvaluesInc_def]
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact Fin.rev_injective.ne hj
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
    exact fun h ↦ hb (by rw [← h, Fin.rev_rev])

/-- **Singular Hermitian adjugate cofactor product**: if `V` is nonempty, `A : Matrix V V ℝ` is
Hermitian, and its smallest eigenvalue `hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩` vanishes, then
`A.adjugate.trace = ∏ k : Fin (Fintype.card V - 1), hA.eigenvaluesInc ⟨k.1 + 1, by omega⟩`. -/
theorem IsHermitian.adjugate_trace_eq_prod_of_eigenvaluesInc_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (h0 : hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0) :
    A.adjugate.trace =
      ∏ k : Fin (Fintype.card V - 1), hA.eigenvaluesInc ⟨k.val + 1, by omega⟩ := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  rw [hA.adjugate_trace_eq_sum_prod_erase_eigenvaluesInc,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀,
      ∏ j ∈ Finset.univ.erase i, hA.eigenvaluesInc j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i₀⟩) h0
    exact (Finset.mem_erase.mp hi).1.symm
  rw [hrest, add_zero]
  refine (Finset.prod_bij
    (fun (k : Fin (Fintype.card V - 1)) _ ↦
      (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin (Fintype.card V)))
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp [i₀]), Finset.mem_univ _⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj hab)))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.sub_add_cancel hj0)⟩

/-- **Singular PSD adjugate cofactor product**: if `V` is nonempty, `A : Matrix V V ℝ` is positive
semidefinite (`hA : A.PosSemidef`), and `A.det = 0`, then `A.adjugate.trace` equals the product of
the `|V| - 1` largest eigenvalues `∏ k : Fin (Fintype.card V - 1), hA.isHermitian.eigenvaluesInc
⟨k.1 + 1, by omega⟩`. -/
theorem PosSemidef.adjugate_trace_eq_prod_of_det_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (hdet : A.det = 0) :
    A.adjugate.trace =
      ∏ k : Fin (Fintype.card V - 1), hA.isHermitian.eigenvaluesInc ⟨k.val + 1, by omega⟩ := by
  have hprod : ∏ k : Fin (Fintype.card V), hA.isHermitian.eigenvaluesInc k = 0 := by
    have hdet_eig : A.det = ∏ k : Fin (Fintype.card V), hA.isHermitian.eigenvaluesInc k := by
      rw [hA.isHermitian.det_eq_prod_eigenvalues,
        ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).prod_comp]
      refine Finset.prod_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun b _ ↦ ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩) fun k _ ↦ ?_
      simp [hA.isHermitian.eigenvalues_apply_equivOfCardEq, IsHermitian.eigenvaluesInc_def]
    rw [← hdet_eig, hdet]
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hle : hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      hA.isHermitian.eigenvaluesInc k :=
    hA.isHermitian.eigenvaluesInc_mono (Fin.zero_le k)
  have hnonneg : 0 ≤ hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
    hA.eigenvaluesInc_nonneg _
  have h0 : hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0 := by linarith
  exact hA.isHermitian.adjugate_trace_eq_prod_of_eigenvaluesInc_zero h0

/-- **Frobenius squared-trace identity in ascending eigenvalue enumeration**: for any real Hermitian
matrix `A : Matrix V V ℝ`, `∑ k : Fin (Fintype.card V), hA.eigenvaluesInc k ^ 2 = (A * A).trace`.
-/
theorem IsHermitian.sum_sq_eigenvaluesInc_eq_trace_mul_self {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    ∑ k : Fin (Fintype.card V), hA.eigenvaluesInc k ^ 2 = (A * A).trace := by
  rw [hA.trace_mul_self_eq_sum_sq_eigenvalues₀]
  refine Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun b _ ↦ ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩) fun k _ ↦ ?_
  rw [IsHermitian.eigenvaluesInc_def]

end AdjugateTraceSpectrum

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Strict Schur majorization and singular PSD cofactor-product witness (`Fin 2`)**: the real
symmetric all-ones matrix `A = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)` has eigenvalues `2, 0`,
diagonal `![1, 1] ≺ ![2, 0]`, `A.adjugate.trace = 2`, and a strict prefix gap `1 < 2`. -/
theorem exists_schurMajorization_strict_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    ∃ hA : A.IsHermitian,
      A.PosSemidef ∧
      A.det = 0 ∧
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 ∧
      hA.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ = 0 ∧
      (fun i : Fin 2 ↦ A i i) = ![1, 1] ∧
      TauCeti.MajorizedBy ![(1 : ℝ), 1] ![2, 0] ∧
      A.adjugate.trace = 2 ∧
      TauCeti.prefixSum 1 (TauCeti.decSort (fun i : Fin 2 ↦ A i i)) <
        TauCeti.prefixSum 1 (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin 2).symm) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hAsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hAsymm
  have htr : A.trace = 2 := by
    simp only [A, trace_fin_two, of_apply]
    norm_num
  have hdet : A.det = 0 := by
    simp only [A, det_fin_two, of_apply]
    norm_num
  have hdisc : A.trace ^ 2 - 4 * A.det = 2 ^ 2 := by
    rw [htr, hdet]
    norm_num
  have hmin : hA.minEigenvalue = 0 := by
    rw [minEigenvalue_fin_two_of_isSymm hAsymm, hdisc, Real.sqrt_sq (by norm_num), htr]
    norm_num
  have hmax : hA.maxEigenvalue = 2 := by
    rw [maxEigenvalue_fin_two_of_isSymm hAsymm, hdisc, Real.sqrt_sq (by norm_num), htr]
    norm_num
  have hpsd : A.PosSemidef :=
    hA.posSemidef_iff_minEigenvalue_nonneg.mpr (by rw [hmin])
  have heig0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 := by
    simpa only [IsHermitian.maxEigenvalue_def] using hmax
  have heig1 : hA.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ = 0 := by
    simpa only [IsHermitian.minEigenvalue_eq_eigenvalues₀_last, Fintype.card_fin] using hmin
  have hdiag : (fun i : Fin 2 ↦ A i i) = ![1, 1] := by
    ext i
    fin_cases i <;> simp [A]
  have hvec : (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin 2).symm) = ![2, 0] := by
    ext i
    fin_cases i
    · change hA.eigenvalues₀ (finCongr (Fintype.card_fin 2).symm 0) = 2
      rw [← heig0]
      congr 1
    · change hA.eigenvalues₀ (finCongr (Fintype.card_fin 2).symm 1) = 0
      rw [← heig1]
      congr 1
  have hmaj : TauCeti.MajorizedBy ![(1 : ℝ), 1] ![2, 0] := by
    simpa only [hdiag, hvec] using hA.diag_majorizedBy_eigenvalues₀_fin
  have hadj : A.adjugate.trace = 2 := by
    have hprod := hpsd.adjugate_trace_eq_prod_of_det_eq_zero hdet
    have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    have hcard1 : Fintype.card (Fin 2) - 1 = 1 := by omega
    have hidx : hA.eigenvaluesInc ⟨1, by omega⟩ = 2 := by
      rw [IsHermitian.eigenvaluesInc_def, ← heig0]
      congr 1
    rw [hprod, Fintype.prod_equiv (finCongr hcard1) _ (fun _ ↦ (2 : ℝ)) fun k ↦ ?_,
      Fin.prod_univ_one]
    have hk : k.val = 0 := by
      have := k.isLt
      omega
    rw [← hidx]
    congr 1
    exact Fin.ext (by simp [hk])
  have hgap :
      TauCeti.prefixSum 1 (TauCeti.decSort (fun i : Fin 2 ↦ A i i)) <
        TauCeti.prefixSum 1 (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin 2).symm) := by
    rw [hdiag, hvec, TauCeti.decSort_fin2]
    simp [TauCeti.prefixSum_succ]
  exact ⟨hA, hpsd, hdet, heig0, heig1, hdiag, hmaj, hadj, hgap⟩

/-- **Hermitian Kronecker-sum `Fin 2` eigenvalue witness**: for `A = Matrix.diagonal ![2, 1]` and
the real symmetric matrix `B = Matrix.of fun i j ↦ if i = j then 0 else 1`, the roots of
`(A.kroneckerSum B).charpoly` and the multiset of pairwise sums `hA.eigenvalues v +
hB.eigenvalues w` both equal `{3, 1, 2, 0}`. -/
theorem kroneckerSum_eigenvalues_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    ∃ (hA : A.IsHermitian) (hB : B.IsHermitian),
      (A.kroneckerSum B).charpoly.roots = ({3, 1, 2, 0} : Multiset ℝ) ∧
      Multiset.map (fun vw : Fin 2 × Fin 2 ↦ hA.eigenvalues vw.1 + hB.eigenvalues vw.2)
        Finset.univ.val = ({3, 1, 2, 0} : Multiset ℝ) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hcpA : A.charpoly = (X - C 2) * (X - C 1) := by
    rw [charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hrootsA : A.charpoly.roots = ({2, 1} : Multiset ℝ) := by
    rw [hcpA, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hcpB : B.charpoly = (X - C 1) * (X - C (-1)) := by
    rw [charpoly, det_fin_two]
    simp only [charmatrix_apply_eq, charmatrix_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, B, of_apply, ↓reduceIte, map_zero, sub_zero, map_one, map_neg]
    ring
  have hrootsB : B.charpoly.roots = ({1, -1} : Multiset ℝ) := by
    rw [hcpB, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hkron : (A.kroneckerSum B).charpoly.roots = ({3, 1, 2, 0} : Multiset ℝ) := by
    have hsplits := Matrix.charpoly_kroneckerSum_of_splits hA.splits_charpoly hB.splits_charpoly
    have hrew : (Multiset.map (fun pq : ℝ × ℝ ↦ X - C (pq.1 + pq.2))
          (A.charpoly.roots ×ˢ B.charpoly.roots)) =
        Multiset.map (fun a ↦ X - C a)
          ((A.charpoly.roots ×ˢ B.charpoly.roots).map (fun pq : ℝ × ℝ ↦ pq.1 + pq.2)) := by
      rw [Multiset.map_map]
      rfl
    rw [hsplits, hrew, Polynomial.roots_multiset_prod_X_sub_C, hrootsA, hrootsB]
    norm_num
    exact Multiset.cons_swap 1 3 {2, 0}
  have hmult :
      Multiset.map (fun vw : Fin 2 × Fin 2 ↦ hA.eigenvalues vw.1 + hB.eigenvalues vw.2)
        Finset.univ.val = ({3, 1, 2, 0} : Multiset ℝ) := by
    rw [← hA.roots_charpoly_kroneckerSum hB, hkron]
  exact ⟨hA, hB, hkron, hmult⟩

/-- **Sharpness of `det = 0` in the adjugate cofactor-product identity (`Fin 2`)**: for the
nonsingular positive-definite matrix `A = Matrix.diagonal ![1, 2]`, `A.det = 2 ≠ 0`,
`A.adjugate.trace = 3`, and `hA.eigenvaluesInc ⟨1, _⟩ = 2`, so
`A.adjugate.trace ≠ ∏ k, hA.eigenvaluesInc ⟨k.1 + 1, _⟩`. -/
theorem adjugate_trace_prod_det_ne_zero_sharpness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    ∃ hA : A.IsHermitian,
      A.PosSemidef ∧
      A.det ≠ 0 ∧
      A.adjugate.trace = 3 ∧
      hA.eigenvaluesInc ⟨1, by rw [Fintype.card_fin]; omega⟩ = 2 ∧
      A.adjugate.trace ≠
        ∏ k : Fin (Fintype.card (Fin 2) - 1),
          hA.eigenvaluesInc ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hAsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hAsymm
  have htr : A.trace = 3 := by
    simp only [A, trace_fin_two, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdet_eq : A.det = 2 := by
    simp [A]
  have hdet : A.det ≠ 0 := by
    rw [hdet_eq]
    norm_num
  have hpsd : A.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hdisc : A.trace ^ 2 - 4 * A.det = 1 ^ 2 := by
    rw [htr, hdet_eq]
    norm_num
  have hmax : hA.maxEigenvalue = 2 := by
    rw [maxEigenvalue_fin_two_of_isSymm hAsymm, hdisc, Real.sqrt_sq (by norm_num), htr]
    norm_num
  have heig1 : hA.eigenvaluesInc ⟨1, by rw [Fintype.card_fin]; omega⟩ = 2 := by
    simpa only [IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last, Fintype.card_fin] using hmax
  have hadj : A.adjugate.trace = 3 := by
    rw [adjugate_fin_two, trace_fin_two]
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, A, diagonal_apply_eq]
    norm_num
  have hprod :
      ∏ k : Fin (Fintype.card (Fin 2) - 1),
          hA.eigenvaluesInc ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ = 2 := by
    have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    have hcard1 : Fintype.card (Fin 2) - 1 = 1 := by omega
    rw [Fintype.prod_equiv (finCongr hcard1) _ (fun _ ↦ (2 : ℝ)) fun k ↦ ?_,
      Fin.prod_univ_one]
    have hk : k.val = 0 := by
      have := k.isLt
      omega
    rw [← heig1]
    congr 1
    exact Fin.ext (by simp [hk])
  refine ⟨hA, hpsd, hdet, hadj, heig1, ?_⟩
  rw [hadj, hprod]
  norm_num

end Witnesses

end Matrix
