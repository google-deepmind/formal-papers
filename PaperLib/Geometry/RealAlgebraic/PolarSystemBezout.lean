/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.MvPolynomial.Jacobian

import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.KrullDimension
import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

/-!
# Multi-Degree and Polar Bézout Bounds for Regular Real Polynomial Systems

This module establishes two quantitative real-algebraic Bézout bounds used to count critical points
and connected components on lower-dimensional real algebraic sets:

1. **Multi-degree finite-set Bézout bound**
   (`MvPolynomial.finset_card_le_prod_of_jacobianDet_ne_zero`): given
   `G : Fin d → MvPolynomial (Fin d) ℝ` with `(G k).totalDegree ≤ δ k`, any finite set
   `S : Finset (Fin d → ℝ)` of common zeros at which the `d × d` Jacobian determinant does not
   vanish satisfies `S.card ≤ ∏ k : Fin d, δ k` (even if `G` admits singular zeros outside `S`).
2. **Polar critical-locus Bézout bound**
   (`MvPolynomial.ae_finset_card_polar_le_of_surjective_jacobiMatrix`): given `s ≤ d` and
   `E : Fin s → MvPolynomial (Fin d) ℝ` with `(E b).totalDegree ≤ δ b`, for
   Lebesgue-almost-every covector `c : Fin d → ℝ`, any finite set `Q : Finset (Fin d → ℝ)` of
   common zeros of `E` at which `jacobiMatrixAt E q` is surjective and `c` lies in the row span of
   `jacobiMatrixAt E q` has cardinality at most
   `d ^ s * (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s)`.

## Main declarations

- `MvPolynomial.finset_card_le_prod_of_jacobianDet_ne_zero`: multi-degree Bézout bound on finite
  sets of nondegenerate common zeros.
- `MvPolynomial.ae_finset_card_polar_le_of_surjective_jacobiMatrix`: almost-everywhere Bézout bound
  on polar critical points along regular polynomial complete intersections.
- `MvPolynomial.finset_card_polar_hypersurface_fin_one`: concrete one-dimensional specialization.

## References

* Conrad Crowley, Marco Vitturi, *A conditional bound on sphere tangencies in all dimensions*,
  arXiv:2301.06414 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff

namespace MvPolynomial

/-! ### 1. Multi-Degree Bézout Bound on Finite Nonsingular Zero Sets -/

section MultiDegreeBezout

private lemma exists_submatrix_det_ne_zero_of_det_ne_zero {K : Type*} [Field K] {M s : ℕ}
    (hs : s ≤ M) (A : Matrix (Fin M) (Fin M) K) (hdet : A.det ≠ 0) :
    ∃ col : Fin s ↪ Fin M,
      (Matrix.of fun (i j : Fin s) ↦ A ⟨j.val, by omega⟩ (col i)).det ≠ 0 := by
  classical
  let emb : Fin s ↪ Fin M := ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let B : Matrix (Fin s) (Fin M) K := Matrix.of fun j c ↦ A (emb j) c
  have hB_row_li : LinearIndependent K (fun j : Fin s ↦ B j) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp emb emb.injective
  have hB_surj : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    have hrank : B.rank = s := by
      rw [← B.finrank_span_range_row, show B.row = fun j : Fin s ↦ B j from rfl,
        finrank_span_eq_card hB_row_li, Fintype.card_fin]
    exact Submodule.eq_top_of_finrank_eq
      (B.finrank_range_mulVecLin.trans (hrank.trans (Module.finrank_fin_fun K).symm))
  have hspan_cols : Submodule.span K (Set.range (fun c : Fin M ↦ B.col c)) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨v, hv⟩ := hB_surj y
    rw [← hv, show B.mulVecLin v = ∑ c : Fin M, v c • B.col c from by
      ext j; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent K (Set.range (fun c : Fin M ↦ B.col c))
  let b : Module.Basis I K (Fin s → K) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span.trans hspan_cols])
  have _ : Finite I := Module.Finite.finite_basis b
  have hI_card : Nat.card I = s := by
    have := Module.finrank_eq_nat_card_basis b; rw [Module.finrank_fin_fun] at this; exact this.symm
  let eI : Fin s ≃ I := (Finite.equivFinOfCardEq hI_card).symm
  choose f hf using fun i : Fin s ↦ hI_sub (eI i).property
  let col : Fin s ↪ Fin M :=
    ⟨f, fun i₁ i₂ hEq ↦ eI.injective (Subtype.ext (by rw [← hf i₁, ← hf i₂, hEq]))⟩
  refine ⟨col, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have _ : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hli_cols : LinearIndependent K (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row :=
    (show (Matrix.of fun (i j : Fin s) ↦ B j (col i)).row = (fun i : Fin s ↦ (eI i).val) from
      _root_.funext fun i ↦ _root_.funext fun j ↦ congrFun (hf i) j) ▸
      hI_li.comp eI eI.injective
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_cols)).ne_zero

private lemma ringKrullDim_localizationAway_quotient_le_of_jacobianDet {M : ℕ}
    (G : Fin M → MvPolynomial (Fin M) ℝ) :
    let u : MvPolynomial (Fin M) ℝ := (Matrix.of fun (i j : Fin M) ↦ pderiv j (G i)).det
    ∀ s : Fin (M + 1),
      ringKrullDim (Localization.Away u ⧸ Ideal.span (Set.range fun i : Fin s.val ↦
        algebraMap (MvPolynomial (Fin M) ℝ) (Localization.Away u) (G ⟨i.val, by omega⟩))) ≤
        ((M - s.val : ℕ) : WithBot ℕ∞) := by
  classical
  intro u s
  let R := MvPolynomial (Fin M) ℝ
  let L := Localization.Away u
  let gs : Fin s.val → R := fun i ↦ G ⟨i.val, by omega⟩
  let I : Ideal R := Ideal.span (Set.range gs)
  let S := R ⧸ I
  let IL : Ideal L := I.map (algebraMap R L)
  have hIL_eq : Ideal.span (Set.range fun i : Fin s.val ↦ algebraMap R L (gs i)) = IL := by
    change Ideal.span (Set.range (algebraMap R L ∘ gs)) = (Ideal.span (Set.range gs)).map _
    rw [Ideal.map_span, Set.range_comp]
  rw [hIL_eq, ringKrullDim_le_iff_height_le]
  intro P hP
  let uS : S := Ideal.Quotient.mk I u
  let _ : Algebra S (L ⧸ IL) := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have _ : IsLocalization.Away uS (L ⧸ IL) := IsLocalization.Away.quotient u I
  let P₀ : Ideal S := P.under S
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap _
  have huS_notMem : uS ∉ P₀ := fun hmem ↦
    hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem (IsLocalization.Away.algebraMap_isUnit uS))
  let q : Ideal R := P₀.comap (Ideal.Quotient.mk I)
  have _ : q.IsPrime := Ideal.IsPrime.comap _
  let κ := FractionRing (R ⧸ q)
  let φ : R →+* κ := (algebraMap (R ⧸ q) κ).comp (Ideal.Quotient.mk q)
  have hφ_ker : ∀ r : R, φ r = 0 ↔ r ∈ q := fun r ↦ by
    simp only [φ, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ q) κ),
      Ideal.Quotient.eq_zero_iff_mem]
  let A : Matrix (Fin M) (Fin M) κ := Matrix.of fun i j ↦ φ (pderiv j (G i))
  have hA_det : A.det ≠ 0 :=
    (show A.det = φ u by
      change (Matrix.of fun i j ↦ φ (pderiv j (G i))).det =
        φ (Matrix.of fun i j ↦ pderiv j (G i)).det
      rw [RingHom.map_det]; rfl) ▸ mt (hφ_ker u).mp huS_notMem
  obtain ⟨col, hcol_det⟩ :=
    exists_submatrix_det_ne_zero_of_det_ne_zero (Nat.lt_succ_iff.mp s.isLt) A hA_det
  have hminor_notMem : AlgebraicGeometry.Parahoric.jacobianMinor gs col ∉ q := fun hmem ↦ by
    have hmap : φ (AlgebraicGeometry.Parahoric.jacobianMinor gs col) =
        (Matrix.of fun (i j : Fin s.val) ↦ A ⟨j.val, by omega⟩ (col i)).det := by
      rw [AlgebraicGeometry.Parahoric.jacobianMinor_def, RingHom.map_det]; rfl
    exact hcol_det (hmap.symm.trans ((hφ_ker _).mpr hmem))
  let pres := Algebra.PreSubmersivePresentation.naive (R := ℝ) (v := gs) col col.injective
  have hjac_eq : pres.jacobian =
      Ideal.Quotient.mk I (AlgebraicGeometry.Parahoric.jacobianMinor gs col) := by
    rw [pres.jacobian_eq_jacobiMatrix_det]
    have hmat : pres.jacobiMatrix = Matrix.of fun i j ↦ pderiv (col i) (gs j) :=
      Matrix.ext fun i j ↦ Algebra.PreSubmersivePresentation.jacobiMatrix_naive
        (R := ℝ) (v := gs) col col.injective _ _ i j
    rw [hmat, ← AlgebraicGeometry.Parahoric.jacobianMinor_def]
    change algebraMap pres.Ring S (AlgebraicGeometry.Parahoric.jacobianMinor gs col) = _
    rw [pres.algebraMap_eq]
    have haeval : aeval pres.val = Ideal.Quotient.mkₐ ℝ I := by
      ext j; simp only [aeval_X, Ideal.Quotient.mkₐ_eq_mk]; rfl
    exact AlgHom.congr_fun haeval (AlgebraicGeometry.Parahoric.jacobianMinor gs col)
  have hdim_pres : pres.dimension = M - s.val := by simp [Algebra.Presentation.dimension]
  have _ : Algebra.IsStandardSmoothOfRelativeDimension (M - s.val) ℝ
      (Localization.Away pres.jacobian) :=
    hdim_pres ▸ pres.isStandardSmoothOfRelativeDimension_localizationAway _
  have hdisj : Disjoint (Submonoid.powers pres.jacobian : Set S) (P₀ : Set S) := by
    rw [Ideal.disjoint_powers_iff_notMem_of_isPrime, hjac_eq]; exact hminor_notMem
  let P₁ : Ideal (Localization.Away pres.jacobian) :=
    P₀.map (algebraMap S (Localization.Away pres.jacobian))
  have hP₁_prime : P₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers pres.jacobian) (Localization.Away pres.jacobian) P₀ hP₀_prime hdisj
  have _ : Nontrivial (Localization.Away pres.jacobian) := ⟨⟨0, 1, fun h01 ↦
    hP₁_prime.ne_top (Ideal.eq_top_of_isUnit_mem P₁ (h01 ▸ P₁.zero_mem) isUnit_one)⟩⟩
  have hht2 : P₁.height = P₀.height :=
    IsLocalization.height_map_of_disjoint (Submonoid.powers pres.jacobian) P₀ hdisj
  have hht_le : (P.height : WithBot ℕ∞) ≤ ((M - s.val : ℕ) : WithBot ℕ∞) := by
    rw [(IsLocalization.height_under (Submonoid.powers uS) P).symm, ← hht2]
    exact (Ideal.height_le_ringKrullDim_of_ne_top hP₁_prime.ne_top).trans_eq
      (TauCeti.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension ℝ (M - s.val))
  exact_mod_cast hht_le

/-- **Multi-degree Bézout bound for finite nonsingular zero sets**: if
`G : Fin d → MvPolynomial (Fin d) ℝ` satisfies `(G k).totalDegree ≤ δ k` and
`S : Finset (Fin d → ℝ)` consists of common zeros of `G` with nonvanishing Jacobian determinant,
then `S.card ≤ ∏ k : Fin d, δ k`. -/
theorem finset_card_le_prod_of_jacobianDet_ne_zero {d : ℕ}
    (G : Fin d → MvPolynomial (Fin d) ℝ) (δ : Fin d → ℕ) (hdeg : ∀ k, (G k).totalDegree ≤ δ k)
    (S : Finset (Fin d → ℝ))
    (hS : ∀ x ∈ S, (∀ k, eval x (G k) = 0) ∧
      (Matrix.of fun k l ↦ eval x (pderiv l (G k))).det ≠ 0) :
    S.card ≤ ∏ k : Fin d, δ k := by
  classical
  let u : MvPolynomial (Fin d) ℝ := (Matrix.of fun k l ↦ pderiv l (G k)).det
  let R := MvPolynomial (Fin d) ℝ
  let L := Localization.Away u
  let IL : Ideal L := Ideal.span (Set.range fun k : Fin d ↦ algebraMap R L (G k))
  let A := L ⧸ IL
  have hdim_all := ringKrullDim_localizationAway_quotient_le_of_jacobianDet G
  have hbezout : Nat.card (minimalPrimes A) ≤ ∏ k : Fin d, δ k :=
    AlgebraicGeometry.Parahoric.card_minimalPrimes_le_bezout (M := d) (t := d)
      le_rfl u G δ hdeg hdim_all
  have hdimA : ringKrullDim A ≤ (0 : WithBot ℕ∞) := by
    simpa only [Fin.val_last, Nat.sub_self, Nat.cast_zero] using hdim_all (Fin.last d)
  have hu_ne : ∀ x : S, eval x.val u ≠ 0 := fun x ↦ by
    have hdet : eval x.val u = (Matrix.of fun k l ↦ eval x.val (pderiv l (G k))).det := by
      change eval x.val (Matrix.of fun k l ↦ pderiv l (G k)).det = _; rw [RingHom.map_det]; rfl
    exact hdet ▸ (hS x.val x.property).2
  let evL : S → (L →+* ℝ) := fun x ↦
    IsLocalization.Away.lift u (g := eval x.val) (isUnit_iff_ne_zero.mpr (hu_ne x))
  let evA : S → (A →+* ℝ) := fun x ↦
    Ideal.Quotient.lift IL (evL x) fun y hy ↦ (show IL ≤ RingHom.ker (evL x) from by
      rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
      change evL x (algebraMap R L (G k)) = 0
      rw [IsLocalization.Away.lift_eq]; exact (hS x.val x.property).1 k) hy
  let φ : S → minimalPrimes A := fun x ↦
    ⟨RingHom.ker (evA x), by
      have hsurj : Function.Surjective (evA x) := fun r ↦
        ⟨Ideal.Quotient.mk IL (algebraMap R L (C r)), by
          change evL x (algebraMap R L (C r)) = r; rw [IsLocalization.Away.lift_eq, eval_C]⟩
      have hmax : (RingHom.ker (evA x)).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (evA x) hsurj
      refine ⟨⟨hmax.isPrime, bot_le⟩, fun Q hQ hle ↦ ?_⟩
      have hle0 : ((RingHom.ker (evA x)).height : WithBot ℕ∞) ≤ 0 :=
        (Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top).trans hdimA
      have hht0 : (RingHom.ker (evA x)).height = 0 := le_antisymm (by exact_mod_cast hle0) bot_le
      by_contra hnotle
      have hlt : Q < RingHom.ker (evA x) := lt_of_le_of_ne hle fun hEq ↦ hnotle hEq.ge
      have _ : Q.IsPrime := hQ.1
      have _ : (RingHom.ker (evA x)).IsPrime := hmax.isPrime
      have h1 := Ideal.height_strict_mono_of_isPrime hlt
      rw [hht0] at h1; exact not_lt_bot h1⟩
  have hφ_inj : Function.Injective φ := fun x₁ x₂ hEq ↦ Subtype.ext (_root_.funext fun r ↦ by
    have hker_eq : RingHom.ker (evA x₁) = RingHom.ker (evA x₂) := congrArg Subtype.val hEq
    let p : R := X r - C (x₁.val r)
    have hmem1 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₁) := by
      change evL x₁ (algebraMap R L p) = 0; rw [IsLocalization.Away.lift_eq]; simp [p]
    have hmem2 : Ideal.Quotient.mk IL (algebraMap R L p) ∈ RingHom.ker (evA x₂) := hker_eq ▸ hmem1
    change evL x₂ (algebraMap R L p) = 0 at hmem2
    rw [IsLocalization.Away.lift_eq] at hmem2
    simp only [p, map_sub, eval_X, eval_C, sub_eq_zero] at hmem2
    exact hmem2.symm)
  have _ : Finite (minimalPrimes A) := by
    have _ : IsNoetherianRing L := IsLocalization.isNoetherianRing (.powers u) L inferInstance
    have _ : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing IL
    exact minimalPrimes.finite_of_isNoetherianRing A
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  exact hle.trans hbezout

end MultiDegreeBezout

/-! ### 2. Determinant Row-Degree Bounds and Polar Critical-Point Bézout Theorem -/

section PolarBezout

private lemma contDiff_eval_mvPoly {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ∞ (fun x : σ → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show (fun x : σ → ℝ ↦ eval x (C r)) = fun _ ↦ r by ext; simp]
    exact contDiff_const
  | add p₁ p₂ h₁ h₂ =>
    rw [show (fun x : σ → ℝ ↦ eval x (p₁ + p₂)) = fun x ↦ eval x p₁ + eval x p₂ by ext; simp]
    exact h₁.add h₂
  | mul_X p₁ i h₁ =>
    rw [show (fun x : σ → ℝ ↦ eval x (p₁ * X i)) = fun x ↦ eval x p₁ * x i by ext; simp]
    exact h₁.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).contDiff

private lemma hasFDerivAt_apply_pi {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [Finite ι] {f : α → ι → ℝ} {f' : α →L[ℝ] (ι → ℝ)} {x : α} (hf : HasFDerivAt f f' x) (i : ι) :
    HasFDerivAt (fun y ↦ f y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp f') x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
    (x := f x)).comp x hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma totalDegree_finset_prod_le {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_det_le_sum_row {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℝ)) (ρ : ι → ℕ)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ ρ i) :
    M.det.totalDegree ≤ ∑ i : ι, ρ i := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ ↦ ?_)
  have hsign : (Equiv.Perm.sign π • ∏ i : ι, M (π i) i).totalDegree ≤
      (∏ i : ι, M (π i) i).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
  exact (hsign.trans ((totalDegree_finset_prod_le Finset.univ fun i ↦ M (π i) i).trans
    (Finset.sum_le_sum fun i _ ↦ hdeg (π i) i))).trans_eq (Equiv.sum_comp π ρ)

private lemma exists_col_minor_det_ne_zero {d s : ℕ} (hs : s ≤ d)
    (B : Matrix (Fin s) (Fin d) ℝ) (hsurj : Function.Surjective B.mulVec) :
    ∃ σ : Fin s ↪ Fin d, (Matrix.of fun (b b' : Fin s) ↦ B b (σ b')).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℝ (Set.range fun j : Fin d ↦ B.col j) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨v, hv⟩ := hsurj y
    rw [← hv, show B.mulVec v = ∑ j : Fin d, v j • B.col j from by
      ext b; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent ℝ (Set.range fun j : Fin d ↦ B.col j)
  let bas : Module.Basis I ℝ (Fin s → ℝ) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span.trans hspan])
  have _ : Finite I := Module.Finite.finite_basis bas
  have hI_card : Nat.card I = s := by
    have := Module.finrank_eq_nat_card_basis bas
    rw [Module.finrank_fin_fun] at this; exact this.symm
  let eI : Fin s ≃ I := (Finite.equivFinOfCardEq hI_card).symm
  choose f hf using fun b' : Fin s ↦ hI_sub (eI b').property
  let σ : Fin s ↪ Fin d :=
    ⟨f, fun b₁ b₂ hEq ↦ eI.injective (Subtype.ext (by rw [← hf b₁, ← hf b₂, hEq]))⟩
  refine ⟨σ, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have _ : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have hli : LinearIndependent ℝ (Matrix.of fun (b' b : Fin s) ↦ B b (σ b')).row :=
    (show (Matrix.of fun (b' b : Fin s) ↦ B b (σ b')).row = fun b' ↦ (eI b').val from
      _root_.funext fun b' ↦ _root_.funext fun b ↦ congrFun (hf b') b) ▸
      hI_li.comp eI eI.injective
  have hdet_tr : (Matrix.of fun (b' b : Fin s) ↦ B b (σ b')).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero
  rwa [← Matrix.det_transpose]

private lemma complEmb_card {d s : ℕ} [DecidableEq (Fin d)] (σ : Fin s ↪ Fin d) :
    (Finset.univ \ Finset.univ.image σ).card = d - s := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ σ.injective, Finset.card_fin, Finset.card_fin]

private noncomputable def complEmb {d s : ℕ} (σ : Fin s ↪ Fin d) :
    Fin (d - s) ↪ Fin d :=
  ((Finset.univ \ Finset.univ.image σ).orderEmbOfFin (complEmb_card σ)).toEmbedding

private lemma mem_range_or_complEmb {d s : ℕ} (σ : Fin s ↪ Fin d) (j : Fin d) :
    (∃ b : Fin s, σ b = j) ∨ (∃ a : Fin (d - s), complEmb σ a = j) := by
  by_cases hj : j ∈ Finset.univ.image σ
  · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
    exact Or.inl ⟨b, hb⟩
  · have hmem : j ∈ Finset.univ \ Finset.univ.image σ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    have hrng :=
      Finset.range_orderEmbOfFin (Finset.univ \ Finset.univ.image σ) (complEmb_card σ)
    have hj_rng : j ∈ Set.range (complEmb σ) := by
      change j ∈ Set.range ((Finset.univ \ Finset.univ.image σ).orderEmbOfFin (complEmb_card σ))
      rw [hrng]
      exact hmem
    exact Or.inr hj_rng

private noncomputable def minorJacobiPoly {d s : ℕ} (E : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s ↪ Fin d) : Matrix (Fin s) (Fin s) (MvPolynomial (Fin d) ℝ) :=
  Matrix.of fun b b' ↦ pderiv (σ b') (E b)

private noncomputable def minorAdjugateEntry {d s : ℕ} (E : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s ↪ Fin d) (b' b : Fin s) : MvPolynomial (Fin d) ℝ :=
  (minorJacobiPoly E σ).adjugate b' b

private lemma sum_minorAdjugateEntry_mul_right {d s : ℕ} (E : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s ↪ Fin d) (x : Fin d → ℝ) (b' b₀ : Fin s) :
    (∑ b : Fin s, eval x (minorAdjugateEntry E σ b' b) * eval x (pderiv (σ b₀) (E b))) =
      if b' = b₀ then eval x (minorJacobiPoly E σ).det else 0 := by
  let Jx : Matrix (Fin s) (Fin s) ℝ := (eval x).mapMatrix (minorJacobiPoly E σ)
  have h1 := congrFun (congrFun (Matrix.adjugate_mul Jx) b') b₀
  have hadj : ∀ b : Fin s, eval x (minorAdjugateEntry E σ b' b) = Jx.adjugate b' b := fun b ↦
    congrFun (congrFun (RingHom.map_adjugate (eval x) (minorJacobiPoly E σ)) b') b
  have hdet : eval x (minorJacobiPoly E σ).det = Jx.det :=
    RingHom.map_det (eval x) (minorJacobiPoly E σ)
  simp_rw [hadj, hdet]
  simpa [Matrix.mul_apply, Matrix.one_apply, Jx, minorJacobiPoly] using h1

private lemma sum_mul_minorAdjugateEntry_left {d s : ℕ} (E : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s ↪ Fin d) (x : Fin d → ℝ) (b₁ b : Fin s) :
    (∑ b' : Fin s, eval x (pderiv (σ b') (E b₁)) * eval x (minorAdjugateEntry E σ b' b)) =
      if b₁ = b then eval x (minorJacobiPoly E σ).det else 0 := by
  let Jx : Matrix (Fin s) (Fin s) ℝ := (eval x).mapMatrix (minorJacobiPoly E σ)
  have h1 := congrFun (congrFun (Matrix.mul_adjugate Jx) b₁) b
  have hadj : ∀ b' : Fin s, eval x (minorAdjugateEntry E σ b' b) = Jx.adjugate b' b := fun b' ↦
    congrFun (congrFun (RingHom.map_adjugate (eval x) (minorJacobiPoly E σ)) b') b
  have hdet : eval x (minorJacobiPoly E σ).det = Jx.det :=
    RingHom.map_det (eval x) (minorJacobiPoly E σ)
  simp_rw [hadj, hdet]
  simpa [Matrix.mul_apply, Matrix.one_apply, Jx, minorJacobiPoly] using h1

private noncomputable def polarPsi {d s : ℕ} (E : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s ↪ Fin d) (x : Fin d → ℝ) (c_σ : Fin s → ℝ) : Fin d → ℝ :=
  fun j ↦ ∑ b : Fin s,
    (∑ b' : Fin s, c_σ b' *
      (eval x (minorAdjugateEntry E σ b' b) / eval x (minorJacobiPoly E σ).det)) *
      eval x (pderiv j (E b))

private lemma polarPsi_apply_sigma {d s : ℕ} (E : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s ↪ Fin d) {x : Fin d → ℝ}
    (hdet : eval x (minorJacobiPoly E σ).det ≠ 0)
    (c_σ : Fin s → ℝ) (b₀ : Fin s) :
    polarPsi E σ x c_σ (σ b₀) = c_σ b₀ := by
  dsimp only [polarPsi]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ b' : Fin s,
      (∑ b : Fin s, c_σ b' *
        (eval x (minorAdjugateEntry E σ b' b) / eval x (minorJacobiPoly E σ).det) *
        eval x (pderiv (σ b₀) (E b))) = if b' = b₀ then c_σ b₀ else 0 := fun b' ↦ by
    have hrew : (∑ b : Fin s, c_σ b' *
        (eval x (minorAdjugateEntry E σ b' b) / eval x (minorJacobiPoly E σ).det) *
        eval x (pderiv (σ b₀) (E b))) =
        c_σ b' * ((∑ b : Fin s, eval x (minorAdjugateEntry E σ b' b) *
          eval x (pderiv (σ b₀) (E b))) / eval x (minorJacobiPoly E σ).det) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew, sum_minorAdjugateEntry_mul_right]
    split_ifs with hb
    · subst hb; rw [div_self hdet, mul_one]
    · rw [zero_div, mul_zero]
  simp_rw [hinner]
  simp

private lemma polarPsi_eq_of_rowSpan {d s : ℕ} (E : Fin s → MvPolynomial (Fin d) ℝ)
    (σ : Fin s ↪ Fin d) {x c : Fin d → ℝ}
    (hdet : eval x (minorJacobiPoly E σ).det ≠ 0)
    {lam : Fin s → ℝ} (hlam : ∀ j : Fin d, c j = ∑ b : Fin s, lam b * eval x (pderiv j (E b))) :
    polarPsi E σ x (c ∘ σ) = c := by
  ext j
  rw [hlam j]
  dsimp only [polarPsi]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  simp_rw [Function.comp_apply, hlam (σ _), Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ b₁ : Fin s,
      (∑ b' : Fin s, lam b₁ * eval x (pderiv (σ b') (E b₁)) *
        (eval x (minorAdjugateEntry E σ b' b) / eval x (minorJacobiPoly E σ).det)) =
        if b₁ = b then lam b else 0 := fun b₁ ↦ by
    have hrew : (∑ b' : Fin s, lam b₁ * eval x (pderiv (σ b') (E b₁)) *
        (eval x (minorAdjugateEntry E σ b' b) / eval x (minorJacobiPoly E σ).det)) =
        lam b₁ * ((∑ b' : Fin s, eval x (pderiv (σ b') (E b₁)) *
          eval x (minorAdjugateEntry E σ b' b)) / eval x (minorJacobiPoly E σ).det) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ ↦ by ring
    rw [hrew, sum_mul_minorAdjugateEntry_left]
    split_ifs with hb
    · subst hb; rw [div_self hdet, mul_one]
    · rw [zero_div, mul_zero]
  simp_rw [hinner]
  simp

private noncomputable def borderedPoly {d s : ℕ}
    (E : Fin s → MvPolynomial (Fin d) ℝ) (σ : Fin s ↪ Fin d) (c : Fin d → ℝ)
    (a : Fin (d - s)) : MvPolynomial (Fin d) ℝ :=
  (Matrix.fromBlocks
    (minorJacobiPoly E σ)
    (Matrix.of fun (b : Fin s) (_ : Unit) ↦ pderiv (complEmb σ a) (E b))
    (Matrix.of fun (_ : Unit) (b' : Fin s) ↦ C (c (σ b')))
    (Matrix.of fun (_ _ : Unit) ↦ C (c (complEmb σ a)))).det

private lemma totalDegree_borderedPoly_le {d s : ℕ}
    (E : Fin s → MvPolynomial (Fin d) ℝ) {δ : Fin s → ℕ}
    (hdeg : ∀ b, (E b).totalDegree ≤ δ b) (σ : Fin s ↪ Fin d) (c : Fin d → ℝ)
    (a : Fin (d - s)) :
    (borderedPoly E σ c a).totalDegree ≤ ∑ b : Fin s, δ b := by
  let M : Matrix (Fin s ⊕ Unit) (Fin s ⊕ Unit) (MvPolynomial (Fin d) ℝ) :=
    Matrix.fromBlocks
      (minorJacobiPoly E σ)
      (Matrix.of fun (b : Fin s) (_ : Unit) ↦ pderiv (complEmb σ a) (E b))
      (Matrix.of fun (_ : Unit) (b' : Fin s) ↦ C (c (σ b')))
      (Matrix.of fun (_ _ : Unit) ↦ C (c (complEmb σ a)))
  let ρ : Fin s ⊕ Unit → ℕ := Sum.elim δ (fun _ ↦ 0)
  have hle : M.det.totalDegree ≤ ∑ idx : Fin s ⊕ Unit, ρ idx :=
    totalDegree_det_le_sum_row M ρ fun i j ↦ by
      cases i with
      | inl b =>
        cases j with
        | inl _ =>
          exact (MvPolynomial.totalDegree_pderiv_le _ _).trans ((Nat.sub_le _ _).trans (hdeg b))
        | inr _ =>
          exact (MvPolynomial.totalDegree_pderiv_le _ _).trans ((Nat.sub_le _ _).trans (hdeg b))
      | inr _ =>
        cases j <;> simp [M, ρ]
  simpa [borderedPoly, M, ρ] using hle

private lemma eval_borderedPoly_eq {d s : ℕ}
    (E : Fin s → MvPolynomial (Fin d) ℝ) (σ : Fin s ↪ Fin d) (c : Fin d → ℝ)
    (a : Fin (d - s)) {x : Fin d → ℝ}
    (hdet : eval x (minorJacobiPoly E σ).det ≠ 0) :
    eval x (borderedPoly E σ c a) =
      eval x (minorJacobiPoly E σ).det *
        (c (complEmb σ a) - polarPsi E σ x (c ∘ σ) (complEmb σ a)) := by
  let JPoly := minorJacobiPoly E σ
  let Jx : Matrix (Fin s) (Fin s) ℝ := (eval x).mapMatrix JPoly
  have hdet_eq : eval x JPoly.det = Jx.det := RingHom.map_det (eval x) JPoly
  have hJx_ne : Jx.det ≠ 0 := hdet_eq ▸ hdet
  let _ : Invertible Jx :=
    (Matrix.isUnit_iff_isUnit_det Jx |>.mpr (isUnit_iff_ne_zero.mpr hJx_ne)).invertible
  let B_col : Matrix (Fin s) Unit ℝ :=
    Matrix.of fun b _ ↦ eval x (pderiv (complEmb σ a) (E b))
  let C_row : Matrix Unit (Fin s) ℝ := Matrix.of fun _ b' ↦ c (σ b')
  let D_1 : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ c (complEmb σ a)
  have hmap : eval x (borderedPoly E σ c a) =
      (Matrix.fromBlocks Jx B_col C_row D_1).det := by
    dsimp only [borderedPoly]
    rw [RingHom.map_det]
    congr 1
    ext i j; cases i <;> cases j <;> simp [Jx, JPoly, minorJacobiPoly, B_col, C_row, D_1]
  rw [hmap, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, ← hdet_eq]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, D_1, Matrix.of_apply, sub_right_inj]
  rw [Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv]
  dsimp only [polarPsi, Function.comp_apply]
  have hadj_eq : ∀ b' b : Fin s, eval x (minorAdjugateEntry E σ b' b) = Jx.adjugate b' b :=
    fun b' b ↦ congrFun (congrFun (RingHom.map_adjugate (eval x) JPoly) b') b
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [hadj_eq, hdet_eq]
  simp [C_row, div_eq_inv_mul, mul_comm]

/-- Local smooth chart around `x₀` where the `σ`-minor is invertible. -/
private lemma exists_smooth_chart_at_minor {d s : ℕ} (hs : s ≤ d)
    (E : Fin s → MvPolynomial (Fin d) ℝ) (σ : Fin s ↪ Fin d) {x₀ : Fin d → ℝ}
    (hx₀_det : eval x₀ (minorJacobiPoly E σ).det ≠ 0) :
    ∃ (W_open : Set (Fin d → ℝ)) (V_chart : Set (Fin (d - s) → ℝ))
      (φ : (Fin (d - s) → ℝ) → (Fin d → ℝ)),
      IsOpen W_open ∧ x₀ ∈ W_open ∧
      (∀ x ∈ W_open, eval x (minorJacobiPoly E σ).det ≠ 0) ∧
      IsOpen V_chart ∧
      (∀ u ∈ V_chart, ContDiffAt ℝ ∞ φ u) ∧
      (∀ u ∈ V_chart, φ u ∈ TauCeti.affineZeroLocus E ∩ W_open ∧
        (fun a ↦ φ u (complEmb σ a)) = u) ∧
      ∀ x ∈ TauCeti.affineZeroLocus E ∩ W_open, ∃ u ∈ V_chart, φ u = x := by
  classical
  let JPoly := minorJacobiPoly E σ
  let τ := complEmb σ
  let Tgt := (Fin s ⊕ Fin (d - s)) → ℝ
  let F_map : (Fin d → ℝ) → Tgt := fun x ↦
    Sum.elim (fun b ↦ eval x (E b)) (fun a ↦ x (τ a))
  have hF_cd : ContDiff ℝ ∞ F_map := by
    refine contDiff_pi.mpr fun idx ↦ ?_
    cases idx with
    | inl b => exact contDiff_eval_mvPoly (E b)
    | inr a => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) (τ a)).contDiff
  let DF₀ : (Fin d → ℝ) →L[ℝ] Tgt := fderiv ℝ F_map x₀
  have hF_strict : HasStrictFDerivAt F_map DF₀ x₀ :=
    hF_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hDF₀_inj : Function.Injective DF₀ := by
    rw [injective_iff_map_eq_zero]
    intro dx hdx
    have hτ0 : ∀ a : Fin (d - s), dx (τ a) = 0 := fun a ↦ by
      have h1 := hasFDerivAt_apply_pi hF_strict.hasFDerivAt (Sum.inr a)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) (τ a)).hasFDerivAt
        (x := x₀)
      have hv := ContinuousLinearMap.ext_iff.mp (h1.unique h2) dx
      change DF₀ dx (Sum.inr a) = dx (τ a) at hv
      rw [← hv, hdx]; rfl
    have hE0 : ∀ b : Fin s, ∑ j : Fin d, eval x₀ (pderiv j (E b)) * dx j = 0 := fun b ↦ by
      have h1 := hasFDerivAt_apply_pi hF_strict.hasFDerivAt (Sum.inl b)
      have h2 := (E b).hasFDerivAt_eval x₀
      have hv := ContinuousLinearMap.ext_iff.mp (h1.unique h2) dx
      have h0 : DF₀ dx (Sum.inl b) = 0 := by rw [hdx]; rfl
      have hv' : DF₀ dx (Sum.inl b) = ∑ j : Fin d, eval x₀ (pderiv j (E b)) * dx j := by
        simpa [smul_eq_mul] using hv
      exact hv'.symm.trans h0
    let Jx₀ : Matrix (Fin s) (Fin s) ℝ := (eval x₀).mapMatrix JPoly
    have hJx₀_det : Jx₀.det ≠ 0 := (RingHom.map_det (eval x₀) JPoly) ▸ hx₀_det
    have hmul0 : Jx₀.mulVec (dx ∘ σ) = 0 := by
      ext b
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Jx₀, JPoly, minorJacobiPoly,
        RingHom.mapMatrix_apply, Function.comp_apply]
      rw [← hE0 b]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))]
      · exact Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
      · intro j _ hj_not
        rcases mem_range_or_complEmb σ j with ⟨b', rfl⟩ | ⟨a, rfl⟩
        · exact False.elim (hj_not (Finset.mem_image_of_mem σ (Finset.mem_univ b')))
        · rw [hτ0 a, mul_zero]
    have hσ0 : dx ∘ σ = 0 := by
      have hinv := Matrix.nonsing_inv_mul Jx₀ (isUnit_iff_ne_zero.mpr hJx₀_det)
      have := congrArg (Jx₀⁻¹.mulVec) hmul0
      simpa [Matrix.mulVec_mulVec, hinv] using this
    ext j
    rcases mem_range_or_complEmb σ j with ⟨b', rfl⟩ | ⟨a, rfl⟩
    · exact congrFun hσ0 b'
    · exact hτ0 a
  have hdim_eq : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ Tgt := by
    simp [Tgt, Fintype.card_sum, hs]
  have hbij : Function.Bijective DF₀.toLinearMap :=
    ⟨hDF₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hDF₀_inj⟩
  let eL : (Fin d → ℝ) ≃L[ℝ] Tgt :=
    (LinearEquiv.ofBijective DF₀.toLinearMap hbij).toContinuousLinearEquiv
  have heL : (eL : (Fin d → ℝ) →L[ℝ] Tgt) = DF₀ := ContinuousLinearMap.ext fun _ ↦ rfl
  have hse : HasStrictFDerivAt F_map (eL : (Fin d → ℝ) →L[ℝ] Tgt) x₀ := heL.symm ▸ hF_strict
  let oph := hse.toOpenPartialHomeomorph F_map
  have hcoe : (oph : (Fin d → ℝ) → Tgt) = F_map := hse.toOpenPartialHomeomorph_coe
  have hsrc₀ : x₀ ∈ oph.source := hse.mem_toOpenPartialHomeomorph_source
  let U_det : Set (Fin d → ℝ) := {x | eval x JPoly.det ≠ 0}
  have hU_det_open : IsOpen U_det :=
    isOpen_ne_fun (MvPolynomial.continuous_eval JPoly.det) continuous_const
  let W_open : Set (Fin d → ℝ) := oph.source ∩ U_det
  have hW_open : IsOpen W_open := oph.open_source.inter hU_det_open
  let emb0 : (Fin (d - s) → ℝ) → Tgt := fun u ↦ Sum.elim 0 u
  have hemb0_cd : ContDiff ℝ ∞ emb0 := by
    refine contDiff_pi.mpr fun idx ↦ ?_
    cases idx with
    | inl _ => exact contDiff_const
    | inr a =>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d - s) ↦ ℝ) a).contDiff
  let V_chart : Set (Fin (d - s) → ℝ) := emb0 ⁻¹' oph.target ∩ (oph.symm ∘ emb0) ⁻¹' W_open
  have hV_open : IsOpen V_chart :=
    ContinuousOn.isOpen_inter_preimage
      (oph.continuousOn_symm.comp hemb0_cd.continuous.continuousOn fun _ hu ↦ hu)
      (oph.open_target.preimage hemb0_cd.continuous) hW_open
  let φ : (Fin (d - s) → ℝ) → (Fin d → ℝ) := fun u ↦ oph.symm (emb0 u)
  refine ⟨W_open, V_chart, φ, hW_open, ⟨hsrc₀, hx₀_det⟩, fun _ hx ↦ hx.2, hV_open,
    fun u hu ↦ ?_, fun u hu ↦ ?_, fun x ⟨hxE, hxW⟩ ↦ ?_⟩
  · have hsymm_cd : ContDiffAt ℝ ∞ oph.symm (emb0 u) :=
      hse.contDiffAt_toOpenPartialHomeomorph_symm hu.1 hF_cd.contDiffAt
    exact hsymm_cd.comp u hemb0_cd.contDiffAt
  · have hright : F_map (φ u) = emb0 u := hcoe ▸ oph.right_inv hu.1
    refine ⟨⟨TauCeti.mem_affineZeroLocus.mpr fun b ↦ ?_, hu.2⟩, _root_.funext fun a ↦ ?_⟩
    · exact congrFun hright (Sum.inl b)
    · exact congrFun hright (Sum.inr a)
  · let u : Fin (d - s) → ℝ := fun a ↦ x (τ a)
    have hFx : oph x = emb0 u := by
      rw [hcoe]; ext idx; cases idx with
      | inl b => exact (TauCeti.mem_affineZeroLocus.mp hxE) b
      | inr a => rfl
    have hu_tgt : emb0 u ∈ oph.target := hFx ▸ oph.map_source hxW.1
    have hφu : φ u = x := by
      change oph.symm (emb0 u) = x
      rw [← hFx]; exact oph.left_inv hxW.1
    exact ⟨u, ⟨hu_tgt, by change φ u ∈ W_open; rwa [hφu]⟩, hφu⟩

/-- **Polar critical-point Bézout bound along regular real polynomial systems**: for `s ≤ d` and
`E : Fin s → MvPolynomial (Fin d) ℝ` with `(E b).totalDegree ≤ δ b`, for Lebesgue-almost-every
`c : Fin d → ℝ`, any finite set `Q : Finset (Fin d → ℝ)` of common zeros of `E` at which
`jacobiMatrixAt E q` is surjective and `c` lies in the row span of `jacobiMatrixAt E q` satisfies
`Q.card ≤ d ^ s * (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s)`. -/
theorem ae_finset_card_polar_le_of_surjective_jacobiMatrix {d s : ℕ} (hs : s ≤ d)
    (E : Fin s → MvPolynomial (Fin d) ℝ) (δ : Fin s → ℕ)
    (hdeg : ∀ b, (E b).totalDegree ≤ δ b) :
    ∀ᵐ c : Fin d → ℝ ∂volume,
      ∀ (Q : Finset (Fin d → ℝ)),
        (∀ q ∈ Q, (∀ b : Fin s, eval q (E b) = 0) ∧
          Function.Surjective (TauCeti.jacobiMatrixAt E q).mulVec ∧
          ∃ lam : Fin s → ℝ, ∀ j : Fin d, c j = ∑ b : Fin s, lam b * eval q (pderiv j (E b))) →
        Q.card ≤ d ^ s * (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s) := by
  classical
  let M_E := TauCeti.affineZeroLocus E
  let JPolyOf (σ : Fin s ↪ Fin d) := minorJacobiPoly E σ
  let Locus (σ : Fin s ↪ Fin d) : Set (Fin d → ℝ) := M_E ∩ {x | eval x (JPolyOf σ).det ≠ 0}
  have hchart_ex : ∀ (σ : Fin s ↪ Fin d) (x : Locus σ),
      ∃ (W_open : Set (Fin d → ℝ)) (V_chart : Set (Fin (d - s) → ℝ))
        (φ : (Fin (d - s) → ℝ) → (Fin d → ℝ)),
        IsOpen W_open ∧ x.val ∈ W_open ∧
        (∀ y ∈ W_open, eval y (JPolyOf σ).det ≠ 0) ∧
        IsOpen V_chart ∧
        (∀ u ∈ V_chart, ContDiffAt ℝ ∞ φ u) ∧
        (∀ u ∈ V_chart, φ u ∈ M_E ∩ W_open ∧
          (fun a ↦ φ u (complEmb σ a)) = u) ∧
        ∀ y ∈ M_E ∩ W_open, ∃ u ∈ V_chart, φ u = y :=
    fun σ x ↦ exists_smooth_chart_at_minor hs E σ x.property.2
  choose W_of V_of φ_of hspec using hchart_ex
  have hsubcover : ∀ σ : Fin s ↪ Fin d,
      ∃ T : Set (Locus σ), T.Countable ∧ Locus σ ⊆ ⋃ x ∈ T, W_of σ x := fun σ ↦
    (HereditarilyLindelofSpace.isLindelof (Locus σ)).elim_nhds_subcover'
      (fun x hx ↦ W_of σ ⟨x, hx⟩)
      (fun x hx ↦ (hspec σ ⟨x, hx⟩).1.mem_nhds (hspec σ ⟨x, hx⟩).2.1)
  choose T_cov hT_cnt hT_sub using hsubcover
  let ψ_loc (σ : Fin s ↪ Fin d) (x : Locus σ) :
      ((Fin (d - s) → ℝ) × (Fin s → ℝ)) → (Fin d → ℝ) :=
    fun uc ↦ polarPsi E σ (φ_of σ x uc.1) uc.2
  let BadChart (σ : Fin s ↪ Fin d) (x : Locus σ) : Set (Fin d → ℝ) :=
    ψ_loc σ x '' ((V_of σ x ×ˢ Set.univ) ∩
      {uc | ¬ Function.Surjective (fderiv ℝ (ψ_loc σ x) uc)})
  have hBadChart_null : ∀ (σ : Fin s ↪ Fin d) (x : Locus σ), volume (BadChart σ x) = 0 := by
    intro σ x
    obtain ⟨_, _, hW_det, _, hφ_cd, hφ_mem, _⟩ := hspec σ x
    refine TauCeti.addHaar_image_criticalPoints_eq_zero (n := ∞) volume (fun uc huc ↦ ?_) (by simp)
    have hφ_u : ContDiffAt ℝ ∞ (φ_of σ x) uc.1 := hφ_cd uc.1 huc.1
    have hφ_comp : ContDiffAt ℝ ∞ (fun y : (Fin (d - s) → ℝ) × (Fin s → ℝ) ↦ φ_of σ x y.1) uc :=
      hφ_u.comp uc contDiff_fst.contDiffAt
    have hdet_ne : eval (φ_of σ x uc.1) (JPolyOf σ).det ≠ 0 :=
      hW_det _ (hφ_mem uc.1 huc.1).1.2
    refine contDiffAt_pi.mpr fun j ↦ ContDiffAt.sum fun b _ ↦ ContDiffAt.mul ?_ ?_
    · refine ContDiffAt.sum fun b' _ ↦ ContDiffAt.mul ?_ ?_
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) b').contDiff.comp
          contDiff_snd).contDiffAt
      · exact ((contDiff_eval_mvPoly (minorAdjugateEntry E σ b' b)).contDiffAt.comp
          uc hφ_comp).div
          ((contDiff_eval_mvPoly (JPolyOf σ).det).contDiffAt.comp uc hφ_comp) hdet_ne
    · exact (contDiff_eval_mvPoly (pderiv j (E b))).contDiffAt.comp uc hφ_comp
  let BadAll : Set (Fin d → ℝ) :=
    ⋃ (σ : Fin s ↪ Fin d), ⋃ x ∈ T_cov σ, BadChart σ x
  have hBadAll_null : volume BadAll = 0 :=
    measure_iUnion_null fun σ ↦ (measure_biUnion_null_iff (hT_cnt σ)).mpr fun x _ ↦
      hBadChart_null σ x
  rw [ae_iff]
  refine measure_mono_null (fun c hc_not ↦ ?_) hBadAll_null
  push Not at hc_not
  obtain ⟨Q, hQ, hQ_gt⟩ := hc_not
  by_contra hc_good
  -- Bound `Q_σ := Q.filter (det J_σ ≠ 0)` for each `σ : Fin s ↪ Fin d`
  have hcard_each : ∀ σ : Fin s ↪ Fin d,
      (Q.filter fun q ↦ eval q (JPolyOf σ).det ≠ 0).card ≤
        (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s) := fun σ ↦ by
    let τ := complEmb σ
    let Sys : Fin d → MvPolynomial (Fin d) ℝ := fun i ↦
      if hi : i.val < s then E ⟨i.val, hi⟩
      else borderedPoly E σ c ⟨i.val - s, by omega⟩
    let δ_Sys : Fin d → ℕ := fun i ↦
      if hi : i.val < s then δ ⟨i.val, hi⟩ else ∑ b : Fin s, δ b
    have hSys_deg : ∀ i : Fin d, (Sys i).totalDegree ≤ δ_Sys i := fun i ↦ by
      dsimp only [Sys, δ_Sys]
      split_ifs with hi
      · exact hdeg ⟨i.val, hi⟩
      · exact totalDegree_borderedPoly_le E hdeg σ c ⟨i.val - s, by omega⟩
    have hprod_δ : (∏ i : Fin d, δ_Sys i) =
        (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s) := by
      let eSplit : Fin s ⊕ Fin (d - s) ≃ Fin d :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
      rw [← eSplit.prod_comp δ_Sys, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun b _ ↦ ?_
        have hval : (eSplit (Sum.inl b)).val = b.val := by simp [eSplit]
        simp [δ_Sys, hval, b.isLt]
      · have hconst : ∀ a : Fin (d - s), δ_Sys (eSplit (Sum.inr a)) = ∑ b : Fin s, δ b := fun a ↦ by
          have hval : (eSplit (Sum.inr a)).val = s + a.val := by simp [eSplit]
          have hnlt : ¬ (eSplit (Sum.inr a)).val < s := by omega
          simp [δ_Sys, hnlt]
        simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hprod_δ]
    refine finset_card_le_prod_of_jacobianDet_ne_zero Sys δ_Sys hSys_deg _ fun q hq_mem ↦ ?_
    obtain ⟨hqQ, hq_det⟩ := Finset.mem_filter.mp hq_mem
    obtain ⟨hqE, _, ⟨lam, hlam⟩⟩ := hQ q hqQ
    have hq_ME : q ∈ M_E := TauCeti.mem_affineZeroLocus.mpr hqE
    have hpsi_q : polarPsi E σ q (c ∘ σ) = c := polarPsi_eq_of_rowSpan E σ hq_det hlam
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [Sys]
      split_ifs with hi
      · exact hqE ⟨i.val, hi⟩
      · rw [eval_borderedPoly_eq E σ c _ hq_det, hpsi_q, sub_self, mul_zero]
    · -- Prove `det (jacobiMatrixAt Sys q) ≠ 0` via injectivity of `JSys.mulVecLin`
      have hq_loc : q ∈ Locus σ := ⟨hq_ME, hq_det⟩
      obtain ⟨x_cov, hx_T, hq_W⟩ := Set.mem_iUnion₂.mp (hT_sub σ hq_loc)
      obtain ⟨_, _, hW_det, hV_open, hφ_cd, hφ_mem, hφ_surj⟩ := hspec σ x_cov
      obtain ⟨u₀, hu₀_V, hφ_u₀⟩ := hφ_surj q ⟨hq_ME, hq_W⟩
      let c_σ : Fin s → ℝ := c ∘ σ
      have hsurj_psi : Function.Surjective (fderiv ℝ (ψ_loc σ x_cov) (u₀, c_σ)) := by
        by_contra hns
        apply hc_good
        refine Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion₂.mpr ⟨x_cov, hx_T, ?_⟩⟩
        refine ⟨(u₀, c_σ), ⟨⟨hu₀_V, trivial⟩, hns⟩, ?_⟩
        dsimp only [ψ_loc]
        rw [hφ_u₀]
        exact hpsi_q
      have hinj_psi : Function.Injective (fderiv ℝ (ψ_loc σ x_cov) (u₀, c_σ)) := by
        have hdim_psi : Module.finrank ℝ ((Fin (d - s) → ℝ) × (Fin s → ℝ)) =
            Module.finrank ℝ (Fin d → ℝ) := by
          simp [Module.finrank_prod, hs]
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_psi).mpr hsurj_psi
      let JSys : Matrix (Fin d) (Fin d) ℝ :=
        Matrix.of fun k l ↦ eval q (pderiv l (Sys k))
      suffices hinj_sys : Function.Injective JSys.mulVecLin by
        have hsurj_sys : Function.Surjective JSys.mulVecLin :=
          LinearMap.injective_iff_surjective.mp hinj_sys
        choose col_inv hcol_inv using fun j : Fin d ↦ hsurj_sys (Pi.single j (1 : ℝ))
        let B_inv : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun l j ↦ col_inv j l
        have hright_inv : JSys * B_inv = 1 := by
          ext k j
          have hk := congrFun (hcol_inv j) k
          change (JSys.mulVec (col_inv j)) k = (Pi.single j (1 : ℝ) : Fin d → ℝ) k at hk
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, B_inv, Matrix.one_apply,
            Pi.single_apply, eq_comm] using hk
        exact Matrix.det_ne_zero_of_right_inverse hright_inv
      rw [injective_iff_map_eq_zero]
      intro dx hdx
      have hdx_k : ∀ k : Fin d, fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (Sys k)) q dx = 0 := fun k ↦ by
        rw [((Sys k).hasFDerivAt_eval q).fderiv]
        have hk := congrFun hdx k
        simpa [JSys, Matrix.mulVec, dotProduct, smul_eq_mul] using hk
      let du : Fin (d - s) → ℝ := dx ∘ τ
      have hφ_diff : DifferentiableAt ℝ (φ_of σ x_cov) u₀ :=
        (hφ_cd u₀ hu₀_V).differentiableAt (by simp)
      let dx' : Fin d → ℝ := fderiv ℝ (φ_of σ x_cov) u₀ du
      have hdx_eq_dx' : dx = dx' := by
        have hτ_eq : ∀ a : Fin (d - s), dx' (τ a) = du a := fun a ↦ by
          have hloc_τ : (fun u ↦ φ_of σ x_cov u (τ a)) =ᶠ[𝓝 u₀] fun u ↦ u a :=
            Filter.eventually_of_mem (hV_open.mem_nhds hu₀_V) fun u hu ↦
              congrFun (hφ_mem u hu).2 a
          have hd1 := hasFDerivAt_apply_pi hφ_diff.hasFDerivAt (τ a)
          have hd2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d - s) ↦ ℝ) a)
            |>.hasFDerivAt (x := u₀)).congr_of_eventuallyEq hloc_τ
          exact ContinuousLinearMap.ext_iff.mp (hd1.unique hd2) du
        have hE_dx' : ∀ b : Fin s,
            fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (E b)) q dx' = 0 := fun b ↦ by
          have hloc_E : (fun u ↦ eval (φ_of σ x_cov u) (E b)) =ᶠ[𝓝 u₀] fun _ ↦ 0 :=
            Filter.eventually_of_mem (hV_open.mem_nhds hu₀_V) fun u hu ↦
              (TauCeti.mem_affineZeroLocus.mp (hφ_mem u hu).1.1) b
          have hev_u₀ : HasFDerivAt (fun y : Fin d → ℝ ↦ eval y (E b))
              (fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (E b)) q) (φ_of σ x_cov u₀) := by
            rw [hφ_u₀]
            exact ((contDiff_eval_mvPoly (E b)).differentiable (by simp) q).hasFDerivAt
          have hd_comp : HasFDerivAt (fun u ↦ eval (φ_of σ x_cov u) (E b))
              ((fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (E b)) q).comp
                (fderiv ℝ (φ_of σ x_cov) u₀)) u₀ :=
            hev_u₀.comp u₀ hφ_diff.hasFDerivAt
          have hd0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u₀).congr_of_eventuallyEq hloc_E
          have hv := ContinuousLinearMap.ext_iff.mp (hd_comp.unique hd0) du
          simpa [dx'] using hv
        have hE_diff : ∀ b : Fin s,
            ∑ j : Fin d, eval q (pderiv j (E b)) * (dx j - dx' j) = 0 := fun b ↦ by
          have heq_b : Sys ⟨b.val, b.isLt.trans_le hs⟩ = E b := by simp [Sys, b.isLt]
          have hdx_Eb : fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (E b)) q dx = 0 :=
            heq_b ▸ hdx_k ⟨b.val, b.isLt.trans_le hs⟩
          have hsub : fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (E b)) q (dx - dx') = 0 := by
            rw [map_sub, hdx_Eb, hE_dx' b, sub_zero]
          rw [((E b).hasFDerivAt_eval q).fderiv] at hsub
          simpa [smul_eq_mul] using hsub
        let Jq : Matrix (Fin s) (Fin s) ℝ := (eval q).mapMatrix (JPolyOf σ)
        have hJq_det : Jq.det ≠ 0 := (RingHom.map_det (eval q) (JPolyOf σ)) ▸ hq_det
        have hmul0 : Jq.mulVec ((dx - dx') ∘ σ) = 0 := by
          ext b
          simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Jq, JPolyOf, minorJacobiPoly,
            RingHom.mapMatrix_apply, Function.comp_apply, Pi.sub_apply]
          rw [← hE_diff b]; symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))]
          · exact Finset.sum_image fun _ _ _ _ h ↦ σ.injective h
          · intro j _ hj_not
            rcases mem_range_or_complEmb σ j with ⟨b', rfl⟩ | ⟨a, rfl⟩
            · exact False.elim (hj_not (Finset.mem_image_of_mem σ (Finset.mem_univ b')))
            · have hsub0 : dx (τ a) - dx' (τ a) = 0 := by
                rw [hτ_eq a]
                exact sub_self _
              exact mul_eq_zero_of_right _ hsub0
        have hσ0 : (dx - dx') ∘ σ = 0 := by
          have hinv := Matrix.nonsing_inv_mul Jq (isUnit_iff_ne_zero.mpr hJq_det)
          have := congrArg (Jq⁻¹.mulVec) hmul0
          simpa [Matrix.mulVec_mulVec, hinv] using this
        ext j
        rcases mem_range_or_complEmb σ j with ⟨b', rfl⟩ | ⟨a, rfl⟩
        · exact sub_eq_zero.mp (congrFun hσ0 b')
        · exact (hτ_eq a).symm
      -- Show `fderiv ℝ (ψ_loc σ x_cov) (u₀, c_σ) (du, 0) = 0`
      have hpsi_cd : ContDiffAt ℝ ∞ (ψ_loc σ x_cov) (u₀, c_σ) := by
        have hφ_comp : ContDiffAt ℝ ∞
            (fun y : (Fin (d - s) → ℝ) × (Fin s → ℝ) ↦ φ_of σ x_cov y.1) (u₀, c_σ) :=
          (hφ_cd u₀ hu₀_V).comp (u₀, c_σ) contDiff_fst.contDiffAt
        have hdet_u₀ : eval (φ_of σ x_cov u₀) (JPolyOf σ).det ≠ 0 := by
          rw [hφ_u₀]; exact hq_det
        refine contDiffAt_pi.mpr fun j ↦ ContDiffAt.sum fun b _ ↦ ContDiffAt.mul ?_ ?_
        · refine ContDiffAt.sum fun b' _ ↦ ContDiffAt.mul ?_ ?_
          · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) b').contDiff.comp
              contDiff_snd).contDiffAt
          · exact ((contDiff_eval_mvPoly (minorAdjugateEntry E σ b' b)).contDiffAt.comp
              (u₀, c_σ) hφ_comp).div
              ((contDiff_eval_mvPoly (JPolyOf σ).det).contDiffAt.comp (u₀, c_σ) hφ_comp) hdet_u₀
        · exact (contDiff_eval_mvPoly (pderiv j (E b))).contDiffAt.comp (u₀, c_σ) hφ_comp
      have hpsi_diff : DifferentiableAt ℝ (ψ_loc σ x_cov) (u₀, c_σ) :=
        hpsi_cd.differentiableAt (by simp)
      let inlU : (Fin (d - s) → ℝ) →L[ℝ] (Fin (d - s) → ℝ) × (Fin s → ℝ) :=
        (ContinuousLinearMap.id ℝ (Fin (d - s) → ℝ)).prod 0
      have hd_slice : HasFDerivAt (fun u ↦ ψ_loc σ x_cov (u, c_σ))
          ((fderiv ℝ (ψ_loc σ x_cov) (u₀, c_σ)).comp inlU) u₀ := by
        have hinl : HasFDerivAt (fun u : Fin (d - s) → ℝ ↦ (u, c_σ)) inlU u₀ :=
          (hasFDerivAt_id (𝕜 := ℝ) u₀).prodMk (hasFDerivAt_const c_σ u₀)
        exact hpsi_diff.hasFDerivAt.comp u₀ hinl
      have hdu0_all : fderiv ℝ (ψ_loc σ x_cov) (u₀, c_σ) (du, 0) = 0 := by
        ext j
        simp only [Pi.zero_apply]
        rcases mem_range_or_complEmb σ j with ⟨b, rfl⟩ | ⟨a, rfl⟩
        · have hloc_b : (fun u ↦ ψ_loc σ x_cov (u, c_σ) (σ b)) =ᶠ[𝓝 u₀] fun _ ↦ c_σ b :=
            Filter.eventually_of_mem (hV_open.mem_nhds hu₀_V) fun u hu ↦
              polarPsi_apply_sigma E σ (hW_det _ (hφ_mem u hu).1.2) c_σ b
          have hd1 := hasFDerivAt_apply_pi hd_slice (σ b)
          have hd2 := (hasFDerivAt_const (𝕜 := ℝ) (c_σ b) u₀).congr_of_eventuallyEq hloc_b
          have hv := ContinuousLinearMap.ext_iff.mp (hd1.unique hd2) du
          simpa [inlU] using hv
        · let k_a : Fin d := ⟨s + a.val, by omega⟩
          have hSys_ka : Sys k_a = borderedPoly E σ c a := by
            have hnlt : ¬ k_a.val < s := by dsimp [k_a]; omega
            simp [Sys, k_a, hnlt]
          have hd_bord_dx' : fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (borderedPoly E σ c a))
              q dx' = 0 := by
            rw [← hdx_eq_dx', ← hSys_ka]; exact hdx_k k_a
          have hev_b_u₀ : HasFDerivAt (fun y : Fin d → ℝ ↦ eval y (borderedPoly E σ c a))
              (fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (borderedPoly E σ c a)) q)
              (φ_of σ x_cov u₀) := by
            rw [hφ_u₀]
            exact ((contDiff_eval_mvPoly (borderedPoly E σ c a)).differentiable
              (by simp) q).hasFDerivAt
          have hd_bord_comp : HasFDerivAt
              (fun u ↦ eval (φ_of σ x_cov u) (borderedPoly E σ c a))
              ((fderiv ℝ (fun y : Fin d → ℝ ↦ eval y (borderedPoly E σ c a)) q).comp
                (fderiv ℝ (φ_of σ x_cov) u₀)) u₀ :=
            hev_b_u₀.comp u₀ hφ_diff.hasFDerivAt
          have hdet_diff : DifferentiableAt ℝ
              (fun u ↦ eval (φ_of σ x_cov u) (JPolyOf σ).det) u₀ := by
            have hcd : ContDiffAt ℝ ∞ (fun u ↦ eval (φ_of σ x_cov u) (JPolyOf σ).det) u₀ :=
              (contDiff_eval_mvPoly (JPolyOf σ).det).contDiffAt.comp u₀ (hφ_cd u₀ hu₀_V)
            exact hcd.differentiableAt (by simp)
          have hd_sub := (hasFDerivAt_const (c (τ a)) u₀).sub (hasFDerivAt_apply_pi hd_slice (τ a))
          have hd_prod := (hdet_diff.hasFDerivAt.mul hd_sub).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hV_open.mem_nhds hu₀_V) fun u hu ↦
              eval_borderedPoly_eq E σ c a (hW_det _ (hφ_mem u hu).1.2))
          have hv := ContinuousLinearMap.ext_iff.mp (hd_bord_comp.unique hd_prod) du
          have hzero_at_u₀ : c (τ a) - ψ_loc σ x_cov (u₀, c_σ) (τ a) = 0 := by
            dsimp [ψ_loc]; rw [hφ_u₀, hpsi_q, sub_self]
          simp only [ContinuousLinearMap.comp_apply, Pi.sub_apply, zero_sub, smul_neg, hzero_at_u₀,
            zero_smul, add_zero, inlU, hφ_u₀] at hv
          change fderiv ℝ (fun y ↦ eval y (borderedPoly E σ c a)) q dx' =
            -(eval q (JPolyOf σ).det *
              (fderiv ℝ (ψ_loc σ x_cov) (u₀, c_σ) (du, 0)) (τ a)) at hv
          rw [hd_bord_dx', eq_comm, neg_eq_zero, mul_eq_zero] at hv
          exact hv.resolve_left hq_det
      have hdu0 : (du, (0 : Fin s → ℝ)) = 0 :=
        hinj_psi (hdu0_all.trans (map_zero _).symm)
      have hdu_eq : du = 0 := congrArg Prod.fst hdu0
      rw [hdx_eq_dx']; dsimp [dx']; rw [hdu_eq, map_zero]
  -- Cover `Q` by `Q_σ` over all `σ : Fin s ↪ Fin d`
  have hQ_sub : Q ⊆ Finset.univ.biUnion
      (fun σ : Fin s ↪ Fin d ↦ Q.filter fun q ↦ eval q (JPolyOf σ).det ≠ 0) := by
    intro q hq
    obtain ⟨_, hsurj_q, _⟩ := hQ q hq
    obtain ⟨σ, hσ_det⟩ := exists_col_minor_det_ne_zero hs (TauCeti.jacobiMatrixAt E q) hsurj_q
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
    have hdet_eq_q : eval q (JPolyOf σ).det =
        (Matrix.of fun b b' ↦ TauCeti.jacobiMatrixAt E q b (σ b')).det := by
      rw [RingHom.map_det]
      congr 1
      ext b b'
      simp [JPolyOf, minorJacobiPoly, TauCeti.jacobiMatrixAt_apply]
    exact hdet_eq_q.symm ▸ hσ_det
  have hcard_emb : Fintype.card (Fin s ↪ Fin d) ≤ d ^ s := by
    calc Fintype.card (Fin s ↪ Fin d)
        ≤ Fintype.card (Fin s → Fin d) :=
          Fintype.card_le_of_injective _ DFunLike.coe_injective
      _ = d ^ s := by simp
  have hQ_le : Q.card ≤ d ^ s * (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s) := by
    calc Q.card
        ≤ (Finset.univ.biUnion
            fun σ : Fin s ↪ Fin d ↦ Q.filter fun q ↦ eval q (JPolyOf σ).det ≠ 0).card :=
          Finset.card_le_card hQ_sub
      _ ≤ ∑ σ : Fin s ↪ Fin d, (Q.filter fun q ↦ eval q (JPolyOf σ).det ≠ 0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin s ↪ Fin d, (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s) :=
          Finset.sum_le_sum fun σ _ ↦ hcard_each σ
      _ = Fintype.card (Fin s ↪ Fin d) * ((∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ d ^ s * ((∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s)) :=
          Nat.mul_le_mul_right _ hcard_emb
      _ = d ^ s * (∏ b : Fin s, δ b) * (∑ b : Fin s, δ b) ^ (d - s) :=
          (Nat.mul_assoc _ _ _).symm
  exact not_lt_of_ge hQ_le hQ_gt

/-- One-dimensional specialization (`d = 1`, `s = 1`): any finite set of nondegenerate zeros of a
univariate polynomial `p : MvPolynomial (Fin 1) ℝ` of total degree at most `D` has cardinality at
most `D`. -/
theorem finset_card_polar_hypersurface_fin_one {D : ℕ}
    (p : MvPolynomial (Fin 1) ℝ) (hp : p.totalDegree ≤ D) (S : Finset (Fin 1 → ℝ))
    (hS : ∀ x ∈ S, eval x p = 0 ∧ eval x (pderiv 0 p) ≠ 0) :
    S.card ≤ D := by
  have hle := finset_card_le_prod_of_jacobianDet_ne_zero (fun _ : Fin 1 ↦ p) (fun _ ↦ D)
    (fun _ ↦ hp) S fun x hx ↦
      ⟨fun _ ↦ (hS x hx).1, by rw [Matrix.det_unique]; exact (hS x hx).2⟩
  simpa using hle

end PolarBezout

end MvPolynomial
