/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Basic

import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBezout
import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.RingTheory.Localization.Away.Quotient
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.Smooth.KrullDimension
import TauCeti.Topology.ConnectedComponents

/-!
# The Milnor–Thom Connected-Component Bound for Real Hypersurface Complements

This module proves the Milnor–Thom upper bound on the number of connected components of the
positivity set and zero-locus complement of a real multivariate polynomial
`P : MvPolynomial (Fin d) ℝ` of total degree at most `D`:

- `Finite (ConnectedComponents {x : Fin d → ℝ | 0 < eval x P}) ∧
    Nat.card (ConnectedComponents {x : Fin d → ℝ | 0 < eval x P}) ≤ (D + 2) ^ d`
- `Finite (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ∧
    Nat.card (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ≤ 2 * (D + 2) ^ d`
- `Finite (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ∧
    Nat.card (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ≤ 2 * 3 ^ d * D ^ d` (for `1 ≤ D`)

The proof combines:
1. **Exact affine Bézout bound**: for a square polynomial system
   `G : Fin d → MvPolynomial (Fin d) ℝ` of degree at most `D'`, any finite set of common zeros
   with nonvanishing `d × d` Jacobian determinant embeds into the minimal primes of the smooth
   localization quotient and hence has cardinality at most `D' ^ d`
   (`finset_card_le_of_jacobianDet_ne_zero`).
2. **Boundary-damped perturbation and Sard's theorem**: for `d ≥ 1`, enclosing one witness from
   each component of `{0 < eval · P}` inside a large open ball `{∑ xᵢ² < R²}` and multiplying
   `P` by `R² - ∑ xᵢ²` yields a polynomial `H` of degree `≤ D + 2` that vanishes on the frontiers
   of bounded components `V_c`. Applying Sard's theorem to `H` and to the normalized gradient map
   `Ψ(x) = (H(x), ∂₁H/∂₀H, ..., ∂ₘH/∂₀H)` yields a regular value `(ε, v)` such that maximizing
   the linear functional `x₀ + ∑ vⱼ x_{j+1}` on `closure (V_c) ∩ {ε ≤ H}` produces one
   nondegenerate solution per component of the square degree-`(D + 2)` system
   `(H - ε, ∂₁H - v₁ ∂₀H, ..., ∂ₘH - vₘ ∂₀H)`.

## Main declarations

- `PaperLib.MvPolynomial.finset_card_le_of_jacobianDet_ne_zero`: Bézout bound for nondegenerate
  square real polynomial systems.
- `PaperLib.MvPolynomial.finite_connectedComponents_eval_pos`,
  `PaperLib.MvPolynomial.finite_connectedComponents_eval_ne_zero`: finiteness of the connected
  components of `{x : Fin d → ℝ | 0 < eval x P}` and `{x : Fin d → ℝ | eval x P ≠ 0}`.
- `PaperLib.MvPolynomial.card_connectedComponents_eval_pos_le`: finiteness and `(D + 2) ^ d`
  bound for `{x : Fin d → ℝ | 0 < eval x P}`.
- `PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_le`,
  `PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_le_three_pow`: finiteness and
  `2 * (D + 2) ^ d` / `2 * 3 ^ d * D ^ d` bounds for `{x : Fin d → ℝ | eval x P ≠ 0}`.
- `PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_circle_fin_two`,
  `PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_circle_fin_two_le`,
  `PaperLib.MvPolynomial.card_connectedComponents_eval_ne_zero_linear_fin_one`,
  `PaperLib.MvPolynomial.card_connectedComponents_eval_pos_linear_fin_one`: concrete witnesses.

## References

- J. Milnor (1964), *On the Betti numbers of real varieties*, Proceedings of the American
  Mathematical Society 15, 275–280, `doi:10.1090/s0002-9939-1964-0161339-9`.
- S. Basu, R. Pollack, and M.-F. Roy (2006), *Algorithms in Real Algebraic Geometry*, Springer,
  `doi:10.1007/3-540-33099-2`.
- J. Bochnak, M. Coste, and M.-F. Roy (1998), *Real Algebraic Geometry*, Springer,
  `doi:10.1007/978-3-662-03718-8`.
- L. Guth (2016), *Polynomial Methods in Combinatorics*, American Mathematical Society,
  `doi:10.1090/ulect/064`.
* Conrad Crowley, Marco Vitturi, *A conditional bound on sphere tangencies in all dimensions*,
  arXiv:2301.06414 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff

namespace PaperLib.MvPolynomial

/-! ### 1. Exact Affine Bézout Bound for Nondegenerate Square Systems -/

section SquareBezout

/-- Over a field `K`, if an `M × M` matrix `A` has nonzero determinant, then for every `s ≤ M`,
its first `s` rows admit an invertible `s × s` minor. -/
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
      ((B.finrank_range_mulVecLin.trans hrank).trans (Module.finrank_fin_fun K).symm)
  have hspan_cols : Submodule.span K (Set.range (fun c : Fin M ↦ B.col c)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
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
      funext fun i ↦ funext fun j ↦ congrFun (hf i) j) ▸ hI_li.comp eI eI.injective
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_cols)).ne_zero

/-- If `G : Fin M → MvPolynomial (Fin M) ℝ` has Jacobian determinant `u`, then for every
`s : Fin (M + 1)` the quotient of `Localization.Away u` by the first `s` equations has Krull
dimension at most `M - s`. -/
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
  let _ : Algebra S (L ⧸ IL) := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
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

/-- **Bézout bound for nondegenerate square real polynomial systems**: if
`G : Fin d → MvPolynomial (Fin d) ℝ` has each component of total degree at most `D'`, and
`S : Finset (Fin d → ℝ)` satisfies `(∀ k, eval x (G k) = 0)` and nonzero Jacobian determinant at
every `x ∈ S`, then `S.card ≤ D' ^ d`. -/
theorem finset_card_le_of_jacobianDet_ne_zero {d D' : ℕ}
    (G : Fin d → MvPolynomial (Fin d) ℝ) (hdeg : ∀ k, (G k).totalDegree ≤ D')
    (S : Finset (Fin d → ℝ))
    (hS : ∀ x ∈ S, (∀ k, eval x (G k) = 0) ∧
      (Matrix.of fun k l ↦ eval x (pderiv l (G k))).det ≠ 0) :
    S.card ≤ D' ^ d := by
  classical
  let u : MvPolynomial (Fin d) ℝ := (Matrix.of fun k l ↦ pderiv l (G k)).det
  let R := MvPolynomial (Fin d) ℝ
  let L := Localization.Away u
  let IL : Ideal L := Ideal.span (Set.range fun k : Fin d ↦ algebraMap R L (G k))
  let A := L ⧸ IL
  have hdim_all := ringKrullDim_localizationAway_quotient_le_of_jacobianDet G
  have hbezout : Nat.card (minimalPrimes A) ≤ D' ^ d := by
    simpa using AlgebraicGeometry.Parahoric.card_minimalPrimes_le_bezout (M := d) (t := d)
      le_rfl u G (fun _ ↦ D') hdeg hdim_all
  have hdimA : ringKrullDim A ≤ (0 : WithBot ℕ∞) := by
    have hlast := hdim_all (Fin.last d)
    simpa only [Fin.val_last, Nat.sub_self, Nat.cast_zero] using hlast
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
  have hφ_inj : Function.Injective φ := fun x₁ x₂ hEq ↦ Subtype.ext (funext fun r ↦ by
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

end SquareBezout

/-! ### 2. Perturbation, Optimization, and Positivity Component Bound -/

section PositivityBound

/-- Every semialgebraic subset of `Fin d → ℝ` has finitely many connected components. -/
private lemma finite_connectedComponents_of_isSemialgebraic {d : ℕ} {s : Set (Fin d → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : Finite (ConnectedComponents s) := by
  let j : ConnectedComponents s → Set (Fin d → ℝ) :=
    fun C ↦ connectedComponentIn s (Quotient.out C).val
  have hj : Function.Injective j := fun C D hCD ↦ by
    have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out C).property (Quotient.out D).property).2 hCD
    exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
  exact (Set.finite_range_iff hj).mp <| hs.finite_image_connectedComponentIn.subset <| by
    rintro _ ⟨C, rfl⟩; exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩

/-- The positivity set `{x : Fin d → ℝ | 0 < eval x P}` of any real multivariate polynomial
`P : MvPolynomial (Fin d) ℝ` has finitely many connected components. -/
theorem finite_connectedComponents_eval_pos {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Finite (ConnectedComponents {x : Fin d → ℝ | 0 < eval x P}) :=
  finite_connectedComponents_of_isSemialgebraic (TauCeti.isSemialgebraic_eval_pos P)

/-- The hypersurface complement `{x : Fin d → ℝ | eval x P ≠ 0}` of any real multivariate
polynomial `P : MvPolynomial (Fin d) ℝ` has finitely many connected components. -/
theorem finite_connectedComponents_eval_ne_zero {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Finite (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) :=
  finite_connectedComponents_of_isSemialgebraic (TauCeti.isSemialgebraic_eval_ne_zero P)

/-- Normalized gradient map `Ψ(x) = Fin.cons (H(x)) (j ↦ ∂_{j+1} H(x) / ∂₀ H(x))`. -/
private noncomputable def normalizedGradMap {m : ℕ} (H : MvPolynomial (Fin (m + 1)) ℝ)
    (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (eval x H) (fun j : Fin m ↦ eval x (pderiv j.succ H) / eval x (pderiv 0 H))

/-- Fréchet differentiability of `normalizedGradMap H` on `{x | eval x (pderiv 0 H) ≠ 0}`
and its explicit derivative in terms of `G = Fin.cons (H - C ε) (j ↦ ∂_{j+1} H - vⱼ ∂₀ H)`. -/
private lemma hasFDerivAt_normalizedGradMap {m : ℕ} (H : MvPolynomial (Fin (m + 1)) ℝ)
    {x : Fin (m + 1) → ℝ} (hx0 : eval x (pderiv 0 H) ≠ 0) :
    DifferentiableAt ℝ (normalizedGradMap H) x ∧
      (∀ (ε : ℝ) (v : Fin m → ℝ), normalizedGradMap H x = Fin.cons ε v →
        ∀ w : Fin (m + 1) → ℝ,
          let G : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
            Fin.cons (H - C ε) (fun j ↦ pderiv j.succ H - C (v j) * pderiv 0 H)
          fderiv ℝ (normalizedGradMap H) x w 0 =
            ∑ l : Fin (m + 1), eval x (pderiv l (G 0)) * w l ∧
          ∀ j : Fin m, fderiv ℝ (normalizedGradMap H) x w j.succ =
            (∑ l : Fin (m + 1), eval x (pderiv l (G j.succ)) * w l) / eval x (pderiv 0 H)) := by
  let Dh : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ l : Fin (m + 1), eval x (pderiv l H) •
      (ContinuousLinearMap.proj l : (Fin (m + 1) → ℝ) →L[ℝ] ℝ)
  let g : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ eval y (pderiv 0 H)
  let Dg : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ l : Fin (m + 1), eval x (pderiv l (pderiv 0 H)) •
      (ContinuousLinearMap.proj l : (Fin (m + 1) → ℝ) →L[ℝ] ℝ)
  have hinv_g : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp Dg) x :=
    (hasFDerivAt_inv hx0).comp x ((pderiv 0 H).hasFDerivAt_eval x)
  let Df : Fin m → (Fin (m + 1) → ℝ) →L[ℝ] ℝ := fun j ↦
    ∑ l : Fin (m + 1), eval x (pderiv l (pderiv j.succ H)) •
      (ContinuousLinearMap.proj l : (Fin (m + 1) → ℝ) →L[ℝ] ℝ)
  let Dq : Fin m → (Fin (m + 1) → ℝ) →L[ℝ] ℝ := fun j ↦
    eval x (pderiv j.succ H) • ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp Dg) +
      (g x)⁻¹ • Df j
  have hPsi : HasFDerivAt (normalizedGradMap H)
      (ContinuousLinearMap.pi (Fin.cons Dh Dq)) x := by
    refine hasFDerivAt_pi.mpr fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k
    · simpa [normalizedGradMap] using H.hasFDerivAt_eval x
    · simpa [normalizedGradMap, div_eq_mul_inv] using
        ((pderiv j.succ H).hasFDerivAt_eval x).fun_mul hinv_g
  refine ⟨hPsi.differentiableAt, fun ε v hEq w ↦ ?_⟩
  dsimp only; rw [hPsi.fderiv]
  refine ⟨by simp [Dh], fun j ↦ ?_⟩
  have hvj : eval x (pderiv j.succ H) = v j * g x := by
    have h2 := congrFun hEq j.succ
    simp only [normalizedGradMap, Fin.cons_succ] at h2
    exact (div_eq_iff hx0).mp h2
  have hsum_eq :
      ∑ l : Fin (m + 1), eval x (pderiv l (pderiv j.succ H - C (v j) * pderiv 0 H)) * w l =
        Df j w - v j * Dg w := by
    have hG_pd : ∀ l : Fin (m + 1),
        eval x (pderiv l (pderiv j.succ H - C (v j) * pderiv 0 H)) =
          eval x (pderiv l (pderiv j.succ H)) - v j * eval x (pderiv l (pderiv 0 H)) :=
      fun l ↦ by simp [Derivation.leibniz]
    simp_rw [hG_pd, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp [Df]
    · simp only [Dg, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
  change (Dq j) w = (∑ l, eval x (pderiv l (pderiv j.succ H - C (v j) * pderiv 0 H)) * w l) / g x
  rw [hsum_eq]
  simp only [Dq, add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hvj]
  have hgx : g x ≠ 0 := hx0; field_simp [hgx]; ring

/-- Sard's theorem selects a regular value `(ε, v)` with `ε ∈ Ioo 0 η` for both `H` and
`normalizedGradMap H` on `{x | eval x (pderiv 0 H) ≠ 0}`. -/
private lemma exists_regular_level_and_slope {m : ℕ} (H : MvPolynomial (Fin (m + 1)) ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (v : Fin m → ℝ),
      0 < ε ∧ ε < η ∧
      (∀ x : Fin (m + 1) → ℝ, eval x H = ε →
        Function.Surjective (fderiv ℝ (fun y ↦ eval y H) x)) ∧
      (∀ x : Fin (m + 1) → ℝ, eval x (pderiv 0 H) ≠ 0 →
        normalizedGradMap H x = Fin.cons ε v →
          Function.Surjective (fderiv ℝ (normalizedGradMap H) x)) := by
  let W : Set (Fin (m + 1) → ℝ) := {x | eval x (pderiv 0 H) ≠ 0}
  let Bad₁ : Set ℝ :=
    {ε | ¬ ∀ x : Fin (m + 1) → ℝ, eval x H = ε →
      Function.Surjective (fderiv ℝ (fun y ↦ eval y H) x)}
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞ω) (fun y : Fin (m + 1) → ℝ ↦ eval y H) := by
    have hfam : ContDiff ℝ (⊤ : ℕ∞ω) (fun y : Fin (m + 1) → ℝ ↦ fun _ : Unit ↦ eval y H) :=
      (TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ H)).contDiff.of_le le_top
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.comp hfam
  have hBad₁ : volume Bad₁ = 0 :=
    ae_iff.mp (hH_smooth.ae_forall_surjective_fderiv volume (by simp))
  let Bad₂ : Set (Fin (m + 1) → ℝ) :=
    normalizedGradMap H '' (W ∩ {x | ¬ Function.Surjective (fderiv ℝ (normalizedGradMap H) x)})
  have hBad₂ : volume Bad₂ = 0 :=
    TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin volume rfl
      (fun x hx ↦ (hasFDerivAt_normalizedGradMap H hx.1).1.hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx ↦ hx.2)
  let Bad₁' : Set (Fin (m + 1) → ℝ) := Set.univ.pi (Fin.cons Bad₁ fun _ ↦ Set.univ)
  have hBad : volume (Bad₁' ∪ Bad₂) = 0 := by
    refine measure_union_null ?_ hBad₂
    rw [volume_pi_pi, Fin.prod_univ_succ]; simp [hBad₁]
  let Box : Set (Fin (m + 1) → ℝ) := Set.univ.pi (Fin.cons (Set.Ioo 0 η) fun _ ↦ Set.univ)
  have hBox_pos : volume Box ≠ 0 := by
    rw [volume_pi_pi, Fin.prod_univ_succ, Fin.cons_zero]
    refine mul_ne_zero (by rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hη).ne')
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    rw [Fin.cons_succ]; exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty
  have hne : (Box ∩ (Bad₁' ∪ Bad₂)ᶜ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hBox_pos (measure_mono_null (fun y hy ↦ by_contra fun hnot ↦
      Set.notMem_empty y (h ▸ ⟨hy, hnot⟩)) hBad)
  obtain ⟨y, hy_Box, hy_notBad⟩ := hne
  have hy0 : y 0 ∈ Set.Ioo 0 η := by simpa using hy_Box 0 (Set.mem_univ 0)
  refine ⟨y 0, fun j ↦ y j.succ, hy0.1, hy0.2, ?_, ?_⟩
  · by_contra hnot; apply hy_notBad
    refine Or.inl fun i _ ↦ Fin.cases ?_ (fun _ ↦ Set.mem_univ _) i
    simpa [Bad₁] using hnot
  · intro x hxW hxPsi; by_contra hnotSurj
    exact hy_notBad (Or.inr ⟨x, ⟨hxW, hnotSurj⟩,
      hxPsi.trans (funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k)⟩)

/-- At a maximizer `q` of `L(x) = x₀ + ∑ vⱼ x_{j+1}` on `K = closure V ∩ {ε ≤ eval · H}` with
`q ∈ V` and `ε` a regular value of `H`, we have `eval q H = ε`, `eval q (pderiv 0 H) ≠ 0`, and
`normalizedGradMap H q = Fin.cons ε v`. -/
private lemma critical_slope_at_max {m : ℕ} (H : MvPolynomial (Fin (m + 1)) ℝ)
    {V : Set (Fin (m + 1) → ℝ)} (hV_open : IsOpen V) {ε : ℝ} {v : Fin m → ℝ}
    (hregH : ∀ x : Fin (m + 1) → ℝ, eval x H = ε →
      Function.Surjective (fderiv ℝ (fun y ↦ eval y H) x))
    (L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ)
    (hL_def : L = ContinuousLinearMap.proj 0 + ∑ j : Fin m, v j • ContinuousLinearMap.proj j.succ)
    {q : Fin (m + 1) → ℝ} (hq_V : q ∈ V) (hq_ge : ε ≤ eval q H)
    (hq_max : IsMaxOn L (closure V ∩ {x | ε ≤ eval x H}) q) :
    eval q H = ε ∧ eval q (pderiv 0 H) ≠ 0 ∧ normalizedGradMap H q = Fin.cons ε v := by
  let e₀ : Fin (m + 1) → ℝ := Pi.single 0 1
  have hLe₀ : L e₀ = 1 := by simp [hL_def, e₀, Fin.succ_ne_zero]
  have hLe_succ : ∀ j : Fin m, L (Pi.single j.succ 1) = v j := fun j ↦ by
    simp [hL_def, Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj]
  have hq_eq : eval q H = ε := by
    refine le_antisymm ?_ hq_ge
    by_contra hlt
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp
      (hV_open.inter (isOpen_lt continuous_const (continuous_eval H))) q ⟨hq_V, lt_of_not_ge hlt⟩
    have ht_pos : 0 < r / 2 := half_pos hr
    have hdist : dist (q + (r / 2) • e₀) q < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, Pi.norm_single]
      rw [he₀_norm, mul_one]; linarith
    have hL_le : L (q + (r / 2) • e₀) ≤ L q :=
      hq_max ⟨subset_closure (hrO hdist).1,
        show ε ≤ eval (q + (r / 2) • e₀) H from (hrO hdist).2.le⟩
    rw [map_add, map_smul, hLe₀, smul_eq_mul, mul_one] at hL_le
    linarith
  have hsurjH : Function.Surjective (fderiv ℝ (fun y ↦ eval y H) q) := hregH q hq_eq
  let Dh := fderiv ℝ (fun y ↦ eval y H) q
  have hDh_eq : Dh = ∑ l : Fin (m + 1), eval q (pderiv l H) •
      (ContinuousLinearMap.proj l : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) := (H.hasFDerivAt_eval q).fderiv
  have hDh_ker : ∀ w : Fin (m + 1) → ℝ, Dh w = 0 → L w = 0 := by
    have hle0 : ∀ w : Fin (m + 1) → ℝ, Dh w = 0 → L w ≤ 0 := fun w hw ↦ by
      by_contra hnot
      have hLw : 0 < L w := lt_of_not_ge hnot
      obtain ⟨u, hu⟩ := hsurjH 1
      obtain ⟨δ, hδ_pos, hL_pos⟩ : ∃ δ > 0, 0 < L w + δ * L u := by
        by_cases hLu : 0 ≤ L u
        · exact ⟨1, zero_lt_one, by nlinarith⟩
        · have hneg_pos : 0 < -L u := neg_pos.mpr (lt_of_not_ge hLu)
          have hLu_ne : L u ≠ 0 := by linarith
          refine ⟨(L w) / (2 * (-L u)), by positivity, ?_⟩
          have hmul : (L w / (2 * (-L u))) * L u = -(L w / 2) := by field_simp [hLu_ne]
          linarith
      let w' : Fin (m + 1) → ℝ := w + δ • u
      have hDhw' : 0 < Dh w' := by
        simpa [w', map_add, map_smul, smul_eq_mul, hw, show Dh u = 1 from hu] using hδ_pos
      have hLw' : 0 < L w' := by simpa [w', map_add, map_smul, smul_eq_mul] using hL_pos
      have hderiv : HasDerivAt (fun t : ℝ ↦ eval (q + t • w') H) (Dh w') 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ q + t • w') w' 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w').const_add q
        have hq0 : q + (0 : ℝ) • w' = q := by simp
        have hd := (H.hasFDerivAt_eval (q + (0 : ℝ) • w')).comp_hasDerivAt 0 hline
        rwa [hq0, ← (H.hasFDerivAt_eval q).fderiv] at hd
      have hslope_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (eval (q + t • w') H - eval q H) / t :=
        Filter.Eventually.mono ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from
            fun _ hx ↦ ne_of_gt hx)) (Ioi_mem_nhds hDhw'))
          fun t ht ↦ by simpa [slope_def_field] using ht
      have hV_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, q + t • w' ∈ V :=
        ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          |>.continuousWithinAt).eventually_mem (by simpa using hV_open.mem_nhds hq_V)
      have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht_pos, ht_V, ht_slope⟩ := (ht_ev.and (hV_ev.and hslope_pos)).exists
      have ht_gt : ε < eval (q + t • w') H := by
        have hmul := mul_pos ht_slope ht_pos; rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
        linarith [hq_eq]
      have hL_le : L (q + t • w') ≤ L q := hq_max ⟨subset_closure ht_V, ht_gt.le⟩
      rw [map_add, map_smul, smul_eq_mul] at hL_le; nlinarith
    intro w hw
    have h1 := hle0 w hw; have h2 := hle0 (-w) (by rw [map_neg, hw, neg_zero])
    rw [map_neg] at h2; linarith
  obtain ⟨u, hu⟩ := hsurjH 1
  let lam : ℝ := L u
  have hL_eq : ∀ w : Fin (m + 1) → ℝ, L w = lam * Dh w := fun w ↦ by
    have h0 := hDh_ker (w - Dh w • u) (by
      rw [map_sub, map_smul, smul_eq_mul, show Dh u = 1 from hu, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    simpa [lam, mul_comm] using h0
  have hDh_single : ∀ l : Fin (m + 1), Dh (Pi.single l 1) = eval q (pderiv l H) := fun l ↦ by
    rw [hDh_eq]; simp [Pi.single_apply]
  have h1 : 1 = lam * eval q (pderiv 0 H) := by
    have h := hL_eq e₀; rwa [hLe₀, hDh_single 0] at h
  have hpd0_ne : eval q (pderiv 0 H) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h1; exact one_ne_zero h1
  refine ⟨hq_eq, hpd0_ne, funext fun k ↦ Fin.cases hq_eq (fun j ↦ ?_) k⟩
  have hj := hL_eq (Pi.single j.succ 1)
  rw [hLe_succ j, hDh_single j.succ] at hj
  change eval q (pderiv j.succ H) / eval q (pderiv 0 H) = v j
  rw [hj, eq_inv_of_mul_eq_one_left h1.symm, inv_mul_eq_div]

/-- If `fderiv ℝ (normalizedGradMap H) x` is surjective at `x` with `eval x (pderiv 0 H) ≠ 0` and
`normalizedGradMap H x = Fin.cons ε v`, then the square system
`G = Fin.cons (H - C ε) (fun j ↦ pderiv j.succ H - C (v j) * pderiv 0 H)` has nonzero Jacobian
determinant at `x`. -/
private lemma jacobianDet_ne_zero_of_surjective_fderiv {m : ℕ}
    (H : MvPolynomial (Fin (m + 1)) ℝ) {ε : ℝ} {v : Fin m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx0 : eval x (pderiv 0 H) ≠ 0) (hPsi : normalizedGradMap H x = Fin.cons ε v)
    (hsurj : Function.Surjective (fderiv ℝ (normalizedGradMap H) x)) :
    let G : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
      Fin.cons (H - C ε) (fun j ↦ pderiv j.succ H - C (v j) * pderiv 0 H)
    (Matrix.of fun k l ↦ eval x (pderiv l (G k))).det ≠ 0 := by
  intro G
  let JG : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k l ↦ eval x (pderiv l (G k))
  have hinj_df : Function.Injective (fderiv ℝ (normalizedGradMap H) x) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hmul_inj : Function.Injective JG.mulVec := by
    have hlin : Function.Injective JG.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      apply hinj_df; rw [map_zero]
      have hderiv := (hasFDerivAt_normalizedGradMap H hx0).2 ε v hPsi w
      refine funext fun k ↦ Fin.cases ?_ (fun j ↦ ?_) k
      · have h0 := congrFun hw 0
        simp only [JG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Pi.zero_apply] at h0
        exact hderiv.1.trans h0
      · have hj := congrFun hw j.succ
        simp only [JG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Pi.zero_apply] at hj
        rw [hderiv.2 j, hj, zero_div]; rfl
    exact hlin
  exact (Matrix.isUnit_iff_isUnit_det JG |>.mp
    (Matrix.mulVec_injective_iff_isUnit.mp hmul_inj)).ne_zero

/-- Positivity connected-component bound in positive dimension `d = m + 1`. -/
private lemma card_connectedComponents_eval_pos_succ {m D : ℕ}
    (P : MvPolynomial (Fin (m + 1)) ℝ) (hP : P.totalDegree ≤ D) :
    Nat.card (ConnectedComponents {x : Fin (m + 1) → ℝ | 0 < eval x P}) ≤ (D + 2) ^ (m + 1) := by
  classical
  let U : Set (Fin (m + 1) → ℝ) := {x | 0 < eval x P}
  by_cases hU_ne : U.Nonempty
  swap
  · have hEmpty : IsEmpty (ConnectedComponents U) := ⟨fun C ↦ by
      obtain ⟨⟨x, hx⟩, -⟩ := ConnectedComponents.surjective_coe C
      exact hU_ne ⟨x, hx⟩⟩
    simp
  have _ : Finite (ConnectedComponents U) :=
    finite_connectedComponents_of_isSemialgebraic (TauCeti.isSemialgebraic_eval_pos P)
  let _ : Fintype (ConnectedComponents U) := Fintype.ofFinite _
  obtain ⟨x₀, hx₀⟩ := hU_ne
  have _ : Nonempty (ConnectedComponents U) := ⟨ConnectedComponents.mk ⟨x₀, hx₀⟩⟩
  let p : ConnectedComponents U → Fin (m + 1) → ℝ := fun c ↦ (Quotient.out c).val
  have hp_mem : ∀ c, p c ∈ U := fun c ↦ (Quotient.out c).property
  have hp_mk : ∀ c, ConnectedComponents.mk (⟨p c, hp_mem c⟩ : U) = c := fun c ↦
    Quotient.out_eq' c
  let Rsq : ℝ := 1 + ∑ c : ConnectedComponents U, ∑ i : Fin (m + 1), (p c i) ^ 2
  have hp_ball : ∀ c, ∑ i : Fin (m + 1), (p c i) ^ 2 < Rsq := fun c ↦ by
    have hle : ∑ i : Fin (m + 1), (p c i) ^ 2 ≤
        ∑ c' : ConnectedComponents U, ∑ i : Fin (m + 1), (p c' i) ^ 2 :=
      Finset.single_le_sum (fun c' _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ c)
    linarith
  let Q_ball : MvPolynomial (Fin (m + 1)) ℝ := C Rsq - ∑ i : Fin (m + 1), X i ^ 2
  let H : MvPolynomial (Fin (m + 1)) ℝ := P * Q_ball
  have heval_H : ∀ x, eval x H = eval x P * (Rsq - ∑ i : Fin (m + 1), x i ^ 2) := fun x ↦ by
    simp [H, Q_ball]
  have hH_deg : H.totalDegree ≤ D + 2 := by
    have hQ_deg : Q_ball.totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      exact (totalDegree_pow _ _).trans (by simp)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hP hQ_deg)
  have hp_H_pos : ∀ c, 0 < eval (p c) H := fun c ↦ by
    rw [heval_H]; exact mul_pos (hp_mem c) (sub_pos.mpr (hp_ball c))
  let B_R : Set (Fin (m + 1) → ℝ) := {x | ∑ i : Fin (m + 1), x i ^ 2 < Rsq}
  let U_H : Set (Fin (m + 1) → ℝ) := {x | 0 < eval x H} ∩ B_R
  have hsum_cont : Continuous fun x : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), x i ^ 2 := by fun_prop
  have hU_H_open : IsOpen U_H :=
    (isOpen_lt continuous_const (continuous_eval H)).inter (isOpen_lt hsum_cont continuous_const)
  let V : ConnectedComponents U → Set (Fin (m + 1) → ℝ) := fun c ↦ connectedComponentIn U_H (p c)
  have hV_disj : Pairwise fun c₁ c₂ ↦ Disjoint (V c₁) (V c₂) := fun c₁ c₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have hV_sub_U : ∀ c, V c ⊆ U := fun c y hy ↦ by
        have hyUH := connectedComponentIn_subset U_H (p c) hy
        have hposH : 0 < eval y H := hyUH.1; rw [heval_H] at hposH
        exact pos_of_mul_pos_left hposH (sub_pos.mpr hyUH.2).le
      have hsub : ∀ c, V c ⊆ connectedComponentIn U (p c) := fun c ↦
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ⟨hp_H_pos c, hp_ball c⟩) (hV_sub_U c)
      have hcc : connectedComponentIn U (p c₁) = connectedComponentIn U (p c₂) :=
        (connectedComponentIn_eq (hsub c₁ hx₁)).trans
          (connectedComponentIn_eq (hsub c₂ hx₂)).symm
      have hmk := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (hp_mem c₁) (hp_mem c₂)).mpr hcc
      exact hne ((hp_mk c₁).symm.trans (hmk.trans (hp_mk c₂)))
  have hclosure_V_compact : ∀ c, IsCompact (closure (V c)) := fun c ↦ by
    have hRsq_pos : 0 < Rsq := by
      have hnn : 0 ≤ ∑ c' : ConnectedComponents U, ∑ i : Fin (m + 1), (p c' i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hsub_ball : V c ⊆ Metric.closedBall (0 : Fin (m + 1) → ℝ) (Rsq + 1) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro i
      have hsq : (x i) ^ 2 < Rsq := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
        (Finset.mem_univ i)).trans_lt (connectedComponentIn_subset U_H (p c) hx).2
      have hsq_lt : (x i) ^ 2 < (Rsq + 1) ^ 2 := by nlinarith
      rw [Real.dist_eq, Pi.zero_apply, sub_zero]
      exact (abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt (by positivity))).le
    exact (isCompact_closedBall 0 (Rsq + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal hsub_ball Metric.isClosed_closedBall)
  have hfrontier_V : ∀ c, ∀ x ∈ frontier (V c), eval x H ≤ 0 := fun c x hx ↦ by
    have hx_not_UH := TauCeti.frontier_connectedComponentIn_subset_compl hU_H_open (p c) hx
    have hclosed_ball : IsClosed {y : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), y i ^ 2 ≤ Rsq} :=
      isClosed_le hsum_cont continuous_const
    have hx_le : ∑ i : Fin (m + 1), x i ^ 2 ≤ Rsq := hclosed_ball.closure_subset (closure_mono
      ((connectedComponentIn_subset U_H (p c)).trans inter_subset_right |>.trans
        fun _ hy ↦ show ∑ i, _ ^ 2 ≤ Rsq from hy.le) hx.1)
    by_cases hxB : x ∈ B_R
    · exact le_of_not_gt fun hpos ↦ hx_not_UH ⟨hpos, hxB⟩
    · rw [heval_H, le_antisymm hx_le (not_lt.mp hxB), sub_self, mul_zero]
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_min_image Finset.univ (fun c ↦ eval (p c) H)
    Finset.univ_nonempty
  obtain ⟨ε, v, hε_pos, hε_lt_η, hregH, hregPsi⟩ :=
    exists_regular_level_and_slope H (hp_H_pos c₀)
  let L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj 0 + ∑ j : Fin m, v j • ContinuousLinearMap.proj j.succ
  let G : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
    Fin.cons (H - C ε) (fun j ↦ pderiv j.succ H - C (v j) * pderiv 0 H)
  have hG_deg : ∀ k : Fin (m + 1), (G k).totalDegree ≤ D + 2 := fun k ↦ by
    refine Fin.cases ((totalDegree_sub _ _).trans (max_le hH_deg (by simp))) (fun j ↦ ?_) k
    refine (totalDegree_sub _ _).trans
      (max_le ((AlgebraicGeometry.Parahoric.totalDegree_pderiv_le _ _).trans hH_deg) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (AlgebraicGeometry.Parahoric.totalDegree_pderiv_le _ _).trans hH_deg
  have hex_sol : ∀ c : ConnectedComponents U,
      ∃ q ∈ V c, (∀ k : Fin (m + 1), eval q (G k) = 0) ∧
        (Matrix.of fun k l ↦ eval q (pderiv l (G k))).det ≠ 0 := fun c ↦ by
    let K : Set (Fin (m + 1) → ℝ) := closure (V c) ∩ {x | ε ≤ eval x H}
    have hK_compact : IsCompact K :=
      (hclosure_V_compact c).inter_right (isClosed_le continuous_const (continuous_eval H))
    have hK_ne : K.Nonempty := ⟨p c, subset_closure (mem_connectedComponentIn
      (show p c ∈ U_H from ⟨hp_H_pos c, hp_ball c⟩)), hε_lt_η.le.trans (hc₀ c (Finset.mem_univ c))⟩
    obtain ⟨q, hqK, hq_max⟩ := hK_compact.exists_isMaxOn hK_ne L.continuous.continuousOn
    have hq_ge : ε ≤ eval q H := hqK.2
    have hq_V : q ∈ V c := by
      by_contra hnotV
      have hle0 := hfrontier_V c q ⟨hqK.1, by rwa [hU_H_open.connectedComponentIn.interior_eq]⟩
      linarith
    obtain ⟨hq_eq, hpd0_ne, hPsi_eq⟩ :=
      critical_slope_at_max H hU_H_open.connectedComponentIn hregH L rfl hq_V hq_ge hq_max
    have hG_zero : ∀ k : Fin (m + 1), eval q (G k) = 0 := fun k ↦ by
      refine Fin.cases (by simp [G, hq_eq]) (fun j ↦ ?_) k
      have h2 := congrFun hPsi_eq j.succ
      simp only [normalizedGradMap, Fin.cons_succ] at h2
      simp [G, (div_eq_iff hpd0_ne).mp h2]
    exact ⟨q, hq_V, hG_zero,
      jacobianDet_ne_zero_of_surjective_fderiv H hpd0_ne hPsi_eq (hregPsi q hpd0_ne hPsi_eq)⟩
  choose q hq_V hq_G hq_det using hex_sol
  have hq_inj : Function.Injective q := fun c₁ c₂ hEq ↦ by
    by_contra hne; exact (hV_disj hne).notMem_of_mem_left (hq_V c₁) (hEq ▸ hq_V c₂)
  let S : Finset (Fin (m + 1) → ℝ) := Finset.univ.image q
  have hS_card : S.card = Nat.card (ConnectedComponents U) := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Nat.card_eq_fintype_card]
  exact hS_card ▸ finset_card_le_of_jacobianDet_ne_zero G hG_deg S fun x hx ↦ by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨hq_G c, hq_det c⟩

/-- **Milnor–Thom positivity component bound**: for any real multivariate polynomial
`P : MvPolynomial (Fin d) ℝ` of total degree at most `D`, the positivity set
`{x : Fin d → ℝ | 0 < eval x P}` has finitely many connected components, at most `(D + 2) ^ d`. -/
theorem card_connectedComponents_eval_pos_le {d D : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (hP : P.totalDegree ≤ D) :
    Finite (ConnectedComponents {x : Fin d → ℝ | 0 < eval x P}) ∧
      Nat.card (ConnectedComponents {x : Fin d → ℝ | 0 < eval x P}) ≤ (D + 2) ^ d := by
  refine ⟨finite_connectedComponents_eval_pos P, ?_⟩
  cases d with
  | zero =>
    have _ : Subsingleton {x : Fin 0 → ℝ | 0 < eval x P} :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
    have _ : Subsingleton (ConnectedComponents {x : Fin 0 → ℝ | 0 < eval x P}) :=
      ConnectedComponents.subsingleton
    have _ : Fintype (ConnectedComponents {x : Fin 0 → ℝ | 0 < eval x P}) := Fintype.ofFinite _
    simpa [Nat.card_eq_fintype_card] using
      (Fintype.card_le_one_iff_subsingleton.mpr inferInstance :
        Fintype.card (ConnectedComponents {x : Fin 0 → ℝ | 0 < eval x P}) ≤ 1)
  | succ m => exact card_connectedComponents_eval_pos_succ P hP

end PositivityBound

/-! ### 3. Complement Bounds and Concrete Witnesses -/

section ComplementBoundsAndWitnesses

/-- **Milnor–Thom bound (`2 * (D + 2) ^ d` form)**: for any real polynomial
`P : MvPolynomial (Fin d) ℝ` of total degree at most `D`, the hypersurface complement
`{x : Fin d → ℝ | eval x P ≠ 0}` has finitely many connected components, at most
`2 * (D + 2) ^ d`. -/
theorem card_connectedComponents_eval_ne_zero_le {d D : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (hP : P.totalDegree ≤ D) :
    Finite (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ∧
      Nat.card (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ≤ 2 * (D + 2) ^ d := by
  refine ⟨finite_connectedComponents_eval_ne_zero P, ?_⟩
  classical
  let S_ne : Set (Fin d → ℝ) := {x | eval x P ≠ 0}
  let S_pos : Set (Fin d → ℝ) := {x | 0 < eval x P}
  let S_neg : Set (Fin d → ℝ) := {x | 0 < eval x (-P)}
  have hS_pos_sub : S_pos ⊆ S_ne := fun _ hx ↦ ne_of_gt hx
  have hS_neg_sub : S_neg ⊆ S_ne := fun x hx ↦ ne_of_lt (by simpa [S_neg] using hx)
  have _ : Finite (ConnectedComponents S_pos) := finite_connectedComponents_eval_pos P
  have _ : Finite (ConnectedComponents S_neg) := finite_connectedComponents_eval_pos (-P)
  let φ : ConnectedComponents S_ne →
      ConnectedComponents S_pos ⊕ ConnectedComponents S_neg := fun c ↦
    let x := (Quotient.out c).val
    if hx : 0 < eval x P then Sum.inl (ConnectedComponents.mk ⟨x, hx⟩)
    else Sum.inr (ConnectedComponents.mk ⟨x, show x ∈ S_neg from by
      simpa [S_neg] using lt_of_le_of_ne (not_lt.mp hx) (Quotient.out c).property⟩)
  have h_cc_eq : ∀ {T : Set (Fin d → ℝ)} (_ : T ⊆ S_ne) {c₁ c₂ : ConnectedComponents S_ne}
      (hx₁ : (Quotient.out c₁).val ∈ T) (hx₂ : (Quotient.out c₂).val ∈ T),
      ConnectedComponents.mk (⟨(Quotient.out c₁).val, hx₁⟩ : T) =
        ConnectedComponents.mk (⟨(Quotient.out c₂).val, hx₂⟩ : T) → c₁ = c₂ := by
    intro T hT c₁ c₂ hx₁ hx₂ hmk
    have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx₁ hx₂).mp hmk
    have hx₂' : (Quotient.out c₂).val ∈ connectedComponentIn S_ne (Quotient.out c₁).val :=
      connectedComponentIn_mono _ hT (hcc ▸ mem_connectedComponentIn hx₂)
    have hmk' := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out c₁).property (Quotient.out c₂).property).mpr (connectedComponentIn_eq hx₂')
    exact (Quotient.out_eq' c₁).symm.trans (hmk'.trans (Quotient.out_eq' c₂))
  have hφ_inj : Function.Injective φ := fun c₁ c₂ hEq ↦ by
    by_cases h₁ : 0 < eval (Quotient.out c₁).val P <;>
      by_cases h₂ : 0 < eval (Quotient.out c₂).val P <;> simp only [φ, h₁, h₂, ↓reduceDIte] at hEq
    · exact h_cc_eq hS_pos_sub h₁ h₂ (Sum.inl.inj hEq)
    · exact absurd hEq (by simp)
    · exact absurd hEq (by simp)
    · exact h_cc_eq hS_neg_sub
        (by simpa [S_neg] using lt_of_le_of_ne (not_lt.mp h₁) (Quotient.out c₁).property)
        (by simpa [S_neg] using lt_of_le_of_ne (not_lt.mp h₂) (Quotient.out c₂).property)
        (Sum.inr.inj hEq)
  have hcard_le := (Nat.card_le_card_of_injective φ hφ_inj).trans_eq Nat.card_sum
  have hpos_le : Nat.card (ConnectedComponents S_pos) ≤ (D + 2) ^ d :=
    (card_connectedComponents_eval_pos_le P hP).2
  have hneg_le : Nat.card (ConnectedComponents S_neg) ≤ (D + 2) ^ d :=
    (card_connectedComponents_eval_pos_le (-P) (by simpa [totalDegree_neg] using hP)).2
  change Nat.card (ConnectedComponents S_ne) ≤ 2 * (D + 2) ^ d; omega

/-- **Milnor–Thom bound (`2 * 3 ^ d * D ^ d` form)**: for `1 ≤ D` and any real polynomial
`P : MvPolynomial (Fin d) ℝ` of total degree at most `D`, `{x : Fin d → ℝ | eval x P ≠ 0}` has
finitely many connected components and
`Nat.card (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ≤ 2 * 3 ^ d * D ^ d`. -/
theorem card_connectedComponents_eval_ne_zero_le_three_pow {d D : ℕ} (hD : 1 ≤ D)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ D) :
    Finite (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ∧
      Nat.card (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0}) ≤ 2 * 3 ^ d * D ^ d := by
  refine ⟨finite_connectedComponents_eval_ne_zero P, ?_⟩
  calc Nat.card (ConnectedComponents {x : Fin d → ℝ | eval x P ≠ 0})
      ≤ 2 * (D + 2) ^ d := (card_connectedComponents_eval_ne_zero_le P hP).2
    _ ≤ 2 * (3 * D) ^ d := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) d)
    _ = 2 * 3 ^ d * D ^ d := by rw [mul_pow, mul_assoc]

/-- If `S = U₁ ∪ U₂` is a disjoint union of two nonempty preconnected open sets, then `S` has
exactly `2` connected components. -/
private lemma natCard_connectedComponents_eq_two_of_union {X : Type*} [TopologicalSpace X]
    {S U₁ U₂ : Set X} (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (hU₁_pre : IsPreconnected U₁) (hU₂_pre : IsPreconnected U₂)
    (hdisj : Disjoint U₁ U₂) (hunion : U₁ ∪ U₂ = S)
    {p₁ p₂ : X} (hp₁ : p₁ ∈ U₁) (hp₂ : p₂ ∈ U₂) :
    Nat.card (ConnectedComponents S) = 2 := by
  have hp₁S : p₁ ∈ S := hunion ▸ Or.inl hp₁
  have hp₂S : p₂ ∈ S := hunion ▸ Or.inr hp₂
  have hsub₁ : connectedComponentIn S p₁ ⊆ U₁ :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hU₁_open hU₂_open hdisj
      (hunion ▸ connectedComponentIn_subset S p₁) ⟨p₁, mem_connectedComponentIn hp₁S, hp₁⟩
  let f : Fin 2 → ConnectedComponents S :=
    ![ConnectedComponents.mk ⟨p₁, hp₁S⟩, ConnectedComponents.mk ⟨p₂, hp₂S⟩]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hEq ↦ ?_, fun c ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> try rfl
      · exfalso
        have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hp₁S hp₂S).mp hEq
        exact hdisj.notMem_of_mem_left (hsub₁ (hcc ▸ mem_connectedComponentIn hp₂S)) hp₂
      · exfalso
        have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hp₂S hp₁S).mp hEq
        exact hdisj.notMem_of_mem_left (hsub₁ (hcc.symm ▸ mem_connectedComponentIn hp₂S)) hp₂
    · obtain ⟨⟨x, hxS⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      rcases hunion.symm ▸ hxS with hx₁ | hx₂
      · refine ⟨0, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hp₁S hxS).mpr ?_⟩
        exact connectedComponentIn_eq
          (hU₁_pre.subset_connectedComponentIn hp₁ (hunion ▸ subset_union_left) hx₁)
      · refine ⟨1, (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hp₂S hxS).mpr ?_⟩
        exact connectedComponentIn_eq
          (hU₂_pre.subset_connectedComponentIn hp₂ (hunion ▸ subset_union_right) hx₂)
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The exterior `{x : Fin 2 → ℝ | 1 < x 0 ^ 2 + x 1 ^ 2}` of the unit circle is preconnected. -/
private lemma isPreconnected_circle_exterior_fin_two :
    IsPreconnected {x : Fin 2 → ℝ | 1 < x 0 ^ 2 + x 1 ^ 2} := by
  let U_out : Set (Fin 2 → ℝ) := {x | 1 < x 0 ^ 2 + x 1 ^ 2}
  let H_right : Set (Fin 2 → ℝ) := {x | 1 < x 0}
  let H_top : Set (Fin 2 → ℝ) := {x | 1 < x 1}
  let H_left : Set (Fin 2 → ℝ) := {x | x 0 < -1}
  let H_bot : Set (Fin 2 → ℝ) := {x | x 1 < -1}
  have hHr :=
    (convex_halfSpace_gt (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).isLinear 1).isPreconnected
  have hHt :=
    (convex_halfSpace_gt (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).isLinear 1).isPreconnected
  have hHl :=
    (convex_halfSpace_lt (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).isLinear (-1)).isPreconnected
  have hHb :=
    (convex_halfSpace_lt (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).isLinear (-1)).isPreconnected
  let H : Set (Fin 2 → ℝ) := H_right ∪ H_top ∪ H_left ∪ H_bot
  have hH_pre : IsPreconnected H :=
    (((hHr.union' ⟨![2, 2], by change (1 : ℝ) < ![2, 2] 0; norm_num,
      by change (1 : ℝ) < ![2, 2] 1; norm_num⟩ hHt).union'
      ⟨![-2, 2], Or.inr (by change (1 : ℝ) < ![-2, 2] 1; norm_num),
      by change (![-2, 2] : Fin 2 → ℝ) 0 < -1; norm_num⟩ hHl).union'
      ⟨![-2, -2], Or.inr (by change (![-2, -2] : Fin 2 → ℝ) 0 < -1; norm_num),
      by change (![-2, -2] : Fin 2 → ℝ) 1 < -1; norm_num⟩ hHb)
  have hH_sub : H ⊆ U_out := by
    rintro x (((hx | hx) | hx) | hx) <;> change 1 < x 0 ^ 2 + x 1 ^ 2
    · nlinarith [show 1 < x 0 from hx, sq_nonneg (x 1)]
    · nlinarith [show 1 < x 1 from hx, sq_nonneg (x 0)]
    · nlinarith [show x 0 < -1 from hx, sq_nonneg (x 1)]
    · nlinarith [show x 1 < -1 from hx, sq_nonneg (x 0)]
  let base : Fin 2 → ℝ := ![2, 0]
  have hbase_H : base ∈ H := Or.inl (Or.inl (Or.inl (by change (1 : ℝ) < ![2, 0] 0; norm_num)))
  have hsub_cc : U_out ⊆ connectedComponentIn U_out base := fun x hx ↦ by
    let R : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ t • x) '' Set.Ici 1
    have hR_pre : IsPreconnected R :=
      isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
    have hR_sub : R ⊆ U_out := by
      rintro _ ⟨t, ht, rfl⟩
      have ht1 : 1 ≤ t ^ 2 := by nlinarith [show (1 : ℝ) ≤ t from ht]
      change 1 < (t * x 0) ^ 2 + (t * x 1) ^ 2
      nlinarith [show 1 < x 0 ^ 2 + x 1 ^ 2 from hx]
    have hRH_ne : (R ∩ H).Nonempty := by
      have hi : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        have hlt : 1 < x 0 ^ 2 + x 1 ^ 2 := hx; rw [h.1, h.2] at hlt; norm_num at hlt
      have hhit : ∀ i : Fin 2, x i ≠ 0 → ∃ t ≥ 1, 1 < |t * x i| := fun i hi0 ↦ by
        refine ⟨max 1 (2 / |x i|), le_max_left _ _, ?_⟩
        have hmul : 2 ≤ max 1 (2 / |x i|) * |x i| :=
          (div_le_iff₀ (abs_pos.mpr hi0)).mp (le_max_right _ _)
        rw [abs_mul, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]; linarith
      rcases hi with h0 | h1
      · obtain ⟨t, ht1, ht_abs⟩ := hhit 0 h0
        refine ⟨t • x, ⟨t, ht1, rfl⟩, (lt_abs.mp ht_abs).elim (fun h ↦ Or.inl (Or.inl (Or.inl h)))
          fun h ↦ Or.inl (Or.inr (by change t * x 0 < -1; linarith))⟩
      · obtain ⟨t, ht1, ht_abs⟩ := hhit 1 h1
        refine ⟨t • x, ⟨t, ht1, rfl⟩, (lt_abs.mp ht_abs).elim (fun h ↦ Or.inl (Or.inl (Or.inr h)))
          fun h ↦ Or.inr (by change t * x 1 < -1; linarith)⟩
    exact (hR_pre.union' hRH_ne hH_pre).subset_connectedComponentIn (Or.inr hbase_H)
      (union_subset hR_sub hH_sub) (Or.inl ⟨1, le_rfl, one_smul ℝ x⟩)
  intro u v hu hv huv ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨z, hz_cc, hz_uv⟩ := isPreconnected_connectedComponentIn u v hu hv
    ((connectedComponentIn_subset U_out base).trans huv)
    ⟨a, hsub_cc ha.1, ha.2⟩ ⟨b, hsub_cc hb.1, hb.2⟩
  exact ⟨z, connectedComponentIn_subset U_out base hz_cc, hz_uv⟩

/-- **Concrete `Fin 2` circle witness**: the complement
`{x : Fin 2 → ℝ | eval x (X 0 ^ 2 + X 1 ^ 2 - 1) ≠ 0}` of the unit circle in `ℝ²` has exactly
`2` connected components. -/
theorem card_connectedComponents_eval_ne_zero_circle_fin_two :
    Nat.card (ConnectedComponents
      {x : Fin 2 → ℝ | eval x (X 0 ^ 2 + X 1 ^ 2 - 1) ≠ 0}) = 2 := by
  let S : Set (Fin 2 → ℝ) := {x | eval x (X 0 ^ 2 + X 1 ^ 2 - 1) ≠ 0}
  let U_in : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
  let U_out : Set (Fin 2 → ℝ) := {x | 1 < x 0 ^ 2 + x 1 ^ 2}
  have hS_eq : U_in ∪ U_out = S := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, map_sub, map_add, map_pow, eval_X, map_one,
      U_in, U_out, S, ne_iff_lt_or_gt, sub_lt_zero, sub_pos]
  have hU_in_open : IsOpen U_in :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hU_out_open : IsOpen U_out :=
    isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  have hdisj : Disjoint U_in U_out := Set.disjoint_left.mpr fun x h1 h2 ↦
    not_lt_of_gt (show x 0 ^ 2 + x 1 ^ 2 < 1 from h1) (show 1 < x 0 ^ 2 + x 1 ^ 2 from h2)
  have hU_in_pre : IsPreconnected U_in := by
    have hconv : Convex ℝ U_in := fun x hx y hy a b ha hb hab ↦ by
      have hb' : b = 1 - a := by linarith
      have hdiff : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) -
          ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) =
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by subst hb'; ring
      have hnn : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
      rcases eq_or_lt_of_le ha with rfl | _
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa [U_in] using hy
      · change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 < 1
        nlinarith [show x 0 ^ 2 + x 1 ^ 2 < 1 from hx, show y 0 ^ 2 + y 1 ^ 2 < 1 from hy]
    exact hconv.isPreconnected
  exact natCard_connectedComponents_eq_two_of_union hU_in_open hU_out_open hU_in_pre
    isPreconnected_circle_exterior_fin_two hdisj hS_eq
    (show (![0, 0] : Fin 2 → ℝ) ∈ U_in by norm_num [U_in])
    (show (![2, 0] : Fin 2 → ℝ) ∈ U_out by norm_num [U_out])

/-- Milnor–Thom upper bound (`≤ 32`) for the `Fin 2` unit circle complement. -/
theorem card_connectedComponents_eval_ne_zero_circle_fin_two_le :
    Nat.card (ConnectedComponents
      {x : Fin 2 → ℝ | eval x (X 0 ^ 2 + X 1 ^ 2 - 1) ≠ 0}) ≤ 32 := by
  have hdeg : (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_))
      (by simp)) <;> exact (totalDegree_pow _ _).trans (by simp)
  simpa using (card_connectedComponents_eval_ne_zero_le
    (X 0 ^ 2 + X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) hdeg).2

/-- **Concrete `Fin 1` linear witness (complement)**: `{x : Fin 1 → ℝ | eval x (X 0) ≠ 0}` has
`2` connected components (`≤ 6`). -/
theorem card_connectedComponents_eval_ne_zero_linear_fin_one :
    Nat.card (ConnectedComponents {x : Fin 1 → ℝ | eval x (X 0) ≠ 0}) = 2 := by
  let S : Set (Fin 1 → ℝ) := {x | eval x (X 0) ≠ 0}
  let U_neg : Set (Fin 1 → ℝ) := {x | x 0 < 0}
  let U_pos : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  have hS_eq : U_neg ∪ U_pos = S := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, eval_X, U_neg, U_pos, S]
    rw [ne_iff_lt_or_gt]
  exact natCard_connectedComponents_eq_two_of_union
    (isOpen_lt (continuous_apply 0) continuous_const)
    (isOpen_lt continuous_const (continuous_apply 0))
    (convex_halfSpace_lt (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).isLinear 0).isPreconnected
    (convex_halfSpace_gt (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).isLinear 0).isPreconnected
    (Set.disjoint_left.mpr fun x h1 h2 ↦
      not_lt_of_gt (show x 0 < 0 from h1) (show 0 < x 0 from h2))
    hS_eq (show (fun _ ↦ -1 : Fin 1 → ℝ) ∈ U_neg by norm_num [U_neg])
    (show (fun _ ↦ 1 : Fin 1 → ℝ) ∈ U_pos by norm_num [U_pos])

/-- **Concrete `Fin 1` linear witness (positivity)**: `{x : Fin 1 → ℝ | 0 < eval x (X 0)}` has
`1` connected component (`≤ 3`). -/
theorem card_connectedComponents_eval_pos_linear_fin_one :
    Nat.card (ConnectedComponents {x : Fin 1 → ℝ | 0 < eval x (X 0)}) = 1 := by
  let S : Set (Fin 1 → ℝ) := {x | 0 < eval x (X 0)}
  have _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    ((show S = {x : Fin 1 → ℝ | 0 < x 0} from by ext x; simp [S]) ▸
      convex_halfSpace_gt (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).isLinear 0).isPreconnected
  have _ : Subsingleton (ConnectedComponents S) := ConnectedComponents.subsingleton
  have _ : Unique (ConnectedComponents S) :=
    uniqueOfSubsingleton (ConnectedComponents.mk ⟨fun _ ↦ 1, by simp [S]⟩)
  simp

end ComplementBoundsAndWitnesses

end PaperLib.MvPolynomial
