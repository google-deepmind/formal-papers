/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.ApproximationSharpness

/-!
# Kucharz's Curve Approximation Conjecture

This module states, under standard Lean axioms, **Kucharz's curve approximation conjecture**
(Kucharz 2022, *Proyecciones* 41(2), 437–448, Question 4) in universe-polymorphic form for real
affine varieties over arbitrary finite index types `σ`, `τ : Type u`, and derives its equivalence
with the `Fin m → ℝ` / `Fin n → ℝ` coordinate formulation as well as cross-universe uniform
`ε`-approximation and compact-open closure consequences:

- `PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`: for compact nonsingular
  real affine curves `X ⊆ σ → ℝ` (`localKrullDim ℝ X x ≤ 1`) and nonsingular Zariski-irreducible
  rationally connected real affine varieties `Y ⊆ τ → ℝ`, every continuous map `f : C(X, Y)`
  admits uniform `ε`-approximations by regular maps `g : X → Y`.
- `PaperLib.Geometry.RetractRational.kucharzCurveApproximationConjecture_iff`,
  `PaperLib.Geometry.RetractRational.kucharzCurveApproximationConjecture_iff_fin`: unfolding and
  `Fin m → ℝ` / `Fin n → ℝ` coordinate equivalences via biregular coordinate reindexing.
- `PaperLib.Geometry.RetractRational.kucharz_curveApprox_of_conjecture`,
  `PaperLib.Geometry.RetractRational.kucharz_mem_closure_regularMap_of_conjecture`: cross-universe
  uniform approximation and compact-open density consequences across arbitrary universe levels `v`,
  `w`.

## Main declarations

- `PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`
- `PaperLib.Geometry.RetractRational.kucharzCurveApproximationConjecture_iff`
- `PaperLib.Geometry.RetractRational.kucharzCurveApproximationConjecture_iff_fin`
- `PaperLib.Geometry.RetractRational.kucharz_curveApprox_of_conjecture`
- `PaperLib.Geometry.RetractRational.kucharz_mem_closure_regularMap_of_conjecture`

## References

- Wojciech Kucharz, *Some open questions in real algebraic geometry*, Proyecciones 41 (2022), no. 2,
  437–448, Question 4. DOI: `10.22199/issn.0717-6279-5278`.
- Jacek Bochnak and Wojciech Kucharz, *The Weierstrass approximation theorem for maps between real
  algebraic varieties*, Math. Ann. 314 (1999), no. 4, 601–612. DOI: `10.1007/s002080050309`.
- Jacek Bochnak, Michel Coste, and Marie-Françoise Roy, *Real Algebraic Geometry*, Springer, 1998.
  DOI: `10.1007/978-3-662-03718-8`.
- Frédéric Mangolte, *Real Algebraic Varieties*, Springer, 2020.
  DOI: `10.1007/978-3-030-43104-4`.
- Juliusz Banecki, *Retract rational varieties are uniformly retract rational*, unrefereed preprint
  (2024), `arXiv:2411.17892`.
- Juliusz Banecki, *Relative Stone-Weierstrass theorem for mappings between varieties*, unrefereed
  preprint (2024), `arXiv:2408.09233`.
* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

open MvPolynomial Set Topology

namespace PaperLib.Geometry.RetractRational

/-! ### Internal coordinate-reindexing helpers -/

private def reindexToPreimage {K σ τ : Type*} (e : σ ≃ τ) (S : Set (σ → K))
    (x : S) : ↥((· ∘ e) ⁻¹' S) :=
  ⟨x.val ∘ e.symm, by
    change (x.val ∘ e.symm) ∘ e ∈ S
    rw [show (x.val ∘ e.symm) ∘ e = x.val from funext fun i ↦ by simp]; exact x.property⟩

private def reindexFromPreimage {K σ τ : Type*} (e : σ ≃ τ) (S : Set (σ → K))
    (y : ↥((· ∘ e) ⁻¹' S)) : S := ⟨y.val ∘ e, y.property⟩

private lemma isRegularMap_reindexToPreimage {K σ τ : Type*} [Field K] (e : σ ≃ τ)
    (S : Set (σ → K)) : IsRegularMap (reindexToPreimage e S) :=
  fun j ↦ IsRegularFunction.coord (e.symm j)

private lemma isRegularMap_reindexFromPreimage {K σ τ : Type*} [Field K] (e : σ ≃ τ)
    (S : Set (σ → K)) : IsRegularMap (reindexFromPreimage e S) :=
  fun i ↦ IsRegularFunction.coord (e i)

private lemma reindexFromPreimage_toPreimage {K σ τ : Type*} (e : σ ≃ τ) (S : Set (σ → K))
    (x : S) : reindexFromPreimage e S (reindexToPreimage e S x) = x :=
  Subtype.ext (funext fun i ↦ by simp [reindexFromPreimage, reindexToPreimage])

private lemma areBiregularlyIsomorphic_preimage_comp_equiv {K σ τ : Type*} [Field K]
    (e : σ ≃ τ) (S : Set (σ → K)) : AreBiregularlyIsomorphic S ((· ∘ e) ⁻¹' S) :=
  ⟨reindexToPreimage e S, reindexFromPreimage e S, isRegularMap_reindexToPreimage e S,
    isRegularMap_reindexFromPreimage e S, funext (reindexFromPreimage_toPreimage e S),
    funext fun y ↦ Subtype.ext (funext fun j ↦ by simp [reindexFromPreimage, reindexToPreimage])⟩

private lemma isCompact_preimage_comp_equiv {σ τ : Type*} (e : σ ≃ τ) {S : Set (σ → ℝ)}
    (hS : IsCompact S) : IsCompact ((· ∘ e) ⁻¹' S) := by
  have heq : (· ∘ e) ⁻¹' S = (fun x : σ → ℝ ↦ x ∘ e.symm) '' S := by
    ext z
    refine ⟨fun hz ↦ ⟨z ∘ e, hz, funext fun j ↦ by simp⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    change (x ∘ e.symm) ∘ e ∈ S
    rwa [show (x ∘ e.symm) ∘ e = x from funext fun i ↦ by simp]
  rw [heq]
  exact hS.image (continuous_pi fun j ↦ continuous_apply (e.symm j))

private lemma transport_curveApprox_equiv
    {σ σ' τ τ' : Type*} [Fintype τ] [Fintype τ']
    (eσ : σ ≃ σ') (eτ : τ ≃ τ')
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε)
    (hTarget : IsAlgebraicSet ℝ ((· ∘ eσ) ⁻¹' X) → IsCompact ((· ∘ eσ) ⁻¹' X) →
      IsNonsingular ℝ ((· ∘ eσ) ⁻¹' X) →
      (∀ x' : ↥((· ∘ eσ) ⁻¹' X), localKrullDim ℝ ((· ∘ eσ) ⁻¹' X) x' ≤ 1) →
      IsRationallyConnected ((· ∘ eτ) ⁻¹' Y) →
      IsZariskiIrreducible ((· ∘ eτ) ⁻¹' Y) →
      IsNonsingular ℝ ((· ∘ eτ) ⁻¹' Y) →
      ∀ (f' : C(↥((· ∘ eσ) ⁻¹' X), ↥((· ∘ eτ) ⁻¹' Y))),
        ∃ g' : ↥((· ∘ eσ) ⁻¹' X) → ↥((· ∘ eτ) ⁻¹' Y),
          IsRegularMap g' ∧ ∀ x' : ↥((· ∘ eσ) ⁻¹' X), dist (g' x') (f' x') < ε) :
    ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := by
  let X' : Set (σ' → ℝ) := (· ∘ eσ) ⁻¹' X
  let Y' : Set (τ' → ℝ) := (· ∘ eτ) ⁻¹' Y
  have hX' : IsAlgebraicSet ℝ X' := hX.preimage_comp eσ
  have hX'ns : IsNonsingular ℝ X' := (isNonsingular_preimage_comp_equiv_iff eσ X).mpr hXns
  have hX'dim : ∀ x' : X', localKrullDim ℝ X' x' ≤ 1 := fun x' ↦ by
    rw [localKrullDim_preimage_comp_equiv eσ X x']
    exact hXdim ⟨x'.val ∘ eσ, x'.property⟩
  have hY'alg : IsAlgebraicSet ℝ Y' := hYrc.isAlgebraicSet.preimage_comp eτ
  have hisoY : AreBiregularlyIsomorphic Y Y' := areBiregularlyIsomorphic_preimage_comp_equiv eτ Y
  have hY'rc : IsRationallyConnected Y' := hYrc.of_areBiregularlyIsomorphic hY'alg hisoY
  have hY'irr : IsZariskiIrreducible Y' := hisoY.isZariskiIrreducible_iff.mp hYirr
  have hY'ns : IsNonsingular ℝ Y' := (isNonsingular_preimage_comp_equiv_iff eτ Y).mpr hYns
  let iX := reindexToPreimage eσ X; let rX := reindexFromPreimage eσ X
  have hiX := isRegularMap_reindexToPreimage eσ X; have hrX := isRegularMap_reindexFromPreimage eσ X
  let iY := reindexToPreimage eτ Y; let rY := reindexFromPreimage eτ Y
  have hiY := isRegularMap_reindexToPreimage eτ Y; have hrY := isRegularMap_reindexFromPreimage eτ Y
  let f' : C(X', Y') :=
    ⟨fun x' ↦ iY (f (rX x')), hiY.continuous.comp (f.continuous.comp hrX.continuous)⟩
  obtain ⟨g', hg', hdist'⟩ := hTarget hX' (isCompact_preimage_comp_equiv eσ hXcomp)
    hX'ns hX'dim hY'rc hY'irr hY'ns f'
  refine ⟨rY ∘ g' ∘ iX, hrY.comp (hg'.comp hiX), fun x ↦ ?_⟩
  change dist ((rY (g' (iX x))).val) (f x).val < ε
  rw [dist_pi_lt_iff hε]
  intro j
  have hdj := (dist_pi_lt_iff hε).mp (hdist' (iX x)) (eτ j)
  have hrxi : rX (iX x) = x := reindexFromPreimage_toPreimage eσ X x
  simpa [rY, f', iY, reindexFromPreimage, reindexToPreimage, hrxi] using hdj

/-! ### Kucharz's curve approximation conjecture -/

/-- **Kucharz's curve approximation conjecture** (Kucharz 2022, *Proyecciones* 41(2), 437–448,
Question 4): for any finite index types `σ, τ : Type u` (`[Finite σ]`, `[Fintype τ]`), every
compact nonsingular real affine curve `X ⊆ σ → ℝ` (`localKrullDim ℝ X x ≤ 1`), every nonsingular
Zariski-irreducible rationally connected real affine variety `Y ⊆ τ → ℝ`, every continuous map
`f : C(X, Y)`, and every `ε > 0`, there exists a regular map `g : X → Y` uniformly within `ε` of
`f` on `X`. -/
public def KucharzCurveApproximationConjecture.{u} : Prop :=
  ∀ (σ τ : Type u) [Finite σ] [Fintype τ] (X : Set (σ → ℝ)) (Y : Set (τ → ℝ)),
    IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
    (∀ x : X, localKrullDim ℝ X x ≤ 1) →
    IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
    ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
      ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε

/-- Unfolding equivalence for
`PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`. -/
public theorem kucharzCurveApproximationConjecture_iff.{u} :
    KucharzCurveApproximationConjecture.{u} ↔
      ∀ (σ τ : Type u) [Finite σ] [Fintype τ] (X : Set (σ → ℝ)) (Y : Set (τ → ℝ)),
        IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
        (∀ x : X, localKrullDim ℝ X x ≤ 1) →
        IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
        ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
          ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := Iff.rfl

private theorem kucharz_curveApprox_of_fin
    (hfin : ∀ (m n : ℕ) (X : Set (Fin m → ℝ)) (Y : Set (Fin n → ℝ)),
      IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
      (∀ x : X, localKrullDim ℝ X x ≤ 1) →
      IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
      ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
        ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε)
    {σ τ : Type*} [Finite σ] [Fintype τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := by
  obtain ⟨m, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  exact transport_curveApprox_equiv eσ (Fintype.equivFin τ)
    hX hXcomp hXns hXdim hYrc hYirr hYns f hε
    (fun hX' hX'comp hX'ns hX'dim hY'rc hY'irr hY'ns f' ↦
      hfin m (Fintype.card τ) _ _ hX' hX'comp hX'ns hX'dim hY'rc hY'irr hY'ns f' hε)

/-- Equivalence between `KucharzCurveApproximationConjecture.{u}` and the `Fin m → ℝ` / `Fin n → ℝ`
coordinate formulation. -/
public theorem kucharzCurveApproximationConjecture_iff_fin.{u} :
    KucharzCurveApproximationConjecture.{u} ↔
      ∀ (m n : ℕ) (X : Set (Fin m → ℝ)) (Y : Set (Fin n → ℝ)),
        IsAlgebraicSet ℝ X → IsCompact X → IsNonsingular ℝ X →
        (∀ x : X, localKrullDim ℝ X x ≤ 1) →
        IsRationallyConnected Y → IsZariskiIrreducible Y → IsNonsingular ℝ Y →
        ∀ (f : C(X, Y)) {ε : ℝ}, 0 < ε →
          ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε := by
  refine ⟨fun h m n X Y hX hXcomp hXns hXdim hYrc hYirr hYns f ε hε ↦ ?_,
    fun h σ τ _ _ X Y ↦ kucharz_curveApprox_of_fin h⟩
  exact transport_curveApprox_equiv (Equiv.ulift.symm : Fin m ≃ ULift.{u} (Fin m))
    (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)) hX hXcomp hXns hXdim hYrc hYirr hYns f hε
    (fun hX' hX'comp hX'ns hX'dim hY'rc hY'irr hY'ns f' ↦
      h (ULift.{u} (Fin m)) (ULift.{u} (Fin n)) _ _ hX' hX'comp hX'ns hX'dim
        hY'rc hY'irr hY'ns f' hε)

/-- Cross-universe application of `KucharzCurveApproximationConjecture` to arbitrary finite index
types `σ : Type v` (`[Finite σ]`) and `τ : Type w` (`[Fintype τ]`). -/
public theorem kucharz_curveApprox_of_conjecture.{u, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Fintype τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hKuch : KucharzCurveApproximationConjecture.{u})
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε :=
  kucharz_curveApprox_of_fin (kucharzCurveApproximationConjecture_iff_fin.{u}.mp hKuch)
    hX hXcomp hXns hXdim hYrc hYirr hYns f hε

/-- Compact-open closure formulation of `KucharzCurveApproximationConjecture` across arbitrary
universe levels `v`, `w`. -/
public theorem kucharz_mem_closure_regularMap_of_conjecture.{u, v, w}
    {σ : Type v} {τ : Type w} [Finite σ] [Finite τ]
    {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hKuch : KucharzCurveApproximationConjecture.{u})
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hYrc : IsRationallyConnected Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) :
    f ∈ closure {g : C(X, Y) | IsRegularMap g} := by
  cases nonempty_fintype τ
  exact (mem_closure_regularMap_iff_of_isCompact hXcomp).mpr fun _ hε ↦
    kucharz_curveApprox_of_conjecture.{u, v, w} hKuch hX hXcomp hXns hXdim hYrc hYirr hYns f hε

end PaperLib.Geometry.RetractRational
