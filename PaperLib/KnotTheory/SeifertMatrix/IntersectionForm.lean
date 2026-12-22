module

public import PaperLib.KnotTheory.Slice.FoxMilnor
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# The Alternating Seifert Intersection Form, Symplectic Normal Form, and Knot Determinant

Given a square matrix `V : Matrix ι ι R` over a commutative ring `R`, its skew-symmetrization
`seifertIntersection V = V - Vᵀ` represents the homological intersection pairing on a Seifert
surface. When the boundary is a single connected knot component, Poincaré–Lefschetz duality and
Cayley's Pfaffian identity normalize this alternating pairing to determinant `1`, singling out
*knot Seifert matrices* (`IsKnotSeifertMatrix V`).

This module develops:
1. **Alternating Seifert intersection matrix**: `seifertIntersection`, closure under transposition,
   negation, principal submatrices, matrix congruence, block-diagonal sums, and ring homomorphisms,
   odd-dimensional determinant vanishing, even-dimensional Pfaffian squareness, nonnegativity and
   unit characterization over `ℤ`, and determinant invariance under elementary enlargements.
2. **Knot Seifert matrices**: `IsKnotSeifertMatrix`, equivalence with `Δ_V(1) = 1`, even-cardinality
   forcing over nontrivial rings, `ℤ`-unit characterization, structural closure properties, and
   explicit `[Nontrivial R]` positive and negative witnesses (`trefoilSeifertMatrix`,
   `figureEightSeifertMatrix`, `stevedoreSeifertMatrix`, and `0 : Matrix (Fin 2) (Fin 2) R`).
3. **Symplectic normal form over principal ideal domains and `ℤ`**: `LinearMap.BilinForm.IsAlt`
   symplectic bases `b : Module.Basis (Fin g ⊕ Fin g) R M` with Gram matrix `Matrix.J (Fin g) R`
   for perfect alternating pairings on finitely generated free PID modules, and unimodular
   congruence of integral knot Seifert intersection forms to `Matrix.J (Fin g) ℤ` and
   `Matrix.symplecticBlockDiag g ℤ`.
4. **`S`-equivalence invariance and the knot determinant**: knot Seifert matrix invariance on
   `IntegralSquareMatrix`, `knotDeterminant V = |Δ_V(-1)| = |det(V + Vᵀ)|`, `S`-equivalence
   invariance, oddness and positivity of `knotDeterminant V` for integral knot Seifert matrices,
   and exact evaluations on `3₁`, `4₁`, and `6₁`.

## Main declarations

* `TauCeti.KnotTheory.seifertIntersection`, `TauCeti.KnotTheory.isAlternating_seifertIntersection`,
  `TauCeti.KnotTheory.det_seifertIntersection_eq_zero_of_odd`,
  `TauCeti.KnotTheory.isSquare_det_seifertIntersection_of_even`,
  `TauCeti.KnotTheory.det_seifertIntersection_nonneg`,
  `TauCeti.KnotTheory.isUnit_det_seifertIntersection_iff`,
  `TauCeti.KnotTheory.det_seifertIntersection_enlargeColumn`,
  `TauCeti.KnotTheory.det_seifertIntersection_enlargeRow`: alternating intersection matrix `V - Vᵀ`
  and its determinant properties.
* `TauCeti.KnotTheory.IsKnotSeifertMatrix`, `TauCeti.KnotTheory.IsKnotSeifertMatrix.even_card`,
  `TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.IsKnotSeifertMatrix`: knot Seifert matrix predicate
  `det(V - Vᵀ) = 1`, closure rules, and `[Nontrivial R]` witnesses.
* `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_of_isPerfPair`,
  `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_int`,
  `TauCeti.KnotTheory.IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_J`,
  `TauCeti.KnotTheory.IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_J_of_equiv`,
  `TauCeti.KnotTheory.IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_symplecticBlockDiag`,
  `IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_symplecticBlockDiag_of_equiv`:
  Frobenius–Darboux symplectic normal form over PIDs and `ℤ`.
* `TauCeti.KnotTheory.knotDeterminant`,
  `TauCeti.KnotTheory.knotDeterminant_eq_natAbs_det_add_transpose`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.det_seifertIntersection_eq`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.isKnotSeifertMatrix_iff`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.knotDeterminant_eq`,
  `TauCeti.KnotTheory.IsKnotSeifertMatrix.odd_knotDeterminant`,
  `TauCeti.KnotTheory.IsKnotSeifertMatrix.knotDeterminant_pos`: knot determinant `|Δ_V(-1)|`,
  `S`-equivalence invariance, oddness, positivity, and genus-one evaluations.
-/

@[expose] public section

open Matrix LaurentPolynomial

/-! ### Symplectic normal form for perfect alternating bilinear forms over PIDs and `ℤ` -/

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule

section SymplecticPID

/-- Equivalence reindexing `Fin 2 ⊕ (Fin m ⊕ Fin m)` as `Fin (m + 1) ⊕ Fin (m + 1)` by prepending
the two hyperbolic basis indices `0, 1 : Fin 2` to the two summands. -/
def finTwoProdFinSumEquiv (m : ℕ) :
    Fin 2 ⊕ (Fin m ⊕ Fin m) ≃ Fin (m + 1) ⊕ Fin (m + 1) where
  toFun
    | Sum.inl i => if i = 0 then Sum.inl 0 else Sum.inr 0
    | Sum.inr (Sum.inl a) => Sum.inl a.succ
    | Sum.inr (Sum.inr a) => Sum.inr a.succ
  invFun
    | Sum.inl x => Fin.cases (Sum.inl 0) (fun a ↦ Sum.inr (Sum.inl a)) x
    | Sum.inr x => Fin.cases (Sum.inl 1) (fun a ↦ Sum.inr (Sum.inr a)) x
  left_inv x := by
    rcases x with i | (a | a)
    · fin_cases i <;> simp
    · simp
    · simp
  right_inv y := by rcases y with x | x <;> cases x using Fin.cases <;> simp

private theorem apply_cons_cons_eq_J_commRing {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : BilinForm R M} (hB : B.IsAlt) {e f : M} (hfe : B f e = 1) {m : ℕ}
    {c : Fin m ⊕ Fin m → M} (hc : ∀ x y, B (c x) (c y) = Matrix.J (Fin m) R x y)
    (hec : ∀ x, B e (c x) = 0) (hfc : ∀ x, B f (c x) = 0) (x y : Fin (m + 1) ⊕ Fin (m + 1)) :
    B (Sum.elim (Fin.cons e fun a ↦ c (Sum.inl a)) (Fin.cons f fun a ↦ c (Sum.inr a)) x)
        (Sum.elim (Fin.cons e fun a ↦ c (Sum.inl a)) (Fin.cons f fun a ↦ c (Sum.inr a)) y) =
      Matrix.J (Fin (m + 1)) R x y := by
  have hef : B e f = -1 := by rw [← hB.neg_eq, hfe]
  have hce : ∀ x, B (c x) e = 0 := fun x ↦ by rw [← hB.neg_eq, hec, neg_zero]
  have hcf : ∀ x, B (c x) f = 0 := fun x ↦ by rw [← hB.neg_eq, hfc, neg_zero]
  rcases x with x | x <;> rcases y with y | y <;>
    induction x using Fin.cases <;> induction y using Fin.cases <;>
    simp [Matrix.J, Matrix.fromBlocks, hfe, hef, hB.self_eq_zero, hc, hec, hfc, hce, hcf,
      Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero, fun a : Fin m ↦ (Fin.succ_ne_zero a).symm]

private theorem isCompl_span_pair_orthogonal {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : BilinForm R M} (hB : B.IsAlt) {e f : M} (hfe : B f e = 1) :
    IsCompl (span R {e, f}) (B.orthogonal (span R {e, f})) := by
  have hef : B e f = -1 := by rw [← hB.neg_eq, hfe]
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]
    intro x ⟨hx_span, hx_orth⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx_span
    obtain ⟨hex, hfx⟩ : B e (a • e + b • f) = 0 ∧ B f (a • e + b • f) = 0 := by
      simpa [LinearMap.BilinForm.orthogonal] using hx_orth
    simp only [map_add, map_smul, hfe, hef, hB.self_eq_zero, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, mul_neg, neg_eq_zero] at hex hfx
    simp [hex, hfx]
  · rw [Submodule.eq_top_iff']
    intro u
    have hmem : u - B f u • e + B e u • f ∈ B.orthogonal (span R {e, f}) :=
      hB.sub_smul_add_smul_mem_orthogonal_span_pair hfe u
    have hspan : B f u • e - B e u • f ∈ span R {e, f} :=
      sub_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
    have heq : (B f u • e - B e u • f) + (u - B f u • e + B e u • f) = u := by abel
    exact heq ▸ Submodule.add_mem_sup hspan hmem

private theorem exists_basis_toMatrix_eq_J_pid_aux {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∀ n : ℕ, ∀ (M : Type*) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M],
      Module.finrank R M = n → ∀ (B : BilinForm R M), B.IsAlt → B.IsPerfPair →
        ∃ (g : ℕ) (b : Basis (Fin g ⊕ Fin g) R M), BilinForm.toMatrix b B = Matrix.J (Fin g) R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M _ _ _ _ hn B hB hperf
    let b₀ : Basis (Fin (Module.finrank R M)) R M := Module.finBasis R M
    by_cases hn0 : n = 0
    · have h0 : Module.finrank R M = 0 := hn.trans hn0
      have : IsEmpty (Fin (Module.finrank R M)) := by rw [h0]; infer_instance
      have : Subsingleton M := b₀.repr.toEquiv.subsingleton
      exact ⟨0, Basis.empty M, Matrix.ext fun i ↦ i.elim Fin.elim0 Fin.elim0⟩
    · have hpos : 0 < Module.finrank R M := by omega
      let i₀ : Fin (Module.finrank R M) := ⟨0, hpos⟩
      let e : M := b₀ i₀
      obtain ⟨f, hf⟩ := (LinearMap.IsPerfPair.bijective_left B).surjective (b₀.coord i₀)
      have hfe : B f e = 1 := by rw [hf]; simp [e]
      set H := span R {e, f}
      set Z := B.orthogonal H
      have hc : IsCompl H Z := isCompl_span_pair_orthogonal hB hfe
      have hli : LinearIndependent R ![e, f] := hB.linearIndependent_pair_of_apply_eq_one hfe
      have hrange : Set.range ![e, f] = {e, f} := Matrix.range_cons_cons_empty e f ![]
      let bH : Basis (Fin 2) R H :=
        (Basis.span hli).map (LinearEquiv.ofEq _ _ (congrArg (span R) hrange))
      have hbH0 : (bH 0 : M) = e := by simp [bH]
      have hbH1 : (bH 1 : M) = f := by simp [bH]
      let bZ : Basis (Fin (Module.finrank R Z)) R Z := Module.finBasis R Z
      let bHZ : Basis (Fin 2 ⊕ Fin (Module.finrank R Z)) R M :=
        (bH.prod bZ).map (Submodule.prodEquivOfIsCompl H Z hc)
      have hbHZ_inl (i : Fin 2) : bHZ (Sum.inl i) = (bH i : M) := by simp [bHZ]
      have hbHZ_inr (j : Fin (Module.finrank R Z)) : bHZ (Sum.inr j) = (bZ j : M) := by simp [bHZ]
      have hrank : 2 + Module.finrank R Z = n := by
        have hcard := Fintype.card_congr (bHZ.indexEquiv b₀)
        simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
      have hblock : BilinForm.toMatrix bHZ B =
          fromBlocks (BilinForm.toMatrix bH (B.restrict H)) 0 0
            (BilinForm.toMatrix bZ (B.restrict Z)) := by
        ext (i | i) (j | j)
        · simp [BilinForm.toMatrix_apply, hbHZ_inl]
        · simp [BilinForm.toMatrix_apply, hbHZ_inl, hbHZ_inr, (bZ j).property (bH i)
            (bH i).property]
        · have horth : B (bZ i) (bH j) = 0 := by
            rw [← hB.neg_eq, (bZ i).property (bH j) (bH j).property, neg_zero]
          simp [BilinForm.toMatrix_apply, hbHZ_inl, hbHZ_inr, horth]
        · simp [BilinForm.toMatrix_apply, hbHZ_inr]
      have hdet_HZ : IsUnit (BilinForm.toMatrix bHZ B).det :=
        bHZ.isUnit_det_of_isPerfPair bHZ B hperf
      have hdet_H : (BilinForm.toMatrix bH (B.restrict H)).det = 1 := by
        have hef : B e f = -1 := by rw [← hB.neg_eq, hfe]
        rw [Matrix.det_fin_two]
        simp [BilinForm.toMatrix_apply, hbH0, hbH1, hfe, hef, hB.self_eq_zero]
      have hdet_Z : IsUnit (BilinForm.toMatrix bZ (B.restrict Z)).det := by
        rwa [hblock, Matrix.det_fromBlocks_zero₂₁, hdet_H, one_mul] at hdet_HZ
      have hperf_Z : (B.restrict Z).IsPerfPair :=
        bZ.isPerfPair_of_isUnit_det bZ (B.restrict Z) hdet_Z
      have halt_Z : (B.restrict Z).IsAlt := fun z ↦ hB.self_eq_zero z
      obtain ⟨m, c, hcJ⟩ := ih (Module.finrank R Z) (by omega) Z rfl (B.restrict Z) halt_Z hperf_Z
      have hc_apply (x y : Fin m ⊕ Fin m) : B (c x) (c y) = Matrix.J (Fin m) R x y := by
        simpa [BilinForm.toMatrix_apply] using congrFun (congrFun hcJ x) y
      have hec (x : Fin m ⊕ Fin m) : B e (c x) = 0 := (c x).property e (subset_span (by simp))
      have hfc (x : Fin m ⊕ Fin m) : B f (c x) = 0 := (c x).property f (subset_span (by simp))
      let bHc : Basis (Fin 2 ⊕ (Fin m ⊕ Fin m)) R M :=
        (bH.prod c).map (Submodule.prodEquivOfIsCompl H Z hc)
      let b : Basis (Fin (m + 1) ⊕ Fin (m + 1)) R M := bHc.reindex (finTwoProdFinSumEquiv m)
      have hb_apply (x : Fin (m + 1) ⊕ Fin (m + 1)) :
          b x = Sum.elim (Fin.cons e fun a ↦ (c (Sum.inl a) : M))
            (Fin.cons f fun a ↦ (c (Sum.inr a) : M)) x := by
        rcases x with x | x <;> cases x using Fin.cases <;>
          simp [b, bHc, finTwoProdFinSumEquiv, hbH0, hbH1]
      refine ⟨m + 1, b, Matrix.ext fun x y ↦ ?_⟩
      rw [BilinForm.toMatrix_apply, hb_apply, hb_apply]
      exact apply_cons_cons_eq_J_commRing hB hfe hc_apply hec hfc x y

/-- **Frobenius–Darboux symplectic basis theorem over a principal ideal domain.** Every alternating
bilinear form `B` on a finitely generated free module `M` over a principal ideal domain `R` that
forms a perfect pairing (`B.IsPerfPair`, equivalently having unit Gram determinant in any finite
basis) admits a symplectic `R`-basis `b : Module.Basis (Fin g ⊕ Fin g) R M` in which its Gram
matrix is `Matrix.J (Fin g) R`. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_of_isPerfPair {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {B : BilinForm R M} (hB : B.IsAlt) (hperf : B.IsPerfPair) :
    ∃ (g : ℕ) (b : Basis (Fin g ⊕ Fin g) R M), BilinForm.toMatrix b B = Matrix.J (Fin g) R :=
  exists_basis_toMatrix_eq_J_pid_aux (Module.finrank R M) M rfl B hB hperf

/-- **Symplectic basis theorem over `ℤ`.** Every unimodular (`B.IsPerfPair`) alternating bilinear
form `B` on a finitely generated free `ℤ`-module `M` admits a `ℤ`-basis indexed by
`Fin g ⊕ Fin g` in which its Gram matrix is `Matrix.J (Fin g) ℤ`. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_int {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {B : BilinForm ℤ M} (hB : B.IsAlt)
    (hperf : B.IsPerfPair) :
    ∃ (g : ℕ) (b : Basis (Fin g ⊕ Fin g) ℤ M), BilinForm.toMatrix b B = Matrix.J (Fin g) ℤ :=
  hB.exists_basis_toMatrix_eq_J_of_isPerfPair hperf

/-- Variant of `IsAlt.exists_basis_toMatrix_eq_J_of_isPerfPair` taking unit Gram determinant in a
given finite basis `b₀`. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_of_isUnit_det {R M ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    (b₀ : Basis ι R M) {B : BilinForm R M} (hB : B.IsAlt)
    (hdet : IsUnit (BilinForm.toMatrix b₀ B).det) :
    ∃ (g : ℕ) (b : Basis (Fin g ⊕ Fin g) R M), BilinForm.toMatrix b B = Matrix.J (Fin g) R := by
  have : Module.Free R M := .of_basis b₀
  have : Module.Finite R M := .of_basis b₀
  exact hB.exists_basis_toMatrix_eq_J_of_isPerfPair (b₀.isPerfPair_of_isUnit_det b₀ B hdet)

end SymplecticPID

end LinearMap.BilinForm

namespace TauCeti.KnotTheory

/-! ### Alternating Seifert intersection matrix -/

section SeifertIntersectionAddCommGroup

variable {R S ι κ : Type*} [AddCommGroup R] [AddCommGroup S]

/-- The **Seifert intersection matrix** `V - Vᵀ` of a square matrix `V`, representing the
antisymmetrized homological intersection pairing associated to `V`. -/
def seifertIntersection (V : Matrix ι ι R) : Matrix ι ι R := V - Vᵀ

/-- Unfolding identity for `seifertIntersection`. -/
theorem seifertIntersection_def (V : Matrix ι ι R) : seifertIntersection V = V - Vᵀ := rfl

/-- Entrywise evaluation of `seifertIntersection V`. -/
@[simp, grind =]
theorem seifertIntersection_apply (V : Matrix ι ι R) (i j : ι) :
    seifertIntersection V i j = V i j - V j i := rfl

/-- The Seifert intersection matrix of the zero matrix is zero. -/
@[simp]
theorem seifertIntersection_zero : seifertIntersection (0 : Matrix ι ι R) = 0 := by
  simp [seifertIntersection]

/-- Every Seifert intersection matrix is skew-symmetric: `(V - Vᵀ)ᵀ = -(V - Vᵀ)`. -/
@[simp]
theorem transpose_seifertIntersection (V : Matrix ι ι R) :
    (seifertIntersection V)ᵀ = -seifertIntersection V := by
  simp [seifertIntersection]

/-- Transposing `V` negates `seifertIntersection V`. -/
@[simp]
theorem seifertIntersection_transpose (V : Matrix ι ι R) :
    seifertIntersection Vᵀ = -seifertIntersection V := by
  simp [seifertIntersection]

/-- Negating `V` negates `seifertIntersection V`. -/
@[simp]
theorem seifertIntersection_neg (V : Matrix ι ι R) :
    seifertIntersection (-V) = -seifertIntersection V := by
  ext i j; simp [seifertIntersection]; abel

/-- Principal submatrix formation commutes with `seifertIntersection`. -/
@[simp]
theorem seifertIntersection_submatrix (V : Matrix ι ι R) (e : κ → ι) :
    seifertIntersection (V.submatrix e e) = (seifertIntersection V).submatrix e e := by
  ext i j; simp

/-- Orthogonal block sum commutes with `seifertIntersection`. -/
@[simp]
theorem seifertIntersection_fromBlocks_zero (V : Matrix ι ι R) (W : Matrix κ κ R) :
    seifertIntersection (Matrix.fromBlocks V 0 0 W) =
      Matrix.fromBlocks (seifertIntersection V) 0 0 (seifertIntersection W) := by
  ext (i | i) (j | j) <;> simp

/-- Entrywise application of an additive homomorphism commutes with `seifertIntersection`. -/
@[simp]
theorem map_seifertIntersection {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)
    (V : Matrix ι ι R) :
    (seifertIntersection V).map f = seifertIntersection (V.map f) := by
  ext i j; simp

/-- Every Seifert intersection matrix `V - Vᵀ` is alternating (`(V - Vᵀ)ᵀ = -(V - Vᵀ)` and
`(V - Vᵀ) i i = 0` for all `i`), without any characteristic assumption on `R`. -/
theorem isAlternating_seifertIntersection (V : Matrix ι ι R) :
    (seifertIntersection V).IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨transpose_seifertIntersection V, fun i ↦ sub_self (V i i)⟩

end SeifertIntersectionAddCommGroup

section SeifertIntersectionRing

variable {R ι κ : Type*}

/-- Matrix congruence `P * V * Pᵀ` acts by congruence on `seifertIntersection V`. -/
theorem seifertIntersection_congr [CommRing R] [Fintype ι] (P : Matrix κ ι R) (V : Matrix ι ι R) :
    seifertIntersection (P * V * Pᵀ) = P * seifertIntersection V * Pᵀ := by
  simp only [seifertIntersection_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

section CommRing

variable [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Congruence `V ↦ P * V * Pᵀ` multiplies `(seifertIntersection V).det` by `P.det ^ 2`. -/
theorem det_seifertIntersection_congr (P V : Matrix ι ι R) :
    (seifertIntersection (P * V * Pᵀ)).det = P.det ^ 2 * (seifertIntersection V).det := by
  rw [seifertIntersection_congr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- Evaluating the Conway-normalized Alexander polynomial at `T = 1` recovers the determinant of
`seifertIntersection V`. -/
theorem eval₂_one_alexander_eq_det_seifertIntersection (V : Matrix ι ι R) :
    eval₂ (RingHom.id R) 1 (alexander V) = (seifertIntersection V).det :=
  eval₂_one_alexander V

/-- **Odd-dimensional vanishing of the Seifert intersection determinant.** Over any commutative
ring `R`, if `Fintype.card ι` is odd, then `(seifertIntersection V).det = 0`. -/
theorem det_seifertIntersection_eq_zero_of_odd (V : Matrix ι ι R) (hodd : Odd (Fintype.card ι)) :
    (seifertIntersection V).det = 0 :=
  (isAlternating_seifertIntersection V).det_eq_zero_of_odd hodd

/-- **Cayley's Pfaffian identity for the Seifert intersection matrix.** Along any bijection
`e : Fin (2 * g) ≃ ι`, `(seifertIntersection V).det` equals the square of the Pfaffian of
`(seifertIntersection V).submatrix e e`. -/
theorem det_seifertIntersection_eq_pfaffian_sq {g : ℕ} (V : Matrix ι ι R) (e : Fin (2 * g) ≃ ι) :
    (seifertIntersection V).det =
      ((isAlternating_seifertIntersection V).submatrix e).pfaffian ^ 2 := by
  rw [((isAlternating_seifertIntersection V).submatrix e).pfaffian_sq_eq_det,
    Matrix.det_submatrix_equiv_self]

/-- **Pfaffian squareness of the Seifert intersection determinant.** Over any commutative ring `R`,
if `Fintype.card ι` is even, then `(seifertIntersection V).det` is a square in `R`. -/
theorem isSquare_det_seifertIntersection_of_even (V : Matrix ι ι R)
    (heven : Even (Fintype.card ι)) : IsSquare (seifertIntersection V).det :=
  (isAlternating_seifertIntersection V).isSquare_det_of_even heven

/-- Elementary column enlargement preserves the determinant of `seifertIntersection`. -/
@[simp]
theorem det_seifertIntersection_enlargeColumn (V : Matrix ι ι R) (ξ : ι → R) :
    (seifertIntersection (enlargeColumn V ξ)).det = (seifertIntersection V).det := by
  rw [← eval₂_one_alexander_eq_det_seifertIntersection, alexander_enlargeColumn,
    eval₂_one_alexander_eq_det_seifertIntersection]

/-- Elementary row enlargement preserves the determinant of `seifertIntersection`. -/
@[simp]
theorem det_seifertIntersection_enlargeRow (V : Matrix ι ι R) (η : ι → R) :
    (seifertIntersection (enlargeRow V η)).det = (seifertIntersection V).det := by
  rw [← eval₂_one_alexander_eq_det_seifertIntersection, alexander_enlargeRow,
    eval₂_one_alexander_eq_det_seifertIntersection]

/-- Canonically reindexed column enlargement preserves `(seifertIntersection V).det`. -/
@[simp]
theorem det_seifertIntersection_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (ξ : Fin n → R) :
    (seifertIntersection (enlargeColumnFin V ξ)).det = (seifertIntersection V).det := by
  rw [enlargeColumnFin_def, seifertIntersection_submatrix, Matrix.det_submatrix_equiv_self,
    det_seifertIntersection_enlargeColumn]

/-- Canonically reindexed row enlargement preserves `(seifertIntersection V).det`. -/
@[simp]
theorem det_seifertIntersection_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (η : Fin n → R) :
    (seifertIntersection (enlargeRowFin V η)).det = (seifertIntersection V).det := by
  rw [enlargeRowFin_def, seifertIntersection_submatrix, Matrix.det_submatrix_equiv_self,
    det_seifertIntersection_enlargeRow]

end CommRing

section Int

variable [Fintype ι] [DecidableEq ι]

/-- Over `ℤ`, the determinant of `seifertIntersection V` is always nonnegative (`0` in odd size,
and an integer square in even size). -/
theorem det_seifertIntersection_nonneg (V : Matrix ι ι ℤ) : 0 ≤ (seifertIntersection V).det := by
  rcases Nat.even_or_odd (Fintype.card ι) with heven | hodd
  · obtain ⟨m, hm⟩ := isSquare_det_seifertIntersection_of_even V heven
    exact hm ▸ mul_self_nonneg m
  · rw [det_seifertIntersection_eq_zero_of_odd V hodd]

/-- Over `ℤ`, `(seifertIntersection V).det` is a unit (`±1`) if and only if it equals `1`. -/
theorem isUnit_det_seifertIntersection_iff (V : Matrix ι ι ℤ) :
    IsUnit (seifertIntersection V).det ↔ (seifertIntersection V).det = 1 := by
  refine ⟨fun hu ↦ ?_, fun h1 ↦ h1 ▸ isUnit_one⟩
  have hnonneg := det_seifertIntersection_nonneg V
  rcases Int.isUnit_eq_one_or hu with h1 | hm1 <;> omega

end Int

end SeifertIntersectionRing

/-! ### Knot Seifert matrices and structural closure -/

section IsKnotSeifertMatrix

variable {R S ι κ : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

/-- A finite square matrix `V : Matrix ι ι R` over a commutative ring `R` is a **knot Seifert
matrix** if its alternating Seifert intersection matrix `V - Vᵀ` has determinant `1`. -/
def IsKnotSeifertMatrix (V : Matrix ι ι R) : Prop := (seifertIntersection V).det = 1

/-- Unfolding identity for `IsKnotSeifertMatrix`. -/
theorem isKnotSeifertMatrix_def (V : Matrix ι ι R) :
    IsKnotSeifertMatrix V = ((seifertIntersection V).det = 1) := rfl

/-- Characterization of `IsKnotSeifertMatrix V` directly as `(V - Vᵀ).det = 1`. -/
@[grind =]
theorem isKnotSeifertMatrix_iff {V : Matrix ι ι R} :
    IsKnotSeifertMatrix V ↔ (V - Vᵀ).det = 1 := Iff.rfl

/-- Every knot Seifert matrix satisfies `Δ_V(1) = 1`. -/
theorem IsKnotSeifertMatrix.eval₂_one_alexander {V : Matrix ι ι R} (hV : IsKnotSeifertMatrix V) :
    eval₂ (RingHom.id R) 1 (alexander V) = 1 := by
  rw [TauCeti.KnotTheory.eval₂_one_alexander, isKnotSeifertMatrix_iff.mp hV]

/-- A finite square matrix `V` is a knot Seifert matrix if and only if `Δ_V(1) = 1`. -/
theorem isKnotSeifertMatrix_iff_eval₂_one_alexander (V : Matrix ι ι R) :
    IsKnotSeifertMatrix V ↔ eval₂ (RingHom.id R) 1 (alexander V) = 1 := by
  rw [eval₂_one_alexander, isKnotSeifertMatrix_iff]

/-- Over a nontrivial commutative ring `R`, every knot Seifert matrix has even index cardinality. -/
theorem IsKnotSeifertMatrix.even_card [Nontrivial R] {V : Matrix ι ι R}
    (hV : IsKnotSeifertMatrix V) : Even (Fintype.card ι) := by
  rcases Nat.even_or_odd (Fintype.card ι) with heven | hodd
  · exact heven
  · have h1 : (seifertIntersection V).det = 1 := hV
    exact False.elim (one_ne_zero (h1.symm.trans (det_seifertIntersection_eq_zero_of_odd V hodd)))

/-- Over a nontrivial commutative ring `R`, every knot Seifert matrix has size `2 * g` for a unique
genus `g = Fintype.card ι / 2`. -/
theorem IsKnotSeifertMatrix.exists_card_eq_two_mul [Nontrivial R] {V : Matrix ι ι R}
    (hV : IsKnotSeifertMatrix V) : ∃ g : ℕ, Fintype.card ι = 2 * g := by
  obtain ⟨g, hg⟩ := hV.even_card; exact ⟨g, by omega⟩

/-- Over `ℤ`, a square matrix `V` is a knot Seifert matrix if and only if `(V - Vᵀ).det` is a unit
(`±1`), since alternating integer determinants are nonnegative. -/
theorem isKnotSeifertMatrix_int_iff_isUnit (V : Matrix ι ι ℤ) :
    IsKnotSeifertMatrix V ↔ IsUnit (V - Vᵀ).det :=
  (isUnit_det_seifertIntersection_iff V).symm

/-- Every matrix on an empty index type is a knot Seifert matrix (`det = 1`). -/
@[simp]
theorem isKnotSeifertMatrix_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) :
    IsKnotSeifertMatrix V := by
  simp [IsKnotSeifertMatrix]

/-- Simultaneous bijective reindexing preserves `IsKnotSeifertMatrix`. -/
theorem IsKnotSeifertMatrix.submatrix_equiv [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {V : Matrix ι ι R} (hV : IsKnotSeifertMatrix V) :
    IsKnotSeifertMatrix (V.submatrix e e) := by
  simpa [IsKnotSeifertMatrix] using hV

/-- Simultaneous bijective reindexing preserves and reflects `IsKnotSeifertMatrix`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_submatrix_equiv_iff [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (V : Matrix ι ι R) :
    IsKnotSeifertMatrix (V.submatrix e e) ↔ IsKnotSeifertMatrix V := by
  simp [IsKnotSeifertMatrix]

/-- Congruence `V ↦ P * V * Pᵀ` by any matrix with `P.det ^ 2 = 1` preserves
`IsKnotSeifertMatrix`. -/
theorem IsKnotSeifertMatrix.congr_of_det_sq_eq_one {P V : Matrix ι ι R} (hP : P.det ^ 2 = 1)
    (hV : IsKnotSeifertMatrix V) : IsKnotSeifertMatrix (P * V * Pᵀ) := by
  rwa [IsKnotSeifertMatrix, det_seifertIntersection_congr, hP, one_mul]

/-- Congruence `V ↦ P * V * Pᵀ` by any matrix with `P.det ^ 2 = 1` preserves and reflects
`IsKnotSeifertMatrix`. -/
theorem isKnotSeifertMatrix_congr_iff_of_det_sq_eq_one {P : Matrix ι ι R} (hP : P.det ^ 2 = 1)
    (V : Matrix ι ι R) :
    IsKnotSeifertMatrix (P * V * Pᵀ) ↔ IsKnotSeifertMatrix V := by
  rw [IsKnotSeifertMatrix, IsKnotSeifertMatrix, det_seifertIntersection_congr, hP, one_mul]

/-- Entrywise application of a ring homomorphism preserves `IsKnotSeifertMatrix`. -/
theorem IsKnotSeifertMatrix.map (f : R →+* S) {V : Matrix ι ι R} (hV : IsKnotSeifertMatrix V) :
    IsKnotSeifertMatrix (V.map f) := by
  rw [IsKnotSeifertMatrix, ← map_seifertIntersection f, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, hV, map_one]

/-- Transposing a knot Seifert matrix preserves `IsKnotSeifertMatrix`. -/
theorem IsKnotSeifertMatrix.transpose {V : Matrix ι ι R} (hV : IsKnotSeifertMatrix V) :
    IsKnotSeifertMatrix Vᵀ := by
  rw [isKnotSeifertMatrix_iff_eval₂_one_alexander, alexander_transpose]
  exact hV.eval₂_one_alexander

/-- Transposing a matrix preserves and reflects `IsKnotSeifertMatrix`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_transpose_iff (V : Matrix ι ι R) :
    IsKnotSeifertMatrix Vᵀ ↔ IsKnotSeifertMatrix V :=
  ⟨fun h ↦ by simpa using h.transpose, IsKnotSeifertMatrix.transpose⟩

/-- Negating a knot Seifert matrix preserves `IsKnotSeifertMatrix`. -/
theorem IsKnotSeifertMatrix.neg {V : Matrix ι ι R} (hV : IsKnotSeifertMatrix V) :
    IsKnotSeifertMatrix (-V) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · obtain ⟨g, hg⟩ := hV.exists_card_eq_two_mul
    rw [isKnotSeifertMatrix_iff_eval₂_one_alexander, alexander_neg V hg]
    exact hV.eval₂_one_alexander

/-- Negating a matrix preserves and reflects `IsKnotSeifertMatrix`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_neg_iff (V : Matrix ι ι R) :
    IsKnotSeifertMatrix (-V) ↔ IsKnotSeifertMatrix V :=
  ⟨fun h ↦ by simpa using h.neg, IsKnotSeifertMatrix.neg⟩

/-- Orthogonal block sum of two knot Seifert matrices is a knot Seifert matrix. -/
theorem IsKnotSeifertMatrix.fromBlocks_zero [Fintype κ] [DecidableEq κ] {V : Matrix ι ι R}
    {W : Matrix κ κ R} (hV : IsKnotSeifertMatrix V) (hW : IsKnotSeifertMatrix W) :
    IsKnotSeifertMatrix (Matrix.fromBlocks V 0 0 W) := by
  rw [IsKnotSeifertMatrix, seifertIntersection_fromBlocks_zero, Matrix.det_fromBlocks_zero₂₁,
    hV, hW, mul_one]

/-- Elementary column enlargement preserves and reflects `IsKnotSeifertMatrix`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_enlargeColumn_iff (V : Matrix ι ι R) (ξ : ι → R) :
    IsKnotSeifertMatrix (enlargeColumn V ξ) ↔ IsKnotSeifertMatrix V := by
  rw [IsKnotSeifertMatrix, IsKnotSeifertMatrix, det_seifertIntersection_enlargeColumn]

/-- Elementary column enlargement preserves `IsKnotSeifertMatrix`. -/
theorem IsKnotSeifertMatrix.enlargeColumn {V : Matrix ι ι R} (hV : IsKnotSeifertMatrix V)
    (ξ : ι → R) : IsKnotSeifertMatrix (TauCeti.KnotTheory.enlargeColumn V ξ) :=
  (isKnotSeifertMatrix_enlargeColumn_iff V ξ).mpr hV

/-- Elementary row enlargement preserves and reflects `IsKnotSeifertMatrix`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_enlargeRow_iff (V : Matrix ι ι R) (η : ι → R) :
    IsKnotSeifertMatrix (enlargeRow V η) ↔ IsKnotSeifertMatrix V := by
  rw [IsKnotSeifertMatrix, IsKnotSeifertMatrix, det_seifertIntersection_enlargeRow]

/-- Elementary row enlargement preserves `IsKnotSeifertMatrix`. -/
theorem IsKnotSeifertMatrix.enlargeRow {V : Matrix ι ι R} (hV : IsKnotSeifertMatrix V)
    (η : ι → R) : IsKnotSeifertMatrix (TauCeti.KnotTheory.enlargeRow V η) :=
  (isKnotSeifertMatrix_enlargeRow_iff V η).mpr hV

/-- Canonically reindexed column enlargement preserves and reflects `IsKnotSeifertMatrix`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_enlargeColumnFin_iff {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (ξ : Fin n → R) :
    IsKnotSeifertMatrix (enlargeColumnFin V ξ) ↔ IsKnotSeifertMatrix V := by
  rw [IsKnotSeifertMatrix, IsKnotSeifertMatrix, det_seifertIntersection_enlargeColumnFin]

/-- Canonically reindexed row enlargement preserves and reflects `IsKnotSeifertMatrix`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_enlargeRowFin_iff {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (η : Fin n → R) :
    IsKnotSeifertMatrix (enlargeRowFin V η) ↔ IsKnotSeifertMatrix V := by
  rw [IsKnotSeifertMatrix, IsKnotSeifertMatrix, det_seifertIntersection_enlargeRowFin]

end IsKnotSeifertMatrix

/-! ### Concrete `[Nontrivial R]` positive and negative witnesses -/

section Witnesses

/-- The right-handed trefoil Seifert matrix `V_{3₁}` is an integral knot Seifert matrix. -/
theorem isKnotSeifertMatrix_trefoilSeifertMatrix : IsKnotSeifertMatrix trefoilSeifertMatrix :=
  isKnotSeifertMatrix_iff.mpr det_sub_transpose_trefoilSeifertMatrix

/-- The right-handed trefoil Seifert matrix mapped into any commutative ring `R` is a knot Seifert
matrix. -/
theorem isKnotSeifertMatrix_map_trefoilSeifertMatrix (R : Type*) [CommRing R] :
    IsKnotSeifertMatrix (trefoilSeifertMatrix.map (Int.castRingHom R)) :=
  isKnotSeifertMatrix_trefoilSeifertMatrix.map (Int.castRingHom R)

/-- The figure-eight Seifert matrix `V_{4₁}` is an integral knot Seifert matrix. -/
theorem isKnotSeifertMatrix_figureEightSeifertMatrix :
    IsKnotSeifertMatrix figureEightSeifertMatrix :=
  isKnotSeifertMatrix_iff.mpr det_sub_transpose_figureEightSeifertMatrix

/-- The figure-eight Seifert matrix mapped into any commutative ring `R` is a knot Seifert
matrix. -/
theorem isKnotSeifertMatrix_map_figureEightSeifertMatrix (R : Type*) [CommRing R] :
    IsKnotSeifertMatrix (figureEightSeifertMatrix.map (Int.castRingHom R)) :=
  isKnotSeifertMatrix_figureEightSeifertMatrix.map (Int.castRingHom R)

/-- The stevedore Seifert matrix `V_{6₁}` is an integral knot Seifert matrix. -/
theorem isKnotSeifertMatrix_stevedoreSeifertMatrix : IsKnotSeifertMatrix stevedoreSeifertMatrix :=
  isKnotSeifertMatrix_iff.mpr det_sub_transpose_stevedoreSeifertMatrix

/-- The stevedore Seifert matrix mapped into any commutative ring `R` is a knot Seifert matrix. -/
theorem isKnotSeifertMatrix_map_stevedoreSeifertMatrix (R : Type*) [CommRing R] :
    IsKnotSeifertMatrix (stevedoreSeifertMatrix.map (Int.castRingHom R)) :=
  isKnotSeifertMatrix_stevedoreSeifertMatrix.map (Int.castRingHom R)

/-- Positive witness on `Fin 2`: there exists a `2 × 2` knot Seifert matrix over every commutative
ring `R` (in particular over every nontrivial commutative ring `R`). -/
theorem exists_isKnotSeifertMatrix_fin_two (R : Type*) [CommRing R] :
    ∃ V : Matrix (Fin 2) (Fin 2) R, IsKnotSeifertMatrix V :=
  ⟨trefoilSeifertMatrix.map (Int.castRingHom R), isKnotSeifertMatrix_map_trefoilSeifertMatrix R⟩

/-- Negative `[Nontrivial R]` witness on `Fin 2`: the `2 × 2` zero matrix is not a knot Seifert
matrix over any nontrivial commutative ring `R`. -/
theorem not_isKnotSeifertMatrix_zero_fin_two (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsKnotSeifertMatrix (0 : Matrix (Fin 2) (Fin 2) R) := by
  rw [isKnotSeifertMatrix_iff, transpose_zero, sub_zero, Matrix.det_fin_two]; simp

/-- Combined non-tautology witness on `Fin 2`: over any nontrivial commutative ring `R`,
`IsKnotSeifertMatrix` is neither empty nor universal on `2 × 2` matrices. -/
theorem exists_not_isKnotSeifertMatrix_fin_two (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ V : Matrix (Fin 2) (Fin 2) R, ¬ IsKnotSeifertMatrix V :=
  ⟨0, not_isKnotSeifertMatrix_zero_fin_two R⟩

end Witnesses

/-! ### Symplectic normal form of integral knot Seifert intersection matrices -/

section IntegralSymplecticNormalForm

private def sumFinTwoToProdEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin 2 × Fin g where
  toFun := Sum.elim (fun r ↦ (1, r)) (fun r ↦ (0, r))
  invFun p := if p.1 = 0 then Sum.inr p.2 else Sum.inl p.2
  left_inv x := by rcases x with r | r <;> simp
  right_inv p := by rcases p with ⟨i, r⟩; fin_cases i <;> simp

private def sumFinTwoToTwoMulEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin (2 * g) :=
  (sumFinTwoToProdEquiv g).trans ((Equiv.prodComm (Fin 2) (Fin g)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm g 2))))

private theorem submatrix_sumFinTwoToTwoMulEquiv_J (g : ℕ) (R : Type*) [CommRing R] :
    (Matrix.J (Fin g) R).submatrix (sumFinTwoToTwoMulEquiv g).symm
      (sumFinTwoToTwoMulEquiv g).symm = Matrix.symplecticBlockDiag g R := by
  have htrans :
      (Matrix.J (Fin g) R).submatrix (sumFinTwoToTwoMulEquiv g).symm
        (sumFinTwoToTwoMulEquiv g).symm =
      Matrix.reindex ((Equiv.prodComm (Fin 2) (Fin g)).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm g 2))))
        ((Equiv.prodComm (Fin 2) (Fin g)).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm g 2))))
        (Matrix.reindex (sumFinTwoToProdEquiv g) (sumFinTwoToProdEquiv g)
          (Matrix.J (Fin g) R)) := by ext i j; rfl
  rw [htrans, Matrix.symplecticBlockDiag_def]
  congr 1
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;> by_cases hrs : r = s <;>
    simp [sumFinTwoToProdEquiv, Matrix.J, Matrix.blockDiagonal_apply, hrs]

/-- **Integral symplectic normal form along any prescribed split bijection.** For every integral
knot Seifert matrix `V : Matrix ι ι ℤ` and every bijection `e : Fin g ⊕ Fin g ≃ ι`, there exists an
invertible integer matrix `P` (`IsUnit P.det`) carrying `(seifertIntersection V).submatrix e e` by
unimodular congruence to the standard split symplectic matrix `Matrix.J (Fin g) ℤ`. -/
theorem IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_J_of_equiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : ℕ} {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V)
    (e : Fin g ⊕ Fin g ≃ ι) :
    ∃ P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      IsUnit P.det ∧ P * (seifertIntersection V).submatrix e e * Pᵀ = Matrix.J (Fin g) ℤ := by
  let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := (seifertIntersection V).submatrix e e
  have hM_alt : M.IsAlternating := (isAlternating_seifertIntersection V).submatrix e
  have hM_det : IsUnit M.det := by rw [Matrix.det_submatrix_equiv_self, hV]; exact isUnit_one
  let b₀ := Pi.basisFun ℤ (Fin g ⊕ Fin g)
  have hB_det : IsUnit (LinearMap.BilinForm.toMatrix b₀ M.toBilin').det := by
    rwa [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']
  obtain ⟨g', b, hb⟩ :=
    hM_alt.isAlt_toBilin'.exists_basis_toMatrix_eq_J_of_isUnit_det b₀ hB_det
  have hg' : g' = g := by
    have hcard := Fintype.card_congr (b.indexEquiv b₀)
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  subst hg'
  let Q : Matrix (Fin g' ⊕ Fin g') (Fin g' ⊕ Fin g') ℤ := b₀.toMatrix b
  have hQ_det : IsUnit Q.det := b₀.isUnit_det b
  have hmul := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₀ b M.toBilin'
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin', hb] at hmul
  exact ⟨Qᵀ, by rwa [Matrix.det_transpose],
    by simpa only [Q, Matrix.transpose_transpose] using hmul⟩

/-- **Integral symplectic normal form (split `Matrix.J` form).** For every integral knot Seifert
matrix `V : Matrix ι ι ℤ`, there exist `g : ℕ`, a bijection `e : Fin g ⊕ Fin g ≃ ι`, and an
invertible integer matrix `P` (`IsUnit P.det`) such that
`P * (seifertIntersection V).submatrix e e * Pᵀ = Matrix.J (Fin g) ℤ`. -/
theorem IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_J {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) :
    ∃ (g : ℕ) (e : Fin g ⊕ Fin g ≃ ι) (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      IsUnit P.det ∧ P * (seifertIntersection V).submatrix e e * Pᵀ = Matrix.J (Fin g) ℤ := by
  obtain ⟨g, hg⟩ := hV.exists_card_eq_two_mul
  let e : Fin g ⊕ Fin g ≃ ι := Fintype.equivOfCardEq (by simp [hg, two_mul])
  obtain ⟨P, hP, hPJ⟩ := hV.exists_congr_seifertIntersection_eq_J_of_equiv e
  exact ⟨g, e, P, hP, hPJ⟩

/-- **Integral symplectic normal form along any prescribed `Fin (2 * g)` bijection.** For every
integral knot Seifert matrix `V : Matrix ι ι ℤ` and every bijection `e' : Fin (2 * g) ≃ ι`, there
exists an invertible integer matrix `Q` (`IsUnit Q.det`) carrying
`(seifertIntersection V).submatrix e' e'` by unimodular congruence to the `g`-fold `2 × 2`
block-diagonal symplectic matrix `Matrix.symplecticBlockDiag g ℤ`. -/
theorem IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_symplecticBlockDiag_of_equiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ} {V : Matrix ι ι ℤ}
    (hV : IsKnotSeifertMatrix V) (e' : Fin (2 * g) ≃ ι) :
    ∃ Q : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ,
      IsUnit Q.det ∧
        Q * (seifertIntersection V).submatrix e' e' * Qᵀ = Matrix.symplecticBlockDiag g ℤ := by
  let σ : Fin g ⊕ Fin g ≃ Fin (2 * g) := sumFinTwoToTwoMulEquiv g
  obtain ⟨P, hP, hPJ⟩ := hV.exists_congr_seifertIntersection_eq_J_of_equiv (σ.trans e')
  let Q : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := P.submatrix σ.symm σ.symm
  have hQ_det : IsUnit Q.det := by simpa [Q] using hP
  refine ⟨Q, hQ_det, ?_⟩
  have hQT : Qᵀ = Pᵀ.submatrix σ.symm σ.symm := rfl
  have hsub : (seifertIntersection V).submatrix e' e' =
      ((seifertIntersection V).submatrix (σ.trans e') (σ.trans e')).submatrix σ.symm σ.symm := by
    ext i j; simp
  rw [hsub, hQT, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hPJ,
    submatrix_sumFinTwoToTwoMulEquiv_J]

/-- **Integral symplectic normal form (`Matrix.symplecticBlockDiag` form).** For every integral knot
Seifert matrix `V : Matrix ι ι ℤ`, there exist `g : ℕ`, a bijection `e' : Fin (2 * g) ≃ ι`, and an
invertible integer matrix `Q` (`IsUnit Q.det`) such that
`Q * (seifertIntersection V).submatrix e' e' * Qᵀ = Matrix.symplecticBlockDiag g ℤ`. -/
theorem IsKnotSeifertMatrix.exists_congr_seifertIntersection_eq_symplecticBlockDiag {ι : Type*}
    [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) :
    ∃ (g : ℕ) (e' : Fin (2 * g) ≃ ι) (Q : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      IsUnit Q.det ∧
        Q * (seifertIntersection V).submatrix e' e' * Qᵀ = Matrix.symplecticBlockDiag g ℤ := by
  obtain ⟨g, hg⟩ := hV.exists_card_eq_two_mul
  let e' : Fin (2 * g) ≃ ι := (finCongr hg.symm).trans (Fintype.equivFin ι).symm
  obtain ⟨Q, hQ, hQsymp⟩ :=
    hV.exists_congr_seifertIntersection_eq_symplecticBlockDiag_of_equiv e'
  exact ⟨g, e', Q, hQ, hQsymp⟩

end IntegralSymplecticNormalForm

/-! ### Knot determinant, `S`-equivalence invariance, and oddness -/

section KnotDeterminant

/-- The **knot determinant** `|Δ_V(-1)|` of an integer square matrix `V`, defined as the natural
number absolute value of the Conway-normalized Alexander polynomial evaluated at `-1`. -/
noncomputable def knotDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) : ℕ :=
  (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V)).natAbs

/-- Unfolding identity for `knotDeterminant`. -/
theorem knotDeterminant_def {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    knotDeterminant V = (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V)).natAbs := rfl

/-- For every integer square matrix `V` (of even or odd size), `knotDeterminant V` equals the
absolute value of the determinant of the symmetrized matrix `V + Vᵀ`. -/
theorem knotDeterminant_eq_natAbs_det_add_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) : knotDeterminant V = (V + Vᵀ).det.natAbs := by
  rw [knotDeterminant_def, eval₂_neg_one_alexander_eq_det, Int.natAbs_mul, Int.natAbs_pow]; simp

/-- On an empty index type, `knotDeterminant V` equals `1`. -/
@[simp]
theorem knotDeterminant_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (V : Matrix ι ι ℤ) : knotDeterminant V = 1 := by simp [knotDeterminant]

/-- Simultaneous bijective reindexing preserves `knotDeterminant`. -/
@[simp]
theorem knotDeterminant_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι ι ℤ) (e : κ ≃ ι) :
    knotDeterminant (V.submatrix e e) = knotDeterminant V := by simp [knotDeterminant]

/-- Unimodular integer congruence `V ↦ P * V * Pᵀ` preserves `knotDeterminant`. -/
theorem knotDeterminant_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℤ}
    (hP : IsUnit P.det) (V : Matrix ι ι ℤ) :
    knotDeterminant (P * V * Pᵀ) = knotDeterminant V := by
  have hsq : P.det ^ 2 = 1 := by rcases Int.isUnit_eq_one_or hP with hd | hd <;> simp [hd]
  rw [knotDeterminant_def, alexander_congruence_of_det_sq_eq_one V hsq, ← knotDeterminant_def]

/-- Transposing an integer matrix preserves `knotDeterminant`. -/
@[simp]
theorem knotDeterminant_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    knotDeterminant Vᵀ = knotDeterminant V := by simp [knotDeterminant]

/-- Negating an integer matrix preserves `knotDeterminant` unconditionally (in both even and odd
cardinalities). -/
@[simp]
theorem knotDeterminant_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    knotDeterminant (-V) = knotDeterminant V := by
  rw [knotDeterminant_eq_natAbs_det_add_transpose, knotDeterminant_eq_natAbs_det_add_transpose]
  have hmat : -V + (-V)ᵀ = -(V + Vᵀ) := by ext i j; simp; ring
  rw [hmat, Matrix.det_neg, Int.natAbs_mul, Int.natAbs_pow]; simp

/-- Elementary column enlargement preserves `knotDeterminant`. -/
@[simp]
theorem knotDeterminant_enlargeColumn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    knotDeterminant (enlargeColumn V ξ) = knotDeterminant V := by simp [knotDeterminant]

/-- Elementary row enlargement preserves `knotDeterminant`. -/
@[simp]
theorem knotDeterminant_enlargeRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (η : ι → ℤ) :
    knotDeterminant (enlargeRow V η) = knotDeterminant V := by simp [knotDeterminant]

/-- Canonically reindexed column enlargement preserves `knotDeterminant`. -/
@[simp]
theorem knotDeterminant_enlargeColumnFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    knotDeterminant (enlargeColumnFin V ξ) = knotDeterminant V := by simp [enlargeColumnFin_def]

/-- Canonically reindexed row enlargement preserves `knotDeterminant`. -/
@[simp]
theorem knotDeterminant_enlargeRowFin {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (η : Fin n → ℤ) :
    knotDeterminant (enlargeRowFin V η) = knotDeterminant V := by simp [enlargeRowFin_def]

/-- Orthogonal block sum multiplies `knotDeterminant` unconditionally across all finite index sets
`ι` and `κ` (without requiring even cardinality). -/
@[simp]
theorem knotDeterminant_fromBlocks_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) :
    knotDeterminant (Matrix.fromBlocks V 0 0 W) = knotDeterminant V * knotDeterminant W := by
  simp only [knotDeterminant_eq_natAbs_det_add_transpose]
  have hsum : Matrix.fromBlocks V 0 0 W + (Matrix.fromBlocks V 0 0 W)ᵀ =
      Matrix.fromBlocks (V + Vᵀ) 0 0 (W + Wᵀ) := by ext (i | i) (j | j) <;> simp
  rw [hsum, Matrix.det_fromBlocks_zero₂₁, Int.natAbs_mul]

/-- For every integral knot Seifert matrix `V`, `Δ_V(-1) ≡ 1 [ZMOD 2]`. -/
theorem IsKnotSeifertMatrix.eval₂_neg_one_alexander_modEq_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡ 1 [ZMOD 2] := by
  have hmod := eval₂_neg_one_modEq_two_eval₂_one (alexander V)
  rwa [hV.eval₂_one_alexander] at hmod

/-- **The knot determinant of any integral knot Seifert matrix is odd.** -/
theorem IsKnotSeifertMatrix.odd_knotDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) : Odd (knotDeterminant V) := by
  rw [knotDeterminant_def, Int.natAbs_odd, Int.odd_iff]
  exact hV.eval₂_neg_one_alexander_modEq_two

/-- **The knot determinant of any integral knot Seifert matrix is strictly positive.** -/
theorem IsKnotSeifertMatrix.knotDeterminant_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) : 0 < knotDeterminant V := by
  obtain ⟨k, hk⟩ := hV.odd_knotDeterminant; omega

/-- For every integral knot Seifert matrix `V`, the symmetrized matrix `V + Vᵀ` has nonzero
determinant (`(V + Vᵀ).det ≠ 0`). -/
theorem IsKnotSeifertMatrix.det_add_transpose_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) : (V + Vᵀ).det ≠ 0 := by
  have hpos := hV.knotDeterminant_pos
  rw [knotDeterminant_eq_natAbs_det_add_transpose] at hpos
  exact Int.natAbs_pos.mp hpos

/-- The knot determinant of the right-handed trefoil `3₁` is `3`. -/
@[simp]
theorem knotDeterminant_trefoilSeifertMatrix : knotDeterminant trefoilSeifertMatrix = 3 := by
  rw [knotDeterminant_def, eval₂_neg_one_alexander_trefoilSeifertMatrix]; rfl

/-- The knot determinant of the figure-eight knot `4₁` is `5`. -/
@[simp]
theorem knotDeterminant_figureEightSeifertMatrix :
    knotDeterminant figureEightSeifertMatrix = 5 := by
  rw [knotDeterminant_def, eval₂_neg_one_alexander_figureEightSeifertMatrix]; rfl

/-- The knot determinant of the stevedore knot `6₁` is `9`. -/
@[simp]
theorem knotDeterminant_stevedoreSeifertMatrix : knotDeterminant stevedoreSeifertMatrix = 9 := by
  rw [knotDeterminant_def, eval₂_neg_one_alexander_stevedoreSeifertMatrix]; rfl

end KnotDeterminant

/-! ### `S`-equivalence invariance on `IntegralSquareMatrix` -/

namespace IntegralSquareMatrix

/-- An element `X : IntegralSquareMatrix` is a **knot Seifert matrix** if its underlying `X.1 × X.1`
integer matrix `X.2` satisfies `(X.2 - X.2ᵀ).det = 1`. -/
def IsKnotSeifertMatrix (X : IntegralSquareMatrix) : Prop :=
  TauCeti.KnotTheory.IsKnotSeifertMatrix X.2

/-- Defining formula for `IntegralSquareMatrix.IsKnotSeifertMatrix`. -/
theorem isKnotSeifertMatrix_def (X : IntegralSquareMatrix) :
    IsKnotSeifertMatrix X = TauCeti.KnotTheory.IsKnotSeifertMatrix X.2 := rfl

/-- Characterization of `IntegralSquareMatrix.IsKnotSeifertMatrix X` in terms of `X.2`. -/
@[simp, grind =]
theorem isKnotSeifertMatrix_iff {X : IntegralSquareMatrix} :
    IsKnotSeifertMatrix X ↔ TauCeti.KnotTheory.IsKnotSeifertMatrix X.2 := Iff.rfl

/-- Every elementary `S`-equivalence move preserves `(seifertIntersection X.2).det`. -/
theorem IsMove.det_seifertIntersection_eq {X Y : IntegralSquareMatrix} (h : IsMove X Y) :
    (seifertIntersection X.2).det = (seifertIntersection Y.2).det := by
  cases h with
  | congr V P hP =>
      have hsq : P.det ^ 2 = 1 := by rcases Int.isUnit_eq_one_or hP with hd | hd <;> simp [hd]
      rw [det_seifertIntersection_congr, hsq, one_mul]
  | enlargeColumn V ξ => exact (det_seifertIntersection_enlargeColumnFin V ξ).symm
  | enlargeRow V η => exact (det_seifertIntersection_enlargeRowFin V η).symm

/-- **`S`-equivalence preserves the determinant of the Seifert intersection form.** -/
theorem SEquivalent.det_seifertIntersection_eq {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    (seifertIntersection X.2).det = (seifertIntersection Y.2).det := by
  rw [← eval₂_one_alexander_eq_det_seifertIntersection, h.alexander_eq,
    eval₂_one_alexander_eq_det_seifertIntersection]

/-- **`S`-equivalence preserves and reflects `IsKnotSeifertMatrix`.** -/
theorem SEquivalent.isKnotSeifertMatrix_iff {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    IsKnotSeifertMatrix X ↔ IsKnotSeifertMatrix Y := by
  rw [IntegralSquareMatrix.isKnotSeifertMatrix_iff, IntegralSquareMatrix.isKnotSeifertMatrix_iff,
    TauCeti.KnotTheory.isKnotSeifertMatrix_def, TauCeti.KnotTheory.isKnotSeifertMatrix_def,
    h.det_seifertIntersection_eq]

/-- Every elementary `S`-equivalence move preserves `knotDeterminant`. -/
theorem IsMove.knotDeterminant_eq {X Y : IntegralSquareMatrix} (h : IsMove X Y) :
    knotDeterminant X.2 = knotDeterminant Y.2 := by
  rw [knotDeterminant_def, knotDeterminant_def, h.alexander_eq]

/-- **`S`-equivalence preserves the knot determinant `|Δ_V(-1)|`.** -/
theorem SEquivalent.knotDeterminant_eq {X Y : IntegralSquareMatrix} (h : SEquivalent X Y) :
    knotDeterminant X.2 = knotDeterminant Y.2 := by
  rw [knotDeterminant_def, knotDeterminant_def, h.alexander_eq]

/-- Positive witness on `IntegralSquareMatrix`: `(2, trefoilSeifertMatrix)` is a knot Seifert
matrix. -/
theorem isKnotSeifertMatrix_trefoil : IsKnotSeifertMatrix ⟨2, trefoilSeifertMatrix⟩ :=
  isKnotSeifertMatrix_trefoilSeifertMatrix

/-- Negative witness on `IntegralSquareMatrix`: `(2, 0)` is not a knot Seifert matrix. -/
theorem not_isKnotSeifertMatrix_zero_fin_two :
    ¬ IsKnotSeifertMatrix ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩ :=
  TauCeti.KnotTheory.not_isKnotSeifertMatrix_zero_fin_two ℤ

end IntegralSquareMatrix

end TauCeti.KnotTheory
