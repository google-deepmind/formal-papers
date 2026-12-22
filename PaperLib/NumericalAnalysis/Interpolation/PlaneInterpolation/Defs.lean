module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Bivariate Polynomial Interpolation: Poisedness, `n`-Independence, and Maximal Curves

Foundational definitions and linear-algebraic characterizations for Lagrange polynomial
interpolation on finite planar node sets `X : Finset (Fin 2 → K)` over a field `K`, working in
the canonical polynomial space `MvPolynomial.restrictTotalDegree (Fin 2) K n` of dimension
`planePolyDim n`.

## Main definitions

* `PaperLib.PlaneInterpolation.planePolyDim`, `PaperLib.PlaneInterpolation.curveNodeBound`:
  bivariate polynomial space dimension `N_n = (n + 1)(n + 2) / 2` and maximal curve node
  capacity `d(n, k) = N_n - N_{n - k}`.
* `PaperLib.PlaneInterpolation.evalMap`, `PaperLib.PlaneInterpolation.vanishingSubspace`:
  nodal evaluation linear map `Π_n(K) →ₗ[K] (X → K)` and its kernel `P_{n, X}`.
* `PaperLib.PlaneInterpolation.IsFundamentalPoly`, `PaperLib.PlaneInterpolation.IsPoised`,
  `PaperLib.PlaneInterpolation.IsIndependent`, `PaperLib.PlaneInterpolation.IsLine`,
  `PaperLib.PlaneInterpolation.UsesLine`, `PaperLib.PlaneInterpolation.IsGCSet`,
  `PaperLib.PlaneInterpolation.GascaMaeztuConjecture`,
  `PaperLib.PlaneInterpolation.IsMaximalCurve`,
  `PaperLib.PlaneInterpolation.fundamentalPoly`: core concepts of planar multivariate
  interpolation, geometric characterization (`GC_n`) sets, the Gasca–Maeztu conjecture, and
  maximal algebraic curves.

## Main results

* `PaperLib.PlaneInterpolation.isIndependent_iff_surjective_evalMap`,
  `PaperLib.PlaneInterpolation.IsIndependent.card_le`,
  `PaperLib.PlaneInterpolation.IsIndependent.finrank_vanishingSubspace`,
  `PaperLib.PlaneInterpolation.isPoised_iff_isIndependent_and_card`,
  `PaperLib.PlaneInterpolation.isPoised_iff_vanishingSubspace_eq_bot`:
  rank-nullity characterizations of `n`-independence and `n`-poisedness.
* `PaperLib.PlaneInterpolation.isIndependent_insert_of_isFundamentalPoly`,
  `PaperLib.PlaneInterpolation.exists_isPoised_superset`,
  `PaperLib.PlaneInterpolation.finrank_vanishingSubspace_eq_sub_maxIndependent`,
  `PaperLib.PlaneInterpolation.finrank_ker_evalAt_ge`:
  node extension, maximal independent subsets, and hyperplane dimension drops.

## References

* K. C. Chung and T. H. Yao, *On Lattices Admitting Unique Lagrange Interpolations*, SIAM J. Numer.
  Anal. 14 (1977), 735–743, `doi:10.1137/0714050`.
* M. Gasca and J. I. Maeztu, *On Lagrange and Hermite interpolation in ℝ^k*, Numer. Math. 39
  (1982), 1–14, `doi:10.1007/bf01399308`.
* H. Hakopian, K. Jetter, and G. Zimmermann, *The Gasca–Maeztu conjecture for n = 5*, Numer. Math.
  127 (2013), 685–713, `doi:10.1007/s00211-013-0599-4`.
* Hakop Hakopian, Harutyun Kloyan, *On the dimension of spaces of algebraic curves passing
  through $n$-independent nodes*, arXiv:1903.10874 (2019) (source licensed under CC BY 4.0).
-/

open Module

namespace PaperLib.PlaneInterpolation

public section

/-! ### 1. Dimension and Curve Capacity Counts -/

/-- Dimension `N_n = (n + 2).choose 2 = (n + 1)(n + 2) / 2` of the space of bivariate polynomials
of total degree at most `n`. -/
@[expose] def planePolyDim (n : ℕ) : ℕ :=
  (n + 2).choose 2

/-- Definitional formula for `PaperLib.PlaneInterpolation.planePolyDim`. -/
theorem planePolyDim_def (n : ℕ) : planePolyDim n = (n + 2).choose 2 := rfl

/-- Closed-form expression `N_n = (n + 1) * (n + 2) / 2`. -/
theorem planePolyDim_eq (n : ℕ) : planePolyDim n = (n + 1) * (n + 2) / 2 := by
  rw [planePolyDim_def, Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm]

/-- Double-dimension identity `2 * planePolyDim n = (n + 1) * (n + 2)`. -/
theorem two_mul_planePolyDim (n : ℕ) : 2 * planePolyDim n = (n + 1) * (n + 2) := by
  rw [planePolyDim_eq, mul_comm, Nat.div_mul_cancel]
  exact Nat.even_mul_succ_self (n + 1) |>.two_dvd

@[simp, grind =]
theorem planePolyDim_zero : planePolyDim 0 = 1 := by decide

@[simp, grind =]
theorem planePolyDim_succ (n : ℕ) : planePolyDim (n + 1) = planePolyDim n + (n + 2) := by
  rw [planePolyDim_def, planePolyDim_def, show n + 1 + 2 = (n + 2) + 1 by omega,
    Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem planePolyDim_strictMono : StrictMono planePolyDim := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [planePolyDim_succ]
  omega

theorem planePolyDim_pos (n : ℕ) : 0 < planePolyDim n := by
  cases n with
  | zero => simp
  | succ n => exact (planePolyDim_pos n).trans (planePolyDim_strictMono (Nat.lt_succ_self n))

/-- Dimension of `MvPolynomial.restrictTotalDegree (Fin 2) R n` over any commutative semiring `R`
with strong rank condition equals `planePolyDim n`. -/
theorem finrank_restrictTotalDegree_fin_two (R : Type*) [CommSemiring R] [StrongRankCondition R]
    (n : ℕ) :
    finrank R (MvPolynomial.restrictTotalDegree (Fin 2) R n) = planePolyDim n := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, planePolyDim_def]

/-- Curve capacity `d(n, k) = N_n - N_{n - k}` for nodes on a plane curve of degree `k ≤ n`. -/
@[expose] def curveNodeBound (n k : ℕ) : ℕ :=
  planePolyDim n - planePolyDim (n - k)

/-- Definitional formula for `PaperLib.PlaneInterpolation.curveNodeBound`. -/
theorem curveNodeBound_def (n k : ℕ) :
    curveNodeBound n k = planePolyDim n - planePolyDim (n - k) := rfl

@[simp, grind =]
theorem curveNodeBound_zero (n : ℕ) : curveNodeBound n 0 = 0 := by
  simp [curveNodeBound_def]

@[simp, grind =]
theorem curveNodeBound_one {n : ℕ} (hn : 1 ≤ n) : curveNodeBound n 1 = n + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [curveNodeBound_def, Nat.add_sub_cancel, planePolyDim_succ]
  omega

@[simp, grind =]
theorem curveNodeBound_self (n : ℕ) : curveNodeBound n n = planePolyDim n - 1 := by
  simp [curveNodeBound_def]

theorem curveNodeBound_le_planePolyDim (n k : ℕ) : curveNodeBound n k ≤ planePolyDim n :=
  Nat.sub_le _ _

theorem curveNodeBound_lt_planePolyDim (n k : ℕ) : curveNodeBound n k < planePolyDim n := by
  rw [curveNodeBound_def]
  exact Nat.sub_lt (planePolyDim_pos n) (planePolyDim_pos (n - k))

theorem planePolyDim_sub_curveNodeBound (n k : ℕ) :
    planePolyDim n - curveNodeBound n k = planePolyDim (n - k) := by
  rw [curveNodeBound_def, Nat.sub_sub_self]
  exact planePolyDim_strictMono.monotone (Nat.sub_le n k)

theorem curveNodeBound_succ_sub {n k : ℕ} (hk : k + 1 ≤ n) :
    curveNodeBound n (k + 1) - curveNodeBound n k = n - k + 1 := by
  have hle2 : planePolyDim (n - k) ≤ planePolyDim n :=
    planePolyDim_strictMono.monotone (Nat.sub_le n k)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hsucc : planePolyDim (n - k) = planePolyDim (n - (k + 1)) + (n - (k + 1) + 2) := by
    rw [hsub, planePolyDim_succ]
  rw [curveNodeBound_def, curveNodeBound_def]
  omega

theorem curveNodeBound_strictMonoOn (n : ℕ) : StrictMonoOn (curveNodeBound n) (Set.Iic n) := by
  intro a ha b hb hab
  have ha' : a ≤ n := ha
  have hb' : b ≤ n := hb
  have hlt : planePolyDim (n - b) < planePolyDim (n - a) :=
    planePolyDim_strictMono (by omega)
  have hle : planePolyDim (n - a) ≤ planePolyDim n :=
    planePolyDim_strictMono.monotone (Nat.sub_le n a)
  rw [curveNodeBound_def, curveNodeBound_def]
  omega

theorem two_mul_curveNodeBound {n k : ℕ} (hk : k ≤ n) :
    2 * curveNodeBound n k = k * (2 * n + 3 - k) := by
  have hle : planePolyDim (n - k) ≤ planePolyDim n :=
    planePolyDim_strictMono.monotone (Nat.sub_le n k)
  have hprod : (n - k + 1) * (n - k + 2) ≤ (n + 1) * (n + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [curveNodeBound_def, Nat.mul_sub_left_distrib, two_mul_planePolyDim, two_mul_planePolyDim]
  zify [hk, hle, hprod, (by omega : k ≤ 2 * n + 3)]
  ring

theorem curveNodeBound_sub_two_add {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    curveNodeBound n k - (curveNodeBound n (k - 2) + 2) = 2 * (n - k) + 3 := by
  have h1 : curveNodeBound n (k - 1) - curveNodeBound n (k - 2) = n - (k - 2) + 1 := by
    have := curveNodeBound_succ_sub (n := n) (k := k - 2) (by omega)
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  have h2 : curveNodeBound n k - curveNodeBound n (k - 1) = n - (k - 1) + 1 := by
    have := curveNodeBound_succ_sub (n := n) (k := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  have hm1 : curveNodeBound n (k - 2) ≤ curveNodeBound n (k - 1) :=
    (curveNodeBound_strictMonoOn n).monotoneOn (by simp; omega) (by simp; omega) (by omega)
  have hm2 : curveNodeBound n (k - 1) ≤ curveNodeBound n k :=
    (curveNodeBound_strictMonoOn n).monotoneOn (by simp; omega) (by simp; omega) (by omega)
  omega

/-! ### 2. Evaluation Maps, Vanishing Subspaces, Poisedness, and `n`-Independence -/

section FieldCore

variable (K : Type*) [CommSemiring K]

/-- Pointwise evaluation linear map from bivariate polynomials of total degree at most `n` to
`X → K`. -/
@[expose] noncomputable def evalMap (n : ℕ) (X : Finset (Fin 2 → K)) :
    MvPolynomial.restrictTotalDegree (Fin 2) K n →ₗ[K] (X → K) where
  toFun p x := MvPolynomial.eval x.val p.val
  map_add' p q := funext fun x ↦ by simp
  map_smul' c p := funext fun x ↦ by simp

/-- Definitional formula for `PaperLib.PlaneInterpolation.evalMap`. -/
theorem evalMap_def (n : ℕ) (X : Finset (Fin 2 → K)) :
    evalMap K n X =
      { toFun := fun p x ↦ MvPolynomial.eval x.val p.val
        map_add' := fun p q ↦ funext fun x ↦ by simp
        map_smul' := fun c p ↦ funext fun x ↦ by simp } := rfl

@[simp, grind =]
theorem evalMap_apply (n : ℕ) (X : Finset (Fin 2 → K))
    (p : MvPolynomial.restrictTotalDegree (Fin 2) K n) (x : X) :
    evalMap K n X p x = MvPolynomial.eval x.val p.val := rfl

/-- Linear subspace `P_{n, X}` of bivariate polynomials of total degree at most `n` vanishing on
every node in `X`. -/
@[expose] noncomputable def vanishingSubspace (n : ℕ) (X : Finset (Fin 2 → K)) :
    Submodule K (MvPolynomial.restrictTotalDegree (Fin 2) K n) :=
  LinearMap.ker (evalMap K n X)

/-- Definitional formula for `PaperLib.PlaneInterpolation.vanishingSubspace`. -/
theorem vanishingSubspace_def (n : ℕ) (X : Finset (Fin 2 → K)) :
    vanishingSubspace K n X = LinearMap.ker (evalMap K n X) := rfl

@[grind =]
theorem mem_vanishingSubspace_iff {n : ℕ} {X : Finset (Fin 2 → K)}
    {p : MvPolynomial.restrictTotalDegree (Fin 2) K n} :
    p ∈ vanishingSubspace K n X ↔ ∀ x ∈ X, MvPolynomial.eval x p.val = 0 := by
  simp [vanishingSubspace_def, LinearMap.mem_ker, funext_iff]

/-- Predicate asserting that `l` is a line (bivariate polynomial of exact total degree `1`). -/
@[expose] def IsLine (l : MvPolynomial (Fin 2) K) : Prop :=
  l.totalDegree = 1

/-- Definitional characterization of `PaperLib.PlaneInterpolation.IsLine`. -/
theorem isLine_def (l : MvPolynomial (Fin 2) K) : IsLine K l ↔ l.totalDegree = 1 := Iff.rfl

end FieldCore

/-- Cardinality of filtered nodes in `X` equals `Nat.card {A : X // P A.1}` under any decidable
predicate. -/
theorem natCard_subtype_eq_card_filter {K : Type*} (X : Finset (Fin 2 → K))
    (P : (Fin 2 → K) → Prop) [DecidablePred P] :
    Nat.card {A : X // P A.val} = (X.filter P).card := by
  rw [Nat.card_eq_fintype_card]
  let e : {A : X // P A.val} ≃ (X.filter P : Finset (Fin 2 → K)) :=
    { toFun := fun A ↦ ⟨A.val.val, Finset.mem_filter.mpr ⟨A.val.property, A.property⟩⟩
      invFun := fun A ↦ ⟨⟨A.val, (Finset.mem_filter.mp A.property).1⟩,
        (Finset.mem_filter.mp A.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

theorem IsLine.ne_zero {K : Type*} [CommSemiring K]
    {l : MvPolynomial (Fin 2) K} (hl : IsLine K l) : l ≠ 0 := by
  rintro rfl
  simp [isLine_def] at hl

section FieldDefs

variable (K : Type*) [Field K]

/-- Predicate asserting that `p` is an `n`-fundamental polynomial for the node `A ∈ X` with
respect to `X`. -/
@[expose] def IsFundamentalPoly (n : ℕ) (X : Finset (Fin 2 → K)) (A : Fin 2 → K)
    (p : MvPolynomial (Fin 2) K) : Prop :=
  A ∈ X ∧ p ∈ MvPolynomial.restrictTotalDegree (Fin 2) K n ∧ MvPolynomial.eval A p = 1 ∧
    ∀ B ∈ X, B ≠ A → MvPolynomial.eval B p = 0

/-- Definitional characterization of `PaperLib.PlaneInterpolation.IsFundamentalPoly`. -/
theorem isFundamentalPoly_def (n : ℕ) (X : Finset (Fin 2 → K)) (A : Fin 2 → K)
    (p : MvPolynomial (Fin 2) K) :
    IsFundamentalPoly K n X A p ↔
      A ∈ X ∧ p ∈ MvPolynomial.restrictTotalDegree (Fin 2) K n ∧ MvPolynomial.eval A p = 1 ∧
        ∀ B ∈ X, B ≠ A → MvPolynomial.eval B p = 0 := Iff.rfl

/-- Predicate asserting that `X` is `n`-poised over `K`: `evalMap K n X` is bijective. -/
@[expose] def IsPoised (n : ℕ) (X : Finset (Fin 2 → K)) : Prop :=
  Function.Bijective (evalMap K n X)

/-- Definitional characterization of `PaperLib.PlaneInterpolation.IsPoised`. -/
theorem isPoised_def (n : ℕ) (X : Finset (Fin 2 → K)) :
    IsPoised K n X ↔ Function.Bijective (evalMap K n X) := Iff.rfl

/-- `X` is `n`-poised iff every target data tuple `(c A)` on `X` is interpolated by a unique
polynomial of total degree at most `n`. -/
theorem isPoised_iff_forall_existsUnique {n : ℕ} {X : Finset (Fin 2 → K)} :
    IsPoised K n X ↔
      ∀ c : X → K, ∃! p : MvPolynomial.restrictTotalDegree (Fin 2) K n,
        ∀ x : X, MvPolynomial.eval x.val p.val = c x := by
  rw [isPoised_def, Function.bijective_iff_existsUnique]
  simp [funext_iff]

/-- Predicate asserting that `X` is `n`-independent over `K`: every node in `X` admits an
`n`-fundamental polynomial with respect to `X`. -/
@[expose] def IsIndependent (n : ℕ) (X : Finset (Fin 2 → K)) : Prop :=
  ∀ A ∈ X, ∃ p, IsFundamentalPoly K n X A p

/-- Definitional characterization of `PaperLib.PlaneInterpolation.IsIndependent`. -/
theorem isIndependent_def (n : ℕ) (X : Finset (Fin 2 → K)) :
    IsIndependent K n X ↔ ∀ A ∈ X, ∃ p, IsFundamentalPoly K n X A p := Iff.rfl

/-- Predicate asserting that node `A ∈ X` uses the line `l` with respect to `X`, i.e., `l` divides
some `n`-fundamental polynomial of `A` with respect to `X`. -/
@[expose] def UsesLine (n : ℕ) (X : Finset (Fin 2 → K)) (A : Fin 2 → K)
    (l : MvPolynomial (Fin 2) K) : Prop :=
  IsLine K l ∧ ∃ p, IsFundamentalPoly K n X A p ∧ l ∣ p

/-- Definitional characterization of `PaperLib.PlaneInterpolation.UsesLine`. -/
theorem usesLine_def (n : ℕ) (X : Finset (Fin 2 → K)) (A : Fin 2 → K)
    (l : MvPolynomial (Fin 2) K) :
    UsesLine K n X A l ↔ IsLine K l ∧ ∃ p, IsFundamentalPoly K n X A p ∧ l ∣ p := Iff.rfl

/-- Predicate asserting that `X` is a `GC_n`-set over `K`: `X` is `n`-poised and every
`n`-fundamental polynomial factors as a product of `n` lines. -/
@[expose] def IsGCSet (n : ℕ) (X : Finset (Fin 2 → K)) : Prop :=
  IsPoised K n X ∧ ∀ A ∈ X, ∀ p, IsFundamentalPoly K n X A p →
    ∃ factors : Fin n → MvPolynomial (Fin 2) K,
      (∀ i, IsLine K (factors i)) ∧ p = ∏ i, factors i

/-- Definitional characterization of `PaperLib.PlaneInterpolation.IsGCSet`. -/
theorem isGCSet_def (n : ℕ) (X : Finset (Fin 2 → K)) :
    IsGCSet K n X ↔
      IsPoised K n X ∧ ∀ A ∈ X, ∀ p, IsFundamentalPoly K n X A p →
        ∃ factors : Fin n → MvPolynomial (Fin 2) K,
          (∀ i, IsLine K (factors i)) ∧ p = ∏ i, factors i := Iff.rfl

/-- **The Gasca–Maeztu conjecture** (M. Gasca and J. I. Maeztu, *On Lagrange and Hermite
interpolation in ℝ^k*, Numer. Math. 39 (1982), 1–14) over `K`: every `GC_n`-set in `K^2` contains
at least `n + 1` collinear nodes. -/
@[expose] def GascaMaeztuConjecture : Prop :=
  ∀ (n : ℕ) (X : Finset (Fin 2 → K)), IsGCSet K n X →
    ∃ l : MvPolynomial (Fin 2) K, IsLine K l ∧
      n + 1 ≤ Nat.card {A : X // MvPolynomial.eval A.val l = 0}

/-- Definitional unfolding of `PaperLib.PlaneInterpolation.GascaMaeztuConjecture`. -/
theorem gascaMaeztuConjecture_def :
    GascaMaeztuConjecture K ↔
      ∀ (n : ℕ) (X : Finset (Fin 2 → K)), IsGCSet K n X →
        ∃ l : MvPolynomial (Fin 2) K, IsLine K l ∧
          n + 1 ≤ Nat.card {A : X // MvPolynomial.eval A.val l = 0} := Iff.rfl

/-- Predicate asserting that `μ` is a maximal curve of degree `k ≤ n` for the `n`-independent
node set `X`: `μ ≠ 0`, `μ.totalDegree = k`, and `μ` passes through `d(n, k)` nodes of `X`. -/
@[expose] def IsMaximalCurve (n k : ℕ) (X : Finset (Fin 2 → K))
    (μ : MvPolynomial (Fin 2) K) : Prop :=
  k ≤ n ∧ IsIndependent K n X ∧ curveNodeBound n k ≤ X.card ∧ μ ≠ 0 ∧
    μ.totalDegree = k ∧
    Nat.card {A : X // MvPolynomial.eval A.val μ = 0} = curveNodeBound n k

/-- Definitional characterization of `PaperLib.PlaneInterpolation.IsMaximalCurve`. -/
theorem isMaximalCurve_def (n k : ℕ) (X : Finset (Fin 2 → K)) (μ : MvPolynomial (Fin 2) K) :
    IsMaximalCurve K n k X μ ↔
      k ≤ n ∧ IsIndependent K n X ∧ curveNodeBound n k ≤ X.card ∧ μ ≠ 0 ∧
        μ.totalDegree = k ∧
        Nat.card {A : X // MvPolynomial.eval A.val μ = 0} = curveNodeBound n k := Iff.rfl

end FieldDefs

/-! ### 3. Linear-Algebraic Characterizations of Poisedness and `n`-Independence -/

section LinearAlgebraProps

variable {K : Type*} [Field K]

/-- Every `n`-independent set `X` has surjective evaluation map `evalMap K n X`, and
conversely. -/
theorem isIndependent_iff_surjective_evalMap {n : ℕ} {X : Finset (Fin 2 → K)} :
    IsIndependent K n X ↔ Function.Surjective (evalMap K n X) := by
  classical
  constructor
  · intro hX c
    choose p hp using fun x : X ↦ hX x.val x.property
    refine ⟨∑ x : X, c x • ⟨p x, (hp x).2.1⟩, funext fun y ↦ ?_⟩
    rw [evalMap_apply, Submodule.coe_sum]
    simp only [SetLike.val_smul, MvPolynomial.smul_eq_C_mul, map_sum, map_mul,
      MvPolynomial.eval_C]
    rw [Finset.sum_eq_single y]
    · rw [(hp y).2.2.1, mul_one]
    · intro x _ hxy
      rw [(hp x).2.2.2 y.val y.property (fun h ↦ hxy (Subtype.ext h.symm)), mul_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · intro hsurj A hA
    let c : X → K := fun x ↦ if x.val = A then 1 else 0
    obtain ⟨⟨p, hp_mem⟩, hpc⟩ := hsurj c
    refine ⟨p, hA, hp_mem, ?_, ?_⟩
    · have h := congrFun hpc ⟨A, hA⟩
      simpa [c] using h
    · intro B hB hBA
      have h := congrFun hpc ⟨B, hB⟩
      simpa [c, hBA] using h

/-- An `n`-independent set has at most `planePolyDim n` nodes. -/
theorem IsIndependent.card_le {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) :
    X.card ≤ planePolyDim n := by
  have hsurj := isIndependent_iff_surjective_evalMap.mp hX
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    finrank_restrictTotalDegree_fin_two] at hle

/-- Dimension of the vanishing space `P_{n, X}` of an `n`-independent set:
`finrank K (vanishingSubspace K n X) = planePolyDim n - X.card`. -/
theorem IsIndependent.finrank_vanishingSubspace {n : ℕ} {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) :
    finrank K (vanishingSubspace K n X) = planePolyDim n - X.card := by
  have hsurj := isIndependent_iff_surjective_evalMap.mp hX
  have hrk := (evalMap K n X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, finrank_restrictTotalDegree_fin_two, ← vanishingSubspace_def] at hrk
  omega

/-- Every subset of an `n`-independent set is `n`-independent. -/
theorem IsIndependent.subset {n : ℕ} {X Y : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) (hYX : Y ⊆ X) : IsIndependent K n Y := by
  intro A hA
  obtain ⟨p, -, hp_mem, hpA, hp0⟩ := hX A (hYX hA)
  exact ⟨p, hA, hp_mem, hpA, fun B hB hBA ↦ hp0 B (hYX hB) hBA⟩

/-- Every `n`-poised set is `n`-independent and has cardinality `planePolyDim n`. -/
theorem isPoised_iff_isIndependent_and_card {n : ℕ} {X : Finset (Fin 2 → K)} :
    IsPoised K n X ↔ IsIndependent K n X ∧ X.card = planePolyDim n := by
  have hdim_dom : finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K n) = planePolyDim n :=
    finrank_restrictTotalDegree_fin_two K n
  have hdim_cod : finrank K (X → K) = X.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  constructor
  · intro hP
    refine ⟨isIndependent_iff_surjective_evalMap.mpr hP.surjective, ?_⟩
    have heq := (LinearEquiv.ofBijective (evalMap K n X) hP).finrank_eq
    omega
  · rintro ⟨hI, hcard⟩
    have hdim_eq :
        finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K n) = finrank K (X → K) := by
      omega
    have hsurj := isIndependent_iff_surjective_evalMap.mp hI
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj, hsurj⟩

theorem IsPoised.isIndependent {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) :
    IsIndependent K n X :=
  (isPoised_iff_isIndependent_and_card.mp hX).1

theorem IsPoised.card_eq {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsPoised K n X) :
    X.card = planePolyDim n :=
  (isPoised_iff_isIndependent_and_card.mp hX).2

/-- A node set of cardinality `planePolyDim n` is `n`-poised iff only the zero polynomial in
`Π_n` vanishes on all of `X`. -/
theorem isPoised_iff_vanishingSubspace_eq_bot {n : ℕ} {X : Finset (Fin 2 → K)}
    (hcard : X.card = planePolyDim n) :
    IsPoised K n X ↔ vanishingSubspace K n X = ⊥ := by
  have hdim_eq :
      finrank K (MvPolynomial.restrictTotalDegree (Fin 2) K n) = finrank K (X → K) := by
    rw [finrank_restrictTotalDegree_fin_two, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      hcard]
  rw [isPoised_def, Function.Bijective, and_iff_left_iff_imp.mpr
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp,
    ← LinearMap.ker_eq_bot, vanishingSubspace_def]

/-- Equivalent form of `isPoised_iff_vanishingSubspace_eq_bot` in terms of `MvPolynomial`. -/
theorem isPoised_iff_forall_vanish_eq_zero {n : ℕ} {X : Finset (Fin 2 → K)}
    (hcard : X.card = planePolyDim n) :
    IsPoised K n X ↔
      ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin 2) K n,
        (∀ A ∈ X, MvPolynomial.eval A p = 0) → p = 0 := by
  rw [isPoised_iff_vanishingSubspace_eq_bot hcard, Submodule.eq_bot_iff]
  refine ⟨fun h p hp hvan ↦
      congrArg Subtype.val (h ⟨p, hp⟩ ((mem_vanishingSubspace_iff K).mpr hvan)),
    fun h ⟨p, hp⟩ hpv ↦ Subtype.ext (h p hp ((mem_vanishingSubspace_iff K).mp hpv))⟩

/-- Every node `A ∈ X` of an `n`-poised set `X` has a unique `n`-fundamental polynomial. -/
theorem IsPoised.existsUnique_fundamentalPoly {n : ℕ} {X : Finset (Fin 2 → K)}
    (hX : IsPoised K n X) {A : Fin 2 → K} (hA : A ∈ X) :
    ∃! p, IsFundamentalPoly K n X A p := by
  obtain ⟨p, hp⟩ := hX.isIndependent A hA
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have hsub : ⟨q - p, sub_mem hq.2.1 hp.2.1⟩ ∈ vanishingSubspace K n X := by
    rw [mem_vanishingSubspace_iff]
    intro B hB
    simp only [map_sub]
    by_cases hBA : B = A
    · subst hBA; rw [hq.2.2.1, hp.2.2.1, sub_self]
    · rw [hq.2.2.2 B hB hBA, hp.2.2.2 B hB hBA, sub_self]
  have hbot : vanishingSubspace K n X = ⊥ :=
    (isPoised_iff_vanishingSubspace_eq_bot hX.card_eq).mp hX
  rw [hbot, Submodule.mem_bot] at hsub
  exact sub_eq_zero.mp (congrArg Subtype.val hsub)

/-- The canonical (unique, when `X` is `n`-poised) `n`-fundamental polynomial of `A ∈ X`. -/
@[expose] noncomputable def fundamentalPoly (n : ℕ) (X : Finset (Fin 2 → K))
    (A : Fin 2 → K) : MvPolynomial (Fin 2) K :=
  by
    classical
    exact if h : ∃ p, IsFundamentalPoly K n X A p then Classical.choose h else 0

/-- Definitional unfolding of `PaperLib.PlaneInterpolation.fundamentalPoly`. -/
theorem fundamentalPoly_def (n : ℕ) (X : Finset (Fin 2 → K)) (A : Fin 2 → K) :
    fundamentalPoly (K := K) n X A =
      by classical exact if h : ∃ p, IsFundamentalPoly K n X A p then Classical.choose h else 0 :=
  rfl

theorem fundamentalPoly_spec {n : ℕ} {X : Finset (Fin 2 → K)} {A : Fin 2 → K}
    (h : ∃ p, IsFundamentalPoly K n X A p) :
    IsFundamentalPoly K n X A (fundamentalPoly n X A) := by
  classical
  dsimp only [fundamentalPoly]
  split_ifs
  exact Classical.choose_spec ‹_›

theorem IsPoised.fundamentalPoly_spec {n : ℕ} {X : Finset (Fin 2 → K)}
    (hX : IsPoised K n X) {A : Fin 2 → K} (hA : A ∈ X) :
    IsFundamentalPoly K n X A (fundamentalPoly n X A) :=
  PaperLib.PlaneInterpolation.fundamentalPoly_spec (hX.isIndependent A hA)

theorem IsPoised.eq_fundamentalPoly {n : ℕ} {X : Finset (Fin 2 → K)}
    (hX : IsPoised K n X) {A : Fin 2 → K} (hA : A ∈ X) {p : MvPolynomial (Fin 2) K}
    (hp : IsFundamentalPoly K n X A p) :
    p = fundamentalPoly n X A :=
  (hX.existsUnique_fundamentalPoly hA).unique hp (hX.fundamentalPoly_spec hA)

theorem IsPoised.usesLine_iff {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsPoised K n X)
    {A : Fin 2 → K} {l : MvPolynomial (Fin 2) K} :
    UsesLine K n X A l ↔ A ∈ X ∧ IsLine K l ∧ l ∣ fundamentalPoly n X A := by
  constructor
  · rintro ⟨hl, p, hp, hdvd⟩
    refine ⟨hp.1, hl, ?_⟩
    rwa [← hX.eq_fundamentalPoly hp.1 hp]
  · rintro ⟨hA, hl, hdvd⟩
    exact ⟨hl, fundamentalPoly n X A, hX.fundamentalPoly_spec hA, hdvd⟩

@[grind =]
theorem isGCSet_iff_fundamentalPoly {n : ℕ} {X : Finset (Fin 2 → K)} :
    IsGCSet K n X ↔
      IsPoised K n X ∧ ∀ A ∈ X,
        ∃ factors : Fin n → MvPolynomial (Fin 2) K,
          (∀ i, IsLine K (factors i)) ∧ fundamentalPoly n X A = ∏ i, factors i := by
  constructor
  · rintro ⟨hP, hfac⟩
    exact ⟨hP, fun A hA ↦ hfac A hA _ (hP.fundamentalPoly_spec hA)⟩
  · rintro ⟨hP, hfac⟩
    refine ⟨hP, fun A hA p hp ↦ ?_⟩
    rw [hP.eq_fundamentalPoly hA hp]
    exact hfac A hA

/-! ### 4. Node Extension, Maximal Subsets, and Hyperplane Dimension Drops -/

/-- Adding a node `A ∉ X` that admits an `n`-fundamental polynomial on `insert A X` preserves
`n`-independence. -/
theorem isIndependent_insert_of_isFundamentalPoly [DecidableEq K] {n : ℕ}
    {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X) {A : Fin 2 → K} (hA : A ∉ X)
    {pA : MvPolynomial (Fin 2) K} (hpA : IsFundamentalPoly K n (insert A X) A pA) :
    IsIndependent K n (insert A X) := by
  intro B hB
  rcases Finset.mem_insert.mp hB with rfl | hBX
  · exact ⟨pA, hpA⟩
  · obtain ⟨qB, -, hqB_mem, hqBB, hqB0⟩ := hX B hBX
    refine ⟨qB - MvPolynomial.C (MvPolynomial.eval A qB) * pA, hB, ?_, ?_, ?_⟩
    · refine sub_mem hqB_mem ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hpA.2.1
    · have hpAB : MvPolynomial.eval B pA = 0 :=
        hpA.2.2.2 B (Finset.mem_insert_of_mem hBX) (fun h ↦ hA (h ▸ hBX))
      simp [hqBB, hpAB]
    · intro C hC hCB
      rcases Finset.mem_insert.mp hC with rfl | hCX
      · simp [hpA.2.2.1]
      · have hpAC : MvPolynomial.eval C pA = 0 :=
          hpA.2.2.2 C (Finset.mem_insert_of_mem hCX) (fun h ↦ hA (h ▸ hCX))
        simp [hqB0 C hCX hCB, hpAC]

/-- Equivalent form of `isIndependent_insert_of_isFundamentalPoly` starting from a polynomial
`p ∈ Π_n` vanishing on `X` with `p(A) ≠ 0`. -/
theorem isIndependent_insert_of_vanish [DecidableEq K] {n : ℕ} {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) {A : Fin 2 → K} {p : MvPolynomial (Fin 2) K}
    (hp_mem : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) K n)
    (hp0 : ∀ B ∈ X, MvPolynomial.eval B p = 0) (hpA : MvPolynomial.eval A p ≠ 0) :
    A ∉ X ∧ IsIndependent K n (insert A X) := by
  have hAX : A ∉ X := fun h ↦ hpA (hp0 A h)
  refine ⟨hAX, isIndependent_insert_of_isFundamentalPoly hX hAX
    (pA := MvPolynomial.C (MvPolynomial.eval A p)⁻¹ * p) ?_⟩
  refine ⟨Finset.mem_insert_self A X, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hp_mem
  · simp [inv_mul_cancel₀ hpA]
  · intro B hB hBA
    rcases Finset.mem_insert.mp hB with rfl | hBX
    · exact absurd rfl hBA
    · simp [hp0 B hBX]

/-- Over an infinite field `K`, any `n`-independent set can be enlarged to an `n`-poised set. -/
theorem exists_isPoised_superset [Infinite K] {n : ℕ} {X : Finset (Fin 2 → K)}
    (hX : IsIndependent K n X) :
    ∃ Y : Finset (Fin 2 → K), X ⊆ Y ∧ IsPoised K n Y := by
  classical
  suffices h : ∀ d : ℕ, ∀ X : Finset (Fin 2 → K), IsIndependent K n X →
      planePolyDim n - X.card = d → ∃ Y : Finset (Fin 2 → K), X ⊆ Y ∧ IsPoised K n Y from
    h (planePolyDim n - X.card) X hX rfl
  intro d
  induction d with
  | zero =>
    intro X hX hd
    have hcard : X.card = planePolyDim n := by have := hX.card_le; omega
    exact ⟨X, Finset.Subset.rfl, isPoised_iff_isIndependent_and_card.mpr ⟨hX, hcard⟩⟩
  | succ d ih =>
    intro X hX hd
    have hpos : 0 < finrank K (vanishingSubspace K n X) := by
      rw [hX.finrank_vanishingSubspace, hd]
      exact Nat.succ_pos d
    have hne_bot : vanishingSubspace K n X ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hpos
      exact Nat.not_lt_zero 0 hpos
    obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hp_poly_ne : p.val ≠ 0 := fun h ↦ hp_ne (Subtype.ext h)
    have hnot_all : ¬ ∀ A : Fin 2 → K, MvPolynomial.eval A p.val = 0 := fun hall ↦
      hp_poly_ne (MvPolynomial.funext fun A ↦ by simp [hall A])
    push Not at hnot_all
    obtain ⟨A, hAp⟩ := hnot_all
    obtain ⟨hAX, hX'⟩ := isIndependent_insert_of_vanish hX p.property
      ((mem_vanishingSubspace_iff K).mp hp_mem) hAp
    have hd' : planePolyDim n - (insert A X).card = d := by
      rw [Finset.card_insert_of_notMem hAX]
      omega
    obtain ⟨Y, hXY, hYP⟩ := ih (insert A X) hX' hd'
    exact ⟨Y, (Finset.subset_insert A X).trans hXY, hYP⟩

/-- For any finite set `X` and any inclusion-maximal `n`-independent subset `Y ⊆ X`,
`finrank K (vanishingSubspace K n X) = planePolyDim n - Y.card`. -/
theorem finrank_vanishingSubspace_eq_sub_maxIndependent [DecidableEq K] {n : ℕ}
    {X Y : Finset (Fin 2 → K)} (hYX : Y ⊆ X) (hY : IsIndependent K n Y)
    (hmax : ∀ A ∈ X, A ∉ Y → ¬ IsIndependent K n (insert A Y)) :
    finrank K (vanishingSubspace K n X) = planePolyDim n - Y.card := by
  have heq : vanishingSubspace K n X = vanishingSubspace K n Y := by
    refine le_antisymm ?_ ?_
    · intro p hp
      rw [mem_vanishingSubspace_iff] at hp ⊢
      exact fun A hA ↦ hp A (hYX hA)
    · intro p hp
      rw [mem_vanishingSubspace_iff]
      intro A hA
      by_cases hAY : A ∈ Y
      · exact ((mem_vanishingSubspace_iff K).mp hp) A hAY
      · by_contra hAp
        exact hmax A hA hAY
          (isIndependent_insert_of_vanish hY p.property ((mem_vanishingSubspace_iff K).mp hp) hAp).2
  rw [heq, hY.finrank_vanishingSubspace]

/-- Every finite node set `X` contains an inclusion-maximal `n`-independent subset `Y ⊆ X`
realizing `finrank K (vanishingSubspace K n X) = planePolyDim n - Y.card`. -/
theorem exists_maxIndependent_subset (n : ℕ) (X : Finset (Fin 2 → K)) :
    ∃ Y : Finset (Fin 2 → K), Y ⊆ X ∧ IsIndependent K n Y ∧
      finrank K (vanishingSubspace K n X) = planePolyDim n - Y.card := by
  classical
  let indepSubs := X.powerset.filter (IsIndependent K n)
  have hne : indepSubs.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset X,
    fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨Y, hY_mem, hY_max⟩ := indepSubs.exists_max_image Finset.card hne
  obtain ⟨hYX_pow, hY_ind⟩ := Finset.mem_filter.mp hY_mem
  have hYX : Y ⊆ X := Finset.mem_powerset.mp hYX_pow
  refine ⟨Y, hYX, hY_ind, finrank_vanishingSubspace_eq_sub_maxIndependent hYX hY_ind ?_⟩
  intro A hAX hAY hIns
  have hmem : insert A Y ∈ indepSubs := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hAX, hYX⟩), hIns⟩
  have hle := hY_max (insert A Y) hmem
  rw [Finset.card_insert_of_notMem hAY] at hle
  omega

/-- Adding one point-vanishing condition to a subspace `V` drops its dimension by at most `1`. -/
theorem finrank_ker_evalAt_ge {k : ℕ}
    (V : Submodule K (MvPolynomial.restrictTotalDegree (Fin 2) K k)) (A : Fin 2 → K) :
    finrank K V - 1 ≤ finrank K ↥(V ⊓ vanishingSubspace K k {A}) := by
  let φ : V →ₗ[K] K :=
    { toFun := fun p ↦ MvPolynomial.eval A p.val.val
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp }
  have hker_le : LinearMap.ker φ ≤ (V ⊓ vanishingSubspace K k {A}).comap V.subtype := by
    intro p hp
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      mem_vanishingSubspace_iff, Finset.mem_singleton]
    refine ⟨p.property, fun B hB ↦ ?_⟩
    subst hB
    exact LinearMap.mem_ker.mp hp
  have hfin_map :
      ↥((V ⊓ vanishingSubspace K k {A}).comap V.subtype) ≃ₗ[K]
        ↥(V ⊓ vanishingSubspace K k {A}) :=
    { toFun := fun p ↦ ⟨p.val.val, Submodule.mem_comap.mp p.property⟩
      invFun := fun q ↦ ⟨⟨q.val, q.property.1⟩, q.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let _ : Ring K := inferInstance
  let _ : AddCommGroup ↥V := Submodule.addCommGroup V
  have hrk : finrank K (LinearMap.range φ) + finrank K (LinearMap.ker φ) = finrank K ↥V :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hrange : finrank K (LinearMap.range φ) ≤ 1 := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_self] at hle
  have hker_dim : finrank K (LinearMap.ker φ) ≤ finrank K ↥(V ⊓ vanishingSubspace K k {A}) := by
    rw [← hfin_map.finrank_eq]
    exact Submodule.finrank_mono hker_le
  omega

/-- Adding one node `A` to `X` drops the dimension of any subspace `V ≤ vanishingSubspace K k X`
by at most `1`. -/
theorem finrank_vanishingSubspace_insert_ge [DecidableEq K] {k : ℕ} {X : Finset (Fin 2 → K)}
    {V : Submodule K (MvPolynomial.restrictTotalDegree (Fin 2) K k)}
    (hV : V ≤ vanishingSubspace K k X) (A : Fin 2 → K) :
    finrank K V - 1 ≤ finrank K ↥(V ⊓ vanishingSubspace K k (insert A X)) := by
  have heq : V ⊓ vanishingSubspace K k {A} ≤ V ⊓ vanishingSubspace K k (insert A X) := by
    intro p ⟨hpV, hpA⟩
    refine ⟨hpV, (mem_vanishingSubspace_iff K).mpr fun B hB ↦ ?_⟩
    rcases Finset.mem_insert.mp hB with rfl | hBX
    · exact ((mem_vanishingSubspace_iff K).mp hpA) B (Finset.mem_singleton_self B)
    · exact ((mem_vanishingSubspace_iff K).mp (hV hpV)) B hBX
  exact (finrank_ker_evalAt_ge V A).trans (Submodule.finrank_mono heq)

end LinearAlgebraProps

end

/-! ### 5. Non-Vacuity and Separation Witnesses over `ℝ` -/

section Witnesses

/-- The standard triangle `{(0, 0), (1, 0), (0, 1)}` in `ℝ^2`. -/
private noncomputable def triangleNodes : Finset (Fin 2 → ℝ) :=
  by
    classical
    exact {![0, 0], ![1, 0], ![0, 1]}

private lemma pt10_ne_pt00 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 0] := by
  intro h; exact absurd (congrFun h 0) (by norm_num)

private lemma pt01_ne_pt00 : (![0, 1] : Fin 2 → ℝ) ≠ ![0, 0] := by
  intro h; exact absurd (congrFun h 1) (by norm_num)

private lemma mem_triangleNodes_iff (A : Fin 2 → ℝ) :
    A ∈ triangleNodes ↔ A = ![0, 0] ∨ A = ![1, 0] ∨ A = ![0, 1] := by
  classical
  simp [triangleNodes]

private lemma triangleNodes_card : triangleNodes.card = 3 := by
  classical
  change ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)).card = 3
  rw [Finset.card_insert_of_notMem (by simp [pt10_ne_pt00.symm, pt01_ne_pt00.symm]),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private lemma single01_ne_single11 :
    Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp at h0

/-- Positive non-vacuity witness: the standard triangle `{(0, 0), (1, 0), (0, 1)}` in `ℝ^2` is
`1`-poised and a `GC_1`-set. -/
private theorem triangleNodes_isGCSet : IsGCSet ℝ 1 triangleNodes := by
  have hcard : triangleNodes.card = planePolyDim 1 := by
    rw [triangleNodes_card, planePolyDim_eq]
  have hpoised : IsPoised ℝ 1 triangleNodes := by
    rw [isPoised_iff_forall_vanish_eq_zero hcard]
    intro p hp hvan
    have hp_deg : p.totalDegree ≤ 1 := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 p).mp hp
    have h00 : p.coeff 0 = 0 := by
      have hv := hvan ![0, 0] ((mem_triangleNodes_iff _).mpr (Or.inl rfl))
      have hzero : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> simp
      rw [hzero, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hv
      exact hv
    have hp_eq : p = MvPolynomial.C (p.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (p.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 := by
      ext d
      classical
      rw [AddMonoidAlgebra.coeff_add]
      change p.coeff d =
        (MvPolynomial.C (p.coeff (Finsupp.single 0 1)) * MvPolynomial.X (0 : Fin 2)).coeff d +
          (MvPolynomial.C (p.coeff (Finsupp.single 1 1)) * MvPolynomial.X (1 : Fin 2)).coeff d
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_X]
      by_cases hd0 : d ∈ p.support
      · have hle : d 0 + d 1 ≤ 1 := by
          have := MvPolynomial.le_totalDegree hd0
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
          exact this.trans hp_deg
        have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by
          omega
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hd_eq : d = 0 := by ext i; fin_cases i <;> simp [h0, h1]
          subst hd_eq
          have hne (i : Fin 2) : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          simp [h00, hne]
        · have hd_eq : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst hd_eq
          simp [single01_ne_single11]
        · have hd_eq : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
          subst hd_eq
          simp [single01_ne_single11.symm]
      · have hcz : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd0
        rw [hcz]
        by_cases h0 : d = Finsupp.single (0 : Fin 2) 1
        · subst h0
          simp [single01_ne_single11, hcz]
        · by_cases h1 : d = Finsupp.single (1 : Fin 2) 1
          · subst h1
            simp [h0, hcz]
          · simp [h0, h1]
    have hc0 : p.coeff (Finsupp.single 0 1) = 0 := by
      have hv := hvan ![1, 0] ((mem_triangleNodes_iff _).mpr (Or.inr (Or.inl rfl)))
      rw [hp_eq] at hv
      simpa using hv
    have hc1 : p.coeff (Finsupp.single 1 1) = 0 := by
      have hv := hvan ![0, 1] ((mem_triangleNodes_iff _).mpr (Or.inr (Or.inr rfl)))
      rw [hp_eq] at hv
      simpa using hv
    rw [hp_eq, hc0, hc1]; simp
  rw [isGCSet_iff_fundamentalPoly]
  refine ⟨hpoised, fun A hA ↦ ?_⟩
  refine ⟨fun _ ↦ fundamentalPoly 1 triangleNodes A, fun _ ↦ ?_, by simp⟩
  set q := fundamentalPoly 1 triangleNodes A
  have hspec := hpoised.fundamentalPoly_spec hA
  have hle : q.totalDegree ≤ 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 q).mp hspec.2.1
  have hne_zero : q.totalDegree ≠ 0 := by
    intro hz
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
    have h1 : q.coeff 0 = 1 := by
      have := hspec.2.2.1
      change MvPolynomial.eval A q = 1 at this
      conv_lhs at this => rw [hz]
      simpa using this
    obtain ⟨B, hB, hBA⟩ : ∃ B ∈ triangleNodes, B ≠ A := by
      rw [mem_triangleNodes_iff] at hA
      rcases hA with rfl | rfl | rfl
      · exact ⟨![1, 0], (mem_triangleNodes_iff _).mpr (Or.inr (Or.inl rfl)), pt10_ne_pt00⟩
      · exact ⟨![0, 0], (mem_triangleNodes_iff _).mpr (Or.inl rfl), pt10_ne_pt00.symm⟩
      · exact ⟨![0, 0], (mem_triangleNodes_iff _).mpr (Or.inl rfl), pt01_ne_pt00.symm⟩
    have h0 := hspec.2.2.2 B hB hBA
    change MvPolynomial.eval B q = 0 at h0
    conv_lhs at h0 => rw [hz]
    rw [MvPolynomial.eval_C, h1] at h0
    exact one_ne_zero h0
  rw [isLine_def]
  change q.totalDegree = 1
  omega

/-- Negative separation witness: three distinct collinear nodes in `ℝ^2` are `1`-dependent (not
`1`-independent). -/
example :
    ∃ X : Finset (Fin 2 → ℝ), X.card = 3 ∧ (∀ A ∈ X, A 1 = 0) ∧ ¬ IsIndependent ℝ 1 X := by
  classical
  let X : Finset (Fin 2 → ℝ) := {![0, 0], ![1, 0], ![2, 0]}
  have h01 : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := pt10_ne_pt00.symm
  have h02 : (![0, 0] : Fin 2 → ℝ) ≠ ![2, 0] := by
    intro heq; exact absurd (congrFun heq 0) (by norm_num)
  have h12 : (![1, 0] : Fin 2 → ℝ) ≠ ![2, 0] := by
    intro heq; exact absurd (congrFun heq 0) (by norm_num)
  have hcard : X.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  refine ⟨X, hcard, ?_, ?_⟩
  · intro A hA
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> simp
  · intro hind
    obtain ⟨p, -, hp_deg, hp2, hp0⟩ := hind ![2, 0] (by simp [X])
    have hdeg : p.totalDegree ≤ 1 := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 p).mp hp_deg
    have h00 : MvPolynomial.eval ![0, 0] p = 0 := hp0 ![0, 0] (by simp [X]) h02
    have h10 : MvPolynomial.eval ![1, 0] p = 0 := hp0 ![1, 0] (by simp [X]) h12
    let f : Fin 2 → Polynomial ℝ := fun i ↦ if i = 0 then Polynomial.X else 0
    let q : Polynomial ℝ := MvPolynomial.aeval f p
    have hq_deg : q.natDegree ≤ 1 := by
      refine MvPolynomial.aeval_natDegree_le p hdeg f (n := 1) fun i ↦ ?_
      fin_cases i <;> simp [f]
    have hq_eval (t : ℝ) : q.eval t = MvPolynomial.eval ![t, 0] p := by
      rw [← Polynomial.coe_aeval_eq_eval]
      dsimp only [q]
      rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
      have harg : (fun i ↦ Polynomial.aeval t (f i)) = ![t, 0] := by
        ext i; fin_cases i <;> simp [f]
      rw [harg]
    have hr0 : q.IsRoot 0 := by rw [Polynomial.IsRoot, hq_eval]; exact h00
    have hr1 : q.IsRoot 1 := by rw [Polynomial.IsRoot, hq_eval]; exact h10
    have hq0 : q = 0 := by
      by_contra hne
      have hsub : ({0, 1} : Finset ℝ) ⊆ q.roots.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        rcases hx with rfl | rfl
        · exact hr0
        · exact hr1
      have hle_card : ({0, 1} : Finset ℝ).card ≤ q.roots.card :=
        (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le q.roots)
      have hcard2 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
      have hle := (Polynomial.card_roots' q).trans hq_deg
      omega
    have hp2' := hp2
    rw [← hq_eval, hq0, Polynomial.eval_zero] at hp2'
    exact zero_ne_one hp2'

/-- Non-vacuity witness for `IsMaximalCurve`: the coordinate line `X 1` (`y = 0`) is a maximal
curve of degree `1` for the `1`-poised triangle `{(0, 0), (1, 0), (0, 1)}` (passing through
`d(1, 1) = 2` nodes). -/
example : IsMaximalCurve ℝ 1 1 triangleNodes (MvPolynomial.X 1) := by
  classical
  have hpoised := triangleNodes_isGCSet.1
  refine ⟨le_rfl, hpoised.isIndependent, ?_, MvPolynomial.X_ne_zero 1, MvPolynomial.totalDegree_X 1,
    ?_⟩
  · rw [curveNodeBound_one le_rfl, triangleNodes_card]; omega
  · rw [natCard_subtype_eq_card_filter triangleNodes
      (fun A ↦ MvPolynomial.eval A (MvPolynomial.X 1) = 0)]
    have hfilter :
        triangleNodes.filter (fun A ↦ MvPolynomial.eval A (MvPolynomial.X 1) = 0) =
          {![0, 0], ![1, 0]} := by
      ext A
      simp only [Finset.mem_filter, mem_triangleNodes_iff, Finset.mem_insert,
        Finset.mem_singleton, MvPolynomial.eval_X]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · left; rfl
        · right; rfl
        · norm_num at h
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp⟩
    rw [hfilter, Finset.card_pair pt10_ne_pt00.symm, curveNodeBound_one le_rfl]

end Witnesses

end PaperLib.PlaneInterpolation
