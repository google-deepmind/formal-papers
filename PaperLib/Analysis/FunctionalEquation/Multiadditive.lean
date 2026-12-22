module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Real.CauchyFunctional

/-!
# Multiadditive Functional Equations on `ℝ^p`

This module develops multiadditive difference-operator identities and the automatic regularity and
classification theory of `p`-additive functions `f : (Fin p → ℝ) → ℝ` and
`f : EuclideanSpace ℝ (Fin p) → ℝ`:

1. *Multiadditive algebra and forward-difference identities* (`GroupPolynomial`):
   Closure of `GroupPolynomial.IsMultiadditive` under zero, addition, negation, subtraction, and
   scalar multiplication, coordinate-slicing via `Fin.cons`, and mixed forward-difference
   polarization and annihilation identities along `List.ofFn` and arbitrary `List V`
   (`GroupPolynomial.IsMultiadditive.fwdDiffList_ofFn_diag`,
   `GroupPolynomial.IsMultiadditive.fwdDiffList_ofFn_diag_eq_zero_of_lt`,
   `GroupPolynomial.IsMultiadditive.fwdDiffList_diag`,
   `GroupPolynomial.IsMultiadditive.fwdDiffList_diag_eq_zero_of_lt`).
2. *Continuous `p`-additive functions on `ℝ^p` and `EuclideanSpace ℝ (Fin p)`* (`Real`):
   Classification of continuous `p`-additive functions as scalar multiples of the coordinate product
   `x ↦ c * ∏ i : Fin p, x i` (`Real.isMultiadditive_eq_mul_prod_of_continuous`,
   `Real.exists_eq_mul_prod_of_isMultiadditive_of_continuous`) together with the Euclidean `L²`
   transfer via `WithLp.equiv 2 (Fin p → ℝ)`.
3. *Positive-measure one-sided boundedness implies continuity* (`Real`):
   Multidimensional Ostrowski theorem: any `p`-additive map on `ℝ^p` (or `EuclideanSpace ℝ (Fin p)`)
   bounded above or below on a Lebesgue null-measurable set of strictly positive measure is
   continuous and therefore equals `x ↦ f (fun _ ↦ 1) * ∏ i : Fin p, x i`
   (`Real.continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos`,
   `Real.continuous_of_isMultiadditive_of_bddBelow_nullMeasurableSet_volume_pos`,
   `Real.isMultiadditive_eq_mul_prod_of_bddAbove_nullMeasurableSet_volume_pos`,
   `Real.isMultiadditive_eq_mul_prod_of_bddBelow_nullMeasurableSet_volume_pos`,
   `Real.isMultiadditive_eq_mul_prod_of_bddAbove_or_bddBelow`).
4. *Examples and counterexamples* (`Real`):
   The continuous `2`-additive map `x ↦ 3 * x 0 * x 1` and the discontinuous `2`-additive map
   `x ↦ φ (x 0) * φ (x 1)` built from a dense-graph Hamel additive endomorphism, proving that it is
   `2`-additive, discontinuous, and unbounded above on every positive-measure null-measurable set.

## Main declarations

* `GroupPolynomial.IsMultiadditive.zero`, `GroupPolynomial.IsMultiadditive.add`,
  `GroupPolynomial.IsMultiadditive.neg`, `GroupPolynomial.IsMultiadditive.sub`,
  `GroupPolynomial.IsMultiadditive.smul`: algebraic closure of `GroupPolynomial.IsMultiadditive`.
* `GroupPolynomial.IsMultiadditive.fwdDiffList_ofFn_diag`,
  `GroupPolynomial.IsMultiadditive.fwdDiffList_ofFn_diag_eq_zero_of_lt`,
  `GroupPolynomial.IsMultiadditive.fwdDiffList_diag`,
  `GroupPolynomial.IsMultiadditive.fwdDiffList_diag_eq_zero_of_lt`: mixed forward-difference
  identities on diagonals of multiadditive maps.
* `Real.isMultiadditive_eq_mul_prod_of_continuous`,
  `Real.exists_eq_mul_prod_of_isMultiadditive_of_continuous`,
  `Real.isMultiadditive_eq_mul_prod_of_continuous_euclideanSpace`,
  `Real.exists_eq_mul_prod_of_continuous_euclideanSpace`: classification of continuous
  `p`-additive functions on `ℝ^p` and `EuclideanSpace ℝ (Fin p)`.
* `Real.continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos`,
  `Real.continuous_of_isMultiadditive_of_bddBelow_nullMeasurableSet_volume_pos`,
  `Real.isMultiadditive_eq_mul_prod_of_bddAbove_nullMeasurableSet_volume_pos`,
  `Real.isMultiadditive_eq_mul_prod_of_bddBelow_nullMeasurableSet_volume_pos`,
  `Real.isMultiadditive_eq_mul_prod_of_bddAbove_or_bddBelow`,
  `Real.continuous_of_isMultiadditive_bddAbove_euclideanSpace`,
  `Real.continuous_of_isMultiadditive_bddBelow_euclideanSpace`,
  `Real.isMultiadditive_eq_mul_prod_bddAbove_euclideanSpace`,
  `Real.isMultiadditive_eq_mul_prod_bddBelow_euclideanSpace`,
  `Real.isMultiadditive_eq_mul_prod_bddAbove_or_bddBelow_euclideanSpace`:
  positive-measure one-sided boundedness implies continuity and product form.
* `Real.isMultiadditive_and_continuous_three_mul_finTwo`,
  `Real.exists_isMultiadditive_not_continuous_unbounded_finTwo`: continuous and discontinuous
  unbounded `2`-additive examples.

## References

* Zoltán Boros, Eszter Gselmann, *Hyers--Ulam stability of derivations and linear functions*,
  arXiv:1307.0638 (2013) (source licensed under CC BY 3.0).
-/

namespace GroupPolynomial

section MultiadditiveAlgebra

/-- The identically zero map `(Fin p → V) → B` is `p`-additive. -/
public theorem IsMultiadditive.zero {p : ℕ} {V B : Type*} [AddCommMonoid V] [AddCommMonoid B] :
    IsMultiadditive (0 : (Fin p → V) → B) := by
  rw [isMultiadditive_iff]
  intro _ _ _ _
  simp

/-- The pointwise sum of two `p`-additive maps is `p`-additive. -/
public theorem IsMultiadditive.add {p : ℕ} {V B : Type*} [AddCommMonoid V] [AddCommMonoid B]
    {f g : (Fin p → V) → B} (hf : IsMultiadditive f) (hg : IsMultiadditive g) :
    IsMultiadditive (f + g) := by
  rw [isMultiadditive_iff]
  intro v i x y
  simp only [Pi.add_apply, hf v i x y, hg v i x y]
  exact add_add_add_comm _ _ _ _

/-- The pointwise negation of a `p`-additive map into an abelian group is `p`-additive. -/
public theorem IsMultiadditive.neg {p : ℕ} {V B : Type*} [AddCommMonoid V] [AddCommGroup B]
    {f : (Fin p → V) → B} (hf : IsMultiadditive f) : IsMultiadditive (-f) := by
  rw [isMultiadditive_iff]
  intro v i x y
  simp only [Pi.neg_apply, hf v i x y, neg_add]

/-- The pointwise difference of two `p`-additive maps into an abelian group is `p`-additive. -/
public theorem IsMultiadditive.sub {p : ℕ} {V B : Type*} [AddCommMonoid V] [AddCommGroup B]
    {f g : (Fin p → V) → B} (hf : IsMultiadditive f) (hg : IsMultiadditive g) :
    IsMultiadditive (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- A scalar multiple of a `p`-additive map under a distributive action is `p`-additive. -/
public theorem IsMultiadditive.smul {R V B : Type*} [Monoid R] [AddCommMonoid V] [AddCommMonoid B]
    [DistribMulAction R B] {p : ℕ} (r : R) {f : (Fin p → V) → B} (hf : IsMultiadditive f) :
    IsMultiadditive (r • f) := by
  rw [isMultiadditive_iff]
  intro v i x y
  simp only [Pi.smul_apply, hf v i x y, smul_add]

private lemma fin_cons_update_succ {p : ℕ} {V : Type*} (t : V) (v : Fin p → V) (i : Fin p)
    (z : V) :
    Function.update (Fin.cons t v : Fin (p + 1) → V) i.succ z =
      Fin.cons t (Function.update v i z) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · intro m
    by_cases hm : m = i
    · subst hm
      simp
    · have hne : m.succ ≠ i.succ := fun h ↦ hm (Fin.succ_injective _ h)
      simp [Function.update_of_ne hne, Function.update_of_ne hm]

private lemma fin_cons_eq_update_zero {p : ℕ} {V : Type*} (z t : V) (y : Fin p → V) :
    (Fin.cons z y : Fin (p + 1) → V) = Function.update (Fin.cons t y) 0 z := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro m
    simp

/-- Fixing the initial coordinate of a `(p + 1)`-additive map yields a `p`-additive map. -/
public theorem IsMultiadditive.finCons {p : ℕ} {V B : Type*} [AddCommMonoid V] [AddCommMonoid B]
    {f : (Fin (p + 1) → V) → B} (hf : IsMultiadditive f) (t : V) :
    IsMultiadditive (fun y : Fin p → V ↦ f (Fin.cons t y)) := by
  rw [isMultiadditive_iff]
  intro v i x y
  simp only [← fin_cons_update_succ]
  exact hf (Fin.cons t v) i.succ x y

/-- A `(p + 1)`-additive map is additive in its initial `Fin.cons` coordinate. -/
public theorem IsMultiadditive.map_finCons_add {p : ℕ} {V B : Type*}
    [AddCommMonoid V] [AddCommMonoid B]
    {f : (Fin (p + 1) → V) → B} (hf : IsMultiadditive f) (a b : V) (y : Fin p → V) :
    f (Fin.cons (a + b) y) = f (Fin.cons a y) + f (Fin.cons b y) := by
  rw [fin_cons_eq_update_zero (a + b) 0 y, fin_cons_eq_update_zero a 0 y,
    fin_cons_eq_update_zero b 0 y]
  exact hf (Fin.cons 0 y) 0 a b

/-- A `(p + 1)`-additive map into an abelian group vanishes whenever its initial `Fin.cons`
coordinate is `0`. -/
public theorem IsMultiadditive.map_finCons_zero {p : ℕ} {V B : Type*}
    [AddCommMonoid V] [AddCommGroup B]
    {f : (Fin (p + 1) → V) → B} (hf : IsMultiadditive f) (y : Fin p → V) :
    f (Fin.cons 0 y) = 0 := by
  have h := hf.map_finCons_add 0 0 y
  rw [add_zero] at h
  exact left_eq_add.mp h

end MultiadditiveAlgebra

section MultiadditiveFwdDiff

/-- Mixed forward-difference polarization along `List.ofFn h` for the diagonal of a symmetric
`p`-additive map `f : V^p → B`: `(Δ_{h₀} ⋯ Δ_{h_{p-1}} f*)(x) = p! • f(h)`. -/
public theorem IsMultiadditive.fwdDiffList_ofFn_diag {p : ℕ} {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {f : (Fin p → V) → B} (hf : IsMultiadditive f)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → V), f (v ∘ σ) = f v)
    (h : Fin p → V) (x : V) :
    TauCeti.fwdDiffList (List.ofFn h) (fun t ↦ f (fun _ ↦ t)) x = p.factorial • f h := by
  have hsym' : hf.toMultilinearMap.IsSymmetric := hf.isSymmetric_toMultilinearMap_iff.mpr hsym
  have heval : hf.toMultilinearMap.evalDiag = fun t ↦ f (fun _ ↦ t) := by
    ext t
    rw [MultilinearMap.evalDiag_apply, hf.toMultilinearMap_apply]
  have hpol := hsym'.fwdDiffList_ofFn_evalDiag h x
  rwa [heval, hf.toMultilinearMap_apply] at hpol

/-- Any mixed forward difference along `List.ofFn h` of length `n > p` annihilates the diagonal
of a `p`-additive map `f : V^p → B`. -/
public theorem IsMultiadditive.fwdDiffList_ofFn_diag_eq_zero_of_lt {p n : ℕ} {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {f : (Fin p → V) → B} (hf : IsMultiadditive f)
    (hpn : p < n) (h : Fin n → V) (x : V) :
    TauCeti.fwdDiffList (List.ofFn h) (fun t ↦ f (fun _ ↦ t)) x = 0 := by
  have heval : hf.toMultilinearMap.evalDiag = fun t ↦ f (fun _ ↦ t) := by
    ext t
    rw [MultilinearMap.evalDiag_apply, hf.toMultilinearMap_apply]
  have hzero := hf.toMultilinearMap.fwdDiffList_ofFn_evalDiag_eq_zero_of_lt hpn h x
  rwa [heval] at hzero

/-- Mixed forward-difference polarization along an increment list `hs : List V` of length `p` for
the diagonal of a symmetric `p`-additive map `f : V^p → B`. -/
public theorem IsMultiadditive.fwdDiffList_diag {p : ℕ} {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {f : (Fin p → V) → B} (hf : IsMultiadditive f)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → V), f (v ∘ σ) = f v)
    {hs : List V} (hlen : hs.length = p) (x : V) :
    TauCeti.fwdDiffList hs (fun t ↦ f (fun _ ↦ t)) x =
      p.factorial • f (fun i ↦ hs[i.val]'(hlen ▸ i.isLt)) := by
  subst p
  have hlist : List.ofFn (fun i : Fin hs.length ↦ hs[i.val]'i.isLt) = hs := List.ofFn_getElem
  have heq : TauCeti.fwdDiffList hs (fun t ↦ f (fun _ ↦ t)) x =
      TauCeti.fwdDiffList (List.ofFn (fun i : Fin hs.length ↦ hs[i.val]'i.isLt))
        (fun t ↦ f (fun _ ↦ t)) x :=
    congrArg (fun l ↦ TauCeti.fwdDiffList l (fun t ↦ f (fun _ ↦ t)) x) hlist.symm
  rw [heq]
  exact hf.fwdDiffList_ofFn_diag hsym (fun i : Fin hs.length ↦ hs[i.val]'i.isLt) x

/-- Any mixed forward difference along an increment list `hs : List V` of length `p < hs.length`
annihilates the diagonal of a `p`-additive map `f : V^p → B`. -/
public theorem IsMultiadditive.fwdDiffList_diag_eq_zero_of_lt {p : ℕ} {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {f : (Fin p → V) → B} (hf : IsMultiadditive f)
    {hs : List V} (hpn : p < hs.length) (x : V) :
    TauCeti.fwdDiffList hs (fun t ↦ f (fun _ ↦ t)) x = 0 := by
  rw [← List.ofFn_getElem (xs := hs)]
  exact hf.fwdDiffList_ofFn_diag_eq_zero_of_lt hpn (fun i : Fin hs.length ↦ hs[i.val]'i.isLt) x

/-- The diagonal `t ↦ f (fun _ ↦ t)` of a `p`-additive map `f : V^p → B` is a group polynomial
of degree at most `p`. -/
public theorem IsMultiadditive.isGroupPolynomialOfDegLe_diag {p : ℕ} {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {f : (Fin p → V) → B} (hf : IsMultiadditive f) :
    IsGroupPolynomialOfDegLe p (fun t ↦ f (fun _ ↦ t)) := by
  rw [isGroupPolynomialOfDegLe_iff_apply]
  intro hs hlen x
  exact hf.fwdDiffList_diag_eq_zero_of_lt (hlen ▸ Nat.lt_succ_self p) x

end MultiadditiveFwdDiff

end GroupPolynomial

namespace Real

open Filter MeasureTheory Set
open scoped ENNReal

section ContinuousMultiadditive

private lemma continuous_finCons_left {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hc : Continuous f) (y : Fin k → ℝ) : Continuous (fun t : ℝ ↦ f (Fin.cons t y)) := by
  refine hc.comp (continuous_pi fun j ↦ ?_)
  refine Fin.cases ?_ ?_ j
  · exact continuous_id
  · intro m
    exact continuous_const

private lemma continuous_finCons_right {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hc : Continuous f) (t : ℝ) : Continuous (fun y : Fin k → ℝ ↦ f (Fin.cons t y)) := by
  refine hc.comp (continuous_pi fun j ↦ ?_)
  refine Fin.cases ?_ ?_ j
  · exact continuous_const
  · intro m
    exact continuous_apply m

private lemma fin_cons_ones {k : ℕ} (a : ℝ) :
    Fin.cons a (fun _ : Fin k ↦ a) = fun _ : Fin (k + 1) ↦ a := by
  ext j
  refine Fin.cases rfl (fun _ ↦ rfl) j

/-- Every continuous `p`-additive map `f : (Fin p → ℝ) → ℝ` satisfies
`f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i` for all `x : Fin p → ℝ`. -/
public theorem isMultiadditive_eq_mul_prod_of_continuous {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive f) (hc : Continuous f) (x : Fin p → ℝ) :
    f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i := by
  induction p with
  | zero =>
    have hx : x = fun _ ↦ 1 := Subsingleton.elim x _
    rw [hx, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | succ k ih =>
    let y : Fin k → ℝ := Fin.tail x
    let φ : ℝ →+ ℝ :=
      { toFun := fun t ↦ f (Fin.cons t y)
        map_zero' := hf.map_finCons_zero y
        map_add' := fun a b ↦ hf.map_finCons_add a b y }
    have hφc : Continuous φ := continuous_finCons_left hc y
    have h0 := eq_mul_one_of_continuous hφc (x 0)
    change f (Fin.cons (x 0) y) = f (Fin.cons 1 y) * x 0 at h0
    rw [Fin.cons_self_tail x] at h0
    have h1 := ih (hf.finCons 1) (continuous_finCons_right hc 1) y
    rw [fin_cons_ones (1 : ℝ)] at h1
    rw [h0, h1, Fin.prod_univ_succ]
    change f (fun _ ↦ 1) * (∏ i : Fin k, x i.succ) * x 0 =
      f (fun _ ↦ 1) * (x 0 * ∏ i : Fin k, x i.succ)
    ring

/-- Every continuous `p`-additive map `f : (Fin p → ℝ) → ℝ` is a scalar multiple of the coordinate
product `x ↦ c * ∏ i : Fin p, x i`. -/
public theorem exists_eq_mul_prod_of_isMultiadditive_of_continuous {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive f) (hc : Continuous f) :
    ∃ c : ℝ, ∀ x : Fin p → ℝ, f x = c * ∏ i : Fin p, x i :=
  ⟨f (fun _ ↦ 1), isMultiadditive_eq_mul_prod_of_continuous hf hc⟩

/-- Every continuous map `f : EuclideanSpace ℝ (Fin p) → ℝ` that is `p`-additive under
`WithLp.equiv 2 (Fin p → ℝ)` satisfies
`f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i : Fin p, x i`. -/
public theorem isMultiadditive_eq_mul_prod_of_continuous_euclideanSpace {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm))
    (hc : Continuous f) (x : EuclideanSpace ℝ (Fin p)) :
    f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i : Fin p, x i := by
  have hc' : Continuous (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm) :=
    hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ))
  have h := isMultiadditive_eq_mul_prod_of_continuous hf hc' (WithLp.equiv 2 (Fin p → ℝ) x)
  simpa using h

/-- Every continuous map `f : EuclideanSpace ℝ (Fin p) → ℝ` that is `p`-additive under
`WithLp.equiv 2 (Fin p → ℝ)` is a scalar multiple of `x ↦ c * ∏ i : Fin p, x i`. -/
public theorem exists_eq_mul_prod_of_continuous_euclideanSpace {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm))
    (hc : Continuous f) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin p), f x = c * ∏ i : Fin p, x i :=
  ⟨f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)),
    isMultiadditive_eq_mul_prod_of_continuous_euclideanSpace hf hc⟩

end ContinuousMultiadditive

section PositiveMeasureBoundedness

private lemma exists_Icc_pos_or_neg_volume_pos {k : ℕ} {T₀ : Set (Fin (k + 1) → ℝ)}
    (hT₀pos : 0 < volume T₀) :
    (∃ n : ℕ,
      0 < volume (T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)})) ∨
    (∃ n : ℕ,
      0 < volume (T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc (-(n + 1 : ℝ)) (-((n + 1 : ℝ)⁻¹))})) := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hpos0, hneg0⟩
  have hpos_null : ∀ n : ℕ,
      volume (T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)}) = 0 :=
    fun n ↦ nonpos_iff_eq_zero.mp (hpos0 n)
  have hneg_null : ∀ n : ℕ,
      volume (T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc (-(n + 1 : ℝ)) (-((n + 1 : ℝ)⁻¹))}) = 0 :=
    fun n ↦ nonpos_iff_eq_zero.mp (hneg0 n)
  have hzero_null : volume {x : Fin (k + 1) → ℝ | x 0 = 0} = 0 :=
    Measure.pi_hyperplane (fun _ ↦ volume) 0 0
  have hcov : T₀ ⊆ {x : Fin (k + 1) → ℝ | x 0 = 0} ∪
      (⋃ n : ℕ, T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)}) ∪
      (⋃ n : ℕ, T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc (-(n + 1 : ℝ)) (-((n + 1 : ℝ)⁻¹))}) := by
    intro x hx
    rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
    · right
      obtain ⟨n, hn⟩ := exists_nat_ge (max (-(x 0)) (-(x 0))⁻¹)
      have hn1 : -(x 0) ≤ (n : ℝ) + 1 := (le_max_left _ _).trans (hn.trans (by linarith))
      have hn2 : (-(x 0))⁻¹ ≤ (n : ℝ) + 1 := (le_max_right _ _).trans (hn.trans (by linarith))
      have hn3 : ((n : ℝ) + 1)⁻¹ ≤ -(x 0) :=
        inv_le_of_inv_le₀ (neg_pos.mpr hlt) hn2
      exact mem_iUnion.mpr ⟨n, hx, ⟨by linarith, by linarith⟩⟩
    · left; left; exact heq
    · left; right
      obtain ⟨n, hn⟩ := exists_nat_ge (max (x 0) (x 0)⁻¹)
      have hn1 : x 0 ≤ (n : ℝ) + 1 := (le_max_left _ _).trans (hn.trans (by linarith))
      have hn2 : (x 0)⁻¹ ≤ (n : ℝ) + 1 := (le_max_right _ _).trans (hn.trans (by linarith))
      have hn3 : ((n : ℝ) + 1)⁻¹ ≤ x 0 := inv_le_of_inv_le₀ hgt hn2
      exact mem_iUnion.mpr ⟨n, hx, ⟨hn3, hn1⟩⟩
  have hU_null : volume ({x : Fin (k + 1) → ℝ | x 0 = 0} ∪
      (⋃ n : ℕ, T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)}) ∪
      (⋃ n : ℕ, T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc (-(n + 1 : ℝ)) (-((n + 1 : ℝ)⁻¹))})) = 0 :=
    measure_union_null (measure_union_null hzero_null (measure_iUnion_null hpos_null))
      (measure_iUnion_null hneg_null)
  have hT₀_zero : volume T₀ = 0 := measure_mono_null hcov hU_null
  exact hT₀pos.ne' hT₀_zero

private lemma volume_finCons_slice_pos_set_pos {k : ℕ} {T₁ : Set (Fin (k + 1) → ℝ)}
    (hT₁m : MeasurableSet T₁) (hT₁pos : 0 < volume T₁) :
    MeasurableSet {y : Fin k → ℝ | 0 < volume {t : ℝ | Fin.cons t y ∈ T₁}} ∧
      0 < volume {y : Fin k → ℝ | 0 < volume {t : ℝ | Fin.cons t y ∈ T₁}} := by
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  let T₁' : Set (ℝ × (Fin k → ℝ)) := e.symm ⁻¹' T₁
  have hT₁'m : MeasurableSet T₁' := e.symm.measurable hT₁m
  have hT₁'pos : 0 < volume T₁' := by
    rwa [he.symm.measure_preimage hT₁m.nullMeasurableSet]
  have hslice_eq : ∀ y : Fin k → ℝ,
      (fun t : ℝ ↦ (t, y)) ⁻¹' T₁' = {t : ℝ | Fin.cons t y ∈ T₁} := by
    intro y
    ext t
    simp only [T₁', mem_preimage, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_zero]
    rfl
  have hmeas_fn : Measurable (fun y : Fin k → ℝ ↦ volume {t : ℝ | Fin.cons t y ∈ T₁}) := by
    have hm := measurable_measure_prodMk_right (α := ℝ) (β := Fin k → ℝ)
      (μ := (volume : Measure ℝ)) hT₁'m
    simpa only [hslice_eq] using hm
  refine ⟨hmeas_fn measurableSet_Ioi, ?_⟩
  by_contra hS0
  have hS_null : volume {y : Fin k → ℝ | 0 < volume {t : ℝ | Fin.cons t y ∈ T₁}} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hS0)
  have hae : (fun y : Fin k → ℝ ↦ volume ((fun t : ℝ ↦ (t, y)) ⁻¹' T₁')) =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    convert hS_null using 2
    ext y
    simp [hslice_eq y, pos_iff_ne_zero]
  have hzero : volume T₁' = 0 := by
    rw [show (volume : Measure (ℝ × (Fin k → ℝ))) = volume.prod volume from rfl,
      Measure.prod_apply_symm hT₁'m]
    exact lintegral_eq_zero_of_ae_eq_zero hae
  exact hT₁'pos.ne' hzero

private lemma eq_mul_one_finCons_on_slice_pos {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive f) {T₁ : Set (Fin (k + 1) → ℝ)}
    (hT₁m : MeasurableSet T₁) {M : ℝ} (hbdd : ∀ x ∈ T₁, f x ≤ M)
    {y : Fin k → ℝ} (hy : 0 < volume {t : ℝ | Fin.cons t y ∈ T₁}) (t : ℝ) :
    f (Fin.cons t y) = f (Fin.cons 1 y) * t := by
  let E : Set ℝ := {s : ℝ | Fin.cons s y ∈ T₁}
  have hEm : MeasurableSet E := by
    have hcont : Continuous (fun s : ℝ ↦ (Fin.cons s y : Fin (k + 1) → ℝ)) := by
      refine continuous_pi fun j ↦ ?_
      refine Fin.cases ?_ ?_ j
      · exact continuous_id
      · intro m; exact continuous_const
    exact hcont.measurable hT₁m
  let φ : ℝ →+ ℝ :=
    { toFun := fun s ↦ f (Fin.cons s y)
      map_zero' := hf.map_finCons_zero y
      map_add' := fun a b ↦ hf.map_finCons_add a b y }
  exact eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos (f := φ) hEm.nullMeasurableSet hy
    (fun s hs ↦ hbdd (Fin.cons s y) hs) t

private lemma continuous_finCons_one_of_interval_slice {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive f) {T₀ : Set (Fin (k + 1) → ℝ)}
    (hT₀m : MeasurableSet T₀) {M : ℝ} (hbdd : ∀ x ∈ T₀, f x ≤ M)
    (ih : ∀ {g : (Fin k → ℝ) → ℝ}, GroupPolynomial.IsMultiadditive g →
      ∀ {S : Set (Fin k → ℝ)}, NullMeasurableSet S volume → 0 < volume S →
      ∀ {M' : ℝ}, (∀ y ∈ S, g y ≤ M') → Continuous g)
    {a b : ℝ} (hab : 0 < a ∨ b < 0)
    (hpos : 0 < volume (T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc a b})) :
    ∃ S : Set (Fin k → ℝ), MeasurableSet S ∧ 0 < volume S ∧
      (∀ y ∈ S, ∀ t : ℝ, f (Fin.cons t y) = f (Fin.cons 1 y) * t) ∧
      Continuous (fun y : Fin k → ℝ ↦ f (Fin.cons 1 y)) := by
  let T₁ : Set (Fin (k + 1) → ℝ) := T₀ ∩ {x : Fin (k + 1) → ℝ | x 0 ∈ Icc a b}
  have hT₁m : MeasurableSet T₁ :=
    hT₀m.inter ((measurable_pi_apply 0) measurableSet_Icc)
  have hT₁bdd : ∀ x ∈ T₁, f x ≤ M := fun x hx ↦ hbdd x hx.1
  obtain ⟨hSm, hSpos⟩ := volume_finCons_slice_pos_set_pos hT₁m hpos
  let S : Set (Fin k → ℝ) := {y : Fin k → ℝ | 0 < volume {t : ℝ | Fin.cons t y ∈ T₁}}
  have hslice : ∀ y ∈ S, ∀ t : ℝ, f (Fin.cons t y) = f (Fin.cons 1 y) * t :=
    fun y hy t ↦ eq_mul_one_finCons_on_slice_pos hf hT₁m hT₁bdd hy t
  refine ⟨S, hSm, hSpos, hslice, ?_⟩
  rcases hab with ha | hb
  · have hbdd1 : ∀ y ∈ S, f (Fin.cons 1 y) ≤ max M 0 / a := by
      intro y hy
      obtain ⟨t₀, ht₀⟩ := nonempty_of_measure_ne_zero hy.ne'
      have ht₀I : a ≤ t₀ := ht₀.2.1
      have ht₀pos : 0 < t₀ := lt_of_lt_of_le ha ht₀I
      have hleM : f (Fin.cons 1 y) * t₀ ≤ max M 0 := by
        rw [← hslice y hy t₀]
        exact (hbdd _ ht₀.1).trans (le_max_left M 0)
      have hdiv : f (Fin.cons 1 y) ≤ max M 0 / t₀ := (le_div_iff₀ ht₀pos).mpr hleM
      exact hdiv.trans (div_le_div_of_nonneg_left (le_max_right M 0) ha ht₀I)
    exact ih (hf.finCons 1) hSm.nullMeasurableSet hSpos hbdd1
  · have hbdd1 : ∀ y ∈ S, -(f (Fin.cons 1 y)) ≤ max M 0 / (-b) := by
      intro y hy
      obtain ⟨t₀, ht₀⟩ := nonempty_of_measure_ne_zero hy.ne'
      have ht₀I : t₀ ≤ b := ht₀.2.2
      have hnegb : 0 < -b := neg_pos.mpr hb
      have hnegt₀ : 0 < -t₀ := lt_of_lt_of_le hnegb (neg_le_neg ht₀I)
      have hleM : (-(f (Fin.cons 1 y))) * (-t₀) ≤ max M 0 := by
        rw [neg_mul_neg, ← hslice y hy t₀]
        exact (hbdd _ ht₀.1).trans (le_max_left M 0)
      have hdiv : -(f (Fin.cons 1 y)) ≤ max M 0 / (-t₀) := (le_div_iff₀ hnegt₀).mpr hleM
      exact hdiv.trans (div_le_div_of_nonneg_left (le_max_right M 0) hnegb (neg_le_neg ht₀I))
    have hcn := ih (hf.finCons 1).neg hSm.nullMeasurableSet hSpos hbdd1
    simpa only [neg_neg] using hcn.neg

/-- **Multidimensional Ostrowski Automatic Continuity (Upper-Bound Version).** If a `p`-additive
map `f : (Fin p → ℝ) → ℝ` is bounded above on a Lebesgue null-measurable set `T` of strictly
positive Lebesgue measure, then `f` is continuous on `Fin p → ℝ`. -/
public theorem continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos :
    ∀ {p : ℕ} {f : (Fin p → ℝ) → ℝ}, GroupPolynomial.IsMultiadditive f →
      ∀ {T : Set (Fin p → ℝ)}, NullMeasurableSet T volume → 0 < volume T →
      ∀ {M : ℝ}, (∀ x ∈ T, f x ≤ M) → Continuous f
  | 0, f, _, _, _, _, _, _ => by
    have hfconst : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hfconst]
    exact continuous_const
  | k + 1, f, hf, T, hTm, hTpos, M, hbdd => by
    obtain ⟨T₀, hT₀sub, hT₀m, hT₀ae⟩ := hTm.exists_measurable_subset_ae_eq
    have hT₀pos : 0 < volume T₀ := by rwa [measure_congr hT₀ae]
    have hT₀bdd : ∀ x ∈ T₀, f x ≤ M := fun x hx ↦ hbdd x (hT₀sub hx)
    have ih : ∀ {g : (Fin k → ℝ) → ℝ}, GroupPolynomial.IsMultiadditive g →
        ∀ {S : Set (Fin k → ℝ)}, NullMeasurableSet S volume → 0 < volume S →
        ∀ {M' : ℝ}, (∀ y ∈ S, g y ≤ M') → Continuous g :=
      fun {g} hg {S} hSm hSpos {M'} hbdd' ↦
        continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos hg hSm hSpos hbdd'
    have hex : ∃ S : Set (Fin k → ℝ), MeasurableSet S ∧ 0 < volume S ∧
        (∀ y ∈ S, ∀ t : ℝ, f (Fin.cons t y) = f (Fin.cons 1 y) * t) ∧
        Continuous (fun y : Fin k → ℝ ↦ f (Fin.cons 1 y)) := by
      rcases exists_Icc_pos_or_neg_volume_pos hT₀pos with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact continuous_finCons_one_of_interval_slice hf hT₀m hT₀bdd ih
          (Or.inl (inv_pos.mpr (by positivity))) hn
      · exact continuous_finCons_one_of_interval_slice hf hT₀m hT₀bdd ih
          (Or.inr (neg_lt_zero.mpr (inv_pos.mpr (by positivity)))) hn
    obtain ⟨S, hSm, hSpos, hslice, hc1⟩ := hex
    have h1_prod : ∀ y : Fin k → ℝ,
        f (Fin.cons 1 y) = f (fun _ ↦ 1) * ∏ j : Fin k, y j := by
      intro y
      have h := isMultiadditive_eq_mul_prod_of_continuous (hf.finCons 1) hc1 y
      rwa [fin_cons_ones (1 : ℝ)] at h
    have hH_null : volume (⋃ i : Fin k, {y : Fin k → ℝ | y i = 0}) = 0 :=
      measure_iUnion_null fun i ↦ Measure.pi_hyperplane (fun _ ↦ volume) i 0
    have hSdiff_pos : 0 < volume (S \ ⋃ i : Fin k, {y : Fin k → ℝ | y i = 0}) := by
      rwa [measure_sdiff_null hH_null]
    obtain ⟨y₀, hy₀S, hy₀H⟩ := nonempty_of_measure_ne_zero hSdiff_pos.ne'
    have hy₀_prod_ne : (∏ j : Fin k, y₀ j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      exact hy₀H (mem_iUnion.mpr ⟨j, h0⟩)
    have hfull : ∀ t : ℝ, ∀ y : Fin k → ℝ, f (Fin.cons t y) = t * f (Fin.cons 1 y) := by
      intro t y
      let g : (Fin k → ℝ) → ℝ := fun z ↦ f (Fin.cons t z) - t * f (Fin.cons 1 z)
      have hg_add : GroupPolynomial.IsMultiadditive g :=
        (hf.finCons t).sub ((hf.finCons 1).smul t)
      have hg_S : ∀ z ∈ S, g z ≤ 0 := by
        intro z hz
        simp only [g, hslice z hz t, sub_eq_zero.mpr (mul_comm _ _), le_refl]
      have hgc : Continuous g := ih hg_add hSm.nullMeasurableSet hSpos hg_S
      have hg_prod := isMultiadditive_eq_mul_prod_of_continuous hg_add hgc
      have hg_y₀ : g y₀ = 0 := by
        simp only [g, hslice y₀ hy₀S t, sub_eq_zero.mpr (mul_comm _ _)]
      have hg1_zero : g (fun _ ↦ 1) = 0 := by
        have hval := hg_prod y₀
        rw [hg_y₀] at hval
        exact (mul_eq_zero.mp hval.symm).resolve_right hy₀_prod_ne
      have hg_y : g y = 0 := by rw [hg_prod y, hg1_zero, zero_mul]
      exact sub_eq_zero.mp hg_y
    have hfeq : f = fun x : Fin (k + 1) → ℝ ↦ f (fun _ ↦ 1) * ∏ i : Fin (k + 1), x i := by
      ext x
      rw [← Fin.cons_self_tail x, hfull (x 0) (Fin.tail x), h1_prod (Fin.tail x),
        Fin.prod_univ_succ]
      change x 0 * (f (fun _ ↦ 1) * ∏ j : Fin k, x j.succ) =
        f (fun _ ↦ 1) * (x 0 * ∏ j : Fin k, x j.succ)
      ring
    rw [hfeq]
    exact continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i)

/-- **Multidimensional Ostrowski Automatic Continuity (Lower-Bound Version).** If a `p`-additive
map `f : (Fin p → ℝ) → ℝ` is bounded below on a Lebesgue null-measurable set `T` of strictly
positive Lebesgue measure, then `f` is continuous on `Fin p → ℝ`. -/
public theorem continuous_of_isMultiadditive_of_bddBelow_nullMeasurableSet_volume_pos {p : ℕ}
    {f : (Fin p → ℝ) → ℝ} (hf : GroupPolynomial.IsMultiadditive f) {T : Set (Fin p → ℝ)}
    (hTm : NullMeasurableSet T volume) (hTpos : 0 < volume T) {m : ℝ}
    (hbdd : ∀ x ∈ T, m ≤ f x) : Continuous f := by
  have hneg := continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos hf.neg
    hTm hTpos (fun x hx ↦ neg_le_neg (hbdd x hx))
  simpa only [neg_neg] using hneg.neg

/-- A `p`-additive map `f : (Fin p → ℝ) → ℝ` bounded above on a Lebesgue null-measurable set of
strictly positive measure satisfies `f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i` everywhere. -/
public theorem isMultiadditive_eq_mul_prod_of_bddAbove_nullMeasurableSet_volume_pos {p : ℕ}
    {f : (Fin p → ℝ) → ℝ} (hf : GroupPolynomial.IsMultiadditive f) {T : Set (Fin p → ℝ)}
    (hTm : NullMeasurableSet T volume) (hTpos : 0 < volume T) {M : ℝ}
    (hbdd : ∀ x ∈ T, f x ≤ M) (x : Fin p → ℝ) :
    f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i :=
  isMultiadditive_eq_mul_prod_of_continuous hf
    (continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos hf hTm hTpos hbdd) x

/-- A `p`-additive map `f : (Fin p → ℝ) → ℝ` bounded below on a Lebesgue null-measurable set of
strictly positive measure satisfies `f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i` everywhere. -/
public theorem isMultiadditive_eq_mul_prod_of_bddBelow_nullMeasurableSet_volume_pos {p : ℕ}
    {f : (Fin p → ℝ) → ℝ} (hf : GroupPolynomial.IsMultiadditive f) {T : Set (Fin p → ℝ)}
    (hTm : NullMeasurableSet T volume) (hTpos : 0 < volume T) {m : ℝ}
    (hbdd : ∀ x ∈ T, m ≤ f x) (x : Fin p → ℝ) :
    f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i :=
  isMultiadditive_eq_mul_prod_of_continuous hf
    (continuous_of_isMultiadditive_of_bddBelow_nullMeasurableSet_volume_pos hf hTm hTpos hbdd) x

/-- A `p`-additive map `f : (Fin p → ℝ) → ℝ` bounded above or below on a Lebesgue null-measurable
set of strictly positive measure satisfies `f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i` everywhere. -/
public theorem isMultiadditive_eq_mul_prod_of_bddAbove_or_bddBelow {p : ℕ}
    {f : (Fin p → ℝ) → ℝ} (hf : GroupPolynomial.IsMultiadditive f) {T : Set (Fin p → ℝ)}
    (hTm : NullMeasurableSet T volume) (hTpos : 0 < volume T)
    (hbdd : (∃ M : ℝ, ∀ x ∈ T, f x ≤ M) ∨ (∃ m : ℝ, ∀ x ∈ T, m ≤ f x))
    (x : Fin p → ℝ) :
    f x = f (fun _ ↦ 1) * ∏ i : Fin p, x i := by
  rcases hbdd with ⟨M, hM⟩ | ⟨m, hm⟩
  · exact isMultiadditive_eq_mul_prod_of_bddAbove_nullMeasurableSet_volume_pos hf hTm hTpos hM x
  · exact isMultiadditive_eq_mul_prod_of_bddBelow_nullMeasurableSet_volume_pos hf hTm hTpos hm x

private lemma continuous_of_isMultiadditive_pullback_euclideanSpace {p : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin p))}
    (hTm : NullMeasurableSet T volume) (hTpos : 0 < volume T) :
    ∃ T' : Set (Fin p → ℝ), NullMeasurableSet T' volume ∧ 0 < volume T' ∧
      ∀ x ∈ T', (WithLp.equiv 2 (Fin p → ℝ)).symm x ∈ T := by
  obtain ⟨T₀, hT₀sub, hT₀m, hT₀ae⟩ := hTm.exists_measurable_subset_ae_eq
  have hT₀pos : 0 < volume T₀ := by rwa [measure_congr hT₀ae]
  let e : (Fin p → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin p) := MeasurableEquiv.toLp 2 (Fin p → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin p)
  refine ⟨e ⁻¹' T₀, (e.measurable hT₀m).nullMeasurableSet, ?_, fun x hx ↦ hT₀sub hx⟩
  rwa [he.measure_preimage hT₀m.nullMeasurableSet]

/-- **Euclidean-Space Multidimensional Ostrowski Continuity (Upper-Bound Version).** If
`f : EuclideanSpace ℝ (Fin p) → ℝ` is `p`-additive under `WithLp.equiv 2 (Fin p → ℝ)` and bounded
above on a Lebesgue null-measurable set `T` of positive measure, then `f` is continuous. -/
public theorem continuous_of_isMultiadditive_bddAbove_euclideanSpace {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm))
    {T : Set (EuclideanSpace ℝ (Fin p))} (hTm : NullMeasurableSet T volume)
    (hTpos : 0 < volume T) {M : ℝ} (hbdd : ∀ x ∈ T, f x ≤ M) : Continuous f := by
  obtain ⟨T', hT'm, hT'pos, hsub⟩ := continuous_of_isMultiadditive_pullback_euclideanSpace hTm hTpos
  have hc' := continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos hf hT'm hT'pos
    (fun x hx ↦ hbdd _ (hsub x hx))
  have hfeq : f = (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm) ∘ (WithLp.equiv 2 (Fin p → ℝ)) := by
    ext x; simp
  rw [hfeq]
  exact hc'.comp (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ))

/-- **Euclidean-Space Multidimensional Ostrowski Continuity (Lower-Bound Version).** If
`f : EuclideanSpace ℝ (Fin p) → ℝ` is `p`-additive under `WithLp.equiv 2 (Fin p → ℝ)` and bounded
below on a Lebesgue null-measurable set `T` of positive measure, then `f` is continuous. -/
public theorem continuous_of_isMultiadditive_bddBelow_euclideanSpace {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm))
    {T : Set (EuclideanSpace ℝ (Fin p))} (hTm : NullMeasurableSet T volume)
    (hTpos : 0 < volume T) {m : ℝ} (hbdd : ∀ x ∈ T, m ≤ f x) : Continuous f := by
  have hneg := continuous_of_isMultiadditive_bddAbove_euclideanSpace (f := -f) hf.neg hTm hTpos
    (fun x hx ↦ neg_le_neg (hbdd x hx))
  simpa only [neg_neg] using hneg.neg

/-- On `EuclideanSpace ℝ (Fin p)`, a `p`-additive map bounded above on a positive-measure
null-measurable set satisfies `f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i, x i`.
-/
public theorem isMultiadditive_eq_mul_prod_bddAbove_euclideanSpace {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm))
    {T : Set (EuclideanSpace ℝ (Fin p))} (hTm : NullMeasurableSet T volume)
    (hTpos : 0 < volume T) {M : ℝ} (hbdd : ∀ x ∈ T, f x ≤ M)
    (x : EuclideanSpace ℝ (Fin p)) :
    f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i : Fin p, x i :=
  isMultiadditive_eq_mul_prod_of_continuous_euclideanSpace hf
    (continuous_of_isMultiadditive_bddAbove_euclideanSpace hf hTm hTpos hbdd) x

/-- On `EuclideanSpace ℝ (Fin p)`, a `p`-additive map bounded below on a positive-measure
null-measurable set satisfies `f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i, x i`.
-/
public theorem isMultiadditive_eq_mul_prod_bddBelow_euclideanSpace {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm))
    {T : Set (EuclideanSpace ℝ (Fin p))} (hTm : NullMeasurableSet T volume)
    (hTpos : 0 < volume T) {m : ℝ} (hbdd : ∀ x ∈ T, m ≤ f x)
    (x : EuclideanSpace ℝ (Fin p)) :
    f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i : Fin p, x i :=
  isMultiadditive_eq_mul_prod_of_continuous_euclideanSpace hf
    (continuous_of_isMultiadditive_bddBelow_euclideanSpace hf hTm hTpos hbdd) x

/-- On `EuclideanSpace ℝ (Fin p)`, a `p`-additive map bounded above or below on a positive-measure
null-measurable set satisfies `f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i, x i`.
-/
public theorem isMultiadditive_eq_mul_prod_bddAbove_or_bddBelow_euclideanSpace {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive (f ∘ (WithLp.equiv 2 (Fin p → ℝ)).symm))
    {T : Set (EuclideanSpace ℝ (Fin p))} (hTm : NullMeasurableSet T volume)
    (hTpos : 0 < volume T)
    (hbdd : (∃ M : ℝ, ∀ x ∈ T, f x ≤ M) ∨ (∃ m : ℝ, ∀ x ∈ T, m ≤ f x))
    (x : EuclideanSpace ℝ (Fin p)) :
    f x = f ((WithLp.equiv 2 (Fin p → ℝ)).symm (fun _ ↦ 1)) * ∏ i : Fin p, x i := by
  rcases hbdd with ⟨M, hM⟩ | ⟨m, hm⟩
  · exact isMultiadditive_eq_mul_prod_bddAbove_euclideanSpace hf hTm hTpos hM x
  · exact isMultiadditive_eq_mul_prod_bddBelow_euclideanSpace hf hTm hTpos hm x

end PositiveMeasureBoundedness

section MultiadditiveExamples

/-- The bilinear map `x ↦ 3 * x 0 * x 1` on `Fin 2 → ℝ` is `2`-additive and continuous. -/
public theorem isMultiadditive_and_continuous_three_mul_finTwo :
    GroupPolynomial.IsMultiadditive (fun x : Fin 2 → ℝ ↦ 3 * x 0 * x 1) ∧
      Continuous (fun x : Fin 2 → ℝ ↦ 3 * x 0 * x 1) := by
  refine ⟨?_, (continuous_const.mul (continuous_apply 0)).mul (continuous_apply 1)⟩
  rw [GroupPolynomial.isMultiadditive_iff]
  intro v i a b
  fin_cases i
  · simp
    ring
  · simp
    ring

/-- The bilinear product `x ↦ φ (x 0) * φ (x 1)` of any additive endomorphism `φ : ℝ →+ ℝ` is
`2`-additive on `Fin 2 → ℝ`. -/
public theorem isMultiadditive_mul_addMonoidHom_finTwo (φ : ℝ →+ ℝ) :
    GroupPolynomial.IsMultiadditive (fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1)) := by
  rw [GroupPolynomial.isMultiadditive_iff]
  intro v i a b
  fin_cases i
  · simp [map_add]
    ring
  · simp [map_add]
    ring

/-- For any additive endomorphism `φ : ℝ →+ ℝ` with dense graph (equivalently not of the form
`x ↦ φ 1 * x`), `x ↦ φ (x 0) * φ (x 1)` is discontinuous on `Fin 2 → ℝ` and unbounded above on
every Lebesgue null-measurable set of strictly positive measure. -/
public theorem not_continuous_and_unbounded_mul_addMonoidHom_finTwo {φ : ℝ →+ ℝ}
    (hd : Dense {p : ℝ × ℝ | p.2 = φ p.1}) :
    ¬ Continuous (fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1)) ∧
      ∀ {T : Set (Fin 2 → ℝ)}, NullMeasurableSet T volume → 0 < volume T →
        ∀ M : ℝ, ∃ x ∈ T, M < φ (x 0) * φ (x 1) := by
  have hnotlin : ¬ ∀ x : ℝ, φ x = φ 1 * x :=
    (dense_graph_iff_not_forall_eq_mul_one φ).mp hd
  push Not at hnotlin
  obtain ⟨x₀, hx₀⟩ := hnotlin
  have hnotprod :
      ¬ ∀ x : Fin 2 → ℝ, φ (x 0) * φ (x 1) = (φ 1 * φ 1) * ∏ i : Fin 2, x i := by
    intro hall
    by_cases hφ1 : φ 1 = 0
    · have hval := hall (fun _ ↦ x₀)
      simp only [hφ1, zero_mul, Fin.prod_univ_two] at hval
      exact hx₀ (by rw [hφ1, zero_mul]; exact mul_self_eq_zero.mp hval)
    · have hval := hall ![x₀, 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, mul_one] at hval
      have hmul : φ x₀ * φ 1 = (φ 1 * x₀) * φ 1 := by linarith
      exact hx₀ (mul_right_cancel₀ hφ1 hmul)
  have hadd := isMultiadditive_mul_addMonoidHom_finTwo φ
  refine ⟨fun hc ↦ hnotprod (fun x ↦ ?_), fun hTm hTpos M ↦ ?_⟩
  · simpa using isMultiadditive_eq_mul_prod_of_continuous hadd hc x
  · by_contra hle
    push Not at hle
    exact hnotprod (fun x ↦ by
      simpa using isMultiadditive_eq_mul_prod_of_bddAbove_nullMeasurableSet_volume_pos
        hadd hTm hTpos hle x)

/-- Existence of a discontinuous `2`-additive map via Hamel bases: there exists `φ : ℝ →+ ℝ` such
that `x ↦ φ (x 0) * φ (x 1)` is `2`-additive on `Fin 2 → ℝ`, discontinuous, and unbounded above on
every Lebesgue null-measurable set of strictly positive measure. -/
public theorem exists_isMultiadditive_not_continuous_unbounded_finTwo :
    ∃ φ : ℝ →+ ℝ,
      GroupPolynomial.IsMultiadditive (fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1)) ∧
      ¬ Continuous (fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1)) ∧
      ∀ {T : Set (Fin 2 → ℝ)}, NullMeasurableSet T volume → 0 < volume T →
        ∀ M : ℝ, ∃ x ∈ T, M < φ (x 0) * φ (x 1) := by
  obtain ⟨φ, -, -, hd, -, -⟩ := exists_addMonoidHom_dense_graph_and_not_aemeasurable
  obtain ⟨hnc, hunb⟩ := not_continuous_and_unbounded_mul_addMonoidHom_finTwo hd
  exact ⟨φ, isMultiadditive_mul_addMonoidHom_finTwo φ, hnc, hunb⟩

end MultiadditiveExamples

end Real
