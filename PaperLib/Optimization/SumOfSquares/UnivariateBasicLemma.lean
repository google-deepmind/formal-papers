module

public import PaperLib.Algebra.Order.QuadraticModule.Archimedean
public import PaperLib.FieldTheory.IsRealClosed.RealClosure
public import PaperLib.FieldTheory.RealClosure.SemialgebraicProjection
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Algebra.Ring.Basic

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Hom.Ring
import Mathlib.Basic.Real.Embedding
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# Univariate Basic Closed Sets, Augustin–Averkov Lemmas, Putinar, and Marshall's Basic Lemma

Univariate basic closed semialgebraic sets over ordered fields, Cauchy's root bound, Augustin's
and Averkov's lemmas, the univariate Putinar Positivstellensatz, and Marshall's Univariate Basic
Lemma over Archimedean ordered real closed fields.

## Main declarations

- `Polynomial.uniBasicClosedSet`, `Polynomial.isFiniteUnionOfPointsAndIntervals_uniBasicClosedSet`,
  `Polynomial.archimedean_algebraicClosure_real`
- `Polynomial.rootCauchyBound`, `Polynomial.one_le_rootCauchyBound`,
  `Polynomial.abs_lt_rootCauchyBound_of_isRoot`
- `Polynomial.linear_sub_mul_mem_quadraticModuleClosure`
- `MvPolynomial.exists_mem_quadraticModuleClosure_sub_pos_on_compact`
- `Polynomial.exists_nat_sub_X_sq_mem_quadraticModuleClosure_of_bounded`,
  `Polynomial.isArchimedeanOn_quadraticModuleClosure_of_isCompact`,
  `Polynomial.mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded`
- `Polynomial.exists_pos_bezout_of_bounded_uniBasicClosedSet`,
  `Polynomial.exists_isSumSq_bezout_of_bounded_mul`

## References

* Jose Abel Castellanos-Joo, Deepak Kapur, *Computing Certificates in Archimedean Univariate
  Saturated Quadratic Modules*, arXiv:2605.18980 (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Set
open scoped Topology

private lemma isSumSq_map_ringHom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {s : R} (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => rw [map_add, map_mul]; exact (IsSumSq.mul_self _).add ih

private lemma mem_quadraticModuleClosure_empty {R : Type*} [CommRing R] {p : R}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure (∅ : Set R)) : IsSumSq p := by
  let S : AddSubmonoid R := ⟨⟨{q | IsSumSq q}, fun ha hb ↦ ha.add hb⟩, .zero⟩
  have hS : S.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨IsSumSq.one, fun a _ hq ↦ (IsSquare.sq a).isSumSq.mul hq⟩
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hS).mpr (by simp) hp

private lemma mem_quadraticModuleClosure_insert {R : Type*} [CommRing R] {h : R} {G : Set R}
    {p : R} (hp : p ∈ AddSubmonoid.quadraticModuleClosure (insert h G)) :
    ∃ g ∈ AddSubmonoid.quadraticModuleClosure G, ∃ s : R, IsSumSq s ∧ p = g + s * h := by
  let QM := AddSubmonoid.quadraticModuleClosure G
  let hQM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  let N : AddSubmonoid R :=
    { carrier := {q | ∃ g ∈ QM, ∃ s : R, IsSumSq s ∧ q = g + s * h}
      zero_mem' := ⟨0, QM.zero_mem, 0, .zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨g₁, hg₁, s₁, hs₁, rfl⟩ ⟨g₂, hg₂, s₂, hs₂, rfl⟩
        exact ⟨g₁ + g₂, QM.add_mem hg₁ hg₂, s₁ + s₂, hs₁.add hs₂, by ring⟩ }
  have hN : N.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨⟨1, hQM.one_mem, 0, .zero, by simp⟩, by
      rintro a _ ⟨g, hg, s, hs, rfl⟩
      exact ⟨a ^ 2 * g, hQM.sq_mul_mem _ hg, a ^ 2 * s, (IsSquare.sq a).isSumSq.mul hs, by ring⟩⟩
  refine (AddSubmonoid.quadraticModuleClosure_le_iff hN).mpr ?_ hp
  rintro y (rfl | hy)
  · exact ⟨0, QM.zero_mem, 1, .one, by simp⟩
  · exact ⟨y, AddSubmonoid.subset_quadraticModuleClosure G hy, 0, .zero, by simp⟩

namespace Polynomial

section BasicClosedSet

/-- The univariate basic closed semialgebraic set `{x : K | ∀ g ∈ G, 0 ≤ g.eval x}`. -/
@[expose] def uniBasicClosedSet {K : Type*} [CommSemiring K] [Preorder K]
    (G : Set K[X]) : Set K := {x : K | ∀ g ∈ G, 0 ≤ g.eval x}

/-- Explicit definitional formula for `Polynomial.uniBasicClosedSet`. -/
theorem uniBasicClosedSet_def {K : Type*} [CommSemiring K] [Preorder K] (G : Set K[X]) :
    uniBasicClosedSet G = {x : K | ∀ g ∈ G, 0 ≤ g.eval x} := rfl

/-- Membership characterization of `Polynomial.uniBasicClosedSet`. -/
@[grind =]
theorem mem_uniBasicClosedSet_iff {K : Type*} [CommSemiring K] [Preorder K]
    {G : Set K[X]} {x : K} : x ∈ uniBasicClosedSet G ↔ ∀ g ∈ G, 0 ≤ g.eval x := Iff.rfl

/-- `Polynomial.uniBasicClosedSet` reverses set inclusions. -/
theorem uniBasicClosedSet_anti {K : Type*} [CommSemiring K] [Preorder K]
    {G₁ G₂ : Set K[X]} (h : G₁ ⊆ G₂) : uniBasicClosedSet G₂ ⊆ uniBasicClosedSet G₁ :=
  fun _ hx g hg ↦ hx g (h hg)

/-- The univariate basic closed set cut out by the empty set is `Set.univ`. -/
@[simp]
theorem uniBasicClosedSet_empty {K : Type*} [CommSemiring K] [Preorder K] :
    uniBasicClosedSet (∅ : Set K[X]) = Set.univ := by ext; simp [mem_uniBasicClosedSet_iff]

/-- The univariate basic closed set of a union is the intersection of the basic closed sets. -/
@[simp]
theorem uniBasicClosedSet_union {K : Type*} [CommSemiring K] [Preorder K] (G₁ G₂ : Set K[X]) :
    uniBasicClosedSet (G₁ ∪ G₂) = uniBasicClosedSet G₁ ∩ uniBasicClosedSet G₂ := by
  ext; simp [mem_uniBasicClosedSet_iff, or_imp, forall_and]

/-- Inserting a polynomial `g` intersects `uniBasicClosedSet G` with `{x | 0 ≤ g.eval x}`. -/
@[simp]
theorem uniBasicClosedSet_insert {K : Type*} [CommSemiring K] [Preorder K]
    (g : K[X]) (G : Set K[X]) :
    uniBasicClosedSet (insert g G) = {x : K | 0 ≤ g.eval x} ∩ uniBasicClosedSet G := by
  ext; simp [mem_uniBasicClosedSet_iff, forall_eq_or_imp]

/-- Every univariate basic closed set is topologically closed over an ordered topological ring. -/
theorem isClosed_uniBasicClosedSet {K : Type*} [CommRing K] [Preorder K] [TopologicalSpace K]
    [IsTopologicalRing K] [OrderClosedTopology K] (G : Set K[X]) :
    IsClosed (uniBasicClosedSet G) := by
  rw [show uniBasicClosedSet G = ⋂ g ∈ G, {x : K | 0 ≤ g.eval x} by
    ext; simp [mem_uniBasicClosedSet_iff]]
  exact isClosed_biInter fun g _ ↦ isClosed_le continuous_const g.continuous

/-- Every element of `AddSubmonoid.quadraticModuleClosure G` evaluates nonnegatively on
`uniBasicClosedSet G`. -/
theorem eval_nonneg_of_mem_quadraticModuleClosure {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : Set K[X]} {f : K[X]}
    (hf : f ∈ AddSubmonoid.quadraticModuleClosure G) {x : K} (hx : x ∈ uniBasicClosedSet G) :
    0 ≤ f.eval x := by
  let M : AddSubmonoid K[X] :=
    { carrier := {p | 0 ≤ p.eval x}, zero_mem' := by simp
      add_mem' := fun hp hq ↦ by simp only [Set.mem_ofPred_eq, eval_add]; exact add_nonneg hp hq }
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨by simp [M], fun a p hp ↦ by
      change 0 ≤ (a ^ 2 * p).eval x; rw [eval_mul, eval_pow]; exact mul_nonneg (sq_nonneg _) hp⟩
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hM).mpr hx hf

/-- Every element of `Subsemiring.preorderingClosure G` evaluates nonnegatively on
`uniBasicClosedSet G`. -/
theorem eval_nonneg_of_mem_preorderingClosure {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : Set K[X]} {f : K[X]}
    (hf : f ∈ Subsemiring.preorderingClosure G) {x : K} (hx : x ∈ uniBasicClosedSet G) :
    0 ≤ f.eval x := by
  let Sx : Subsemiring K[X] := (Subsemiring.nonneg K).comap (Polynomial.evalRingHom x)
  exact (Subsemiring.preorderingClosure_le_iff (S := Sx)).mpr
    ⟨fun _ hs ↦ (isSumSq_map_ringHom (Polynomial.evalRingHom x)
      (Subsemiring.mem_sumSq.mp hs)).nonneg, hx⟩ hf

/-- Over any ordered real closed field `K`, the basic closed set of a finite set of polynomials is
a finite union of points and open intervals or rays. -/
theorem isFiniteUnionOfPointsAndIntervals_uniBasicClosedSet {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {G : Set K[X]} (hG : G.Finite) :
    (uniBasicClosedSet G).IsFiniteUnionOfPointsAndIntervals := by
  rw [← IsRealClosed.isSemialgebraic_fin_one_iff_isFiniteUnionOfPointsAndIntervals]
  let φ : K[X] →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (MvPolynomial.X 0)
  have heval (g : K[X]) (v : Fin 1 → K) : MvPolynomial.eval v (φ g) = g.eval (v 0) := by
    have hcomp : (MvPolynomial.eval v).comp φ.toRingHom = Polynomial.evalRingHom (v 0) := by
      apply Polynomial.ringHom_ext <;> simp [φ]
    simpa using RingHom.congr_fun hcomp g
  rw [show {v : Fin 1 → K | v 0 ∈ uniBasicClosedSet G} =
      ⋂ g ∈ G, {v : Fin 1 → K | 0 ≤ MvPolynomial.eval v (φ g)} by
    ext v; simp only [Set.mem_ofPred_eq, mem_uniBasicClosedSet_iff, Set.mem_iInter, heval]]
  exact TauCeti.IsSemialgebraic.biInter hG fun g _ ↦ TauCeti.isSemialgebraic_eval_nonneg (φ g)

/-- The relative algebraic closure `algebraicClosure F ℝ` of any subfield/algebra `F` inside `ℝ` is
Archimedean (stated as a theorem to avoid orphan global instances). -/
theorem archimedean_algebraicClosure_real {F : Type*} [Field F] [Algebra F ℝ] :
    Archimedean (algebraicClosure F ℝ) :=
  ⟨fun x y hy ↦ let ⟨n, hn⟩ := Archimedean.arch (x : ℝ) (show (0 : ℝ) < y from hy); ⟨n, hn⟩⟩

end BasicClosedSet

section CauchyBound

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- Cauchy's root bound `1 + ∑ i < p.natDegree, |p.coeff i| / |p.leadingCoeff|` for roots of
`p : K[X]`. -/
@[expose] noncomputable def rootCauchyBound (p : K[X]) : K :=
  1 + ∑ i ∈ Finset.range p.natDegree, |p.coeff i| / |p.leadingCoeff|

omit [IsStrictOrderedRing K] in
/-- Explicit definitional formula for `Polynomial.rootCauchyBound`. -/
theorem rootCauchyBound_def (p : K[X]) :
    p.rootCauchyBound = 1 + ∑ i ∈ Finset.range p.natDegree, |p.coeff i| / |p.leadingCoeff| := rfl

/-- Cauchy's root bound is always at least `1`. -/
theorem one_le_rootCauchyBound (p : K[X]) : 1 ≤ p.rootCauchyBound := by
  rw [rootCauchyBound_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range p.natDegree) ↦
    div_nonneg (abs_nonneg (p.coeff i)) (abs_nonneg p.leadingCoeff)]

/-- Every root `x` of a nonzero polynomial `p : K[X]` satisfies `|x| < p.rootCauchyBound`. -/
theorem abs_lt_rootCauchyBound_of_isRoot {p : K[X]} (hp : p ≠ 0) {x : K} (hx : p.IsRoot x) :
    |x| < p.rootCauchyBound := by
  by_contra! hge
  have hdeg : 0 < p.natDegree := by
    by_contra! hd0; have h0 := Nat.eq_zero_of_le_zero hd0
    rw [IsRoot.def, eq_C_of_natDegree_eq_zero h0, eval_C, ← h0, coeff_natDegree] at hx
    exact leadingCoeff_ne_zero.mpr hp hx
  have hx1 : 1 ≤ |x| := (one_le_rootCauchyBound p).trans hge
  have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have hev : p.leadingCoeff * x ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    have h0 : p.eval x = 0 := hx
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hle : |p.leadingCoeff| * |x| ^ p.natDegree ≤
      (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * |x| ^ (p.natDegree - 1) :=
    calc |p.leadingCoeff| * |x| ^ p.natDegree
        = |∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i| := by
          rw [← abs_pow, ← abs_mul, hev, abs_neg]
      _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |x| ^ i :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_pow])
      _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |x| ^ (p.natDegree - 1) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range p.natDegree, |p.coeff i|) * |x| ^ (p.natDegree - 1) :=
          (Finset.sum_mul _ _ _).symm
  rw [show |x| ^ p.natDegree = |x| * |x| ^ (p.natDegree - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hdeg], ← mul_assoc] at hle
  have hdiv_le : |x| ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| / |p.leadingCoeff| := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, le_mul_inv_iff₀ hlc_pos, mul_comm]
    exact le_of_mul_le_mul_right hle (pow_pos (zero_lt_one.trans_le hx1) _)
  rw [rootCauchyBound_def] at hge; linarith

end CauchyBound

section AugustinLemma

/-- **Augustin's Lemma**: over an ordered real closed field `K`, if `a ≤ c₁ ≤ c₂ ≤ b`, then
`(X - C c₁) * (X - C c₂)` equals `σ₀ + C γ * ((X - C a) * (X - C b))` for some `0 ≤ γ` and
`IsSumSq σ₀`, and hence lies in `AddSubmonoid.quadraticModuleClosure {(X - C a) * (X - C b)}`. -/
theorem linear_sub_mul_mem_quadraticModuleClosure {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {a c₁ c₂ b : K}
    (ha : a ≤ c₁) (hc : c₁ ≤ c₂) (hb : c₂ ≤ b) :
    (∃ γ : K, 0 ≤ γ ∧ ∃ σ₀ : K[X], IsSumSq σ₀ ∧
      (X - C c₁) * (X - C c₂) = σ₀ + C γ * ((X - C a) * (X - C b))) ∧
    (X - C c₁) * (X - C c₂) ∈ AddSubmonoid.quadraticModuleClosure {(X - C a) * (X - C b)} := by
  have hmain : ∃ γ : K, 0 ≤ γ ∧ ∃ σ₀ : K[X], IsSumSq σ₀ ∧
      (X - C c₁) * (X - C c₂) = σ₀ + C γ * ((X - C a) * (X - C b)) := by
    rcases (ha.trans (hc.trans hb)).eq_or_lt with rfl | hab
    · refine ⟨1, zero_le_one, 0, .zero, ?_⟩
      simp [le_antisymm (hc.trans hb) ha, le_antisymm hb (ha.trans hc)]
    · have hd : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne')
      let d := (b - a) ^ 2; let α := (b - c₁) * (b - c₂) / d
      let β := (c₁ - a) * (c₂ - a) / d; let γ := ((c₁ - a) * (b - c₂) + (c₂ - a) * (b - c₁)) / d
      obtain ⟨r₁, hr₁⟩ := IsSquare.of_nonneg (div_nonneg (mul_nonneg
        (sub_nonneg.mpr (hc.trans hb)) (sub_nonneg.mpr hb)) hd.le)
      obtain ⟨r₂, hr₂⟩ := IsSquare.of_nonneg (div_nonneg (mul_nonneg
        (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hc))) hd.le)
      let σ₀ : K[X] := (C r₁ * (X - C a)) ^ 2 + (C r₂ * (X - C b)) ^ 2
      refine ⟨γ, div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
        (mul_nonneg (sub_nonneg.mpr (ha.trans hc)) (sub_nonneg.mpr (hc.trans hb)))) hd.le,
        σ₀, ((IsSquare.sq _).isSumSq).add ((IsSquare.sq _).isSumSq), ?_⟩
      apply mul_left_cancel₀ (C_ne_zero.mpr hd.ne')
      have hσ₀' : σ₀ = C α * (X - C a) ^ 2 + C β * (X - C b) ^ 2 := by
        dsimp [σ₀]; rw [mul_pow, mul_pow, show C r₁ ^ 2 = C α from by rw [sq, ← C_mul, ← hr₁],
          show C r₂ ^ 2 = C β from by rw [sq, ← C_mul, ← hr₂]]
      rw [hσ₀', mul_add, mul_add, ← mul_assoc (C d) (C α), ← mul_assoc (C d) (C β),
        ← mul_assoc (C d) (C γ), ← C_mul, ← C_mul, ← C_mul, mul_div_cancel₀ _ hd.ne',
        mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
      simp only [C_pow, C_add, C_mul, C_sub]; ring
  obtain ⟨γ, hγ, σ₀, hσ₀, heq⟩ := hmain; obtain ⟨r, hr⟩ := IsSquare.of_nonneg hγ
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    ({(X - C a) * (X - C b)} : Set K[X])
  refine ⟨⟨γ, hγ, σ₀, hσ₀, heq⟩, ?_⟩
  rw [heq, show C γ = C r ^ 2 by rw [← C_pow, sq, ← hr]]
  exact (AddSubmonoid.quadraticModuleClosure _).add_mem (hqm.mem_of_isSumSq hσ₀)
    (hqm.sq_mul_mem (C r) (AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_singleton _)))

end AugustinLemma

end Polynomial

namespace MvPolynomial

/-- **Averkov's Lemma**: for a finite variable index type `σ`, generator set `G`, and compact
subset `B ⊆ (σ → ℝ)`, any polynomial `f : MvPolynomial σ ℝ` strictly positive on
`MvPolynomial.basicClosedSet G` is strictly dominated on `B` by some element
`g ∈ AddSubmonoid.quadraticModuleClosure G`. -/
theorem exists_mem_quadraticModuleClosure_sub_pos_on_compact {σ : Type*} [Finite σ]
    {G : Set (MvPolynomial σ ℝ)} {B : Set (σ → ℝ)} (hB : IsCompact B) {f : MvPolynomial σ ℝ}
    (hf : ∀ x ∈ basicClosedSet G, 0 < eval x f) :
    ∃ g ∈ AddSubmonoid.quadraticModuleClosure G, ∀ x ∈ B, 0 < eval x (f - g) := by
  cases nonempty_fintype σ; classical
  let u : MvPolynomial σ ℝ := ∑ i : σ, X i ^ 2
  obtain ⟨R, hR⟩ := (hB.image (continuous_eval u)).bddAbove
  let N : ℕ := ⌈max R 0⌉₊ + 1; let b : MvPolynomial σ ℝ := (N : MvPolynomial σ ℝ) - u
  have hb_pos : ∀ x ∈ B, 0 < eval x b := fun x hx ↦ by
    have hceil : max R 0 ≤ (⌈max R 0⌉₊ : ℝ) := Nat.le_ceil _
    have hN : R < (N : ℝ) := by
      have : (N : ℝ) = (⌈max R 0⌉₊ : ℝ) + 1 := by dsimp [N]; push_cast; rfl
      linarith [le_max_left R 0]
    have hxu : eval x u ≤ R := hR ⟨x, hx, rfl⟩
    dsimp only [b]; rw [map_sub, map_natCast]; linarith
  let K : Set (σ → ℝ) := basicClosedSet (insert b G)
  have hK_compact : IsCompact K := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : σ ↦ isCompact_Icc (a := -(N : ℝ)) (b := (N : ℝ)))
    (isClosed_basicClosedSet _) fun x hx i _ ↦ by
      have hev : 0 ≤ eval x b := hx b (Set.mem_insert b G)
      have hxi : x i ^ 2 ≤ eval x u := by
        simp only [u, map_sum, map_pow, eval_X]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero N
      dsimp only [b] at hev; rw [map_sub, map_natCast] at hev
      exact abs_le_of_sq_le_sq' (by linarith) (by positivity)
  obtain ⟨ε, hε_pos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, 0 < eval x (f - C ε) := by
    rcases K.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, by simp [hemp]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_compact.exists_isMinOn hne (continuous_eval f).continuousOn
      have hx₀_pos : 0 < eval x₀ f := hf x₀ fun g hg ↦ hx₀ g (Set.mem_insert_of_mem b hg)
      refine ⟨eval x₀ f / 2, half_pos hx₀_pos, fun x hx ↦ ?_⟩
      have hle : eval x₀ f ≤ eval x f := hmin hx; simp only [map_sub, eval_C]; linarith
  have hM : (AddSubmonoid.quadraticModuleClosure (insert b G)).IsArchimedeanQuadraticModule :=
    AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
      ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, N,
        AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_insert b G)⟩
  have hf_M : f - C ε ∈ AddSubmonoid.quadraticModuleClosure (insert b G) := by
    refine mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM fun x hx ↦ ?_
    rw [basicClosedSet_quadraticModuleClosure] at hx; exact hε x hx
  obtain ⟨g, hg, s, hs, heq⟩ := mem_quadraticModuleClosure_insert hf_M
  refine ⟨g, hg, fun x hxB ↦ ?_⟩
  rw [show f - g = C ε + s * b by linear_combination heq, map_add, map_mul, eval_C]
  linarith [mul_nonneg (isSumSq_eval_nonneg hs x) (hb_pos x hxB).le]

end MvPolynomial

namespace Polynomial

section ArchimedeanAndPutinar

private lemma coeff_X_sq_mul {K : Type*} [CommRing K] {q : K[X]} {k : ℕ} (hk : 2 ≤ k) :
    (X ^ 2 * q).coeff k = q.coeff (k - 2) := by
  have hk' : k - 2 + 2 = k := Nat.sub_add_cancel hk
  conv_lhs => rw [← hk', mul_comm, coeff_mul_X_pow]

private lemma exists_even_natDegree_leadingCoeff_neg_mem_quadraticModuleClosure
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    {G : Finset K[X]} (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) :
    ∃ h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]),
      Even h.natDegree ∧ h.leadingCoeff < 0 := by
  by_cases hG : ∃ g ∈ G, Even g.natDegree ∧ g.leadingCoeff < 0
  · obtain ⟨g, hg, hev, hlc⟩ := hG
    exact ⟨g, AddSubmonoid.subset_quadraticModuleClosure _ hg, hev, hlc⟩
  · push Not at hG; obtain ⟨B, hB⟩ := hbd
    have hg₁ : ∃ g₁ ∈ G, Odd g₁.natDegree ∧ 0 < g₁.leadingCoeff := by
      by_contra! hno; obtain ⟨B₁, hB₁⟩ := G.toList.exists_signs_atBot
      let x : K := min B₁ (-B) - 1
      have hxG : x ∈ uniBasicClosedSet (G : Set K[X]) := fun g hg ↦ by
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hs := hB₁ g (Finset.mem_toList.mpr hg) x ((sub_one_lt _).trans_le (min_le_left _ _))
          rcases Nat.even_or_odd g.natDegree with hev | hodd
          · rw [hev.neg_one_pow, mul_one, sign_pos (lt_of_le_of_ne (hG g hg hev)
              (leadingCoeff_ne_zero.mpr hg0).symm)] at hs
            exact (sign_eq_one_iff.mp hs).le
          · rw [hodd.neg_one_pow, mul_neg_one, sign_pos (neg_pos.mpr
              (lt_of_le_of_ne (hno g hg hodd) (leadingCoeff_ne_zero.mpr hg0)))] at hs
            exact (sign_eq_one_iff.mp hs).le
      linarith [(abs_le.mp (hB x hxG)).1, (sub_one_lt (min B₁ (-B))).trans_le (min_le_right _ _)]
    have hg₂ : ∃ g₂ ∈ G, Odd g₂.natDegree ∧ g₂.leadingCoeff < 0 := by
      by_contra! hno; obtain ⟨B₂, hB₂⟩ := G.toList.exists_signs_atTop
      let x : K := max B₂ B + 1
      have hxG : x ∈ uniBasicClosedSet (G : Set K[X]) := fun g hg ↦ by
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hs := hB₂ g (Finset.mem_toList.mpr hg) x ((le_max_left _ _).trans_lt (lt_add_one _))
          rcases Nat.even_or_odd g.natDegree with hev | hodd
          · rw [sign_pos (lt_of_le_of_ne (hG g hg hev) (leadingCoeff_ne_zero.mpr hg0).symm)] at hs
            exact (sign_eq_one_iff.mp hs).le
          · rw [sign_pos (lt_of_le_of_ne (hno g hg hodd) (leadingCoeff_ne_zero.mpr hg0).symm)] at hs
            exact (sign_eq_one_iff.mp hs).le
      linarith [(abs_le.mp (hB x hxG)).2, (le_max_right B₂ B).trans_lt (lt_add_one _)]
    obtain ⟨g₁, hg₁_mem, hg₁_odd, hg₁_lc⟩ := hg₁; obtain ⟨g₂, hg₂_mem, hg₂_odd, hg₂_lc⟩ := hg₂
    let d := max g₁.natDegree g₂.natDegree
    have hd_odd : Odd d := by
      dsimp [d]; rcases max_choice g₁.natDegree g₂.natDegree with h | h <;> rw [h] <;> assumption
    have hm : g₁.natDegree + 2 * ((d - g₁.natDegree) / 2) = d := by
      obtain ⟨_, _⟩ := hg₁_odd; obtain ⟨_, _⟩ := hd_odd; omega
    have hn : g₂.natDegree + 2 * ((d - g₂.natDegree) / 2) = d := by
      obtain ⟨_, _⟩ := hg₂_odd; obtain ⟨_, _⟩ := hd_odd; omega
    obtain ⟨r₁, hr₁⟩ := IsSquare.of_nonneg (inv_nonneg.mpr hg₁_lc.le)
    obtain ⟨r₂, hr₂⟩ := IsSquare.of_nonneg (inv_nonneg.mpr (neg_pos.mpr hg₂_lc).le)
    let q₁ : K[X] := (C r₁ * X ^ ((d - g₁.natDegree) / 2)) ^ 2 * g₁
    let q₂ : K[X] := (C r₂ * X ^ ((d - g₂.natDegree) / 2)) ^ 2 * g₂
    have hq₁_eq : q₁ = C g₁.leadingCoeff⁻¹ * (X ^ (2 * ((d - g₁.natDegree) / 2)) * g₁) := by
      dsimp [q₁]; rw [mul_pow, ← C_pow, sq, ← hr₁, ← pow_mul, mul_comm _ 2, mul_assoc]
    have hq₂_eq : q₂ = C (-g₂.leadingCoeff)⁻¹ * (X ^ (2 * ((d - g₂.natDegree) / 2)) * g₂) := by
      dsimp [q₂]; rw [mul_pow, ← C_pow, sq, ← hr₂, ← pow_mul, mul_comm _ 2, mul_assoc]
    have hq₁_deg : q₁.natDegree = d := by
      rw [hq₁_eq, natDegree_C_mul (inv_ne_zero hg₁_lc.ne'),
        natDegree_X_pow_mul _ (leadingCoeff_ne_zero.mp hg₁_lc.ne'), hm]
    have hq₂_deg : q₂.natDegree = d := by
      rw [hq₂_eq, natDegree_C_mul (inv_ne_zero (neg_pos.mpr hg₂_lc).ne'),
        natDegree_X_pow_mul _ (leadingCoeff_ne_zero.mp hg₂_lc.ne), hn]
    have hq₁_lc : q₁.leadingCoeff = 1 := by
      rw [hq₁_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X_pow, one_mul,
        inv_mul_cancel₀ hg₁_lc.ne']
    have hq₂_lc : q₂.leadingCoeff = -1 := by
      rw [hq₂_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X_pow, one_mul,
        ← neg_inv, neg_mul, inv_mul_cancel₀ hg₂_lc.ne]
    let c : K := |(q₁ + q₂).coeff (d - 1)| + 1
    let h : K[X] := (X - C c) ^ 2 * q₁ + (X + C c) ^ 2 * q₂
    have hh_eq : h = X ^ 2 * (q₁ + q₂) + C (2 * c) * (X * (q₂ - q₁)) + C (c ^ 2) * (q₁ + q₂) := by
      dsimp [h]; simp only [C_mul, C_pow, C_ofNat]; ring
    have hsum_deg : (q₁ + q₂).natDegree < d := by
      by_cases h0 : q₁ + q₂ = 0
      · obtain ⟨_, hk⟩ := hd_odd; simp [h0, hk]
      · refine lt_of_le_of_ne ((natDegree_add_le _ _).trans (max_le hq₁_deg.le hq₂_deg.le)) ?_
        intro heq
        have hlc0 : (q₁ + q₂).coeff d = 0 := by
          rw [coeff_add, ← hq₁_deg, coeff_natDegree, hq₁_lc, hq₁_deg, ← hq₂_deg, coeff_natDegree,
            hq₂_lc, add_neg_cancel]
        exact leadingCoeff_ne_zero.mpr h0 (by simpa [leadingCoeff, heq] using hlc0)
    have hcoeff_gt : ∀ k : ℕ, d + 1 < k → h.coeff k = 0 := fun k hk ↦ by
      rw [hh_eq, coeff_add, coeff_add, coeff_X_sq_mul (by omega), coeff_C_mul,
        show k = (k - 1) + 1 by omega, coeff_X_mul, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt
          (((natDegree_sub_le q₂ q₁).trans (max_le hq₂_deg.le hq₁_deg.le)).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero, add_zero, add_zero]
    have hcoeff_top : h.coeff (d + 1) < 0 := by
      rw [hh_eq, coeff_add, coeff_add, coeff_X_sq_mul (by omega), coeff_C_mul, coeff_X_mul,
        coeff_C_mul, show d + 1 - 2 = d - 1 by omega,
        show (q₁ + q₂).coeff (d + 1) = 0 from coeff_eq_zero_of_natDegree_lt (by omega),
        mul_zero, add_zero, show (q₂ - q₁).coeff d = -2 by
          rw [coeff_sub, ← hq₂_deg, coeff_natDegree, hq₂_lc, hq₂_deg, ← hq₁_deg, coeff_natDegree,
            hq₁_lc]; norm_num]
      dsimp only [c]; linarith [le_abs_self ((q₁ + q₂).coeff (d - 1)),
        abs_nonneg ((q₁ + q₂).coeff (d - 1))]
    have hh_deg : h.natDegree = d + 1 := le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt) (le_natDegree_of_ne_zero hcoeff_top.ne)
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G : Set K[X])
    refine ⟨h, (AddSubmonoid.quadraticModuleClosure _).add_mem
        (hqm.sq_mul_mem _ (hqm.sq_mul_mem _ (AddSubmonoid.subset_quadraticModuleClosure _ hg₁_mem)))
        (hqm.sq_mul_mem _ (hqm.sq_mul_mem _
          (AddSubmonoid.subset_quadraticModuleClosure _ hg₂_mem))),
      by obtain ⟨k, hk⟩ := hd_odd; exact ⟨k + 1, by omega⟩, ?_⟩
    rw [leadingCoeff, hh_deg]; exact hcoeff_top

/-- Over an Archimedean ordered real closed field `K`, if the basic closed set of a finite
`G : Finset K[X]` is bounded, then `(N : K[X]) - X ^ 2 ∈ AddSubmonoid.quadraticModuleClosure G`
for some `N : ℕ` with `0 < N`. -/
theorem exists_nat_sub_X_sq_mem_quadraticModuleClosure_of_bounded {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {G : Finset K[X]} (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) :
    ∃ N : ℕ, 0 < N ∧ (N : K[X]) - X ^ 2 ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  obtain ⟨h₀, hh₀_mem, hh₀_even, hh₀_lc⟩ :=
    exists_even_natDegree_leadingCoeff_neg_mem_quadraticModuleClosure hbd
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G : Set K[X])
  let h : K[X] := X ^ 4 * h₀
  have hh_mem : h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
    dsimp only [h]; rw [show X ^ 4 * h₀ = (X ^ 2) ^ 2 * h₀ by ring]; exact hqm.sq_mul_mem _ hh₀_mem
  have hh_deg : h.natDegree = h₀.natDegree + 4 :=
    natDegree_X_pow_mul 4 (leadingCoeff_ne_zero.mp hh₀_lc.ne)
  have hh_even : Even h.natDegree := hh_deg ▸ hh₀_even.add (by decide)
  have hh_lc : h.leadingCoeff < 0 := by
    dsimp only [h]; rw [leadingCoeff_mul, leadingCoeff_X_pow, one_mul]; exact hh₀_lc
  have hL_pos : 0 < (2 : K) / (-h.leadingCoeff) := div_pos two_pos (neg_pos.mpr hh_lc)
  obtain ⟨r, hr⟩ := IsSquare.of_nonneg hL_pos.le
  let q : K[X] := C (2 / (-h.leadingCoeff)) * (-h)
  let p₀ : K[X] := (C r) ^ 2 * (-h) - X ^ 2
  have hp₀_eq : p₀ = q - X ^ 2 := by dsimp [p₀, q]; rw [← C_pow, sq, ← hr]
  have hq_deg : q.natDegree = h.natDegree := by rw [natDegree_C_mul hL_pos.ne', natDegree_neg]
  have hq_lc : q.leadingCoeff = 2 := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_neg]
    exact div_mul_cancel₀ _ (neg_pos.mpr hh_lc).ne'
  have hdeg_lt : (X ^ 2 : K[X]).natDegree < q.natDegree := by simp; omega
  have hp₀_deg : p₀.natDegree = h.natDegree := by
    rw [hp₀_eq, sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt, hq_deg]
    simpa using hdeg_lt
  have hp₀_lc : 0 < p₀.leadingCoeff := by
    rw [leadingCoeff, hp₀_deg, hp₀_eq, coeff_sub,
      show (X ^ 2 : K[X]).coeff h.natDegree = 0 by simp; omega, ← hq_deg, coeff_natDegree, hq_lc,
      sub_zero]
    exact zero_lt_two
  obtain ⟨x₀, hx₀⟩ := exists_forall_eval_le_of_even_natDegree hp₀_lc (hp₀_deg ▸ hh_even)
  obtain ⟨N₀, hN₀⟩ := Archimedean.arch (-p₀.eval x₀) zero_lt_one
  let N : ℕ := N₀ + 1
  have hnn : ∀ x : K, 0 ≤ (p₀ + (N : K[X])).eval x := fun x ↦ by
    have hN₀' : -p₀.eval x₀ ≤ (N₀ : K) := by simpa using hN₀
    have : (N : K) = (N₀ : K) + 1 := by dsimp [N]; push_cast; rfl
    simp only [eval_add, eval_natCast]; linarith [hx₀ x]
  have hss := ((forall_eval_nonneg_tfae (p₀ + (N : K[X]))).out 1 3).mp hnn
  exact ⟨N, Nat.succ_pos N₀, show (N : K[X]) - X ^ 2 = (p₀ + (N : K[X])) + (C r) ^ 2 * h by
      dsimp [p₀]; ring ▸ (AddSubmonoid.quadraticModuleClosure _).add_mem
    (hqm.mem_of_isSumSq hss) (hqm.sq_mul_mem (C r) hh_mem)⟩

/-- Over `ℝ`, if `uniBasicClosedSet (G : Set ℝ[X])` is compact for `G : Finset ℝ[X]`, then
`AddSubmonoid.quadraticModuleClosure (G : Set ℝ[X])` is Archimedean. -/
theorem isArchimedeanOn_quadraticModuleClosure_of_isCompact {G : Finset ℝ[X]}
    (hcomp : IsCompact (uniBasicClosedSet (G : Set ℝ[X]))) :
    (AddSubmonoid.quadraticModuleClosure (G : Set ℝ[X])).IsArchimedeanOn := by
  have hbd : ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet (G : Set ℝ[X]), |x| ≤ B := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hcomp.isBounded
    rcases (uniBasicClosedSet (G : Set ℝ[X])).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp [hemp]⟩
    · exact ⟨C + |x₀|, fun x hx ↦ by
        have hd : |x - x₀| ≤ C := hC hx hx₀; linarith [abs_sub_abs_le_abs_sub x x₀]⟩
  obtain ⟨N, _, hN⟩ := exists_nat_sub_X_sq_mem_quadraticModuleClosure_of_bounded hbd
  refine (AddSubmonoid.isArchimedeanOn_iff_sum_sq_of_finset_adjoin_eq_top
    (s := {X}) (by simp)).mpr ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, N, ?_⟩
  simp [hN]

private noncomputable def embedRealRingHom (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] : K →+*o ℝ where
  toFun := Archimedean.embedReal K
  map_one' := Archimedean.embedReal_one
  map_zero' := (Archimedean.embedReal K).map_zero
  map_add' := (Archimedean.embedReal K).map_add
  monotone' := (Archimedean.embedRealFun_strictMono K).monotone
  map_mul' := by
    let f := Archimedean.embedReal K
    have hsm : StrictMono f := Archimedean.embedRealFun_strictMono K
    have hrat : ∀ q : ℚ, f (q : K) = (q : ℝ) := fun q ↦ by
      have hq : (q.den : ℕ) • (q : K) = q.num • (1 : K) := by
        rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, ← Rat.cast_natCast (α := K),
          ← Rat.cast_intCast (α := K), ← Rat.cast_mul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
      have h1 := congrArg f hq
      rw [map_nsmul, map_zsmul, show f 1 = 1 from Archimedean.embedReal_one, nsmul_eq_mul,
        zsmul_eq_mul, mul_one] at h1
      conv_rhs => rw [Rat.cast_def q]
      rw [eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero), mul_comm, h1]
    have hpos : ∀ {x y : K}, 0 < x → 0 < y → f (x * y) = f x * f y := fun {x y} hx hy ↦ by
      have hx' : 0 < f x := map_zero f ▸ hsm hx
      have hy' : 0 < f y := map_zero f ▸ hsm hy
      apply le_antisymm <;> by_contra! hlt
      · obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn ((lt_div_iff₀ hy').mpr hlt)
        have hq₁ : (0 : ℝ) < q₁ := hx'.trans h1
        obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn ((lt_div_iff₀' hq₁).mpr ((lt_div_iff₀ hy').mp h2))
        have hxy : x * y < ((q₁ * q₂ : ℚ) : K) := by
          rw [Rat.cast_mul]
          exact mul_lt_mul' (hsm.lt_iff_lt.mp (by rw [hrat]; exact h1)).le
            (hsm.lt_iff_lt.mp (by rw [hrat]; exact h3)) hy.le
            ((Rat.cast_pos (K := K)).mpr ((Rat.cast_pos (K := ℝ)).mp hq₁))
        have hxy' := hsm hxy; rw [hrat, Rat.cast_mul] at hxy'
        linarith [(lt_div_iff₀' hq₁).mp h4]
      · have hxy_pos : 0 < f (x * y) := map_zero f ▸ hsm (mul_pos hx hy)
        obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hy').mpr hlt)
        have hq₁ : (0 : ℝ) < q₁ := (div_pos hxy_pos hy').trans h1
        obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn ((div_lt_iff₀' hq₁).mpr ((div_lt_iff₀ hy').mp h1))
        have hxy : ((q₁ * q₂ : ℚ) : K) < x * y := by
          rw [Rat.cast_mul]
          exact mul_lt_mul' (hsm.lt_iff_lt.mp (by rw [hrat]; exact h2)).le
            (hsm.lt_iff_lt.mp (by rw [hrat]; exact h4))
            ((Rat.cast_nonneg (K := K)).mpr
              ((Rat.cast_nonneg (K := ℝ)).mp ((div_pos hxy_pos hq₁).trans h3).le)) hx
        have hxy' := hsm hxy; rw [hrat, Rat.cast_mul] at hxy'
        linarith [(div_lt_iff₀' hq₁).mp h3]
    have hnn : ∀ {x y : K}, 0 ≤ x → 0 ≤ y → f (x * y) = f x * f y := fun {x y} hx hy ↦ by
      rcases hx.eq_or_lt with rfl | hx'
      · simp
      · rcases hy.eq_or_lt with rfl | hy'
        · simp
        · exact hpos hx' hy'
    intro x y; rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact hnn hx hy
    · simpa [mul_neg, map_neg] using congrArg Neg.neg (hnn hx (neg_nonneg.mpr hy))
    · simpa [neg_mul, map_neg] using congrArg Neg.neg (hnn (neg_nonneg.mpr hx) hy)
    · simpa [neg_mul_neg] using hnn (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)

private lemma embedRealRingHom_strictMono {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] : StrictMono (embedRealRingHom K) :=
  Archimedean.embedRealFun_strictMono K

private lemma exists_sign_agree_of_strictMono {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [IsRealClosed L] (ι : K →+*o L) (hι : StrictMono ι) (P : Finset K[X]) (y : L) :
    ∃ x : K, ∀ p ∈ P, SignType.sign ((p.map ι.toRingHom).eval y) = SignType.sign (p.eval x) := by
  classical
  let Q : K[X] := ∏ p ∈ P.filter (· ≠ 0), p
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
  let S : Finset K := Q.roots.toFinset
  have hQ_roots_L : ∀ z : L, (Q.map ι.toRingHom).eval z = 0 → ∃ r ∈ S, z = ι r := by
    have hsub : S.image ι ⊆ (Q.map ι.toRingHom).roots.toFinset := by
      intro z hz; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      refine Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hQ0)).mpr ?_)
      change (Q.map ι.toRingHom).eval (ι.toRingHom r) = 0
      rw [eval_map_apply, (mem_roots hQ0).mp (Multiset.mem_toFinset.mp hr), map_zero]
    have hcard : (Q.map ι.toRingHom).roots.toFinset.card ≤ (S.image ι).card := by
      rw [Finset.card_image_of_injective S hι.injective,
        card_roots_toFinset_map_eq_of_strictMono hι
          (show StrictMono (RingHom.id K) from fun _ _ h ↦ h) Q, Polynomial.map_id]
    have heq := (Finset.eq_of_subset_of_card_le hsub hcard).symm
    intro z hz
    have hz' : z ∈ S.image ι :=
      heq ▸ Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hQ0)).mpr hz)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz'; exact ⟨r, hr, rfl⟩
  by_cases hyS : ∃ r ∈ S, y = ι r
  · obtain ⟨r, _, rfl⟩ := hyS
    refine ⟨r, fun p _ ↦ ?_⟩
    change SignType.sign ((p.map ι.toRingHom).eval (ι.toRingHom r)) = SignType.sign (p.eval r)
    rw [eval_map_apply]; exact hι.sign_comp (p.eval r)
  · push Not at hyS
    let L_set := S.filter fun r ↦ ι r < y; let R_set := S.filter fun r ↦ y < ι r
    let x : K :=
      if hL : L_set.Nonempty then
        if hR : R_set.Nonempty then (L_set.max' hL + R_set.min' hR) / 2 else L_set.max' hL + 1
      else if hR : R_set.Nonempty then R_set.min' hR - 1 else 0
    have hx_L : ∀ hL : L_set.Nonempty, ι (L_set.max' hL) < ι x := fun hL ↦ by
      apply hι; by_cases hR : R_set.Nonempty <;> simp only [x, hL, hR, ↓reduceDIte]
      · exact left_lt_add_div_two.mpr (hι.lt_iff_lt.mp
          ((Finset.mem_filter.mp (L_set.max'_mem hL)).2.trans
            (Finset.mem_filter.mp (R_set.min'_mem hR)).2))
      · exact lt_add_one _
    have hx_R : ∀ hR : R_set.Nonempty, ι x < ι (R_set.min' hR) := fun hR ↦ by
      apply hι; by_cases hL : L_set.Nonempty <;> simp only [x, hL, hR, ↓reduceDIte]
      · exact add_div_two_lt_right.mpr (hι.lt_iff_lt.mp
          ((Finset.mem_filter.mp (L_set.max'_mem hL)).2.trans
            (Finset.mem_filter.mp (R_set.min'_mem hR)).2))
      · exact sub_one_lt _
    have hx_no : ∀ z ∈ Set.uIcc y (ι x), (Q.map ι.toRingHom).eval z ≠ 0 := fun z hz hz0 ↦ by
      obtain ⟨r, hr, rfl⟩ := hQ_roots_L z hz0
      rcases lt_trichotomy (ι r) y with hlt | heq | hgt
      · have hrL : r ∈ L_set := Finset.mem_filter.mpr ⟨hr, hlt⟩
        have h1 := hι.monotone (L_set.le_max' r hrL); have h2 := hx_L ⟨r, hrL⟩
        rcases Set.mem_uIcc.mp hz with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · exact hyS r hr heq.symm
      · have hrR : r ∈ R_set := Finset.mem_filter.mpr ⟨hr, hgt⟩
        have h1 := hι.monotone (R_set.min'_le r hrR); have h2 := hx_R ⟨r, hrR⟩
        rcases Set.mem_uIcc.mp hz with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    refine ⟨x, fun p hp ↦ ?_⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_no : ∀ z ∈ Set.uIcc y (ι x), (p.map ι.toRingHom).eval z ≠ 0 := fun z hz hzp ↦
        hx_no z hz (by
          have hp_mem : p ∈ P.filter (· ≠ 0) := Finset.mem_filter.mpr ⟨hp, hp0⟩
          obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun a : K[X] ↦ a) hp_mem
          dsimp only [Q]; rw [hq, Polynomial.map_mul, eval_mul, hzp, zero_mul])
      have hconst : SignType.sign ((p.map ι.toRingHom).eval y) =
          SignType.sign ((p.map ι.toRingHom).eval (ι x)) := by
        rcases le_total y (ι x) with hyx | hxy
        · exact (p.map ι.toRingHom).sign_eval_const hyx fun z hz ↦ hp_no z (Set.uIcc_of_le hyx ▸ hz)
        · exact ((p.map ι.toRingHom).sign_eval_const hxy
            fun z hz ↦ hp_no z (Set.uIcc_of_ge hxy ▸ hz)).symm
      rw [hconst]
      change SignType.sign ((p.map ι.toRingHom).eval (ι.toRingHom x)) = SignType.sign (p.eval x)
      rw [eval_map_apply]; exact hι.sign_comp (p.eval x)

private lemma exists_mem_uniBasicClosedSet_sign_agree {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]} (p : K[X])
    {y : ℝ} (hy : y ∈ uniBasicClosedSet
      ((G.image (Polynomial.map (embedRealRingHom K).toRingHom)) : Set ℝ[X])) :
    ∃ x ∈ uniBasicClosedSet (G : Set K[X]),
      SignType.sign ((p.map (embedRealRingHom K).toRingHom).eval y) = SignType.sign (p.eval x) := by
  let ι := embedRealRingHom K
  obtain ⟨x, hx⟩ := exists_sign_agree_of_strictMono ι embedRealRingHom_strictMono (insert p G) y
  refine ⟨x, fun g hg ↦ ?_, hx p (Finset.mem_insert_self p G)⟩
  have hyg : 0 ≤ (g.map ι.toRingHom).eval y :=
    hy _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
  have hs := hx g (Finset.mem_insert_of_mem hg)
  rcases hyg.eq_or_lt with h0 | hpos
  · rw [← h0, sign_zero] at hs; exact (sign_eq_zero_iff.mp hs.symm).ge
  · rw [sign_pos hpos] at hs; exact (sign_eq_one_iff.mp hs.symm).le

private lemma forall_eval_nonneg_map_of_uniBasicClosedSet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]} {p : K[X]}
    (hp : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 ≤ p.eval x) :
    ∀ y ∈ uniBasicClosedSet
      ((G.image (Polynomial.map (embedRealRingHom K).toRingHom)) : Set ℝ[X]),
      0 ≤ (p.map (embedRealRingHom K).toRingHom).eval y := fun y hy ↦ by
  obtain ⟨x, hxG, hs⟩ := exists_mem_uniBasicClosedSet_sign_agree p hy
  rcases (hp x hxG).eq_or_lt with h0 | hpos
  · rw [← h0, sign_zero] at hs; exact (sign_eq_zero_iff.mp hs).ge
  · rw [sign_pos hpos] at hs; exact (sign_eq_one_iff.mp hs).le

private lemma forall_eval_pos_map_of_uniBasicClosedSet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]} {p : K[X]}
    (hp : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 < p.eval x) :
    ∀ y ∈ uniBasicClosedSet
      ((G.image (Polynomial.map (embedRealRingHom K).toRingHom)) : Set ℝ[X]),
      0 < (p.map (embedRealRingHom K).toRingHom).eval y := fun y hy ↦ by
  obtain ⟨x, hxG, hs⟩ := exists_mem_uniBasicClosedSet_sign_agree p hy
  rw [sign_pos (hp x hxG)] at hs; exact sign_eq_one_iff.mp hs

private lemma isCompact_map_uniBasicClosedSet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]} {B : K}
    (hB : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) :
    IsCompact (uniBasicClosedSet
      ((G.image (Polynomial.map (embedRealRingHom K).toRingHom)) : Set ℝ[X])) := by
  let ι := embedRealRingHom K
  have hsq : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 ≤ (C (max B 0 ^ 2) - X ^ 2).eval x :=
    fun x hx ↦ by
      simp only [eval_sub, eval_C, eval_pow, eval_X, sub_nonneg]
      exact sq_le_sq.mpr (by
        simpa [abs_of_nonneg (le_max_right B 0)] using (hB x hx).trans (le_max_left B 0))
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := -ι (max B 0)) (b := ι (max B 0))) (isClosed_uniBasicClosedSet _)
    fun y hy ↦ ?_
  have hy_sq := forall_eval_nonneg_map_of_uniBasicClosedSet hsq y hy
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow, map_X, eval_sub, eval_C,
    eval_pow, eval_X, sub_nonneg] at hy_sq
  have hy_sq' : y ^ 2 ≤ (ι (max B 0)) ^ 2 := by simpa [map_pow] using hy_sq
  have hnn : 0 ≤ ι (max B 0) := map_zero ι ▸ OrderHomClass.mono ι (le_max_right B 0)
  exact abs_le_of_sq_le_sq' hy_sq' hnn

private lemma map_ratCast_map_embedReal {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] (p : ℚ[X]) :
    (p.map (Rat.castHom K)).map (embedRealRingHom K).toRingHom = p.map (Rat.castHom ℝ) := by
  rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _

private lemma abs_eval_le_sum_coeff_mul_max_pow {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    (y : ℝ) : |p.eval y| ≤ (∑ i ∈ Finset.range (d + 1), |p.coeff i|) * (max 1 |y|) ^ d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg y) (le_max_right 1 |y|) i).trans
    (pow_le_pow_right₀ (le_max_left 1 |y|) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    (abs_nonneg _)

private lemma exists_rat_poly_near_global (u : ℝ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ uq : ℚ[X], uq.natDegree ≤ u.natDegree ∧
      ∀ y : ℝ, |(u - uq.map (Rat.castHom ℝ)).eval y| ≤ ε * (max 1 |y|) ^ u.natDegree := by
  let δ : ℝ := ε / ((u.natDegree : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hpt : ∀ i : ℕ, ∃ q : ℚ, |u.coeff i - (q : ℝ)| < δ := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u.coeff i - δ < u.coeff i + δ by linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hpt
  let uq : ℚ[X] := ∑ i ∈ Finset.range (u.natDegree + 1), Polynomial.C (q i) * X ^ i
  have hdeg : uq.natDegree ≤ u.natDegree := natDegree_sum_le_of_forall_le _ _ fun i hi ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  refine ⟨uq, hdeg, fun y ↦ ?_⟩
  refine (abs_eval_le_sum_coeff_mul_max_pow
    (natDegree_sub_le _ _ |>.trans (max_le le_rfl (natDegree_map_le.trans hdeg))) y).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc ∑ i ∈ Finset.range (u.natDegree + 1), |(u - uq.map (Rat.castHom ℝ)).coeff i|
      ≤ ∑ _i ∈ Finset.range (u.natDegree + 1), δ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hcoeff : (uq.map (Rat.castHom ℝ)).coeff i = (q i : ℝ) := by
          rw [coeff_map, eq_ratCast]; dsimp [uq]
          rw [← lcoeff_apply, map_sum, Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [lcoeff_apply, hbi.symm]
          · intro hni; exact absurd hi hni
        rw [coeff_sub, hcoeff]; exact (hq i).le
    _ = ((u.natDegree : ℝ) + 1) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ε := by dsimp [δ]; field_simp

private lemma max_one_abs_pow_le_one_add_even_pow (y : ℝ) {k D : ℕ} (hk : k ≤ 2 * D) :
    (max 1 |y|) ^ k ≤ 1 + y ^ (2 * D) := by
  rcases le_or_gt |y| 1 with hy1 | hy1
  · rw [max_eq_left hy1, one_pow]
    have hy2D : 0 ≤ y ^ (2 * D) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg y) D
    linarith
  · rw [max_eq_right hy1.le]
    have h1 : |y| ^ k ≤ |y| ^ (2 * D) := pow_le_pow_right₀ hy1.le hk
    have h2 : |y| ^ (2 * D) = y ^ (2 * D) := by rw [pow_mul, sq_abs, ← pow_mul]
    linarith

private lemma exists_rat_sumSq_near {s : ℝ[X]} (hs : IsSumSq s) :
    ∃ D : ℕ, ∀ {ε : ℝ}, 0 < ε → ∃ sQ : ℚ[X], IsSumSq sQ ∧
      ∀ y : ℝ, |(s - sQ.map (Rat.castHom ℝ)).eval y| ≤ ε * (max 1 |y|) ^ (2 * D) := by
  induction hs with
  | zero =>
    exact ⟨0, fun {ε} hε ↦ ⟨0, .zero, fun y ↦ by
      simp only [Polynomial.map_zero, sub_zero, eval_zero, abs_zero, mul_zero, pow_zero, mul_one]
      exact hε.le⟩⟩
  | @sq_add a b _ ih =>
    obtain ⟨Db, hDb⟩ := ih
    refine ⟨max a.natDegree Db, fun {ε} hε ↦ ?_⟩
    let C_a : ℝ := ∑ i ∈ Finset.range (a.natDegree + 1), |a.coeff i|
    have hC_a : 0 ≤ C_a := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let δ : ℝ := min 1 ((ε / 2) / (2 * C_a + 1))
    have hδ : 0 < δ := lt_min one_pos (div_pos (half_pos hε) (by positivity))
    obtain ⟨aQ, _, haQ⟩ := exists_rat_poly_near_global a hδ
    obtain ⟨bQ, hbQ_ss, hbQ⟩ := hDb (half_pos hε)
    refine ⟨aQ ^ 2 + bQ, (IsSquare.sq aQ).isSumSq.add hbQ_ss, fun y ↦ ?_⟩
    have hm1 : 1 ≤ max 1 |y| := le_max_left _ _
    have hp1 : (max 1 |y|) ^ (2 * a.natDegree) ≤ (max 1 |y|) ^ (2 * max a.natDegree Db) :=
      pow_le_pow_right₀ hm1 (by omega)
    have hp2 : (max 1 |y|) ^ (2 * Db) ≤ (max 1 |y|) ^ (2 * max a.natDegree Db) :=
      pow_le_pow_right₀ hm1 (by omega)
    have ha_ev : |a.eval y| ≤ C_a * (max 1 |y|) ^ a.natDegree :=
      abs_eval_le_sum_coeff_mul_max_pow le_rfl y
    have hdiff := haQ y
    have hsum : |(a + aQ.map (Rat.castHom ℝ)).eval y| ≤
        (2 * C_a + 1) * (max 1 |y|) ^ a.natDegree := by
      have hid : a + aQ.map (Rat.castHom ℝ) = 2 • a - (a - aQ.map (Rat.castHom ℝ)) := by
        rw [two_nsmul]; ring
      rw [hid, eval_sub, two_nsmul, eval_add]
      have hδ1 : δ ≤ 1 := min_le_left _ _
      calc |a.eval y + a.eval y - (a - aQ.map (Rat.castHom ℝ)).eval y|
          ≤ |a.eval y + a.eval y| + |(a - aQ.map (Rat.castHom ℝ)).eval y| := abs_sub _ _
        _ ≤ (2 * C_a * (max 1 |y|) ^ a.natDegree) + δ * (max 1 |y|) ^ a.natDegree :=
            add_le_add ((abs_add_le _ _).trans (by linarith)) hdiff
        _ ≤ (2 * C_a + 1) * (max 1 |y|) ^ a.natDegree := by
            nlinarith [show 0 ≤ (max 1 |y|) ^ a.natDegree by positivity]
    have ha_sq : |(a ^ 2 - (aQ ^ 2).map (Rat.castHom ℝ)).eval y| ≤
        (ε / 2) * (max 1 |y|) ^ (2 * a.natDegree) := by
      have hδ2 : (2 * C_a + 1) * δ ≤ ε / 2 := by
        have h := min_le_right 1 ((ε / 2) / (2 * C_a + 1))
        calc (2 * C_a + 1) * δ ≤ (2 * C_a + 1) * ((ε / 2) / (2 * C_a + 1)) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = ε / 2 := by field_simp [show 2 * C_a + 1 ≠ 0 by positivity]
      rw [show a ^ 2 - (aQ ^ 2).map (Rat.castHom ℝ) =
          (a - aQ.map (Rat.castHom ℝ)) * (a + aQ.map (Rat.castHom ℝ)) by
          rw [Polynomial.map_pow]; ring, eval_mul, abs_mul]
      calc |(a - aQ.map (Rat.castHom ℝ)).eval y| * |(a + aQ.map (Rat.castHom ℝ)).eval y|
          ≤ (δ * (max 1 |y|) ^ a.natDegree) * ((2 * C_a + 1) * (max 1 |y|) ^ a.natDegree) :=
            mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
        _ = ((2 * C_a + 1) * δ) * ((max 1 |y|) ^ a.natDegree * (max 1 |y|) ^ a.natDegree) := by
            ring
        _ = ((2 * C_a + 1) * δ) * (max 1 |y|) ^ (2 * a.natDegree) := by rw [← pow_add, ← two_mul]
        _ ≤ (ε / 2) * (max 1 |y|) ^ (2 * a.natDegree) :=
            mul_le_mul_of_nonneg_right hδ2 (by positivity)
    rw [Polynomial.map_add,
      show a * a + b - ((aQ ^ 2).map (Rat.castHom ℝ) + bQ.map (Rat.castHom ℝ)) =
        (a ^ 2 - (aQ ^ 2).map (Rat.castHom ℝ)) + (b - bQ.map (Rat.castHom ℝ)) by ring, eval_add]
    calc |(a ^ 2 - (aQ ^ 2).map (Rat.castHom ℝ)).eval y + (b - bQ.map (Rat.castHom ℝ)).eval y|
        ≤ |(a ^ 2 - (aQ ^ 2).map (Rat.castHom ℝ)).eval y| + |(b - bQ.map (Rat.castHom ℝ)).eval y| :=
          abs_add_le _ _
      _ ≤ (ε / 2) * (max 1 |y|) ^ (2 * max a.natDegree Db) +
            (ε / 2) * (max 1 |y|) ^ (2 * max a.natDegree Db) :=
          add_le_add (ha_sq.trans (mul_le_mul_of_nonneg_left hp1 (half_pos hε).le))
            ((hbQ y).trans (mul_le_mul_of_nonneg_left hp2 (half_pos hε).le))
      _ = ε * (max 1 |y|) ^ (2 * max a.natDegree Db) := by ring

/-- **Univariate Putinar Positivstellensatz over Archimedean Real Closed Fields**: over any
Archimedean ordered real closed field `K`, if `G : Finset K[X]` cuts out a bounded
`uniBasicClosedSet (G : Set K[X])`, then every polynomial `f : K[X]` strictly positive on
`uniBasicClosedSet (G : Set K[X])` lies in `AddSubmonoid.quadraticModuleClosure (G : Set K[X])`. -/
theorem mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {G : Finset K[X]} (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {f : K[X]} (hf : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 < f.eval x) :
    f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  classical
  let ι : K →+*o ℝ := embedRealRingHom K; have hι : StrictMono ι := embedRealRingHom_strictMono
  let S_R : Set ℝ[X] := (G.image (Polynomial.map ι.toRingHom) : Set ℝ[X])
  obtain ⟨B, hB⟩ := hbd
  have hSR_compact : IsCompact (uniBasicClosedSet S_R) := isCompact_map_uniBasicClosedSet hB
  have hf_R := forall_eval_pos_map_of_uniBasicClosedSet hf
  obtain ⟨ε, hε_pos, hε⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ uniBasicClosedSet S_R, 0 < (f.map ι.toRingHom - C ε).eval y := by
    rcases (uniBasicClosedSet S_R).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, by simp [hemp]⟩
    · obtain ⟨y₀, hy₀, hmin⟩ :=
        hSR_compact.exists_isMinOn hne (f.map ι.toRingHom).continuous.continuousOn
      have hy₀_pos : 0 < (f.map ι.toRingHom).eval y₀ := hf_R y₀ hy₀
      refine ⟨(f.map ι.toRingHom).eval y₀ / 2, half_pos hy₀_pos, fun y hy ↦ ?_⟩
      have hle : (f.map ι.toRingHom).eval y₀ ≤ (f.map ι.toRingHom).eval y := hmin hy
      simp only [eval_sub, eval_C]; linarith
  have hArch : (AddSubmonoid.quadraticModuleClosure S_R).IsArchimedeanOn :=
    isArchimedeanOn_quadraticModuleClosure_of_isCompact hSR_compact
  have hFT : Algebra.FiniteType ℝ ℝ[X] := ⟨⟨{X}, by simp⟩⟩
  have hf_QM_R : f.map ι.toRingHom - C ε ∈ AddSubmonoid.quadraticModuleClosure S_R := by
    refine hArch.mem_of_forall_eval_pos_of_finiteType fun α hα ↦ ?_
    rw [AlgHom.realCharacterLocus_quadraticModuleClosure] at hα
    have hev : ∀ p : ℝ[X], α p = p.eval (α X) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, eval_add, hp, hq]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, eval_mul, eval_C, eval_pow, eval_X]
        congr 1; exact AlgHom.commutes α a
    rw [hev]; exact hε (α X) fun g hg ↦ by rw [← hev g]; exact hα g hg
  have hdecomp : ∀ p ∈ AddSubmonoid.quadraticModuleClosure S_R,
      ∃ σ₀ : ℝ[X], ∃ σ : K[X] → ℝ[X], IsSumSq σ₀ ∧ (∀ g ∈ G, IsSumSq (σ g)) ∧
        p = σ₀ + ∑ g ∈ G, σ g * (g.map ι.toRingHom) := by
    let Q : AddSubmonoid ℝ[X] :=
      { carrier := {p | ∃ σ₀ : ℝ[X], ∃ σ : K[X] → ℝ[X], IsSumSq σ₀ ∧
          (∀ g ∈ G, IsSumSq (σ g)) ∧ p = σ₀ + ∑ g ∈ G, σ g * (g.map ι.toRingHom)}
        zero_mem' := ⟨0, fun _ ↦ 0, .zero, fun _ _ ↦ .zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨σ₀₁, σ₁, h0₁, h1, rfl⟩ ⟨σ₀₂, σ₂, h0₂, h2, rfl⟩
          exact ⟨σ₀₁ + σ₀₂, fun g ↦ σ₁ g + σ₂ g, h0₁.add h0₂, fun g hg ↦ (h1 g hg).add (h2 g hg),
            by simp only [add_mul, Finset.sum_add_distrib]; abel⟩ }
    have hQ : Q.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨⟨1, fun _ ↦ 0, .one, fun _ _ ↦ .zero, by simp⟩, by
        rintro a _ ⟨σ₀, σ, h0, hg, rfl⟩
        exact ⟨a ^ 2 * σ₀, fun g ↦ a ^ 2 * σ g, (IsSquare.sq a).isSumSq.mul h0,
          fun g hm ↦ (IsSquare.sq a).isSumSq.mul (hg g hm),
          by rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun g _ ↦ by ring⟩⟩
    refine fun p hp ↦ (AddSubmonoid.quadraticModuleClosure_le_iff hQ).mpr ?_ hp
    rintro _ hg; obtain ⟨g, hgG, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨0, fun h ↦ if h = g then 1 else 0, .zero,
      fun h _ ↦ by dsimp only; split_ifs <;> [exact .one; exact .zero],
      by simp [Finset.sum_ite_eq', hgG]⟩
  obtain ⟨σ₀, σ, hσ₀, hσ_ss, hfeq⟩ := hdecomp _ hf_QM_R
  obtain ⟨h_bd, hh_mem, hh_even, hh_lc⟩ :=
    exists_even_natDegree_leadingCoeff_neg_mem_quadraticModuleClosure ⟨B, hB⟩
  have hh_ne : h_bd ≠ 0 := leadingCoeff_ne_zero.mp hh_lc.ne
  choose D_g hD_g using fun g : G ↦ exists_rat_sumSq_near (hσ_ss g.val g.property)
  let D : ℕ := Finset.univ.sup fun g : G ↦ D_g g + g.val.natDegree
  let M : ℕ := D + 1; let W : ℝ[X] := X ^ (2 * M) * (-h_bd.map ι.toRingHom)
  have hW_deg : W.natDegree = 2 * M + h_bd.natDegree := by
    have hne : -h_bd.map ι.toRingHom ≠ 0 := by simp [hh_ne]
    rw [natDegree_X_pow_mul _ hne, natDegree_neg, natDegree_map_eq_of_injective hι.injective]; omega
  have hW_even : Even W.natDegree := by rw [hW_deg]; exact (even_two_mul M).add hh_even
  have hW_lc : 0 < W.leadingCoeff := by
    dsimp [W]; rw [leadingCoeff_mul, leadingCoeff_X_pow, one_mul, leadingCoeff_neg,
      leadingCoeff_map_of_injective hι.injective]; simpa using hι (neg_pos.mpr hh_lc)
  let W₁ : ℝ[X] := W - (1 + X ^ (2 * D))
  have hD_lt : (1 + (X : ℝ[X]) ^ (2 * D)).natDegree < W.natDegree := by
    have : (1 + (X : ℝ[X]) ^ (2 * D)).natDegree ≤ 2 * D := (natDegree_add_le _ _).trans (by simp)
    have hM_def : M = D + 1 := rfl; rw [hW_deg, hM_def]; omega
  have hW₁_deg : W₁.natDegree = W.natDegree := by
    dsimp only [W₁]; rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    rw [natDegree_neg]; exact hD_lt
  have hW₁_lc : 0 < W₁.leadingCoeff := by
    rw [leadingCoeff, hW₁_deg]; dsimp only [W₁]
    rw [coeff_sub, coeff_natDegree, coeff_eq_zero_of_natDegree_lt hD_lt, sub_zero]; exact hW_lc
  obtain ⟨y₁, hy₁⟩ := exists_forall_eval_le_of_even_natDegree hW₁_lc (hW₁_deg ▸ hW_even)
  let M₁ : ℝ := max (-W₁.eval y₁) 0
  have hW_dom : ∀ y : ℝ, 1 + y ^ (2 * D) - M₁ ≤ W.eval y := fun y ↦ by
    have h1 := hy₁ y; dsimp only [M₁, W₁] at h1 ⊢
    simp only [eval_sub, eval_add, eval_one, eval_pow, eval_X] at h1 ⊢
    linarith [le_max_left (-(W.eval y₁ - (1 + y₁ ^ (2 * D)))) 0]
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn
    (Real.sqrt_pos.mpr (div_pos hε_pos (show 0 < 2 * (M₁ + 1) by
      have : 0 ≤ M₁ := le_max_right _ _; positivity)))
  have hq_sq : (q : ℝ) ^ 2 * M₁ ≤ ε / 2 := by
    have h1 : (q : ℝ) ^ 2 ≤ (Real.sqrt (ε / (2 * (M₁ + 1)))) ^ 2 := sq_le_sq' (by linarith) hq_lt.le
    rw [Real.sq_sqrt (div_nonneg hε_pos.le (by have : 0 ≤ M₁ := le_max_right _ _; positivity)),
      div_mul_eq_div_div, le_div_iff₀ (by have : 0 ≤ M₁ := le_max_right _ _; positivity)] at h1
    nlinarith [sq_nonneg (q : ℝ)]
  let C_g (g : G) : ℝ := ∑ i ∈ Finset.range (g.val.natDegree + 1), |(g.val.map ι.toRingHom).coeff i|
  let η_g (g : G) : ℝ := (q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1) * (C_g g + 1))
  have hη_pos (g : G) : 0 < η_g g := by
    have hCg : 0 ≤ C_g g := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact div_pos (sq_pos_of_ne_zero hq_pos.ne') (by positivity)
  let σ_Q (g : G) : ℚ[X] := (hD_g g (hη_pos g)).choose
  have hσ_Q_ss (g : G) : IsSumSq (σ_Q g) := (hD_g g (hη_pos g)).choose_spec.1
  have hE_bound : ∀ y : ℝ,
      |(∑ g : G, (σ g.val - (σ_Q g).map (Rat.castHom ℝ)) * (g.val.map ι.toRingHom)).eval y| ≤
        ((q : ℝ) ^ 2 / 2) * (1 + y ^ (2 * D)) := fun y ↦ by
    have hm1 : 1 ≤ max 1 |y| := le_max_left _ _
    rw [← coe_evalRingHom, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ g : G, |((σ g.val - (σ_Q g).map (Rat.castHom ℝ)) * (g.val.map ι.toRingHom)).eval y|
        ≤ ∑ _g : G, ((q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1))) * (1 + y ^ (2 * D)) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          have h1 := (hD_g g (hη_pos g)).choose_spec.2 y
          have hCg : 0 ≤ C_g g := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have h2 : |(g.val.map ι.toRingHom).eval y| ≤
              (C_g g + 1) * (max 1 |y|) ^ g.val.natDegree :=
            (abs_eval_le_sum_coeff_mul_max_pow natDegree_map_le y).trans
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          have hle_D : 2 * D_g g + g.val.natDegree ≤ 2 * D := by
            have := Finset.le_sup (f := fun g : G ↦ D_g g + g.val.natDegree) (Finset.mem_univ g)
            omega
          have hpow := (pow_le_pow_right₀ hm1 hle_D).trans
            (max_one_abs_pow_le_one_add_even_pow y le_rfl)
          rw [eval_mul, abs_mul]
          calc |(σ g.val - (σ_Q g).map (Rat.castHom ℝ)).eval y| * |(g.val.map ι.toRingHom).eval y|
              ≤ (η_g g * (max 1 |y|) ^ (2 * D_g g)) * ((C_g g +
                  1) * (max 1 |y|) ^ g.val.natDegree) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = (η_g g * (C_g g + 1)) * (max 1 |y|) ^ (2 * D_g g + g.val.natDegree) := by
                rw [pow_add]; ring
            _ ≤ ((q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1))) * (1 + y ^ (2 * D)) := by
                have hη_eq : η_g g * (C_g g + 1) = (q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1)) := by
                  dsimp [η_g]; field_simp [show C_g g + 1 ≠ 0 by positivity]
                rw [hη_eq]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (G.card : ℝ) * ((q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1))) * (1 + y ^ (2 * D)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((q : ℝ) ^ 2 / 2) * (1 + y ^ (2 * D)) := by
          have h12D : 0 ≤ 1 + y ^ (2 * D) := by rw [pow_mul]; positivity
          have hG_le : (G.card : ℝ) * ((q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1))) ≤
              (q : ℝ) ^ 2 / 2 := by
            calc (G.card : ℝ) * ((q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1)))
                ≤ ((G.card : ℝ) + 1) * ((q : ℝ) ^ 2 / (2 * ((G.card : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (q : ℝ) ^ 2 / 2 := by field_simp [show (G.card : ℝ) + 1 ≠ 0 by positivity]
          exact mul_le_mul_of_nonneg_right hG_le h12D
  let R_K : K[X] :=
      f - ∑ g : G, (σ_Q g).map (Rat.castHom K) * g.val - (C (q : K) * X ^ M) ^ 2 * h_bd
  have hRK_pos : ∀ x : K, 0 < R_K.eval x := fun x ↦ by
    have hsum_G : ∑ g ∈ G, σ g * g.map ι.toRingHom = ∑ g : G, σ g.val * g.val.map ι.toRingHom :=
      (Finset.sum_coe_sort G fun g ↦ σ g * g.map ι.toRingHom).symm
    have hfeq' : f.map ι.toRingHom = C ε + σ₀ + ∑ g : G, σ g.val * g.val.map ι.toRingHom := by
      rw [← hsum_G]; exact (sub_eq_iff_eq_add'.mp hfeq).trans (by ring)
    have hRK_map : R_K.map ι.toRingHom =
        (C ε + σ₀) + (∑ g : G, (σ g.val - (σ_Q g).map (Rat.castHom ℝ)) * (g.val.map ι.toRingHom)) +
          C ((q : ℝ) ^ 2) * W := by
      simp only [R_K, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, map_X, map_ratCast ι.toRingHom q, hfeq']
      simp_rw [show ∀ g : G, ((σ_Q g).map (Rat.castHom K)).map ι.toRingHom =
          (σ_Q g).map (Rat.castHom ℝ) from fun g ↦ map_ratCast_map_embedReal _]
      dsimp only [W]; rw [mul_pow, ← C_pow, ← pow_mul, mul_comm M 2]
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    have hmap_pos : 0 < (R_K.map ι.toRingHom).eval (ι x) := by
      rw [hRK_map, eval_add, eval_add, eval_add, eval_C, eval_mul, eval_C]
      have hσ₀_nn : 0 ≤ σ₀.eval (ι x) :=
        eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
          ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hσ₀) (by simp)
      have hE := (abs_le.mp (hE_bound (ι x))).1
      rw [show (q : ℝ) ^ 2 / 2 * (1 + (ι x) ^ (2 * D)) =
          ((q : ℝ) ^ 2 * (1 + (ι x) ^ (2 * D))) / 2 by ring] at hE
      have hW_mul : (q : ℝ) ^ 2 * (1 + (ι x) ^ (2 * D)) - (q : ℝ) ^ 2 * M₁ ≤
          (q : ℝ) ^ 2 * W.eval (ι x) := by
        simpa only [mul_sub] using mul_le_mul_of_nonneg_left (hW_dom (ι x)) (sq_nonneg (q : ℝ))
      have hA_nn : 0 ≤ (q : ℝ) ^ 2 * (1 + (ι x) ^ (2 * D)) := by rw [pow_mul]; positivity
      linarith
    rw [← hι.lt_iff_lt, map_zero]; change 0 < ι.toRingHom (R_K.eval x); rwa [← eval_map_apply]
  have hRK_ss := ((forall_eval_nonneg_tfae R_K).out 1 3).mp fun x ↦ (hRK_pos x).le
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G : Set K[X])
  rw [show f = R_K + (∑ g : G, (σ_Q g).map (Rat.castHom K) * g.val) +
      (C (q : K) * X ^ M) ^ 2 * h_bd by dsimp [R_K]; ring]
  refine (AddSubmonoid.quadraticModuleClosure _).add_mem
    ((AddSubmonoid.quadraticModuleClosure _).add_mem (hqm.mem_of_isSumSq hRK_ss)
      (AddSubmonoid.sum_mem _ fun g _ ↦ hqm.isSumSq_mul_mem
        (isSumSq_map_ringHom (Polynomial.mapRingHom (Rat.castHom K)) (hσ_Q_ss g))
        (AddSubmonoid.subset_quadraticModuleClosure _ g.property)))
    (hqm.sq_mul_mem _ hh_mem)

end ArchimedeanAndPutinar

section MarshallBasicLemma

/-- **Marshall's Univariate Basic Lemma**: over an Archimedean ordered real closed field `K`, if
`G : Finset K[X]` cuts out a bounded `S := uniBasicClosedSet (G : Set K[X])` and `f, g : K[X]`
are coprime and nonnegative on `S`, then there exist `σ, τ : K[X]` strictly positive on `S` such
that `σ * f + τ * g = 1`. -/
theorem exists_pos_bezout_of_bounded_uniBasicClosedSet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {G : Finset K[X]} (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {f g : K[X]} (hcop : IsCoprime f g)
    (hf : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 ≤ f.eval x)
    (hg : ∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 ≤ g.eval x) :
    ∃ σ τ : K[X], (∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 < σ.eval x) ∧
      (∀ x ∈ uniBasicClosedSet (G : Set K[X]), 0 < τ.eval x) ∧ σ * f + τ * g = 1 := by
  classical
  obtain ⟨s, t, hst⟩ := hcop
  rcases (uniBasicClosedSet (G : Set K[X])).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · exact ⟨s, t, by simp [hemp], by simp [hemp], hst⟩
  · let ι : K →+*o ℝ := embedRealRingHom K; have hι : StrictMono ι := embedRealRingHom_strictMono
    let S_R : Set ℝ[X] := (G.image (Polynomial.map ι.toRingHom) : Set ℝ[X])
    obtain ⟨B, hB⟩ := hbd
    have hSR_compact : IsCompact (uniBasicClosedSet S_R) := isCompact_map_uniBasicClosedSet hB
    have hx₀R : ι x₀ ∈ uniBasicClosedSet S_R := fun g' hg' ↦ by
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hg'
      change 0 ≤ (g₁.map ι.toRingHom).eval (ι.toRingHom x₀)
      rw [eval_map_apply, ← map_zero ι]; exact OrderHomClass.mono ι (hx₀ g₁ hg₁)
    let f_R := f.map ι.toRingHom; let g_R := g.map ι.toRingHom
    let s_R := s.map ι.toRingHom; let t_R := t.map ι.toRingHom
    have hst_R : s_R * f_R + t_R * g_R = 1 := by
      simpa [f_R, g_R, s_R, t_R, Polynomial.map_add, Polynomial.map_mul] using
        congrArg (Polynomial.map ι.toRingHom) hst
    have hf_R := forall_eval_nonneg_map_of_uniBasicClosedSet hf
    have hg_R := forall_eval_nonneg_map_of_uniBasicClosedSet hg
    have hfg_pos : ∀ y ∈ uniBasicClosedSet S_R, 0 < (f_R + g_R).eval y := fun y hy ↦ by
      rw [eval_add]; by_contra! hle
      have hf0 : f_R.eval y = 0 := le_antisymm (by linarith [hg_R y hy]) (hf_R y hy)
      have hg0 : g_R.eval y = 0 := le_antisymm (by linarith [hf_R y hy]) (hg_R y hy)
      have h1 := congrArg (Polynomial.eval y) hst_R
      simp only [eval_add, eval_mul, eval_one, hf0, hg0, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    obtain ⟨y_min, hy_min, hmin⟩ :=
      hSR_compact.exists_isMinOn ⟨ι x₀, hx₀R⟩ (f_R + g_R).continuous.continuousOn
    obtain ⟨y_max, hy_max, hmax⟩ :=
      hSR_compact.exists_isMaxOn ⟨ι x₀, hx₀R⟩ (f_R + g_R).continuous.continuousOn
    let m := (f_R + g_R).eval y_min; let M := (f_R + g_R).eval y_max
    have hm_pos : 0 < m := hfg_pos y_min hy_min
    have hM_pos : 0 < M := hm_pos.trans_le (hmin hy_max)
    let B_R : ℝ := ι (max B 0)
    let φ : ℝ → ℝ := fun y ↦ (t_R.eval y - s_R.eval y) / max (m / 2) ((f_R + g_R).eval y)
    have hφ_cont : Continuous φ := Continuous.div (t_R.continuous.sub s_R.continuous)
      (continuous_const.max (f_R + g_R).continuous) fun y ↦
        (lt_of_lt_of_le (half_pos hm_pos) (le_max_left _ _)).ne'
    let ε : ℝ := 1 / (2 * M ^ 2); have hε : 0 < ε := by positivity
    obtain ⟨u_R, hu_R⟩ := exists_polynomial_near_of_continuousOn (-B_R) B_R φ hφ_cont.continuousOn
      (ε / 2) (half_pos hε)
    obtain ⟨u_Q, _, hu_Q⟩ := exists_rat_poly_near_global u_R
      (div_pos (half_pos hε) (show 0 < 2 * (max 1 |B_R|) ^ u_R.natDegree by positivity))
    let u : K[X] := u_Q.map (Rat.castHom K)
    refine ⟨s + u * g, t - u * f, fun x hx ↦ ?_, fun x hx ↦ ?_, by linear_combination hst⟩
    all_goals
      have hyS : ι x ∈ uniBasicClosedSet S_R := fun g' hg' ↦ by
        obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hg'
        change 0 ≤ (g₁.map ι.toRingHom).eval (ι.toRingHom x)
        rw [eval_map_apply, ← map_zero ι]; exact OrderHomClass.mono ι (hx g₁ hg₁)
      have hy_Icc : ι x ∈ Set.Icc (-B_R) B_R := abs_le.mp <| by
        simpa [B_R, map_neg] using OrderHomClass.mono ι ((hB x hx).trans (le_max_left B 0))
      have hu_err : |(u_Q.map (Rat.castHom ℝ)).eval (ι x) - φ (ι x)| < ε := by
        have hm : max 1 |ι x| ≤ max 1 |B_R| := max_le (le_max_left 1 |B_R|)
          (((abs_le.mpr hy_Icc).trans (le_abs_self B_R)).trans (le_max_right 1 |B_R|))
        have hpow := pow_le_pow_left₀ (by positivity) hm u_R.natDegree
        have h2 : |(u_R - u_Q.map (Rat.castHom ℝ)).eval (ι x)| ≤ ε / 4 := by
          refine (hu_Q (ι x)).trans ?_
          calc ((ε / 2) / (2 * (max 1 |B_R|) ^ u_R.natDegree)) * (max 1 |ι x|) ^ u_R.natDegree
              ≤ ((ε / 2) / (2 * (max 1 |B_R|) ^ u_R.natDegree)) * (max 1 |B_R|) ^ u_R.natDegree :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = ε / 4 := by field_simp; norm_num
        rw [eval_sub, abs_sub_comm] at h2
        linarith [hu_R (ι x) hy_Icc,
          abs_sub_le ((u_Q.map (Rat.castHom ℝ)).eval (ι x)) (u_R.eval (ι x)) (φ (ι x))]
      have hm_le : m ≤ f_R.eval (ι x) + g_R.eval (ι x) := (hmin hyS).trans_eq eval_add
      have hM_le : f_R.eval (ι x) + g_R.eval (ι x) ≤ M := eval_add.symm.trans_le (hmax hyS)
      have hmax_d : max (m / 2) ((f_R + g_R).eval (ι x)) = f_R.eval (ι x) + g_R.eval (ι x) := by
        rw [eval_add]; exact max_eq_right (by linarith)
      have h1y := congrArg (Polynomial.eval (ι x)) hst_R
      simp only [eval_add, eval_mul, eval_one] at h1y
      have hd_pos : 0 < f_R.eval (ι x) + g_R.eval (ι x) := hm_pos.trans_le hm_le
      have hf_nn : 0 ≤ f_R.eval (ι x) := hf_R (ι x) hyS
      have hg_nn : 0 ≤ g_R.eval (ι x) := hg_R (ι x) hyS
      have h1M : 1 / M ≤ 1 / (f_R.eval (ι x) + g_R.eval (ι x)) :=
        one_div_le_one_div_of_le hd_pos hM_le
      have hM2 : 1 / M = 2 * (1 / (2 * M)) := by field_simp [hM_pos.ne']
    · have herr : |((u_Q.map (Rat.castHom ℝ)).eval (ι x) - φ (ι x)) * g_R.eval (ι x)| ≤
          1 / (2 * M) := by
        rw [abs_mul, abs_of_nonneg hg_nn]
        calc |(u_Q.map (Rat.castHom ℝ)).eval (ι x) - φ (ι x)| * g_R.eval (ι x)
            ≤ ε * M := mul_le_mul hu_err.le (by linarith) hg_nn hε.le
          _ = 1 / (2 * M) := by dsimp [ε]; field_simp [hM_pos.ne']
      have herr' := (abs_le.mp herr).1; rw [sub_mul] at herr'
      have hφ_id : s_R.eval (ι x) + φ (ι x) * g_R.eval (ι x) =
          1 / (f_R.eval (ι x) + g_R.eval (ι x)) := by
        dsimp [φ]; rw [hmax_d]; field_simp [hd_pos.ne']; linarith
      have hpos : 0 < ((s + u * g).map ι.toRingHom).eval (ι x) := by
        rw [Polynomial.map_add, Polynomial.map_mul, map_ratCast_map_embedReal, eval_add, eval_mul]
        change 0 < s_R.eval (ι x) + (u_Q.map (Rat.castHom ℝ)).eval (ι x) * g_R.eval (ι x)
        linarith [show (0 : ℝ) < 1 / (2 * M) by positivity]
      rw [← hι.lt_iff_lt, map_zero]; change 0 < ι.toRingHom ((s + u * g).eval x)
      rwa [← eval_map_apply]
    · have herr : |((u_Q.map (Rat.castHom ℝ)).eval (ι x) - φ (ι x)) * f_R.eval (ι x)| ≤
          1 / (2 * M) := by
        rw [abs_mul, abs_of_nonneg hf_nn]
        calc |(u_Q.map (Rat.castHom ℝ)).eval (ι x) - φ (ι x)| * f_R.eval (ι x)
            ≤ ε * M := mul_le_mul hu_err.le (by linarith) hf_nn hε.le
          _ = 1 / (2 * M) := by dsimp [ε]; field_simp [hM_pos.ne']
      have herr' := (abs_le.mp herr).2; rw [sub_mul] at herr'
      have hφ_id : t_R.eval (ι x) - φ (ι x) * f_R.eval (ι x) =
          1 / (f_R.eval (ι x) + g_R.eval (ι x)) := by
        dsimp [φ]; rw [hmax_d]; field_simp [hd_pos.ne']; linarith
      have hpos : 0 < ((t - u * f).map ι.toRingHom).eval (ι x) := by
        rw [Polynomial.map_sub, Polynomial.map_mul, map_ratCast_map_embedReal, eval_sub, eval_mul]
        change 0 < t_R.eval (ι x) - (u_Q.map (Rat.castHom ℝ)).eval (ι x) * f_R.eval (ι x)
        linarith [show (0 : ℝ) < 1 / (2 * M) by positivity]
      rw [← hι.lt_iff_lt, map_zero]; change 0 < ι.toRingHom ((t - u * f).eval x)
      rwa [← eval_map_apply]

/-- **Sum-of-Squares Univariate Basic Lemma**: over an Archimedean ordered real closed field `K`,
if `f, g : K[X]` are coprime, `uniBasicClosedSet {f * g}` is bounded, and `f, g ≥ 0` on
`uniBasicClosedSet {f * g}`, then there exist sums of squares `σ, τ : K[X]` such that
`σ * f + τ * g = 1`. -/
theorem exists_isSumSq_bezout_of_bounded_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {f g : K[X]} (hcop : IsCoprime f g)
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet ({f * g} : Set K[X]), |x| ≤ B)
    (hf : ∀ x ∈ uniBasicClosedSet ({f * g} : Set K[X]), 0 ≤ f.eval x)
    (hg : ∀ x ∈ uniBasicClosedSet ({f * g} : Set K[X]), 0 ≤ g.eval x) :
    ∃ σ τ : K[X], IsSumSq σ ∧ IsSumSq τ ∧ σ * f + τ * g = 1 := by
  rw [← Finset.coe_singleton (f * g)] at hbd hf hg
  obtain ⟨σ₁, τ₁, hσ₁, hτ₁, hbez⟩ :=
    exists_pos_bezout_of_bounded_uniBasicClosedSet (G := {f * g}) hbd hcop hf hg
  have hσ₁_qm := mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd hσ₁
  have hτ₁_qm := mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd hτ₁
  have hins : (({f * g} : Finset K[X]) : Set K[X]) = insert (f * g) ∅ := by ext; simp
  rw [hins] at hσ₁_qm hτ₁_qm
  obtain ⟨σ₁₀, hσ₁₀, σ₁₁, hσ₁₁, hσ_eq⟩ := mem_quadraticModuleClosure_insert hσ₁_qm
  obtain ⟨τ₁₀, hτ₁₀, τ₁₁, hτ₁₁, hτ_eq⟩ := mem_quadraticModuleClosure_insert hτ₁_qm
  refine ⟨σ₁₀ + τ₁₁ * g ^ 2, τ₁₀ + σ₁₁ * f ^ 2,
    (mem_quadraticModuleClosure_empty hσ₁₀).add (hτ₁₁.mul (IsSquare.sq g).isSumSq),
    (mem_quadraticModuleClosure_empty hτ₁₀).add (hσ₁₁.mul (IsSquare.sq f).isSumSq), ?_⟩
  linear_combination hbez - f * hσ_eq - g * hτ_eq

end MarshallBasicLemma

end Polynomial
