module

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.Algebra.Order.QuadraticModule.RealRadical
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Defs
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Thom
import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

/-!
# Variable-Bounded Preorderings, Artin–Lang Sign Transfer, and the Real Nullstellensatz

This module develops basic closed semialgebraic loci, variable-bounded Dedekind-cut evaluations on
`MvPolynomial σ ℝ`, multivariate Artin–Lang sign transfer over arbitrary real closed fields,
multivariate Krivine–Stengle Positivstellensätze, and the strong and weak Real Nullstellensätze.

## Main declarations

- `MvPolynomial.basicClosedSet`, `MvPolynomial.isSumSq_eval_nonneg`,
  `MvPolynomial.basicClosedSet_quadraticModuleClosure`,
  `MvPolynomial.basicClosedSet_preorderingClosure`, `MvPolynomial.isClosed_basicClosedSet`:
  basic closed semialgebraic loci `{x : σ → R | ∀ f ∈ S, 0 ≤ MvPolynomial.eval x f}` and their
  quadratic-module, preordering, and topological closure properties.
- `Subsemiring.IsVariableBounded`, `Subsemiring.dedekindCutPoint`,
  `Subsemiring.dedekindCutPoint_mem_basicClosedSet`,
  `Subsemiring.exists_mul_eq_one_add_of_isVariableBounded`: variable-bounded ring preorderings on
  `MvPolynomial σ ℝ`, Dedekind-cut evaluation points, and the variable-bounded Positivstellensatz.
- `MvPolynomial.exists_sign_eval_eq_of_isRealClosed`,
  `MvPolynomial.exists_common_sign_solution_of_isRealClosed`,
  `MvPolynomial.basicClosedSet_eq_empty_iff_neg_one_mem_preorderingClosure`,
  `MvPolynomial.forall_eval_pos_on_basicClosedSet_iff`,
  `MvPolynomial.forall_eval_nonneg_on_basicClosedSet_iff`,
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical`,
  `MvPolynomial.zeroLocus_eq_empty_iff_exists_isSumSq_one_add_mem`: multivariate Artin–Lang sign
  transfer, Krivine–Stengle Positivstellensätze, and the Real Nullstellensatz over arbitrary real
  closed fields `[IsRealClosed R]` and `[Finite σ]`.

## References

* Wenqiang Yang, Wenyuan Wu, Greg Reid, *Index Reduction for Degenerated Differential-Algebraic
  Equations by Embedding*, arXiv:2210.16707 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial Set
open scoped Matrix

namespace MvPolynomial

section BasicClosedSet

variable {σ R : Type*}

/-- The *basic closed semialgebraic locus* `{x : σ → R | ∀ f ∈ S, 0 ≤ MvPolynomial.eval x f}` cut
out by a set of polynomials `S ⊆ MvPolynomial σ R`. -/
def basicClosedSet [CommSemiring R] [Preorder R] (S : Set (MvPolynomial σ R)) : Set (σ → R) :=
  {x : σ → R | ∀ f ∈ S, 0 ≤ eval x f}

/-- Explicit definitional formula for `MvPolynomial.basicClosedSet`. -/
theorem basicClosedSet_def [CommSemiring R] [Preorder R] (S : Set (MvPolynomial σ R)) :
    basicClosedSet S = {x : σ → R | ∀ f ∈ S, 0 ≤ eval x f} := rfl

/-- Membership characterization of `MvPolynomial.basicClosedSet`. -/
@[simp, grind =] theorem mem_basicClosedSet_iff [CommSemiring R] [Preorder R]
    {S : Set (MvPolynomial σ R)} {x : σ → R} :
    x ∈ basicClosedSet S ↔ ∀ f ∈ S, 0 ≤ eval x f := Iff.rfl

/-- The basic closed locus cut out by the empty set of polynomials is `Set.univ`. -/
@[simp] theorem basicClosedSet_empty [CommSemiring R] [Preorder R] :
    basicClosedSet (∅ : Set (MvPolynomial σ R)) = Set.univ := by ext; simp

/-- The basic closed locus of a union of polynomial sets is the intersection of their loci. -/
@[simp] theorem basicClosedSet_union [CommSemiring R] [Preorder R]
    (S₁ S₂ : Set (MvPolynomial σ R)) :
    basicClosedSet (S₁ ∪ S₂) = basicClosedSet S₁ ∩ basicClosedSet S₂ := by
  ext; simp [or_imp, forall_and]

/-- Inserting a polynomial `f` into `S` intersects `basicClosedSet S` with
`{x | 0 ≤ MvPolynomial.eval x f}`. -/
@[simp] theorem basicClosedSet_insert [CommSemiring R] [Preorder R]
    (f : MvPolynomial σ R) (S : Set (MvPolynomial σ R)) :
    basicClosedSet (insert f S) = {x : σ → R | 0 ≤ eval x f} ∩ basicClosedSet S := by
  ext; simp [forall_eq_or_imp]

/-- `MvPolynomial.basicClosedSet` reverses inclusions. -/
theorem basicClosedSet_anti [CommSemiring R] [Preorder R] {S₁ S₂ : Set (MvPolynomial σ R)}
    (h : S₁ ⊆ S₂) : basicClosedSet S₂ ⊆ basicClosedSet S₁ := fun _ hx f hf ↦ hx f (h hf)

/-- Every sum-of-squares polynomial evaluates nonnegatively at every point over an ordered
commutative semiring with additive differences. -/
theorem isSumSq_eval_nonneg [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [ExistsAddOfLE R] {s : MvPolynomial σ R} (hs : IsSumSq s) (x : σ → R) : 0 ≤ eval x s := by
  have hmap : IsSumSq (eval x s) := by
    induction hs with
    | zero => simp [IsSumSq.zero]
    | sq_add a _ ih => rw [map_add, map_mul]; exact (IsSumSq.mul_self _).add ih
  exact hmap.nonneg

/-- Over a linearly ordered commutative ring, `MvPolynomial.basicClosedSet` is unchanged upon
passing to `AddSubmonoid.quadraticModuleClosure G`. -/
@[simp] theorem basicClosedSet_quadraticModuleClosure [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (G : Set (MvPolynomial σ R)) :
    basicClosedSet (AddSubmonoid.quadraticModuleClosure G : Set (MvPolynomial σ R)) =
      basicClosedSet G := by
  refine Subset.antisymm (basicClosedSet_anti (AddSubmonoid.subset_quadraticModuleClosure G))
    fun x hx ↦ ?_
  let M : AddSubmonoid (MvPolynomial σ R) :=
    { carrier := {f | 0 ≤ eval x f}, zero_mem' := by simp,
      add_mem' := fun hf hg ↦ by simp only [Set.mem_ofPred_eq, map_add]; exact add_nonneg hf hg }
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨by simp [M], fun a f hf ↦ by
      change 0 ≤ eval x (a ^ 2 * f); rw [map_mul, map_pow]; exact mul_nonneg (sq_nonneg _) hf⟩
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hM).mpr hx

/-- Over a linearly ordered commutative ring, `MvPolynomial.basicClosedSet` is unchanged upon
passing to `Subsemiring.preorderingClosure G`. -/
@[simp] theorem basicClosedSet_preorderingClosure [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (G : Set (MvPolynomial σ R)) :
    basicClosedSet (Subsemiring.preorderingClosure G : Set (MvPolynomial σ R)) =
      basicClosedSet G := by
  refine Subset.antisymm (basicClosedSet_anti (Subsemiring.subset_preorderingClosure G))
    fun x hx ↦ ?_
  let Sx : Subsemiring (MvPolynomial σ R) := (Subsemiring.nonneg R).comap (eval x)
  exact (Subsemiring.preorderingClosure_le_iff (S := Sx)).mpr
    ⟨fun _ hf ↦ isSumSq_eval_nonneg (Subsemiring.mem_sumSq.mp hf) x, hx⟩

/-- Over a topological commutative ring with order-closed topology, every basic closed
semialgebraic locus is closed in the product topology on `σ → R`. -/
theorem isClosed_basicClosedSet [CommRing R] [Preorder R] [TopologicalSpace R]
    [IsTopologicalRing R] [OrderClosedTopology R] (S : Set (MvPolynomial σ R)) :
    IsClosed (basicClosedSet S) := by
  rw [show basicClosedSet S = ⋂ f ∈ S, {x : σ → R | 0 ≤ eval x f} by ext; simp]
  exact isClosed_biInter fun f _ ↦ isClosed_le continuous_const (continuous_eval f)

end BasicClosedSet

end MvPolynomial

namespace Subsemiring

section VariableBounded

variable {σ : Type*}

/-- A subsemiring `P` of `MvPolynomial σ ℝ` is *variable-bounded* if each coordinate variable
`X i` is bounded above and below in `P` by a natural number. -/
def IsVariableBounded (P : Subsemiring (MvPolynomial σ ℝ)) : Prop :=
  ∀ i : σ, ∃ N : ℕ, (N : MvPolynomial σ ℝ) - X i ∈ P ∧ (N : MvPolynomial σ ℝ) + X i ∈ P

/-- Explicit definitional formula for `Subsemiring.IsVariableBounded`. -/
theorem isVariableBounded_def (P : Subsemiring (MvPolynomial σ ℝ)) :
    P.IsVariableBounded =
      ∀ i : σ, ∃ N : ℕ, (N : MvPolynomial σ ℝ) - X i ∈ P ∧ (N : MvPolynomial σ ℝ) + X i ∈ P := rfl

/-- Characterization of `Subsemiring.IsVariableBounded`. -/
@[simp, grind =] theorem isVariableBounded_iff {P : Subsemiring (MvPolynomial σ ℝ)} :
    P.IsVariableBounded ↔
      ∀ i : σ, ∃ N : ℕ, (N : MvPolynomial σ ℝ) - X i ∈ P ∧ (N : MvPolynomial σ ℝ) + X i ∈ P :=
  Iff.rfl

/-- Variable-boundedness is monotone with respect to subsemiring inclusion. -/
theorem IsVariableBounded.mono {P Q : Subsemiring (MvPolynomial σ ℝ)} (hP : P.IsVariableBounded)
    (hPQ : P ≤ Q) : Q.IsVariableBounded :=
  fun i ↦ let ⟨N, h1, h2⟩ := hP i; ⟨N, hPQ h1, hPQ h2⟩

/-- Non-vacuity witness: the pointwise evaluation ordering `(Subsemiring.nonneg ℝ).comap (eval x)`
is variable-bounded on `MvPolynomial σ ℝ`. -/
theorem isVariableBounded_comap_eval_nonneg (x : σ → ℝ) :
    ((Subsemiring.nonneg ℝ).comap (eval x)).IsVariableBounded := fun i ↦
  ⟨⌈|x i|⌉₊,
    by change 0 ≤ eval x _; simp; linarith [Nat.le_ceil |x i|, le_abs_self (x i)],
    by change 0 ≤ eval x _; simp; linarith [Nat.le_ceil |x i|, neg_le_abs (x i)]⟩

/-- Non-tautology witness: on a nonempty variable set `σ`, `Subsemiring.sumSq (MvPolynomial σ ℝ)`
is not variable-bounded. -/
theorem not_isVariableBounded_sumSq [Nonempty σ] :
    ¬ (Subsemiring.sumSq (MvPolynomial σ ℝ)).IsVariableBounded := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  intro hb; obtain ⟨N, hN, -⟩ := hb i₀
  have hge := MvPolynomial.isSumSq_eval_nonneg (Subsemiring.mem_sumSq.mp hN) (fun _ ↦ (N : ℝ) + 1)
  simp only [map_sub, map_natCast, eval_X] at hge; linarith

private lemma C_mem_of_nonneg {P : Subsemiring (MvPolynomial σ ℝ)} (hP : P.IsPreordering)
    {r : ℝ} (hr : 0 ≤ r) : C r ∈ P :=
  (show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 by rw [← map_pow, Real.sq_sqrt hr]) ▸
    hP.pow_two_mem _

private lemma neg_C_notMem_of_pos {P : Subsemiring (MvPolynomial σ ℝ)} (hP : P.IsPreordering)
    {r : ℝ} (hr : 0 < r) : -C r ∉ P := fun hmem ↦
  hP.neg_one_notMem ((show (-1 : MvPolynomial σ ℝ) = C r⁻¹ * -C r by
    rw [mul_neg, ← map_mul, inv_mul_cancel₀ hr.ne', map_one]) ▸
      P.mul_mem (C_mem_of_nonneg hP (inv_nonneg.mpr hr.le)) hmem)

/-- Lower Dedekind-cut set `{r : ℝ | X i - C r ∈ P}` associated to `P` at coordinate `i`. -/
def dedekindCutSet (P : Subsemiring (MvPolynomial σ ℝ)) (i : σ) : Set ℝ :=
  {r : ℝ | X i - C r ∈ P}

/-- Explicit definitional formula for `Subsemiring.dedekindCutSet`. -/
theorem dedekindCutSet_def (P : Subsemiring (MvPolynomial σ ℝ)) (i : σ) :
    P.dedekindCutSet i = {r : ℝ | X i - C r ∈ P} := rfl

/-- Membership characterization of `Subsemiring.dedekindCutSet`. -/
@[simp, grind =] theorem mem_dedekindCutSet_iff {P : Subsemiring (MvPolynomial σ ℝ)} {i : σ}
    {r : ℝ} : r ∈ P.dedekindCutSet i ↔ X i - C r ∈ P := Iff.rfl

/-- Canonical Dedekind-cut evaluation point `ξ i = sSup {r : ℝ | X i - C r ∈ P}` of `P`. -/
noncomputable def dedekindCutPoint (P : Subsemiring (MvPolynomial σ ℝ)) (i : σ) : ℝ :=
  sSup (P.dedekindCutSet i)

/-- Explicit definitional formula for `Subsemiring.dedekindCutPoint`. -/
theorem dedekindCutPoint_def (P : Subsemiring (MvPolynomial σ ℝ)) :
    P.dedekindCutPoint = fun i ↦ sSup (P.dedekindCutSet i) := rfl

/-- Evaluation formula for `Subsemiring.dedekindCutPoint` at coordinate `i`. -/
@[simp, grind =] theorem dedekindCutPoint_apply (P : Subsemiring (MvPolynomial σ ℝ)) (i : σ) :
    P.dedekindCutPoint i = sSup (P.dedekindCutSet i) := rfl

/-- For a variable-bounded preordering `P`, each Dedekind-cut set `P.dedekindCutSet i` is nonempty
and bounded above in `ℝ`. -/
theorem dedekindCutSet_nonempty_and_bddAbove {P : Subsemiring (MvPolynomial σ ℝ)}
    (hP : P.IsPreordering) (hb : P.IsVariableBounded) (i : σ) :
    (P.dedekindCutSet i).Nonempty ∧ BddAbove (P.dedekindCutSet i) := by
  obtain ⟨N, hsub, hadd⟩ := hb i
  refine ⟨⟨-(N : ℝ), ?_⟩, ⟨(N : ℝ), fun r hr ↦ ?_⟩⟩
  · rw [mem_dedekindCutSet_iff, map_neg, map_natCast, sub_neg_eq_add, add_comm]
    exact hadd
  by_contra! hgt
  exact neg_C_notMem_of_pos hP (sub_pos.mpr hgt)
    ((show (-C (r - (N : ℝ)) : MvPolynomial σ ℝ) = ((N : MvPolynomial σ ℝ) - X i) + (X i - C r) by
      rw [map_sub, map_natCast]; ring) ▸ P.add_mem hsub hr)

private def infinitesimalIdeal {P : Subsemiring (MvPolynomial σ ℝ)} (hP : P.IsPreordering)
    (hb : P.IsVariableBounded) : Ideal (MvPolynomial σ ℝ) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → C ε - f ∈ P ∧ C ε + f ∈ P}
  zero_mem' _ hε := ⟨by simpa using C_mem_of_nonneg hP hε.le,
    by simpa using C_mem_of_nonneg hP hε.le⟩
  add_mem' {f g} hf hg ε hε := by
    have hc : (C ε : MvPolynomial σ ℝ) = C (ε / 2) + C (ε / 2) := by rw [← map_add, add_halves]
    exact ⟨(show C ε - (f + g) = (C (ε / 2) - f) + (C (ε / 2) - g) by rw [hc]; ring) ▸
        P.add_mem (hf _ (half_pos hε)).1 (hg _ (half_pos hε)).1,
      (show C ε + (f + g) = (C (ε / 2) + f) + (C (ε / 2) + g) by rw [hc]; ring) ▸
        P.add_mem (hf _ (half_pos hε)).2 (hg _ (half_pos hε)).2⟩
  smul_mem' g {f} hf := by
    rw [Set.mem_ofPred_eq, smul_eq_mul]
    induction g using MvPolynomial.induction_on with
    | C r =>
      have hC_mul : ∀ (c : ℝ) {h : MvPolynomial σ ℝ},
          (∀ δ : ℝ, 0 < δ → C δ - h ∈ P ∧ C δ + h ∈ P) → ∀ ε : ℝ, 0 < ε → C ε + C c * h ∈ P := by
        intro c h hh ε hε
        rcases lt_trichotomy c 0 with hc | rfl | hc
        · have hnc : 0 < -c := neg_pos.mpr hc
          exact (show C ε + C c * h = C (-c) * (C (ε / -c) - h) by
            rw [mul_sub, ← map_mul, mul_div_cancel₀ ε hnc.ne', map_neg, neg_mul]; ring) ▸
            P.mul_mem (C_mem_of_nonneg hP hnc.le) (hh _ (div_pos hε hnc)).1
        · simpa using C_mem_of_nonneg hP hε.le
        · exact (show C ε + C c * h = C c * (C (ε / c) + h) by
            rw [mul_add, ← map_mul, mul_div_cancel₀ ε hc.ne']) ▸
            P.mul_mem (C_mem_of_nonneg hP hc.le) (hh _ (div_pos hε hc)).2
      exact fun ε hε ↦ ⟨by simpa [sub_eq_add_neg] using hC_mul (-r) hf ε hε, hC_mul r hf ε hε⟩
    | add p q ihp ihq =>
      intro ε hε
      have hc : (C ε : MvPolynomial σ ℝ) = C (ε / 2) + C (ε / 2) := by rw [← map_add, add_halves]
      rw [add_mul]
      exact ⟨(show C ε - (p * f + q * f) = (C (ε / 2) - p * f) + (C (ε / 2) - q * f) by
          rw [hc]; ring) ▸ P.add_mem (ihp _ (half_pos hε)).1 (ihq _ (half_pos hε)).1,
        (show C ε + (p * f + q * f) = (C (ε / 2) + p * f) + (C (ε / 2) + q * f) by
          rw [hc]; ring) ▸ P.add_mem (ihp _ (half_pos hε)).2 (ihq _ (half_pos hε)).2⟩
    | mul_X p i ihp =>
      have hX_mul : ∀ {h : MvPolynomial σ ℝ},
          (∀ δ : ℝ, 0 < δ → C δ - h ∈ P ∧ C δ + h ∈ P) → ∀ ε : ℝ, 0 < ε → C ε + h * X i ∈ P := by
        intro h hh ε hε
        obtain ⟨N, hsub, hadd⟩ := hb i
        let M : ℝ := (N : ℝ) + 1
        have hM_pos : 0 < M := by positivity
        have hM_sub : C M - X i ∈ P :=
          (show C M - (X i : MvPolynomial σ ℝ) = ((N : MvPolynomial σ ℝ) - X i) + 1 by
            dsimp [M]; rw [map_add, map_natCast, map_one]; ring) ▸ P.add_mem hsub P.one_mem
        have hM_add : C M + X i ∈ P :=
          (show C M + (X i : MvPolynomial σ ℝ) = ((N : MvPolynomial σ ℝ) + X i) + 1 by
            dsimp [M]; rw [map_add, map_natCast, map_one]; ring) ▸ P.add_mem hadd P.one_mem
        have hrew : C ε + h * X i =
            C (2⁻¹ : ℝ) * ((C (ε / M) + h) * (C M + X i) + (C (ε / M) - h) * (C M - X i)) := by
          have hc : (C (ε / M) : MvPolynomial σ ℝ) * C M = C ε := by
            rw [← map_mul, div_mul_cancel₀ ε hM_pos.ne']
          have h2 : (C (2⁻¹ : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
            rw [← map_ofNat C 2, ← map_mul]; norm_num
          calc C ε + h * X i = (C (ε / M) * C M + h * X i) * (C (2⁻¹ : ℝ) * 2) := by
                rw [hc, h2, mul_one]
            _ = _ := by ring
        exact hrew ▸ P.mul_mem (C_mem_of_nonneg hP (by positivity))
          (P.add_mem (P.mul_mem (hh _ (div_pos hε hM_pos)).2 hM_add)
            (P.mul_mem (hh _ (div_pos hε hM_pos)).1 hM_sub))
      intro ε hε; rw [show p * X i * f = p * f * X i by ring]
      have hneg : ∀ δ : ℝ, 0 < δ → C δ - -(p * f) ∈ P ∧ C δ + -(p * f) ∈ P :=
        fun δ hδ ↦ ⟨by simpa using (ihp δ hδ).2, by simpa [sub_eq_add_neg] using (ihp δ hδ).1⟩
      exact ⟨by simpa [sub_eq_add_neg] using hX_mul hneg ε hε, hX_mul ihp ε hε⟩

/-- **Dedekind-Cut Approximation Theorem**: for a variable-bounded ring ordering `P` on
`MvPolynomial σ ℝ`, every polynomial `f` is `ε`-approximated in `P` by its evaluation at
`P.dedekindCutPoint`. -/
theorem C_eval_dedekindCutPoint_add_sub_mem {P : Subsemiring (MvPolynomial σ ℝ)}
    (hP : P.IsOrdering) (hb : P.IsVariableBounded) (f : MvPolynomial σ ℝ) {ε : ℝ} (hε : 0 < ε) :
    C (eval P.dedekindCutPoint f + ε) - f ∈ P ∧ f - C (eval P.dedekindCutPoint f - ε) ∈ P := by
  let I := infinitesimalIdeal hP.isPreordering hb
  let ξ := P.dedekindCutPoint
  have hX_mem : ∀ i : σ, X i - C (ξ i) ∈ I := fun i δ hδ ↦ by
    obtain ⟨hne, hbdd⟩ := dedekindCutSet_nonempty_and_bddAbove hP.isPreordering hb i
    refine ⟨?_, ?_⟩
    · have hnot : X i - C (ξ i + δ) ∉ P := fun hmem ↦ by
        linarith [le_csSup hbdd hmem, dedekindCutPoint_apply P i]
      exact (show C δ - (X i - C (ξ i)) = -(X i - C (ξ i + δ)) by rw [map_add]; ring) ▸
        (Subsemiring.isSpanning_def.mp hP.isSpanning _).resolve_left hnot
    · have hlt : ξ i - δ < sSup (P.dedekindCutSet i) := by rw [← dedekindCutPoint_apply]; linarith
      obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup hne hlt
      exact (show C δ + (X i - C (ξ i)) = (X i - C r) + C (r - (ξ i - δ)) by
        rw [map_sub, map_sub]; ring) ▸
        P.add_mem hr_mem (C_mem_of_nonneg hP.isPreordering (by linarith))
  have hf_mem : f - C (eval ξ f) ∈ I := by
    induction f using MvPolynomial.induction_on with
    | C r => simp [I]
    | add p q ihp ihq =>
      exact (show p + q - C (eval ξ (p + q)) = (p - C (eval ξ p)) + (q - C (eval ξ q)) by
        rw [map_add, map_add]; ring) ▸ I.add_mem ihp ihq
    | mul_X p i ihp =>
      exact (show p * X i - C (eval ξ (p * X i)) =
          X i * (p - C (eval ξ p)) + C (eval ξ p) * (X i - C (ξ i)) by
        rw [map_mul, eval_X, map_mul]; ring) ▸
        I.add_mem (I.mul_mem_left _ ihp) (I.mul_mem_left _ (hX_mem i))
  obtain ⟨h1, h2⟩ := hf_mem ε hε
  exact ⟨(show C (eval ξ f + ε) - f = C ε - (f - C (eval ξ f)) by rw [map_add]; ring) ▸ h1,
    (show f - C (eval ξ f - ε) = C ε + (f - C (eval ξ f)) by rw [map_sub]; ring) ▸ h2⟩

/-- For every variable-bounded ring ordering `P` on `MvPolynomial σ ℝ`, its Dedekind-cut point
`P.dedekindCutPoint` belongs to `MvPolynomial.basicClosedSet (P : Set _)`. -/
theorem dedekindCutPoint_mem_basicClosedSet {P : Subsemiring (MvPolynomial σ ℝ)}
    (hP : P.IsOrdering) (hb : P.IsVariableBounded) :
    P.dedekindCutPoint ∈ basicClosedSet (P : Set (MvPolynomial σ ℝ)) := by
  rw [mem_basicClosedSet_iff]; intro f hf; by_contra! hlt
  let ε : ℝ := -eval P.dedekindCutPoint f / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hc : eval P.dedekindCutPoint f + ε = -ε := by dsimp [ε]; ring
  exact neg_C_notMem_of_pos hP.isPreordering hε
    ((show -C ε = (C (eval P.dedekindCutPoint f + ε) - f) + f by rw [hc, map_neg]; ring) ▸
      P.add_mem (C_eval_dedekindCutPoint_add_sub_mem hP hb f hε).1 hf)

/-- If `0 < eval P.dedekindCutPoint f` for a variable-bounded ring ordering `P`, then `f ∈ P` and
`-f ∉ P`. -/
theorem mem_and_neg_notMem_of_eval_dedekindCutPoint_pos {P : Subsemiring (MvPolynomial σ ℝ)}
    (hP : P.IsOrdering) (hb : P.IsVariableBounded) {f : MvPolynomial σ ℝ}
    (hf : 0 < eval P.dedekindCutPoint f) : f ∈ P ∧ -f ∉ P := by
  have hnf : -f ∉ P := fun hnf ↦ by
    have hge := dedekindCutPoint_mem_basicClosedSet hP hb (-f) hnf; rw [map_neg] at hge; linarith
  exact ⟨(Subsemiring.isSpanning_def.mp hP.isSpanning f).resolve_right hnf, hnf⟩

/-- **Variable-Bounded Empty-Locus Positivstellensatz**: for a variable-bounded subsemiring `T`
of `MvPolynomial σ ℝ` containing all sums of squares, `basicClosedSet T = ∅` if and only if
`-1 ∈ T`. -/
theorem basicClosedSet_eq_empty_iff_neg_one_mem_of_isVariableBounded
    {T : Subsemiring (MvPolynomial σ ℝ)} (hT : .sumSq (MvPolynomial σ ℝ) ≤ T)
    (hb : T.IsVariableBounded) :
    basicClosedSet (T : Set (MvPolynomial σ ℝ)) = ∅ ↔ (-1 : MvPolynomial σ ℝ) ∈ T := by
  rw [← forall_not_isOrdering_iff_neg_one_mem hT]
  refine ⟨fun hemp P hTP hP ↦ ?_, fun hall ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · have hmem := basicClosedSet_anti hTP (dedekindCutPoint_mem_basicClosedSet hP (hb.mono hTP))
    rwa [hemp] at hmem
  · have h0 : (0 : ℝ) ≤ eval x (-1) :=
      hx (-1) ((forall_not_isOrdering_iff_neg_one_mem hT).mp hall)
    norm_num at h0

/-- **Variable-Bounded Strict Positivstellensatz**: for a variable-bounded subsemiring `T` of
`MvPolynomial σ ℝ` containing all sums of squares, if `0 < eval x f` on `basicClosedSet T`, then
`t₂ * f = 1 + t₁` for some `t₁, t₂ ∈ T`. -/
theorem exists_mul_eq_one_add_of_isVariableBounded {T : Subsemiring (MvPolynomial σ ℝ)}
    (hT : .sumSq (MvPolynomial σ ℝ) ≤ T) (hb : T.IsVariableBounded) {f : MvPolynomial σ ℝ}
    (hf : ∀ x ∈ basicClosedSet (T : Set (MvPolynomial σ ℝ)), 0 < eval x f) :
    ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₂ * f = 1 + t₁ := by
  rw [← forall_mem_and_notMem_supportIdeal_iff hT f]; intro P hP hTP
  have hξ := basicClosedSet_anti hTP (dedekindCutPoint_mem_basicClosedSet hP (hb.mono hTP))
  obtain ⟨hfP, hnfP⟩ := mem_and_neg_notMem_of_eval_dedekindCutPoint_pos hP (hb.mono hTP) (hf _ hξ)
  exact ⟨hfP, fun hs ↦ hnfP (Subsemiring.mem_support.mp
    ((Subsemiring.mem_supportIdeal hP.isSpanning).mp hs)).2⟩

end VariableBounded

end Subsemiring

namespace MvPolynomial

section ArtinLang

open Polynomial TauCeti TauCeti.SignDetermination

universe u

private lemma exists_eval_sign_eq_iff_tarskiQuery {K J : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Fintype J] [DecidableEq J]
    (Q : J → K[X]) (τ : J → SignType) :
    (∃ t : K, ∀ j : J, SignType.sign ((Q j).eval t) = τ j) ↔
      0 < (fullInverse J *ᵥ fun e ↦
          (tarskiQuery (sampleProduct Q) (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        0 < (fullInverse J *ᵥ fun e ↦
          (tarskiQuery (sampleProduct Q).derivative (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        (∀ j : J, SignType.sign (Q j).leadingCoeff = τ j) ∨
        (∀ j : J, SignType.sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hsign⟩ := exists_mem_signSamples_sign_eq Q x
    have hyτ : ∀ j : J, SignType.sign ((Q j).eval y) = τ j := fun j ↦ (hsign j).trans (hx j)
    rcases (mem_signSamples (sampleProduct Q) y).mp hy with hroot | hdroot | hbot | htop
    · left; rw [fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos]
      exact ⟨y, hroot, hyτ⟩
    · right; left; rw [fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos]
      exact ⟨y, hdroot, hyτ⟩
    · right; right; right
      obtain ⟨B, hB⟩ := List.exists_signs_atBot ((Finset.univ : Finset J).toList.map Q)
      let z : K := min y B - 1
      have hfree : ∀ w ∈ Set.Icc z y, (sampleProduct Q).eval w ≠ 0 := fun w hw hw0 ↦ by
        have hle := Finset.single_le_sum (fun r _ ↦ abs_nonneg r)
          (Multiset.mem_toFinset.mpr ((mem_roots (sampleProduct_ne_zero Q)).mpr hw0))
        exact (by rw [hbot]; linarith [neg_abs_le w] : y < w).not_ge hw.2
      intro j
      have hconst : SignType.sign ((Q j).eval z) = SignType.sign ((Q j).eval y) := by
        by_cases hj : Q j = 0
        · simp [hj]
        · exact (Q j).sign_eval_const (by dsimp [z]; linarith [min_le_left y B]) fun w hw hw0 ↦
            hfree w hw (eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hw0)
      exact (hB (Q j) (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩) z
        (by dsimp [z]; linarith [min_le_right y B])).symm.trans (hconst.trans (hyτ j))
    · right; right; left
      obtain ⟨B, hB⟩ := List.exists_signs_atTop ((Finset.univ : Finset J).toList.map Q)
      let z : K := max y B + 1
      have hfree : ∀ w ∈ Set.Icc y z, (sampleProduct Q).eval w ≠ 0 := fun w hw hw0 ↦ by
        have hle := Finset.single_le_sum (fun r _ ↦ abs_nonneg r)
          (Multiset.mem_toFinset.mpr ((mem_roots (sampleProduct_ne_zero Q)).mpr hw0))
        exact (by rw [htop]; linarith [le_abs_self w] : w < y).not_ge hw.1
      intro j
      have hconst : SignType.sign ((Q j).eval y) = SignType.sign ((Q j).eval z) := by
        by_cases hj : Q j = 0
        · simp [hj]
        · exact (Q j).sign_eval_const (by dsimp [z]; linarith [le_max_left y B]) fun w hw hw0 ↦
            hfree w hw (eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hw0)
      exact (hB (Q j) (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩) z
        (by dsimp [z]; linarith [le_max_right y B])).symm.trans (hconst.symm.trans (hyτ j))
  · rintro (hq | hdq | htop | hbot)
    · rw [fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos] at hq
      obtain ⟨t, _, ht⟩ := hq; exact ⟨t, ht⟩
    · rw [fullInverse_mulVec_tarskiQuery, Nat.cast_pos, Finset.signCount_pos] at hdq
      obtain ⟨t, _, ht⟩ := hdq; exact ⟨t, ht⟩
    · obtain ⟨B, hB⟩ := List.exists_signs_atTop ((Finset.univ : Finset J).toList.map Q)
      exact ⟨B + 1, fun j ↦ (hB (Q j) (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr
        (Finset.mem_univ j), rfl⟩) (B + 1) (lt_add_one B)).trans (htop j)⟩
    · obtain ⟨B, hB⟩ := List.exists_signs_atBot ((Finset.univ : Finset J).toList.map Q)
      exact ⟨B - 1, fun j ↦ (hB (Q j) (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr
        (Finset.mem_univ j), rfl⟩) (B - 1) (sub_one_lt B)).trans (hbot j)⟩

private abbrev SignRep (A : Type u) : Type u :=
  Σ m : ℕ, (Fin m → A) × ULift.{u} ((Fin m → SignType) → Prop)

private def SignRep.Holds {A : Type u} {K : Type*} [CommRing A] [Field K] [LinearOrder K]
    (r : SignRep A) (ψ : A →+* K) : Prop :=
  r.2.2.down fun i ↦ SignType.sign (ψ (r.2.1 i))

private def signRepConst (A : Type u) (p : Prop) : SignRep A :=
  ⟨0, Fin.elim0, ULift.up fun _ ↦ p⟩

@[simp] private lemma holds_signRepConst {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (p : Prop) (ψ : A →+* K) :
    (signRepConst A p).Holds ψ ↔ p := Iff.rfl

private def signRepNot {A : Type u} (r : SignRep A) : SignRep A :=
  ⟨r.1, r.2.1, ULift.up fun ε ↦ ¬ r.2.2.down ε⟩

@[simp] private lemma holds_signRepNot {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (r : SignRep A) (ψ : A →+* K) :
    (signRepNot r).Holds ψ ↔ ¬ r.Holds ψ := Iff.rfl

private def signRepAnd {A : Type u} (r₁ r₂ : SignRep A) : SignRep A :=
  ⟨r₁.1 + r₂.1, Fin.append r₁.2.1 r₂.2.1, ULift.up fun ε ↦
    r₁.2.2.down (fun i ↦ ε (Fin.castAdd r₂.1 i)) ∧ r₂.2.2.down (fun j ↦ ε (Fin.natAdd r₁.1 j))⟩

@[simp] private lemma holds_signRepAnd {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (r₁ r₂ : SignRep A) (ψ : A →+* K) :
    (signRepAnd r₁ r₂).Holds ψ ↔ r₁.Holds ψ ∧ r₂.Holds ψ := by
  simp only [SignRep.Holds, signRepAnd, Fin.append_left, Fin.append_right]

private def signRepOr {A : Type u} (r₁ r₂ : SignRep A) : SignRep A :=
  ⟨r₁.1 + r₂.1, Fin.append r₁.2.1 r₂.2.1, ULift.up fun ε ↦
    r₁.2.2.down (fun i ↦ ε (Fin.castAdd r₂.1 i)) ∨ r₂.2.2.down (fun j ↦ ε (Fin.natAdd r₁.1 j))⟩

@[simp] private lemma holds_signRepOr {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (r₁ r₂ : SignRep A) (ψ : A →+* K) :
    (signRepOr r₁ r₂).Holds ψ ↔ r₁.Holds ψ ∨ r₂.Holds ψ := by
  simp only [SignRep.Holds, signRepOr, Fin.append_left, Fin.append_right]

private def signRepListAll {A : Type u} : List (SignRep A) → SignRep A
  | [] => signRepConst A True
  | r :: rs => signRepAnd r (signRepListAll rs)

@[simp] private lemma holds_signRepListAll {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (rs : List (SignRep A)) (ψ : A →+* K) :
    (signRepListAll rs).Holds ψ ↔ ∀ r ∈ rs, r.Holds ψ := by
  induction rs with
  | nil => simp [signRepListAll]
  | cons r rs ih => simp [signRepListAll, ih]

private def signRepListAny {A : Type u} : List (SignRep A) → SignRep A
  | [] => signRepConst A False
  | r :: rs => signRepOr r (signRepListAny rs)

@[simp] private lemma holds_signRepListAny {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (rs : List (SignRep A)) (ψ : A →+* K) :
    (signRepListAny rs).Holds ψ ↔ ∃ r ∈ rs, r.Holds ψ := by
  induction rs with
  | nil => simp [signRepListAny]
  | cons r rs ih => simp [signRepListAny, ih]

private noncomputable def signRepAll {A : Type u} {ι : Type*} (S : Finset ι)
    (f : ι → SignRep A) : SignRep A := signRepListAll (S.toList.map f)

@[simp] private lemma holds_signRepAll {A : Type u} {ι K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (S : Finset ι) (f : ι → SignRep A) (ψ : A →+* K) :
    (signRepAll S f).Holds ψ ↔ ∀ i ∈ S, (f i).Holds ψ := by simp [signRepAll]

private noncomputable def signRepAny {A : Type u} {ι : Type*} (S : Finset ι)
    (f : ι → SignRep A) : SignRep A := signRepListAny (S.toList.map f)

@[simp] private lemma holds_signRepAny {A : Type u} {ι K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (S : Finset ι) (f : ι → SignRep A) (ψ : A →+* K) :
    (signRepAny S f).Holds ψ ↔ ∃ i ∈ S, (f i).Holds ψ := by simp [signRepAny]

private def signRepAtom {A : Type u} (a₀ : A) (ε : SignType) : SignRep A :=
  ⟨1, fun _ ↦ a₀, ULift.up fun s ↦ s 0 = ε⟩

@[simp] private lemma holds_signRepAtom {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (a₀ : A) (ε : SignType) (ψ : A →+* K) :
    (signRepAtom a₀ ε).Holds ψ ↔ SignType.sign (ψ a₀) = ε := Iff.rfl

private def signRepPmv {A : Type u} (l : List A) (c : ℤ) : SignRep A :=
  ⟨l.length, fun i ↦ l[i], ULift.up fun ε ↦ (List.ofFn ε).permanencesMinusVariations = c⟩

@[simp] private lemma holds_signRepPmv {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (l : List A) (c : ℤ) (ψ : A →+* K) :
    (signRepPmv l c).Holds ψ ↔ (l.map ψ).permanencesMinusVariations = c := by
  dsimp only [SignRep.Holds, signRepPmv]
  have heq : (l.map ψ).permanencesMinusVariations =
      (List.ofFn fun i : Fin l.length ↦ SignType.sign (ψ l[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map l _).symm
  rw [heq]

private noncomputable def signRepMapEqZero {A : Type u} [CommRing A] (P : A[X]) : SignRep A :=
  signRepAll (Finset.range (P.natDegree + 1)) fun i ↦ signRepAtom (P.coeff i) 0

@[simp] private lemma holds_signRepMapEqZero {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (P : A[X]) (ψ : A →+* K) :
    (signRepMapEqZero P).Holds ψ ↔ P.map ψ = 0 := by
  simp only [signRepMapEqZero, holds_signRepAll, holds_signRepAtom, AddMonoidAlgebra.ext_iff,
    Finsupp.ext_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simpa [Polynomial.coeff_map, sign_eq_zero_iff] using h i⟩
  by_cases hi : i < P.natDegree + 1
  · simpa [Polynomial.coeff_map, sign_eq_zero_iff] using h i (Finset.mem_range.mpr hi)
  · rw [Polynomial.coeff_map, coeff_eq_zero_of_natDegree_lt (by omega), map_zero, coeff_zero]

private noncomputable def signRepNatDegreeMapEq {A : Type u} [CommRing A] (P : A[X]) (d : ℕ) :
    SignRep A :=
  let degLe (k : ℕ) : SignRep A :=
    signRepAll ((Finset.range (P.natDegree + 1)).filter (k < ·)) fun i ↦ signRepAtom (P.coeff i) 0
  match d with
  | 0 => degLe 0
  | d + 1 => signRepAnd (degLe (d + 1)) (signRepNot (degLe d))

@[simp] private lemma holds_signRepNatDegreeMapEq {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (P : A[X]) (d : ℕ) (ψ : A →+* K) :
    (signRepNatDegreeMapEq P d).Holds ψ ↔ (P.map ψ).natDegree = d := by
  have hle (k : ℕ) :
      (signRepAll ((Finset.range (P.natDegree + 1)).filter (k < ·))
        (fun i ↦ signRepAtom (P.coeff i) 0)).Holds ψ ↔ (P.map ψ).natDegree ≤ k := by
    simp only [holds_signRepAll, holds_signRepAtom, natDegree_le_iff_coeff_eq_zero]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦
      by simpa [Polynomial.coeff_map, sign_eq_zero_iff] using h i (Finset.mem_filter.mp hi).2⟩
    by_cases hdeg : i < P.natDegree + 1
    · simpa [Polynomial.coeff_map, sign_eq_zero_iff] using
        h i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdeg, hi⟩)
    · rw [Polynomial.coeff_map, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  cases d with
  | zero => simpa [signRepNatDegreeMapEq] using (hle 0).trans Nat.le_zero
  | succ d => simp only [signRepNatDegreeMapEq, holds_signRepAnd, holds_signRepNot, hle]; omega

private noncomputable def signRepLeadingSign {A : Type u} [CommRing A] (P : A[X]) (ε : SignType)
    (atBot : Bool) : SignRep A :=
  signRepOr (signRepAnd (signRepMapEqZero P) (signRepConst A (ε = 0)))
    (signRepAny (Finset.range (P.natDegree + 1)) fun d ↦
      signRepAnd (signRepNot (signRepMapEqZero P))
        (signRepAnd (signRepNatDegreeMapEq P d)
          (signRepAtom (if atBot then P.coeff d * (-1) ^ d else P.coeff d) ε)))

private lemma holds_signRepLeadingSign_false {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (P : A[X]) (ε : SignType) (ψ : A →+* K) :
    (signRepLeadingSign P ε false).Holds ψ ↔ SignType.sign (P.map ψ).leadingCoeff = ε := by
  simp only [signRepLeadingSign, holds_signRepOr, holds_signRepAnd, holds_signRepMapEqZero,
    holds_signRepConst, holds_signRepAny, holds_signRepNot, holds_signRepNatDegreeMapEq,
    holds_signRepAtom, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : P.map ψ = 0
  · simp [h0, eq_comm]
  · simp only [h0, false_and, false_or, not_false_eq_true, true_and]
    refine ⟨?_, fun h ↦ ⟨(P.map ψ).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), rfl, ?_⟩⟩
    · rintro ⟨d, -, rfl, h⟩; rwa [leadingCoeff, Polynomial.coeff_map]
    · rwa [leadingCoeff, Polynomial.coeff_map] at h

private lemma holds_signRepLeadingSign_true {A : Type u} {K : Type*} [CommRing A] [Field K]
    [LinearOrder K] (P : A[X]) (ε : SignType) (ψ : A →+* K) :
    (signRepLeadingSign P ε true).Holds ψ ↔
      SignType.sign ((P.map ψ).leadingCoeff * (-1) ^ (P.map ψ).natDegree) = ε := by
  simp only [signRepLeadingSign, holds_signRepOr, holds_signRepAnd, holds_signRepMapEqZero,
    holds_signRepConst, holds_signRepAny, holds_signRepNot, holds_signRepNatDegreeMapEq,
    holds_signRepAtom, ↓reduceIte]
  by_cases h0 : P.map ψ = 0
  · simp [h0, eq_comm]
  · simp only [h0, false_and, false_or, not_false_eq_true, true_and]
    refine ⟨?_, fun h ↦ ⟨(P.map ψ).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), rfl, ?_⟩⟩
    · rintro ⟨d, -, rfl, h⟩; rw [leadingCoeff, Polynomial.coeff_map]
      simpa [map_mul, map_pow] using h
    · rw [leadingCoeff, Polynomial.coeff_map] at h; simpa [map_mul, map_pow] using h

private lemma tarskiQuery_map_eq_of_monic_iff {A K : Type*} [CommRing A] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (P Q : A[X]) (hP : P.Monic) (c : ℤ) (ψ : A →+* K) :
    tarskiQuery (P.map ψ) (Q.map ψ) = c ↔
      ∃ e ∈ Finset.range (((P.derivative * Q) %ₘ P).natDegree + 1),
        (((P.derivative * Q) %ₘ P).map ψ).natDegree = e ∧
        (((List.range (P.natDegree + 1)).reverse.map
          (signedPsc P (((P.derivative * Q) %ₘ P).reductum (e + 1)) P.natDegree e)).map
            ψ).permanencesMinusVariations = c := by
  let H : A[X] := (P.derivative * Q) %ₘ P
  have hH : H.map ψ = ((P.map ψ).derivative * Q.map ψ) % P.map ψ := by
    dsimp only [H]
    rw [map_modByMonic _ hP, modByMonic_eq_mod _ (hP.map ψ), Polynomial.map_mul, derivative_map]
  have hquery {e : ℕ} (he : (H.map ψ).natDegree = e) :
      tarskiQuery (P.map ψ) (Q.map ψ) =
        (((List.range (P.natDegree + 1)).reverse.map
          (signedPsc P (H.reductum (e + 1)) P.natDegree e)).map ψ).permanencesMinusVariations := by
    rw [tarskiQuery_eq_permanencesMinusVariations_signedPsc, hP.natDegree_map, ← hH, he]
    have hred := map_reductum_natDegree_map_add_one ψ H
    rw [he] at hred; rw [← hred]
    have hs : signedPsc (P.map ψ) ((H.reductum (e + 1)).map ψ) P.natDegree e =
        fun j ↦ ψ (signedPsc P (H.reductum (e + 1)) P.natDegree e j) :=
      _root_.funext fun _ ↦ signedPsc_map_map _ _ _ _ _ _
    rw [hs, List.map_map]; rfl
  refine ⟨fun hc ↦ ⟨(H.map ψ).natDegree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), rfl, hquery rfl ▸ hc⟩, ?_⟩
  rintro ⟨_, -, he, hc⟩
  exact (hquery he).trans hc

private lemma tarskiQuery_map_eq_integralNorm {A K : Type*} [CommRing A] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {P : A[X]} (Q : A[X]) {ψ : A →+* K} {d : ℕ}
    (hx : P.map ψ ≠ 0) (hd : (P.map ψ).natDegree = d) :
    tarskiQuery (P.map ψ) (Q.map ψ) =
      tarskiQuery ((P.reductum (d + 1)).integralNormalization.map ψ)
        ((Polynomial.C ((P.reductum (d + 1)).leadingCoeff ^ Q.natDegree) *
          Q.scaleRoots (P.reductum (d + 1)).leadingCoeff).map ψ) := by
  set a := (P.reductum (d + 1)).leadingCoeff
  have hmap : (P.reductum (d + 1)).map ψ = P.map ψ := by
    simpa only [hd] using map_reductum_natDegree_map_add_one ψ P
  have hdeg : ((P.reductum (d + 1)).map ψ).natDegree = (P.reductum (d + 1)).natDegree := by
    have h := natDegree_reductum_natDegree_map_add_one ψ P; rw [hd] at h; rw [h, hmap, hd]
  have hlc : (P.map ψ).leadingCoeff = ψ a := by
    simp only [← hmap, a, leadingCoeff, Polynomial.coeff_map, hdeg]
  have ha : ψ a ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr hx
  rw [← integralNormalization_map _ _ ha, hmap, tarskiQuery_integralNormalization fun z _ ↦ ?_]
  rw [hlc, Polynomial.eval_map, sign_eval₂_C_pow_mul_scaleRoots _ _ ha, Polynomial.eval_map]

private noncomputable def signRepTarskiQueryEq {A : Type u} [CommRing A]
    (P Q : A[X]) (c : ℤ) : SignRep A :=
  let monicRep (M N : A[X]) : SignRep A :=
    let H : A[X] := (M.derivative * N) %ₘ M
    signRepAny (Finset.range (H.natDegree + 1)) fun e ↦
      signRepAnd (signRepNatDegreeMapEq H e)
        (signRepPmv ((List.range (M.natDegree + 1)).reverse.map
          (signedPsc M (H.reductum (e + 1)) M.natDegree e)) c)
  signRepOr (signRepAnd (signRepMapEqZero P) (signRepConst A (c = 0)))
    (signRepAny (Finset.range (P.natDegree + 1)) fun d ↦
      let Rd := P.reductum (d + 1)
      let a₀ := Rd.leadingCoeff
      signRepAnd (signRepNot (signRepMapEqZero P))
        (signRepAnd (signRepNatDegreeMapEq P d)
          (monicRep Rd.integralNormalization (Polynomial.C (a₀ ^ Q.natDegree) * Q.scaleRoots a₀))))

private lemma holds_signRepTarskiQueryEq {A : Type u} {K : Type*} [CommRing A]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (P Q : A[X]) (c : ℤ) (ψ : A →+* K) :
    (signRepTarskiQueryEq P Q c).Holds ψ ↔ tarskiQuery (P.map ψ) (Q.map ψ) = c := by
  simp only [signRepTarskiQueryEq, holds_signRepOr, holds_signRepAnd, holds_signRepMapEqZero,
    holds_signRepConst, holds_signRepAny, holds_signRepNot, holds_signRepNatDegreeMapEq,
    holds_signRepPmv]
  by_cases hx : P.map ψ = 0
  · simp [hx, eq_comm]
  · simp only [hx, false_and, false_or, not_false_eq_true, true_and]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨d, -, rfl, hmon⟩
      set d := (P.map ψ).natDegree
      have hPd : P.reductum (d + 1) ≠ 0 := fun h0 ↦ hx (by
        rw [← map_reductum_natDegree_map_add_one, h0, Polynomial.map_zero])
      rw [tarskiQuery_map_eq_integralNorm Q hx rfl]
      exact (tarskiQuery_map_eq_of_monic_iff _ _ (monic_integralNormalization hPd) c ψ).mpr hmon
    · set d := (P.map ψ).natDegree
      have hPd : P.reductum (d + 1) ≠ 0 := fun h0 ↦ hx (by
        rw [← map_reductum_natDegree_map_add_one, h0, Polynomial.map_zero])
      refine ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le natDegree_map_le), rfl, ?_⟩
      rw [← tarskiQuery_map_eq_of_monic_iff _ _ (monic_integralNormalization hPd) c ψ,
        ← tarskiQuery_map_eq_integralNorm Q hx rfl]
      exact hc

private noncomputable def signRepTarskiQueryFamily {A : Type u} [CommRing A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : A[X]) (Q : ι → A[X])
    (Ψ : (ι → ℤ) → Prop) : SignRep A :=
  by
    classical
    let V := Finset.Icc (-(P.natDegree : ℤ)) (P.natDegree : ℤ)
    let W : Finset (ι → V) := Finset.univ.filter fun v ↦ Ψ fun i ↦ (v i : ℤ)
    exact signRepAny W fun v ↦
      signRepAll Finset.univ fun i ↦ signRepTarskiQueryEq P (Q i) (v i : ℤ)

private lemma holds_signRepTarskiQueryFamily {A : Type u} {K : Type*} [CommRing A]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : A[X]) (Q : ι → A[X]) (Ψ : (ι → ℤ) → Prop)
    (ψ : A →+* K) :
    (signRepTarskiQueryFamily P Q Ψ).Holds ψ ↔
      Ψ fun i ↦ tarskiQuery (P.map ψ) ((Q i).map ψ) := by
  classical
  simp only [signRepTarskiQueryFamily, holds_signRepAny, holds_signRepAll,
    holds_signRepTarskiQueryEq, Finset.mem_univ, forall_true_left]
  refine ⟨?_, fun hΨ ↦ ?_⟩
  · rintro ⟨v, hv, heq⟩
    have hv' : (fun i ↦ tarskiQuery (P.map ψ) ((Q i).map ψ)) = fun i ↦ (v i : ℤ) :=
      _root_.funext heq
    rw [hv']; exact (Finset.mem_filter.mp hv).2
  · have hmem (i : ι) : tarskiQuery (P.map ψ) ((Q i).map ψ) ∈
        Finset.Icc (-(P.natDegree : ℤ)) (P.natDegree : ℤ) := by
      have h := Polynomial.tarskiQuery_mem_Icc_natDegree (P.map ψ) ((Q i).map ψ)
      have hle : ((P.map ψ).natDegree : ℤ) ≤ P.natDegree := by exact_mod_cast natDegree_map_le
      exact Finset.mem_Icc.mpr ⟨by grind, by grind⟩
    exact ⟨fun i ↦ ⟨_, hmem i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΨ⟩, fun _ ↦ rfl⟩

private noncomputable def signRepExistsEvalSignEq {A : Type u} [CommRing A]
    {J : Type*} [Fintype J] [DecidableEq J] (P : J → A[X]) (τ : J → SignType) : SignRep A :=
  let Qprod : (J → Fin 3) → A[X] := fun e ↦ ∏ j : J, P j ^ (e j).val
  let posCond : ((J → Fin 3) → ℤ) → Prop := fun q ↦ 0 < (fullInverse J *ᵥ fun e ↦ (q e : ℚ)) τ
  signRepAny (Finset.univ : Finset (Finset J)) fun S ↦
    let B : A[X] := ∏ j ∈ S, P j
    signRepAnd (signRepAll S fun j ↦ signRepNot (signRepMapEqZero (P j)))
      (signRepAnd (signRepAll (Finset.univ \ S) fun j ↦ signRepMapEqZero (P j))
        (signRepOr (signRepTarskiQueryFamily B Qprod posCond)
          (signRepOr (signRepTarskiQueryFamily B.derivative Qprod posCond)
            (signRepOr (signRepAll Finset.univ fun j ↦ signRepLeadingSign (P j) (τ j) false)
              (signRepAll Finset.univ fun j ↦ signRepLeadingSign (P j) (τ j) true)))))

private lemma holds_signRepExistsEvalSignEq {A : Type u} {K : Type*} [CommRing A]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    {J : Type*} [Fintype J] [DecidableEq J] (P : J → A[X]) (τ : J → SignType) (ψ : A →+* K) :
    (signRepExistsEvalSignEq P τ).Holds ψ ↔
      ∃ t : K, ∀ j : J, SignType.sign (((P j).map ψ).eval t) = τ j := by
  classical
  simp only [signRepExistsEvalSignEq, holds_signRepAny, Finset.mem_univ, true_and,
    holds_signRepAnd, holds_signRepAll, holds_signRepNot, holds_signRepMapEqZero,
    holds_signRepOr, holds_signRepTarskiQueryFamily, holds_signRepLeadingSign_false,
    holds_signRepLeadingSign_true, forall_true_left]
  have hstratum (S : Finset J) (hS₁ : ∀ j ∈ S, (P j).map ψ ≠ 0)
      (hS₂ : ∀ j ∈ Finset.univ \ S, (P j).map ψ = 0) :
      (∃ t : K, ∀ j : J, SignType.sign (((P j).map ψ).eval t) = τ j) ↔
        0 < (fullInverse J *ᵥ fun e ↦
          (tarskiQuery ((∏ j ∈ S, P j).map ψ) ((∏ j : J, P j ^ (e j).val).map ψ) : ℚ)) τ ∨
        0 < (fullInverse J *ᵥ fun e ↦
          (tarskiQuery ((∏ j ∈ S, P j).derivative.map ψ)
            ((∏ j : J, P j ^ (e j).val).map ψ) : ℚ)) τ ∨
        (∀ j : J, SignType.sign ((P j).map ψ).leadingCoeff = τ j) ∨
        (∀ j : J,
          SignType.sign (((P j).map ψ).leadingCoeff * (-1) ^ ((P j).map ψ).natDegree) = τ j) := by
    have hS_iff : ∀ j : J, j ∈ S ↔ (P j).map ψ ≠ 0 := fun j ↦
      ⟨hS₁ j, fun hj ↦ by
        by_contra hnot
        exact hj (hS₂ j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩))⟩
    have hB : sampleProduct (fun j ↦ (P j).map ψ) = (∏ j ∈ S, P j).map ψ := by
      rw [sampleProduct_def, Polynomial.map_prod]
      exact Finset.prod_congr (by ext j; simp [hS_iff j]) fun _ _ ↦ rfl
    have hQ : ∀ e : J → Fin 3, (∏ j : J, (P j).map ψ ^ (e j).val) =
        (∏ j : J, P j ^ (e j).val).map ψ := fun _ ↦ by simp [Polynomial.map_prod]
    rw [exists_eval_sign_eq_iff_tarskiQuery, hB, ← derivative_map]; simp_rw [hQ]
  refine ⟨fun ⟨S, hS₁, hS₂, hbody⟩ ↦ (hstratum S hS₁ hS₂).mpr hbody, fun hex ↦ ?_⟩
  let S : Finset J := Finset.univ.filter fun j ↦ (P j).map ψ ≠ 0
  have hS₁ : ∀ j ∈ S, (P j).map ψ ≠ 0 := fun _ hj ↦ (Finset.mem_filter.mp hj).2
  have hS₂ : ∀ j ∈ Finset.univ \ S, (P j).map ψ = 0 := fun _ hj ↦ by
    simpa [S, Finset.mem_filter] using (Finset.mem_sdiff.mp hj).2
  exact ⟨S, hS₁, hS₂, (hstratum S hS₁ hS₂).mp hex⟩

private lemma eval_map_finSuccEquiv {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}
    (α : R →+* K) (t : K) (y : Fin n → K) (q : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv R n q).map (eval₂Hom α y)).eval t = eval₂ α (Fin.cons t y) q := by
  have heq : ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (eval₂Hom α y))).comp
      (finSuccEquiv R n).toRingHom = eval₂Hom α (Fin.cons t y) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [finSuccEquiv_apply]
    · intro i; cases i using Fin.cases <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  exact RingHom.congr_fun heq q

private theorem exists_sign_eval_fin_aux {R F : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] (φ : R →+* F) :
    ∀ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) R) (z : Fin n → F),
      ∃ x : Fin n → R,
        ∀ j : Fin m, SignType.sign (MvPolynomial.eval x (p j)) = SignType.sign (eval₂ φ z (p j))
  | 0, _, p, z => by
    refine ⟨Fin.elim0, fun j ↦ ?_⟩
    have hev : eval₂ φ z (p j) = φ (MvPolynomial.eval Fin.elim0 (p j)) := by
      induction p j using MvPolynomial.induction_on with
      | C c => simp
      | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X _ i _ => exact i.elim0
    rw [hev]; set r := MvPolynomial.eval Fin.elim0 (p j)
    rcases lt_trichotomy r 0 with hr | hr | hr
    · rw [sign_neg hr, sign_neg (by simpa using φ.strictMono_of_isRealClosed hr)]
    · simp [hr]
    · rw [sign_pos hr, sign_pos (by simpa using φ.strictMono_of_isRealClosed hr)]
  | n + 1, m, p, z => by
    let P : Fin m → (MvPolynomial (Fin n) R)[X] := fun j ↦ finSuccEquiv R n (p j)
    let τ : Fin m → SignType := fun j ↦ SignType.sign (eval₂ φ z (p j))
    let rep := signRepExistsEvalSignEq P τ
    have hexF : ∃ t : F, ∀ j : Fin m,
        SignType.sign (((P j).map (eval₂Hom φ (Fin.tail z))).eval t) = τ j :=
      ⟨z 0, fun j ↦ by dsimp only [P, τ]; rw [eval_map_finSuccEquiv, Fin.cons_self_tail]⟩
    have hΦF : rep.Holds (eval₂Hom φ (Fin.tail z)) :=
      (holds_signRepExistsEvalSignEq P τ (eval₂Hom φ (Fin.tail z))).mpr hexF
    obtain ⟨x₀, hx₀⟩ := exists_sign_eval_fin_aux φ n rep.1 rep.2.1 (Fin.tail z)
    have hΦR : rep.Holds (MvPolynomial.eval x₀) := by
      simpa only [SignRep.Holds, coe_eval₂Hom, hx₀] using hΦF
    obtain ⟨t₀, ht₀⟩ := (holds_signRepExistsEvalSignEq P τ (MvPolynomial.eval x₀)).mp hΦR
    refine ⟨Fin.cons t₀ x₀, fun j ↦ ?_⟩
    have hj := ht₀ j; dsimp only [P, τ] at hj
    have hevR := eval_map_finSuccEquiv (RingHom.id R) t₀ x₀ (p j)
    rw [MvPolynomial.eval₂_id] at hevR
    have hmap : eval₂Hom (RingHom.id R) x₀ = MvPolynomial.eval x₀ := by
      apply MvPolynomial.ringHom_ext <;> simp
    rw [hmap] at hevR
    rw [← hevR]; exact hj

/-- **Artin–Lang Multivariate Sign Transfer**: if `φ : R →+* F` is a homomorphism between ordered
real closed fields and a finite polynomial family `p : J → MvPolynomial σ R` (`[Finite σ]`)
realizes a sign vector at `z : σ → F`, then `p` already realizes the same sign vector at some
point `x : σ → R`. -/
theorem exists_sign_eval_eq_of_isRealClosed {R F σ J : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] [Finite σ] [Finite J] (φ : R →+* F) (p : J → MvPolynomial σ R) (z : σ → F) :
    ∃ x : σ → R,
      ∀ j : J, SignType.sign (MvPolynomial.eval x (p j)) = SignType.sign (eval₂ φ z (p j)) := by
  cases nonempty_fintype σ; cases nonempty_fintype J
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  obtain ⟨y, hy⟩ := exists_sign_eval_fin_aux φ (Fintype.card σ) (Fintype.card J)
    (fun k ↦ rename eσ (p (eJ.symm k))) (z ∘ eσ.symm)
  refine ⟨y ∘ eσ, fun j ↦ ?_⟩
  have hj := hy (eJ j)
  simp only [Equiv.symm_apply_apply, eval_rename, eval₂_rename] at hj
  have hz : (z ∘ eσ.symm) ∘ eσ = z := by ext s; simp
  rw [hz] at hj; exact hj

/-- **Artin–Lang Existential Transfer for Finite Sign Systems**: if `φ : R →+* F` is a homomorphism
of real closed fields and finite families `S_pos, S_zero, S_nonneg : Finset (MvPolynomial σ R)`
have a common solution in `σ → F`, then they already have a common solution in `σ → R`. -/
theorem exists_common_sign_solution_of_isRealClosed {R F σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] [Finite σ] (φ : R →+* F)
    (S_pos S_zero S_nonneg : Finset (MvPolynomial σ R))
    (hF : ∃ z : σ → F, (∀ f ∈ S_pos, 0 < eval₂ φ z f) ∧
      (∀ f ∈ S_zero, eval₂ φ z f = 0) ∧ (∀ f ∈ S_nonneg, 0 ≤ eval₂ φ z f)) :
    ∃ x : σ → R, (∀ f ∈ S_pos, 0 < MvPolynomial.eval x f) ∧
      (∀ f ∈ S_zero, MvPolynomial.eval x f = 0) ∧ (∀ f ∈ S_nonneg, 0 ≤ MvPolynomial.eval x f) := by
  classical
  obtain ⟨z, hpos, hzero, hnonneg⟩ := hF
  let U : Finset (MvPolynomial σ R) := S_pos ∪ S_zero ∪ S_nonneg
  obtain ⟨x, hx⟩ := exists_sign_eval_eq_of_isRealClosed φ (fun g : U ↦ g.val) z
  refine ⟨x, fun f hf ↦ ?_, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have hs := hx ⟨f, Finset.mem_union_left _ (Finset.mem_union_left _ hf)⟩
    rwa [sign_pos (hpos f hf), sign_eq_one_iff] at hs
  · have hs := hx ⟨f, Finset.mem_union_left _ (Finset.mem_union_right _ hf)⟩
    rwa [hzero f hf, sign_zero, sign_eq_zero_iff] at hs
  · have hs := hx ⟨f, Finset.mem_union_right _ hf⟩
    by_contra! hlt; rw [sign_neg hlt] at hs
    exact (sign_eq_neg_one_iff.mp hs.symm).not_ge (hnonneg f hf)

end ArtinLang

section KrivineStengle

private lemma ringHom_eq_eval₂_comp_C {σ R F : Type*} [CommRing R] [CommRing F]
    (ψ : MvPolynomial σ R →+* F) (p : MvPolynomial σ R) :
    ψ p = eval₂ (ψ.comp C) (fun i ↦ ψ (X i)) p := by
  have heq : ψ = eval₂Hom (ψ.comp C) (fun i ↦ ψ (X i)) := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact RingHom.congr_fun heq p

variable {σ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private lemma exists_mem_basicClosedSet_eval_ne_zero [Finite σ] {G : Set (MvPolynomial σ R)}
    (hG : G.Finite) {f : MvPolynomial σ R}
    (hnot : ∀ k : ℕ, -(f ^ (2 * k)) ∉ Subsemiring.preorderingClosure G) :
    ∃ x ∈ basicClosedSet G, eval x f ≠ 0 := by
  obtain ⟨F, field, order, hoF, hrF, ψ, hT, hf_ne⟩ :=
    Subsemiring.exists_realClosed_ringHom_of_forall_neg_even_pow_notMem
      (Subsemiring.sumSq_le_preorderingClosure G) hnot
  let _ : Field F := field; let _ : LinearOrder F := order
  have hf2_pos : 0 < eval₂ (ψ.comp C) (fun i ↦ ψ (X i)) (f ^ 2) := by
    rw [← ringHom_eq_eval₂_comp_C, map_pow]; exact pow_two_pos_of_ne_zero hf_ne
  obtain ⟨x, hpos, -, hnonneg⟩ := exists_common_sign_solution_of_isRealClosed (ψ.comp C)
    {f ^ 2} ∅ hG.toFinset ⟨fun i ↦ ψ (X i),
      fun g hg ↦ by simp only [Finset.mem_singleton] at hg; exact hg ▸ hf2_pos,
      by simp, fun g hg ↦ by
        rw [← ringHom_eq_eval₂_comp_C]
        exact hT g (Subsemiring.subset_preorderingClosure G (hG.mem_toFinset.mp hg))⟩
  refine ⟨x, fun g hg ↦ hnonneg g (hG.mem_toFinset.mpr hg), fun h0 ↦ ?_⟩
  have hsq_pos := hpos (f ^ 2) (Finset.mem_singleton_self _)
  rw [map_pow, h0, sq, zero_mul] at hsq_pos; exact lt_irrefl 0 hsq_pos

/-- **Multivariate Krivine–Stengle Preordering Vanishing Theorem**: for a finite polynomial set `G`
in finitely many variables over a real closed field `R`, `f` vanishes on `basicClosedSet G` if and
only if `-(f ^ (2 * k)) ∈ Subsemiring.preorderingClosure G` for some `k : ℕ`. -/
theorem forall_eval_eq_zero_on_basicClosedSet_iff [Finite σ] {G : Set (MvPolynomial σ R)}
    (hG : G.Finite) (f : MvPolynomial σ R) :
    (∀ x ∈ basicClosedSet G, eval x f = 0) ↔
      ∃ k : ℕ, -(f ^ (2 * k)) ∈ Subsemiring.preorderingClosure G := by
  refine ⟨fun hvan ↦ ?_, fun ⟨k, hk⟩ x hx ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨x, hxG, hxf⟩ := exists_mem_basicClosedSet_eval_ne_zero hG hnot
    exact hxf (hvan x hxG)
  · have hge : 0 ≤ eval x (-(f ^ (2 * k))) := (basicClosedSet_preorderingClosure G ▸ hx) _ hk
    rw [map_neg, map_pow, pow_mul] at hge
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Left.nonneg_neg_iff] at hge
      exact absurd hge (not_le_of_gt zero_lt_one)
    · have h0 : (eval x f ^ 2) ^ k = 0 :=
        le_antisymm (neg_nonneg.mp hge) (pow_nonneg (sq_nonneg _) k)
      exact pow_eq_zero_iff two_ne_zero |>.mp (pow_eq_zero_iff hk0 |>.mp h0)

/-- **Multivariate Krivine–Stengle Empty-Locus Positivstellensatz**: for a finite set `G` of
multivariate polynomials over a real closed field `R` (`[Finite σ]`), `basicClosedSet G = ∅` if
and only if `-1 ∈ Subsemiring.preorderingClosure G`. -/
theorem basicClosedSet_eq_empty_iff_neg_one_mem_preorderingClosure [Finite σ]
    {G : Set (MvPolynomial σ R)} (hG : G.Finite) :
    basicClosedSet G = ∅ ↔ (-1 : MvPolynomial σ R) ∈ Subsemiring.preorderingClosure G := by
  refine ⟨fun hemp ↦ ?_, fun hneg1 ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (forall_eval_eq_zero_on_basicClosedSet_iff hG 1).mp (by simp [hemp])
    simpa using hk
  · have hge : (0 : R) ≤ eval x (-1) := (basicClosedSet_preorderingClosure G ▸ hx) (-1) hneg1
    rw [map_neg, map_one, Left.nonneg_neg_iff] at hge
    exact not_le_of_gt zero_lt_one hge

/-- **Multivariate Krivine–Stengle Strict Positivstellensatz**: for a finite set `G` of
multivariate polynomials over a real closed field `R` (`[Finite σ]`), `0 < eval x f` for all
`x ∈ basicClosedSet G` if and only if `t₂ * f = 1 + t₁` for some
`t₁, t₂ ∈ Subsemiring.preorderingClosure G`. -/
theorem forall_eval_pos_on_basicClosedSet_iff [Finite σ] {G : Set (MvPolynomial σ R)}
    (hG : G.Finite) (f : MvPolynomial σ R) :
    (∀ x ∈ basicClosedSet G, 0 < eval x f) ↔
      ∃ t₁ ∈ Subsemiring.preorderingClosure G,
        ∃ t₂ ∈ Subsemiring.preorderingClosure G, t₂ * f = 1 + t₁ := by
  have heq_empty : (∀ x ∈ basicClosedSet G, 0 < eval x f) ↔ basicClosedSet (insert (-f) G) = ∅ := by
    rw [basicClosedSet_insert, eq_empty_iff_forall_notMem]
    simp only [mem_inter_iff, mem_ofPred_eq, map_neg, Left.nonneg_neg_iff, not_and]
    exact ⟨fun h x hxf hxG ↦ (h x hxG).not_ge hxf,
      fun h x hxG ↦ lt_of_not_ge fun hxf ↦ h x hxf hxG⟩
  rw [heq_empty, basicClosedSet_eq_empty_iff_neg_one_mem_preorderingClosure (hG.insert (-f)),
    ← Subsemiring.forall_not_isOrdering_iff_neg_one_mem
      (Subsemiring.sumSq_le_preorderingClosure (insert (-f) G)),
    ← Subsemiring.forall_mem_and_notMem_supportIdeal_iff
      (Subsemiring.sumSq_le_preorderingClosure G) f]
  refine ⟨fun hall P hP hGP ↦ ?_, fun hall P hle hP ↦ ?_⟩
  · have hG_sub : G ⊆ (P : Set _) := (Subsemiring.preorderingClosure_le_iff.mp hGP).2
    have hnf : -f ∉ P := fun hnf ↦ hall P
      (Subsemiring.preorderingClosure_le_iff.mpr ⟨hP.isPreordering.sumSq_le,
        Set.insert_subset hnf hG_sub⟩) hP
    exact ⟨(Subsemiring.isSpanning_def.mp hP.isSpanning f).resolve_right hnf,
      fun hs ↦ hnf (Subsemiring.mem_support.mp
        ((Subsemiring.mem_supportIdeal hP.isSpanning).mp hs)).2⟩
  · have hins : insert (-f) G ⊆ (P : Set _) := (Subsemiring.preorderingClosure_le_iff.mp hle).2
    have hGP : Subsemiring.preorderingClosure G ≤ P :=
      Subsemiring.preorderingClosure_le_iff.mpr ⟨hP.isPreordering.sumSq_le,
        (Set.subset_insert (-f) G).trans hins⟩
    obtain ⟨hfP, hnot⟩ := hall P hP hGP
    exact hnot ((Subsemiring.mem_supportIdeal hP.isSpanning).mpr
      (Subsemiring.mem_support.mpr ⟨hfP, hins (Set.mem_insert (-f) G)⟩))

/-- **Multivariate Krivine–Stengle Nonnegative Positivstellensatz**: for a finite set `G` of
multivariate polynomials over a real closed field `R` (`[Finite σ]`), `0 ≤ eval x f` for all
`x ∈ basicClosedSet G` if and only if `t₂ * f = f ^ (2 * k) + t₁` for some `k : ℕ` and
`t₁, t₂ ∈ Subsemiring.preorderingClosure G`. -/
theorem forall_eval_nonneg_on_basicClosedSet_iff [Finite σ] {G : Set (MvPolynomial σ R)}
    (hG : G.Finite) (f : MvPolynomial σ R) :
    (∀ x ∈ basicClosedSet G, 0 ≤ eval x f) ↔
      ∃ k : ℕ, ∃ t₁ ∈ Subsemiring.preorderingClosure G,
        ∃ t₂ ∈ Subsemiring.preorderingClosure G, t₂ * f = f ^ (2 * k) + t₁ := by
  have heq_van : (∀ x ∈ basicClosedSet G, 0 ≤ eval x f) ↔
      ∀ x ∈ basicClosedSet (insert (-f) G), eval x f = 0 := by
    simp only [basicClosedSet_insert, mem_inter_iff, mem_ofPred_eq, map_neg, Left.nonneg_neg_iff]
    exact ⟨fun h x ⟨hxf, hxG⟩ ↦ le_antisymm hxf (h x hxG),
      fun h x hxG ↦ le_of_not_gt fun hlt ↦ hlt.ne (h x ⟨hlt.le, hxG⟩)⟩
  rw [heq_van, forall_eval_eq_zero_on_basicClosedSet_iff (hG.insert (-f)) f,
    ← Subsemiring.forall_mem_supportIdeal_iff_exists_neg_even_pow_mem
      (Subsemiring.sumSq_le_preorderingClosure (insert (-f) G)) f,
    ← Subsemiring.forall_mem_of_isOrdering_iff
      (Subsemiring.sumSq_le_preorderingClosure G) f]
  refine ⟨fun hall P hP hGP ↦ ?_, fun hall P hP hle ↦ ?_⟩
  · rcases Subsemiring.isSpanning_def.mp hP.isSpanning f with hf | hnf
    · exact hf
    · have hle : Subsemiring.preorderingClosure (insert (-f) G) ≤ P :=
        Subsemiring.preorderingClosure_le_iff.mpr
          ⟨hP.isPreordering.sumSq_le,
            Set.insert_subset hnf (Subsemiring.preorderingClosure_le_iff.mp hGP).2⟩
      exact (Subsemiring.mem_support.mp
        ((Subsemiring.mem_supportIdeal hP.isSpanning).mp (hall P hP hle))).1
  · have hins : insert (-f) G ⊆ (P : Set _) := (Subsemiring.preorderingClosure_le_iff.mp hle).2
    have hGP : Subsemiring.preorderingClosure G ≤ P :=
      Subsemiring.preorderingClosure_le_iff.mpr ⟨hP.isPreordering.sumSq_le,
        (Set.subset_insert (-f) G).trans hins⟩
    exact (Subsemiring.mem_supportIdeal hP.isSpanning).mpr
      (Subsemiring.mem_support.mpr ⟨hall P hP hGP, hins (Set.mem_insert (-f) G)⟩)

/-- **Real Nullstellensatz** (`Dubois–Risler`): over any ordered real closed field `R` and finite
variable index type `σ`, the vanishing ideal of the zero locus `MvPolynomial.zeroLocus R I` of any
ideal `I : Ideal (MvPolynomial σ R)` equals `I.realRadical`. -/
theorem vanishingIdeal_zeroLocus_eq_realRadical [Finite σ] (I : Ideal (MvPolynomial σ R)) :
    vanishingIdeal R (zeroLocus R I) = I.realRadical := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB⟩ := IsNoetherian.noetherian I
    let G : Set (MvPolynomial σ R) := (B : Set _) ∪ (fun p ↦ -p) '' (B : Set _)
    have hG_fin : G.Finite := B.finite_toSet.union (B.finite_toSet.image _)
    have hB_ideal : Ideal.span (B : Set (MvPolynomial σ R)) = I := hB
    have hloc : zeroLocus R I = basicClosedSet G := by
      rw [← hB_ideal, zeroLocus_span]
      ext x
      simp only [Set.mem_ofPred_eq, mem_basicClosedSet_iff, G, mem_union, mem_image]
      refine ⟨fun h f hf ↦ ?_, fun h p hp ↦ ?_⟩
      · rcases hf with hfB | ⟨p, hpB, rfl⟩
        · have h0 : eval x f = 0 := by simpa [aeval_def, eval₂_id] using h f hfB
          simp [h0]
        · have h0 : eval x p = 0 := by simpa [aeval_def, eval₂_id] using h p hpB
          simp [h0]
      · have h1 := h p (Or.inl hp)
        have h2 : eval x p ≤ 0 := neg_nonneg.mp (by simpa using h (-p) (Or.inr ⟨p, hp, rfl⟩))
        simpa [aeval_def, eval₂_id] using le_antisymm h2 h1
    intro f hf
    rw [mem_vanishingIdeal_iff, hloc] at hf
    obtain ⟨k, hk⟩ := (forall_eval_eq_zero_on_basicClosedSet_iff hG_fin f).mp fun x hx ↦ by
      simpa [aeval_def, eval₂_id] using hf x hx
    let S_I : Subsemiring (MvPolynomial σ R) :=
      { carrier := {p | ∃ s : MvPolynomial σ R, IsSumSq s ∧ p - s ∈ I}
        zero_mem' := ⟨0, .zero, by simp⟩
        one_mem' := ⟨1, .one, by simp⟩
        add_mem' := fun {p q} ⟨s₁, hs₁, hp⟩ ⟨s₂, hs₂, hq⟩ ↦ ⟨s₁ + s₂, hs₁.add hs₂,
          (show p + q - (s₁ + s₂) = (p - s₁) + (q - s₂) by ring) ▸ I.add_mem hp hq⟩
        mul_mem' := fun {p q} ⟨s₁, hs₁, hp⟩ ⟨s₂, hs₂, hq⟩ ↦ ⟨s₁ * s₂, hs₁.mul hs₂,
          (show p * q - s₁ * s₂ = p * (q - s₂) + s₂ * (p - s₁) by ring) ▸
            I.add_mem (I.mul_mem_left p hq) (I.mul_mem_left s₂ hp)⟩ }
    have hle : Subsemiring.preorderingClosure G ≤ S_I := by
      rw [Subsemiring.preorderingClosure_le_iff]
      refine ⟨fun s hs ↦ ⟨s, Subsemiring.mem_sumSq.mp hs, by simp⟩, fun g hg ↦ ⟨0, .zero, ?_⟩⟩
      rw [sub_zero]
      rcases hg with hgB | ⟨p, hpB, rfl⟩
      · exact hB_ideal ▸ Ideal.subset_span hgB
      · exact I.neg_mem (hB_ideal ▸ Ideal.subset_span hpB)
    obtain ⟨s, hs, hmemI⟩ := hle hk
    exact Ideal.mem_realRadical_iff.mpr ⟨k, s, hs,
      (show f ^ (2 * k) + s = -(-(f ^ (2 * k)) - s) by ring) ▸ I.neg_mem hmemI⟩
  · rintro f ⟨m, s, hs, hmem⟩
    rw [mem_vanishingIdeal_iff]; intro x hx
    have h0 : eval x (f ^ (2 * m) + s) = 0 := by simpa [aeval_def, eval₂_id] using hx _ hmem
    have hs_nonneg : 0 ≤ eval x s := isSumSq_eval_nonneg hs x
    rw [map_add, map_pow, pow_mul] at h0
    suffices eval x f = 0 by simpa [aeval_def, eval₂_id] using this
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [pow_zero] at h0; linarith
    · have hpow0 : (eval x f ^ 2) ^ m = 0 :=
        le_antisymm (by linarith) (pow_nonneg (sq_nonneg _) m)
      exact pow_eq_zero_iff two_ne_zero |>.mp (pow_eq_zero_iff hm0 |>.mp hpow0)

/-- **Weak Real Nullstellensatz**: over an ordered real closed field `R` with `[Finite σ]`,
`zeroLocus R I = ∅` if and only if `1 + s ∈ I` for some sum of squares `s`. -/
theorem zeroLocus_eq_empty_iff_exists_isSumSq_one_add_mem [Finite σ]
    (I : Ideal (MvPolynomial σ R)) :
    zeroLocus R I = ∅ ↔ ∃ s : MvPolynomial σ R, IsSumSq s ∧ 1 + s ∈ I := by
  have heq : zeroLocus R I = ∅ ↔ (1 : MvPolynomial σ R) ∈ vanishingIdeal R (zeroLocus R I) := by
    rw [mem_vanishingIdeal_iff, eq_empty_iff_forall_notMem]; simp
  rw [heq, vanishingIdeal_zeroLocus_eq_realRadical, Ideal.mem_realRadical_iff]
  simp only [one_pow]
  exact ⟨fun ⟨_, s, hs, hI⟩ ↦ ⟨s, hs, hI⟩, fun ⟨s, hs, hI⟩ ↦ ⟨1, s, hs, hI⟩⟩

end KrivineStengle

end MvPolynomial
