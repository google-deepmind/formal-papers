module

public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.FieldTheory.SquareClassGroup.Basic
public import TauCeti.NumberTheory.LocalField.Squares
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Algebra.Field.Shrink
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.Transport.Predicates

/-!
# Leep--Wadsworth Prime Approximation Modulo Squares

Let $K$ be an algebraic number field with ring of integers $\mathcal{O}_K$, and let $S$ be a finite
set of nonzero prime ideals of $\mathcal{O}_K$. A foundational local-to-global step in the theory
of sums of squares and quadratic forms over global fields, due to Leep and Wadsworth
(Lemma 2.1 of D. B. Leep and A. R. Wadsworth, *The transfer ideal of quadratic forms and a
Hasse norm theorem mod squares*, Trans. Amer. Math. Soc. **315** (1989), 415--432; see also
their 1992 global square-sum applications), approximates any prescribed global unit $c \in K^\times$
(or any prescribed family of local square classes on $S$ and the real places of $K$) by a global
unit $b \in K^\times$ and a prime $\mathfrak{q} \notin S$ such that:

1. $\mathfrak{q} \notin S$;
2. $\mathrm{ord}_{\mathfrak{q}}(b) = 1$ (making $b$ a local uniformizer and nonsquare in
   $K_{\mathfrak{q}}$);
3. $\mathrm{ord}_{\mathfrak{p}}(b) = 0$ (and in particular is even) at every finite place
   $\mathfrak{p} \notin S \cup \{\mathfrak{q}\}$;
4. $b$ and $c$ have the same sign at every real infinite place of $K$;
5. $b / c$ lies in the deep unit filtration step $U(K_v, 2 v(2) + 1) \subseteq (K_v^\times)^2$ at
   every $v \in S$ (so $b$ and $c$ represent the same local square class at every $v \in S$).

We prove a strengthened quantitative version under standard Lean axioms at full universe
generality (`{K : Type*} [Field K] [NumberField K]`): the set of primes $\mathfrak{q} \notin S$
admitting such a witness $b \in K^\times$ contains a ray class of **strictly positive Dirichlet
density** $\delta = 1 / |\mathrm{Cl}_{\mathfrak{m}}(K)| > 0$ for the ray modulus
$\mathfrak{m} = \prod_{v \in S} \mathfrak{p}_v^{2 v(2) + 1} \cdot \infty_{\mathbb{R}}$.
Combining this single-element theorem with weak approximation in local square classes yields the
full multi-place family version for arbitrary local targets on $S$ and the real places of $K$,
together with streamlined `TauCeti.squareClass` and `TauCeti.IsUniformizer` interfaces.

## Main declarations

- `PaperLib.NumberField.IsLeepWadsworthSingleWitness`: single-unit Leep--Wadsworth witness
  predicate for $(S, c, \mathfrak{q}, b)$, with unfolding (`_def`,
  `isLeepWadsworthSingleWitness_iff`) and local square-class, sign, and uniformizer projections.
- `PaperLib.NumberField.IsLeepWadsworthFamilyWitness`: multi-place family witness predicate for
  prescribed local units on $S$ and the real places of $K$, bridged from single-unit witnesses via
  `PaperLib.NumberField.IsLeepWadsworthSingleWitness.toFamilyWitness`.
- `PaperLib.NumberField.isSquare_unitAtFinitePlace_of_valuation_sub_one_le`: sharp dyadic-depth
  congruence criterion `v(u - 1) ≤ exp(-(2 * dyadicLevel + 1))` implying unit valuation and local
  squareness in `(v.adicCompletion K)ˣ`.
- `PaperLib.NumberField.exists_positiveDensity_leepWadsworth_single`,
  `PaperLib.NumberField.infinite_leepWadsworth_single`,
  `PaperLib.NumberField.exists_leepWadsworth_single`: positive-Dirichlet-density, infinitude, and
  existence of Leep--Wadsworth primes for a single global unit $c \in K^\times$.
- `PaperLib.NumberField.exists_positiveDensity_leepWadsworth_family`,
  `PaperLib.NumberField.infinite_leepWadsworth_family`,
  `PaperLib.NumberField.exists_leepWadsworth_family`: positive-Dirichlet-density, infinitude, and
  existence of Leep--Wadsworth primes for arbitrary prescribed local square classes on $S$ and real
  places.
- `PaperLib.NumberField.exists_prime_and_unit_localSquare_sign_eq`,
  `PaperLib.NumberField.exists_prime_and_unit_isSquare_unitAtFinitePlace_sign_eq`,
  `PaperLib.NumberField.exists_prime_and_unit_squareClass_eq_of_mem`,
  `PaperLib.NumberField.exists_prime_and_unit_isUniformizer_and_squareClass_eq`: sharp
  $S \cup \{\mathfrak{q}\}$-singular local-square, `TauCeti.squareClass`, and
  `TauCeti.IsUniformizer` realization corollaries.
- `PaperLib.NumberField.exists_positiveDensity_leepWadsworth_rat_dyadic_neg_three`,
  `PaperLib.NumberField.isLeepWadsworthSingleWitness_rat_dyadic_neg_three_nineteen`: concrete
  non-vacuity and explicit witness checks over $K = \mathbb{Q}$ at the dyadic place $S = \{(2)\}$
  with $c = -3$ and $b = -19$ ($\mathfrak{q} = (19)$).

## References

* Przemysław Koprowski, *Solving sums of squares in global fields*, arXiv:2111.08558 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace

namespace PaperLib.NumberField

/-! ### Automatic residue-field finiteness for height-one primes of `𝓞 K` -/

/-- For every number field `K` and height-one prime `v` of `𝓞 K`, the residue field
`𝓞 K ⧸ v.asIdeal` is finite. -/
local instance instFiniteQuotientRingOfIntegersAsIdeal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-! ### Witness predicates and local square-class projections -/

section WitnessPredicates

variable {K : Type*} [Field K] [NumberField K]

/-- Single-unit Leep--Wadsworth witness predicate: for a finite set `S` of finite places of `K` and
a global unit `c : Kˣ`, a finite place `q` and a global unit `b : Kˣ` form a Leep--Wadsworth
witness when `q ∉ S`, `b` has normalized `q`-adic valuation `1`, `b` has even normalized valuation
at every finite place outside `insert q ↑S`, `b` and `c` have strictly positive product under every
real embedding of `K`, and `b / c` lies in the deep unit filtration step
`U(K_v, 2 * dyadicLevel K_v + 1)` at every `v ∈ S`. -/
@[expose]
def IsLeepWadsworthSingleWitness (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) : Prop :=
  q ∉ S ∧
    (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
    (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
      Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd)) ∧
    (∀ w : {w : InfinitePlace K // w.IsReal},
      0 < embedding_of_isReal w.property (b : K) * embedding_of_isReal w.property (c : K)) ∧
    ∀ v ∈ S, v.unitAtFinitePlace (b / c) ∈
      TauCeti.unitFiltration (v.adicCompletion K)
        (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1)

/-- Definitional expansion of `PaperLib.NumberField.IsLeepWadsworthSingleWitness`. -/
theorem isLeepWadsworthSingleWitness_def (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :
    IsLeepWadsworthSingleWitness S c q b =
      (q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          0 < embedding_of_isReal w.property (b : K) * embedding_of_isReal w.property (c : K)) ∧
        ∀ v ∈ S, v.unitAtFinitePlace (b / c) ∈
          TauCeti.unitFiltration (v.adicCompletion K)
            (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1)) :=
  rfl

@[grind =]
theorem isLeepWadsworthSingleWitness_iff {S : Finset (HeightOneSpectrum (𝓞 K))} {c : Kˣ}
    {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ} :
    IsLeepWadsworthSingleWitness S c q b ↔
      q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          0 < embedding_of_isReal w.property (b : K) * embedding_of_isReal w.property (c : K)) ∧
        ∀ v ∈ S, v.unitAtFinitePlace (b / c) ∈
          TauCeti.unitFiltration (v.adicCompletion K)
            (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1) :=
  Iff.rfl

private theorem squareClass_eq_of_isSquare_div {F : Type*} [Field F] {u v : Fˣ}
    (hsq : IsSquare (u / v)) :
    TauCeti.squareClass u = TauCeti.squareClass v := by
  have hmul : u = (u / v) * v := (div_mul_cancel u v).symm
  rw [hmul, TauCeti.squareClass_mul, (TauCeti.squareClass_eq_zero_iff _).mpr hsq, zero_add]

namespace IsLeepWadsworthSingleWitness

variable {S : Finset (HeightOneSpectrum (𝓞 K))} {c : Kˣ} {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ}

/-- The witness prime `q` lies outside `S`. -/
theorem notMem (h : IsLeepWadsworthSingleWitness S c q b) : q ∉ S :=
  h.1

/-- At the witness prime `q`, `b` has normalized valuation `1`. -/
theorem toAdd_normalizedValuation_eq_one (h : IsLeepWadsworthSingleWitness S c q b) :
    (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 :=
  h.2.1

/-- At every finite place `p` outside `insert q ↑S`, `b` has even normalized valuation. -/
theorem even_toAdd_normalizedValuation_of_notMem (h : IsLeepWadsworthSingleWitness S c q b)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K)))) :
    Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd) :=
  h.2.2.1 p hp

/-- At every finite place `p ≠ q` with `p ∉ S`, `b` has even normalized valuation. -/
theorem even_toAdd_normalizedValuation (h : IsLeepWadsworthSingleWitness S c q b)
    {p : HeightOneSpectrum (𝓞 K)} (hpq : p ≠ q) (hpS : p ∉ S) :
    Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd) :=
  h.even_toAdd_normalizedValuation_of_notMem (by simp [hpq, hpS])

/-- At every real infinite place `w`, the real embeddings of `b` and `c` have positive product. -/
theorem mul_embedding_pos (h : IsLeepWadsworthSingleWitness S c q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    0 < embedding_of_isReal w.property (b : K) * embedding_of_isReal w.property (c : K) :=
  h.2.2.2.1 w

/-- At every `v ∈ S`, the localized quotient `b / c` lies in the deep unit filtration step
`U(K_v, 2 * dyadicLevel K_v + 1)`. -/
theorem unitAtFinitePlace_div_mem_unitFiltration (h : IsLeepWadsworthSingleWitness S c q b)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    v.unitAtFinitePlace (b / c) ∈
      TauCeti.unitFiltration (v.adicCompletion K)
        (2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1) :=
  h.2.2.2.2 v hv

/-- At every real infinite place `w`, the ratio `unitAtRealPlace w b / unitAtRealPlace w c` is a
square in `ℝˣ`. -/
theorem isSquare_unitAtRealPlace_div (h : IsLeepWadsworthSingleWitness S c q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    IsSquare (TauCeti.unitAtRealPlace w b / TauCeti.unitAtRealPlace w c) := by
  rw [Units.isSquare_iff_pos, Units.val_div_eq_div_val, TauCeti.unitAtRealPlace_apply,
    TauCeti.unitAtRealPlace_apply]
  exact div_pos_iff.mpr ((mul_pos_iff.mp (h.mul_embedding_pos w)).imp id id)

/-- At every real infinite place `w`, `b` and `c` agree in `TauCeti.SquareClassGroup ℝ`. -/
theorem squareClass_unitAtRealPlace_eq (h : IsLeepWadsworthSingleWitness S c q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    TauCeti.squareClass (TauCeti.unitAtRealPlace w b) =
      TauCeti.squareClass (TauCeti.unitAtRealPlace w c) :=
  squareClass_eq_of_isSquare_div (h.isSquare_unitAtRealPlace_div w)

/-- At every real infinite place `w`, `b` and `c` have equal `Real.sign` under `w`. -/
theorem sign_embedding_eq (h : IsLeepWadsworthSingleWitness S c q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    Real.sign (embedding_of_isReal w.property (b : K)) =
      Real.sign (embedding_of_isReal w.property (c : K)) := by
  rcases mul_pos_iff.mp (h.mul_embedding_pos w) with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · rw [Real.sign_of_pos hb, Real.sign_of_pos hc]
  · rw [Real.sign_of_neg hb, Real.sign_of_neg hc]

/-- At every `v ∈ S`, the localized ratio `v.unitAtFinitePlace b / v.unitAtFinitePlace c` is a
square in `(v.adicCompletion K)ˣ`. -/
theorem isSquare_unitAtFinitePlace_div (h : IsLeepWadsworthSingleWitness S c q b)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) :
    IsSquare (v.unitAtFinitePlace b / v.unitAtFinitePlace c) := by
  rw [← map_div]
  exact Subgroup.mem_square.mp
    (TauCeti.unitFiltration_le_square two_ne_zero (h.unitAtFinitePlace_div_mem_unitFiltration hv))

/-- At every `v ∈ S`, `b` and `c` agree in `TauCeti.SquareClassGroup (v.adicCompletion K)`. -/
theorem squareClass_unitAtFinitePlace_eq (h : IsLeepWadsworthSingleWitness S c q b)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) :
    TauCeti.squareClass (v.unitAtFinitePlace b) = TauCeti.squareClass (v.unitAtFinitePlace c) :=
  squareClass_eq_of_isSquare_div (h.isSquare_unitAtFinitePlace_div v hv)

/-- At the witness prime `q`, `q.unitAtFinitePlace b` is a local uniformizer of
`q.adicCompletion K`. -/
theorem isUniformizer_unitAtFinitePlace_at (h : IsLeepWadsworthSingleWitness S c q b) :
    TauCeti.IsUniformizer (q.adicCompletion K) (q.unitAtFinitePlace b) :=
  (TauCeti.isUniformizer_def _).mpr
    (Multiplicative.toAdd.injective h.toAdd_normalizedValuation_eq_one)

/-- At the witness prime `q`, `q.unitAtFinitePlace b` is not a square in `(q.adicCompletion K)ˣ`
because it is a local uniformizer (normalized valuation `1`). -/
theorem not_isSquare_unitAtFinitePlace_at (h : IsLeepWadsworthSingleWitness S c q b) :
    ¬ IsSquare (q.unitAtFinitePlace b) :=
  TauCeti.not_isSquare_of_isUniformizer h.isUniformizer_unitAtFinitePlace_at

end IsLeepWadsworthSingleWitness

/-- Multi-place family Leep--Wadsworth witness predicate: for a finite set `S` of finite places of
`K`, prescribed local units `γFin` on `S`, and prescribed real units `γReal` at the real places of
`K`, a finite place `q` and global unit `b : Kˣ` form a family witness when `q ∉ S`, `b` has
normalized `q`-adic valuation `1`, `b` has even normalized valuation outside `insert q ↑S`,
`unitAtRealPlace w b / γReal w` is a square at every real place `w`, and
`v.1.unitAtFinitePlace b / γFin v` is a square for every `v : S`. -/
@[expose]
def IsLeepWadsworthFamilyWitness (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.val.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) : Prop :=
  q ∉ S ∧
    (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
    (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
      Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd)) ∧
    (∀ w : {w : InfinitePlace K // w.IsReal},
      IsSquare (TauCeti.unitAtRealPlace w b / γReal w)) ∧
    ∀ v : S, IsSquare (v.val.unitAtFinitePlace b / γFin v)

/-- Definitional expansion of `PaperLib.NumberField.IsLeepWadsworthFamilyWitness`. -/
theorem isLeepWadsworthFamilyWitness_def (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.val.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ)
    (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :
    IsLeepWadsworthFamilyWitness S γFin γReal q b =
      (q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          IsSquare (TauCeti.unitAtRealPlace w b / γReal w)) ∧
        ∀ v : S, IsSquare (v.val.unitAtFinitePlace b / γFin v)) :=
  rfl

@[grind =]
theorem isLeepWadsworthFamilyWitness_iff {S : Finset (HeightOneSpectrum (𝓞 K))}
    {γFin : ∀ v : S, (v.val.adicCompletion K)ˣ}
    {γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ}
    {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ} :
    IsLeepWadsworthFamilyWitness S γFin γReal q b ↔
      q ∉ S ∧
        (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 ∧
        (∀ p : HeightOneSpectrum (𝓞 K), p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) →
          Even ((TauCeti.normalizedValuation (p.adicCompletion K)
            (p.unitAtFinitePlace b)).toAdd)) ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          IsSquare (TauCeti.unitAtRealPlace w b / γReal w)) ∧
        ∀ v : S, IsSquare (v.val.unitAtFinitePlace b / γFin v) :=
  Iff.rfl

namespace IsLeepWadsworthFamilyWitness

variable {S : Finset (HeightOneSpectrum (𝓞 K))}
  {γFin : ∀ v : S, (v.val.adicCompletion K)ˣ}
  {γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ}
  {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ}

/-- The witness prime `q` lies outside `S`. -/
theorem notMem (h : IsLeepWadsworthFamilyWitness S γFin γReal q b) : q ∉ S :=
  h.1

/-- At the witness prime `q`, `b` has normalized valuation `1`. -/
theorem toAdd_normalizedValuation_eq_one
    (h : IsLeepWadsworthFamilyWitness S γFin γReal q b) :
    (TauCeti.normalizedValuation (q.adicCompletion K) (q.unitAtFinitePlace b)).toAdd = 1 :=
  h.2.1

/-- At every finite place `p` outside `insert q ↑S`, `b` has even normalized valuation. -/
theorem even_toAdd_normalizedValuation_of_notMem
    (h : IsLeepWadsworthFamilyWitness S γFin γReal q b)
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K)))) :
    Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd) :=
  h.2.2.1 p hp

/-- At every finite place `p ≠ q` with `p ∉ S`, `b` has even normalized valuation. -/
theorem even_toAdd_normalizedValuation
    (h : IsLeepWadsworthFamilyWitness S γFin γReal q b)
    {p : HeightOneSpectrum (𝓞 K)} (hpq : p ≠ q) (hpS : p ∉ S) :
    Even ((TauCeti.normalizedValuation (p.adicCompletion K) (p.unitAtFinitePlace b)).toAdd) :=
  h.even_toAdd_normalizedValuation_of_notMem (by simp [hpq, hpS])

/-- At every real infinite place `w`, `b` agrees with `γReal w` in `TauCeti.SquareClassGroup ℝ`. -/
theorem squareClass_unitAtRealPlace_eq
    (h : IsLeepWadsworthFamilyWitness S γFin γReal q b)
    (w : {w : InfinitePlace K // w.IsReal}) :
    TauCeti.squareClass (TauCeti.unitAtRealPlace w b) = TauCeti.squareClass (γReal w) :=
  squareClass_eq_of_isSquare_div (h.2.2.2.1 w)

/-- For every `v : S`, `b` agrees with `γFin v` in
`TauCeti.SquareClassGroup (v.1.adicCompletion K)`. -/
theorem squareClass_unitAtFinitePlace_eq
    (h : IsLeepWadsworthFamilyWitness S γFin γReal q b) (v : S) :
    TauCeti.squareClass (v.val.unitAtFinitePlace b) = TauCeti.squareClass (γFin v) :=
  squareClass_eq_of_isSquare_div (h.2.2.2.2 v)

/-- At the witness prime `q`, `q.unitAtFinitePlace b` is a local uniformizer of
`q.adicCompletion K`. -/
theorem isUniformizer_unitAtFinitePlace_at
    (h : IsLeepWadsworthFamilyWitness S γFin γReal q b) :
    TauCeti.IsUniformizer (q.adicCompletion K) (q.unitAtFinitePlace b) :=
  (TauCeti.isUniformizer_def _).mpr
    (Multiplicative.toAdd.injective h.toAdd_normalizedValuation_eq_one)

/-- At the witness prime `q`, `q.unitAtFinitePlace b` is not a square in `(q.adicCompletion K)ˣ`. -/
theorem not_isSquare_unitAtFinitePlace_at
    (h : IsLeepWadsworthFamilyWitness S γFin γReal q b) :
    ¬ IsSquare (q.unitAtFinitePlace b) :=
  TauCeti.not_isSquare_of_isUniformizer h.isUniformizer_unitAtFinitePlace_at

end IsLeepWadsworthFamilyWitness

/-- Combining a single-unit Leep--Wadsworth witness for `c` with square-class approximations of
`(γFin, γReal)` by `c` yields a multi-place family witness for `(γFin, γReal)`. -/
theorem IsLeepWadsworthSingleWitness.toFamilyWitness
    {S : Finset (HeightOneSpectrum (𝓞 K))} {c : Kˣ}
    {γFin : ∀ v : S, (v.val.adicCompletion K)ˣ}
    {γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ}
    {q : HeightOneSpectrum (𝓞 K)} {b : Kˣ}
    (hb : IsLeepWadsworthSingleWitness S c q b)
    (hcFin : ∀ v : S, IsSquare (v.val.unitAtFinitePlace c / γFin v))
    (hcReal : ∀ w : {w : InfinitePlace K // w.IsReal},
      IsSquare (TauCeti.unitAtRealPlace w c / γReal w)) :
    IsLeepWadsworthFamilyWitness S γFin γReal q b := by
  refine ⟨hb.notMem, hb.toAdd_normalizedValuation_eq_one,
    fun p hp ↦ hb.even_toAdd_normalizedValuation_of_notMem hp, fun w ↦ ?_, fun v ↦ ?_⟩
  · rw [← div_mul_div_cancel (TauCeti.unitAtRealPlace w b) (TauCeti.unitAtRealPlace w c) (γReal w)]
    exact (hb.isSquare_unitAtRealPlace_div w).mul (hcReal w)
  · rw [← div_mul_div_cancel (v.val.unitAtFinitePlace b) (v.val.unitAtFinitePlace c) (γFin v)]
    exact (hb.isSquare_unitAtFinitePlace_div v.val v.property).mul (hcFin v)

end WitnessPredicates

/-! ### Local dyadic-depth square criterion -/

section DyadicSquareCriterion

private theorem valued_algebraMap_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x := by
  rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply]

private theorem valuation_eq_one_of_valuation_sub_one_le_exp_neg_nat {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {x : K} {n : ℕ} (hn : 0 < n)
    (h : v.valuation K (x - 1) ≤ WithZero.exp (-(n : ℤ))) :
    v.valuation K x = 1 := by
  have hlt : v.valuation K (x - 1) < 1 :=
    h.trans_lt (WithZero.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (Int.natCast_pos.mpr hn)))
  have h1 : v.valuation K (1 + (x - 1)) = 1 := Valuation.map_one_add_of_lt (v.valuation K) hlt
  rwa [add_sub_cancel] at h1

/-- If a global unit `u ∈ Kˣ` satisfies `v(u - 1) ≤ exp(-(2 * dyadicLevel K_v + 1))` at a finite
place `v` of a number field `K`, then `u` has `v`-adic valuation `1` and maps to a square in the
local unit group `(v.adicCompletion K)ˣ`. -/
theorem isSquare_unitAtFinitePlace_of_valuation_sub_one_le {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ)
    (hu : v.valuation K ((u : K) - 1) ≤
      WithZero.exp
        (-((2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1 : ℕ) : ℤ))) :
    v.valuation K (u : K) = 1 ∧ IsSquare (v.unitAtFinitePlace u) := by
  set k : ℕ := 2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1
  have hu_val : v.valuation K (u : K) = 1 :=
    valuation_eq_one_of_valuation_sub_one_le_exp_neg_nat v (Nat.succ_pos _) hu
  refine ⟨hu_val, ?_⟩
  have hmem : v.unitAtFinitePlace u ∈ TauCeti.unitFiltration (v.adicCompletion K) k := by
    rw [v.mem_unitFiltration_adicCompletion_iff, v.valued_unitAtFinitePlace]
    refine ⟨hu_val, ?_⟩
    rw [v.unitAtFinitePlace_apply, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
      valued_algebraMap_adicCompletion]
    exact hu
  exact Subgroup.mem_square.mp (TauCeti.unitFiltration_le_square two_ne_zero hmem)

end DyadicSquareCriterion

/-! ### Private valuation, ray-class, and universe-transport helpers -/

section PrivateHelpers

/-- On `v.unitAtFinitePlace u`, the normalized valuation of `v.adicCompletion K` cast to `ℤᵐ⁰`
is the inverse of `v.valuation K u`. -/
private theorem coe_normalizedValuation_unitAtFinitePlace
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u) : ℤᵐ⁰) =
      (v.valuation K (u : K))⁻¹ := by
  rw [← TauCeti.normalizedValuationWithZero_coe, v.normalizedValuationWithZero_adicCompletion,
    v.valued_unitAtFinitePlace]

/-- Conversion from `v.valuation K (u : K) = exp (-n)` to `FractionalIdeal.count K v (u) = n`. -/
private theorem count_toPrincipalIdeal_of_valuation_eq_exp_neg {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) {n : ℤ}
    (hv : v.valuation K (u : K) = WithZero.exp (-n)) :
    FractionalIdeal.count K v
        (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K) = n := by
  rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, hv, WithZero.log_exp, neg_neg]

/-- Conversion from `FractionalIdeal.count K v (u) = n` to `v.valuation K (u : K) = exp (-n)`. -/
private theorem valuation_eq_exp_neg_of_count_toPrincipalIdeal {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) {n : ℤ}
    (hc : FractionalIdeal.count K v
      (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K) = n) :
    v.valuation K (u : K) = WithZero.exp (-n) := by
  have hne : v.valuation K (u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr u.ne_zero
  have hlog : WithZero.log (v.valuation K (u : K)) = -n := by
    have h := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K v u
    omega
  rw [← WithZero.exp_log hne, hlog]

/-- Nonvanishing of the additive normalized valuation of `v.unitAtFinitePlace u` is equivalent to
`v.valuation K u ≠ 1`. -/
private theorem toAdd_normalizedValuation_ne_zero_iff_valuation_ne_one
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u)).toAdd ≠ 0 ↔
      v.valuation K (u : K) ≠ 1 := by
  rw [ne_eq, ne_eq, toAdd_eq_zero, ← WithZero.coe_inj, WithZero.coe_one,
    coe_normalizedValuation_unitAtFinitePlace v u, inv_eq_one]

/-- From `v.valuation K (u : K) = exp (-1)`, deduce `(normalizedValuation _ (u)).toAdd = 1`. -/
private theorem toAdd_normalizedValuation_eq_one_of_valuation_eq_exp_neg_one
    {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {u : Kˣ}
    (hv : v.valuation K (u : K) = WithZero.exp (-1)) :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u)).toAdd = 1 := by
  have hexp :
      WithZero.exp (TauCeti.normalizedValuation (v.adicCompletion K)
          (v.unitAtFinitePlace u)).toAdd =
        WithZero.exp (1 : ℤ) := by
    rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd, coe_normalizedValuation_unitAtFinitePlace, hv,
      ← WithZero.exp_neg, neg_neg]
  exact WithZero.exp_injective hexp

/-- From `v.valuation K (u : K) = 1`, deduce `(normalizedValuation _ (u)).toAdd = 0`. -/
private theorem toAdd_normalizedValuation_eq_zero_of_valuation_eq_one
    {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {u : Kˣ}
    (hv : v.valuation K (u : K) = 1) :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u)).toAdd = 0 := by
  by_contra hne
  exact ((toAdd_normalizedValuation_ne_zero_iff_valuation_ne_one v u).mp hne) hv

private noncomputable def dyadicSquareDepth {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1

private theorem dyadicSquareDepth_pos {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 0 < dyadicSquareDepth v :=
  Nat.succ_pos _

private theorem count_prod_unitOfPrime_zpow {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq (HeightOneSpectrum R)]
    (F : Finset (HeightOneSpectrum R)) (f : HeightOneSpectrum R → ℤ) (w : HeightOneSpectrum R) :
    FractionalIdeal.count K w
      ((∏ v ∈ F, v.unitOfPrime K ^ f v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      if w ∈ F then f w else 0 := by
  induction F using Finset.induction_on with
  | empty => simp [FractionalIdeal.count_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul,
      FractionalIdeal.count_mul K w (Units.ne_zero _) (Units.ne_zero _),
      Units.val_zpow_eq_zpow_val, coe_unitOfPrime, FractionalIdeal.count_zpow, ih]
    by_cases hwa : w = a
    · subst hwa
      simp [ha, FractionalIdeal.count_self]
    · rw [FractionalIdeal.count_maximal_coprime K w (Ne.symm hwa)]
      simp [hwa]

/-- Unified `Type`-level ray-class theorem: yields a positive-Dirichlet-density set of primes `P`
whose members admit `S ∪ {q}`-singular witnesses `b : K₀ˣ` satisfying exact valuation `1` outside
`S ∪ {q}` and sharp dyadic-depth congruences on `S`. -/
private theorem exists_positiveDensity_leepWadsworth_singular_zero
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (S : Finset (HeightOneSpectrum (𝓞 K₀))) (c : K₀ˣ) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K₀))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : K₀ˣ,
        q ∉ S ∧
        (∀ w : {w : InfinitePlace K₀ // w.IsReal},
          0 < embedding_of_isReal w.property (b : K₀) * embedding_of_isReal w.property (c : K₀)) ∧
        (∀ v ∈ S,
          v.valuation K₀ (((b * c⁻¹ : K₀ˣ) : K₀) - 1) ≤
            WithZero.exp (-(dyadicSquareDepth v : ℤ))) ∧
        q.valuation K₀ (b : K₀) = WithZero.exp (-1) ∧
        ∀ r : HeightOneSpectrum (𝓞 K₀), r ∉ S → r ≠ q → r.valuation K₀ (b : K₀) = 1 := by
  classical
  -- Step 1: Build the ray-class modulus with finite part `∏_{v ∈ S} v^{2 v(2) + 1}` and all
  -- real places.
  let eExp : HeightOneSpectrum (𝓞 K₀) → ℕ := fun v ↦ if v ∈ S then dyadicSquareDepth v else 0
  let M : Ideal (𝓞 K₀) := ∏ v ∈ S, v.asIdeal ^ dyadicSquareDepth v
  have hM_ne_bot : M ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
      pow_ne_zero _ (by simpa only [Ideal.zero_eq_bot] using v.ne_bot)
  let 𝔪 : TauCeti.GlobalNumberFields.Modulus K₀ :=
    { finitePart := M
      finitePart_ne_bot := hM_ne_bot
      infinitePart := (Set.finite_univ (α := {w : InfinitePlace K₀ // w.IsReal})).toFinset }
  have hsupp_eExp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K₀) ↦
      v.asIdeal ^ eExp v) ⊆ (S : Set (HeightOneSpectrum (𝓞 K₀))) := by
    intro v hv
    by_contra hvS
    exact hv (by simp [eExp, Finset.mem_coe.not.mp hvS])
  have hfin_eExp : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K₀) ↦
      v.asIdeal ^ eExp v :=
    S.finite_toSet.subset hsupp_eExp
  have hM_eq_finprod : M = ∏ᶠ v : HeightOneSpectrum (𝓞 K₀), v.asIdeal ^ eExp v := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_eExp]
    exact Finset.prod_congr rfl fun v hv ↦ by simp [eExp, hv]
  have hexp_𝔪 (v : HeightOneSpectrum (𝓞 K₀)) : 𝔪.exponent v = eExp v := by
    rw [TauCeti.GlobalNumberFields.Modulus.exponent_def]
    change (Associates.mk v.asIdeal).count (Associates.mk M).factors = eExp v
    rw [hM_eq_finprod]
    exact Ideal.count_finprod_asIdeal_pow hfin_eExp v
  have hsupp_𝔪 : 𝔪.support = S := by
    ext v
    rw [TauCeti.GlobalNumberFields.Modulus.mem_support_iff_exponent_ne_zero, hexp_𝔪]
    by_cases hv : v ∈ S <;> simp [eExp, hv, (dyadicSquareDepth_pos v).ne']
  -- Step 2: Factor out the away-from-`S` prime-power part `I_away` of `(c)`, prime to `𝔪`.
  let P_c : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ := toPrincipalIdeal (𝓞 K₀) K₀ c
  let hfin_c := FractionalIdeal.hasFiniteMulSupport_zpow_count
    (P_c : FractionalIdeal (𝓞 K₀)⁰ K₀) fun v ↦ v.unitOfPrime K₀
  let T : Finset (HeightOneSpectrum (𝓞 K₀)) := hfin_c.toFinset \ S
  let I_away : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ :=
    ∏ v ∈ T, v.unitOfPrime K₀ ^ FractionalIdeal.count K₀ v (P_c : FractionalIdeal (𝓞 K₀)⁰ K₀)
  have hcount_away_mem (v : HeightOneSpectrum (𝓞 K₀)) (hv : v ∈ S) :
      FractionalIdeal.count K₀ v (I_away : FractionalIdeal (𝓞 K₀)⁰ K₀) = 0 := by
    rw [count_prod_unitOfPrime_zpow]
    simp [T, hv]
  have hcount_away_notMem (v : HeightOneSpectrum (𝓞 K₀)) (hv : v ∉ S) :
      FractionalIdeal.count K₀ v (I_away : FractionalIdeal (𝓞 K₀)⁰ K₀) =
        FractionalIdeal.count K₀ v (P_c : FractionalIdeal (𝓞 K₀)⁰ K₀) := by
    rw [count_prod_unitOfPrime_zpow]
    by_cases hv_fin : v ∈ hfin_c.toFinset
    · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨hv_fin, hv⟩
      simp [hvT]
    · have hvT : v ∉ T := fun h ↦ hv_fin (Finset.mem_sdiff.mp h).1
      rw [ite_eq_right fun h ↦ (hvT h).elim]
      have hzpow : v.unitOfPrime K₀ ^
          FractionalIdeal.count K₀ v (P_c : FractionalIdeal (𝓞 K₀)⁰ K₀) = 1 :=
        Function.notMem_mulSupport.mp fun h ↦ hv_fin (hfin_c.mem_toFinset.mpr h)
      have hcnt := congrArg (fun J : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ ↦
        FractionalIdeal.count K₀ v (J : FractionalIdeal (𝓞 K₀)⁰ K₀)) hzpow
      simpa [Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow, FractionalIdeal.count_self,
        FractionalIdeal.count_one] using hcnt.symm
  have hI_prime : I_away ∈ TauCeti.GlobalNumberFields.idealsPrimeTo 𝔪 := by
    rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff, hsupp_𝔪]
    exact hcount_away_mem
  let I_away' : TauCeti.GlobalNumberFields.idealsPrimeTo 𝔪 := ⟨I_away, hI_prime⟩
  -- Step 3: Select primes in the Frobenius set of `rayClassArtinEquiv 𝔪 (rayClassMk 𝔪 I_away')`
  -- outside `S` (positive Dirichlet density).
  let L := TauCeti.ClassFieldTheory.rayClassField 𝔪
  let σ : Gal(L/K₀) :=
    TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪 (TauCeti.GlobalNumberFields.rayClassMk 𝔪 I_away')
  let F : Set (HeightOneSpectrum (𝓞 K₀)) :=
    NumberField.Chebotarev.frobeniusPrimeSet K₀ L (ConjClasses.mk σ)
  let P₀ : Set (HeightOneSpectrum (𝓞 K₀)) := F \ (S : Set (HeightOneSpectrum (𝓞 K₀)))
  let δ : ℝ := 1 / (Nat.card Gal(L/K₀) : ℝ)
  have hF_dens : NumberField.Set.HasDirichletDensity F δ :=
    NumberField.Chebotarev.hasDirichletDensity_abelianFrobenius K₀ L
      (fun ρ τ ↦ mul_comm' ρ τ) σ
  have hsymm_fin : (symmDiff P₀ F).Finite := by
    refine S.finite_toSet.subset fun p hp ↦ ?_
    rcases hp with ⟨hpP, hpF⟩ | ⟨hpF, hpP⟩
    · exact False.elim (hpF hpP.1)
    · by_contra hpS
      exact hpP ⟨hpF, hpS⟩
  have hP₀_dens : NumberField.Set.HasDirichletDensity P₀ δ :=
    hF_dens.of_finite_symmDiff hsymm_fin
  have hcard_pos : 0 < Nat.card Gal(L/K₀) := by
    rw [IsGalois.card_aut_eq_finrank]
    exact Module.finrank_pos
  have hδ_pos : 0 < δ := by positivity
  refine ⟨P₀, δ, hδ_pos, hP₀_dens, fun q hq ↦ ?_⟩
  have hqF : q ∈ F := hq.1
  have hqS : q ∉ S := hq.2
  have hq_mem : q.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := by
    rw [TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo,
      TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff]
    refine ⟨q.ne_bot, fun v hv hdvd ↦ hqS ?_⟩
    have hv_eq : v = q := HeightOneSpectrum.ext
      (q.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hdvd)).symm
    rw [← hv_eq, ← hsupp_𝔪]
    exact hv
  let Q_int : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪 := ⟨q.asIdeal, hq_mem⟩
  have : (Q_int : Ideal (𝓞 K₀)).IsMaximal := q.isMaximal
  obtain ⟨hur, hartin⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hqF
  have hrec := TauCeti.ClassFieldTheory.rayClassArtinMap_idealClass
    (L := L) (TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField 𝔪) Q_int hur
  rw [← TauCeti.ClassFieldTheory.rayClassArtinEquiv_apply, hartin] at hrec
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hrec)
  have hσ_eq : TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪
      (TauCeti.GlobalNumberFields.idealClass 𝔪 Q_int) = σ := by
    rw [← hg, mul_comm' g, mul_inv_cancel_right]
  have hcl_q : TauCeti.GlobalNumberFields.idealClass 𝔪 Q_int =
      TauCeti.GlobalNumberFields.rayClassMk 𝔪 I_away' :=
    (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪).injective hσ_eq
  let Q_prime : TauCeti.GlobalNumberFields.idealsPrimeTo 𝔪 :=
    TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K₀ 𝔪.support Q_int
  have hQ_coe : (Q_prime : (FractionalIdeal (𝓞 K₀)⁰ K₀)ˣ) = q.unitOfPrime K₀ := by
    ext
    rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_unitOfPrime]
  rw [TauCeti.GlobalNumberFields.idealClass_apply] at hcl_q
  have hquot_one : TauCeti.GlobalNumberFields.rayClassMk 𝔪 (Q_prime * I_away'⁻¹) = 1 := by
    rw [map_mul, map_inv, hcl_q, mul_inv_cancel]
  obtain ⟨x, hx_congr, hx_prin⟩ :=
    TauCeti.GlobalNumberFields.mem_ray_iff.mp
      (TauCeti.GlobalNumberFields.rayClassMk_eq_one_iff.mp hquot_one)
  have hx_eq : toPrincipalIdeal (𝓞 K₀) K₀ x = q.unitOfPrime K₀ * I_away⁻¹ := by
    rw [hx_prin, Subgroup.coe_mul, Subgroup.coe_inv, hQ_coe]
  let b : K₀ˣ := c * x
  have hbc : b * c⁻¹ = x := by simp [b]
  have hcount_b (p : HeightOneSpectrum (𝓞 K₀)) :
      FractionalIdeal.count K₀ p
        (toPrincipalIdeal (𝓞 K₀) K₀ b : FractionalIdeal (𝓞 K₀)⁰ K₀) =
      FractionalIdeal.count K₀ p (P_c : FractionalIdeal (𝓞 K₀)⁰ K₀) +
        (FractionalIdeal.count K₀ p (q.unitOfPrime K₀ : FractionalIdeal (𝓞 K₀)⁰ K₀) -
          FractionalIdeal.count K₀ p (I_away : FractionalIdeal (𝓞 K₀)⁰ K₀)) := by
    have hprin_b : toPrincipalIdeal (𝓞 K₀) K₀ b = P_c * (q.unitOfPrime K₀ * I_away⁻¹) := by
      rw [show b = c * x from rfl, map_mul, hx_eq]
    rw [hprin_b, Units.val_mul,
      FractionalIdeal.count_mul K₀ p (Units.ne_zero _) (Units.ne_zero _),
      Units.val_mul,
      FractionalIdeal.count_mul K₀ p (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, sub_eq_add_neg]
  refine ⟨b, hqS, fun w ↦ ?_, fun v hv ↦ ?_, ?_, fun r hrS hrq ↦ ?_⟩
  · have hw_mem : w ∈ 𝔪.infinitePart := (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)
    have hx_pos : 0 < embedding_of_isReal w.property (x : K₀) := hx_congr.pos hw_mem
    let σ : K₀ →+* ℝ := embedding_of_isReal w.property
    have hc_ne : σ (c : K₀) ≠ 0 := (map_ne_zero σ).mpr c.ne_zero
    have hid : σ (b : K₀) * σ (c : K₀) = (σ (c : K₀)) ^ 2 * σ (x : K₀) := by
      simp only [b, Units.val_mul, map_mul]
      ring
    rw [hid]
    exact mul_pos (sq_pos_of_ne_zero hc_ne) hx_pos
  · have hv_dvd : v.asIdeal ∣ 𝔪.finitePart :=
      (TauCeti.GlobalNumberFields.Modulus.mem_support_iff 𝔪 v).mp (hsupp_𝔪.symm ▸ hv)
    have hexp_v : 𝔪.exponent v = dyadicSquareDepth v := by simp [hexp_𝔪, eExp, hv]
    rw [hbc, ← hexp_v]
    exact hx_congr.valuation_sub_one_le hv_dvd
  · have hcnt_q : FractionalIdeal.count K₀ q
        (toPrincipalIdeal (𝓞 K₀) K₀ b : FractionalIdeal (𝓞 K₀)⁰ K₀) = 1 := by
      rw [hcount_b q, coe_unitOfPrime, FractionalIdeal.count_self, hcount_away_notMem q hqS]
      ring
    exact valuation_eq_exp_neg_of_count_toPrincipalIdeal q b hcnt_q
  · have hcnt_r : FractionalIdeal.count K₀ r
        (toPrincipalIdeal (𝓞 K₀) K₀ b : FractionalIdeal (𝓞 K₀)⁰ K₀) = 0 := by
      rw [hcount_b r, coe_unitOfPrime, FractionalIdeal.count_maximal_coprime K₀ r hrq.symm,
        hcount_away_notMem r hrS]
      ring
    simpa using valuation_eq_exp_neg_of_count_toPrincipalIdeal r b hcnt_r

/-- Valuation transport along `HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)`.
-/
private theorem valuation_equivOfRingEquiv_apply {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).valuation L (e x) =
      v.valuation K x := by
  have h := HeightOneSpectrum.valuation_ringEquivOfRingEquiv (K := K) (K' := L)
    (RingOfIntegers.mapRingEquiv e)
    (HeightOneSpectrum.asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) x
  rwa [RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv e] at h

/-- Normalized-valuation transport along `e : K ≃+* L`. -/
private theorem toAdd_normalizedValuation_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    (TauCeti.normalizedValuation
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L)
        ((HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv e) v).unitAtFinitePlace (Units.map (e : K →* L) u))).toAdd =
      (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u)).toAdd := by
  set w := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v
  have hcoe :
      (TauCeti.normalizedValuation (w.adicCompletion L)
          (w.unitAtFinitePlace (Units.map (e : K →* L) u)) : ℤᵐ⁰) =
        (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace u) : ℤᵐ⁰) := by
    rw [coe_normalizedValuation_unitAtFinitePlace, coe_normalizedValuation_unitAtFinitePlace]
    exact congrArg Inv.inv (valuation_equivOfRingEquiv_apply e v (u : K))
  exact Multiplicative.toAdd.injective (WithZero.coe_inj.mp hcoe)

/-- Dyadic-level transport along `e : K ≃+* L`. -/
private theorem dyadicLevel_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.dyadicLevel
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L)
        two_ne_zero =
      TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero := by
  set w := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v
  rw [TauCeti.dyadicLevel_def, TauCeti.dyadicLevel_def]
  apply Nat.cast_injective (R := ℤ)
  rw [← TauCeti.toAdd_normalizedValuation_natCast (w.adicCompletion L) 2 two_ne_zero,
    ← TauCeti.toAdd_normalizedValuation_natCast (v.adicCompletion K) 2 two_ne_zero]
  have h2K : Units.mk0 ((2 : ℕ) : v.adicCompletion K) two_ne_zero =
      v.unitAtFinitePlace (Units.mk0 (2 : K) two_ne_zero) :=
    Units.ext (by simp [map_ofNat])
  have h2L : Units.mk0 ((2 : ℕ) : w.adicCompletion L) two_ne_zero =
      w.unitAtFinitePlace (Units.map (e : K →* L) (Units.mk0 (2 : K) two_ne_zero)) :=
    Units.ext (by simp [map_ofNat])
  rw [h2K, h2L]
  exact toAdd_normalizedValuation_equivOfRingEquiv e v (Units.mk0 (2 : K) two_ne_zero)

private theorem dyadicSquareDepth_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) :
    dyadicSquareDepth (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) =
      dyadicSquareDepth v := by
  simp only [dyadicSquareDepth, dyadicLevel_equivOfRingEquiv]

/-- `primeIdealZetaSum` is invariant under pushing sets of height-one primes along `e : K ≃+* L`. -/
private theorem primeIdealZetaSum_image_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (A : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    NumberField.Set.primeIdealZetaSum
        (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) '' A) s =
      NumberField.Set.primeIdealZetaSum A s := by
  let eO := RingOfIntegers.mapRingEquiv e
  let ev := HeightOneSpectrum.equivOfRingEquiv eO
  let evA : A ≃ ↥(ev '' A) := ev.subtypeEquiv fun p ↦ by simp
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← evA.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hnorm : Ideal.absNorm ((evA p).val.asIdeal) = Ideal.absNorm p.val.asIdeal := by
    change Ideal.absNorm (ev p.val).asIdeal = Ideal.absNorm p.val.asIdeal
    rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv eO p.val, Ideal.absNorm_map_of_ringEquiv]
  rw [hnorm]

/-- `HasDirichletDensity` is invariant under pushing sets of height-one primes along
`e : K ≃+* L`. -/
private theorem hasDirichletDensity_image_equivOfRingEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) {A : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hA : NumberField.Set.HasDirichletDensity A δ) :
    NumberField.Set.HasDirichletDensity
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) '' A) δ := by
  let ev := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  rw [NumberField.Set.hasDirichletDensity_iff] at hA ⊢
  have huniv : NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 L))) =
      NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) := by
    ext s
    rw [← Set.image_univ_of_surjective ev.surjective]
    exact primeIdealZetaSum_image_equivOfRingEquiv e Set.univ s
  refine hA.congr fun s ↦ ?_
  rw [primeIdealZetaSum_image_equivOfRingEquiv e A s, huniv]

/-- Universe-polymorphic lift of `exists_positiveDensity_leepWadsworth_singular_zero` via
`Shrink.{0} K`. -/
private theorem exists_positiveDensity_leepWadsworth_singular
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : Kˣ,
        q ∉ S ∧
        (∀ w : {w : InfinitePlace K // w.IsReal},
          0 < embedding_of_isReal w.property (b : K) * embedding_of_isReal w.property (c : K)) ∧
        (∀ v ∈ S,
          v.valuation K (((b * c⁻¹ : Kˣ) : K) - 1) ≤
            WithZero.exp (-(dyadicSquareDepth v : ℤ))) ∧
        q.valuation K (b : K) = WithZero.exp (-1) ∧
        ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q → r.valuation K (b : K) = 1 := by
  classical
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let K₀ : Type := Shrink.{0} K
  let e : K₀ ≃+* K := Shrink.ringEquiv K
  have : NumberField K₀ := .of_ringEquiv K K₀ e.symm
  let ev : HeightOneSpectrum (𝓞 K₀) ≃ HeightOneSpectrum (𝓞 K) :=
    HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  let ew : {w : InfinitePlace K₀ // w.IsReal} ≃ {w : InfinitePlace K // w.IsReal} :=
    InfinitePlace.realEquivOfRingEquiv e
  let S₀ : Finset (HeightOneSpectrum (𝓞 K₀)) := S.map ev.symm.toEmbedding
  let c₀ : K₀ˣ := Units.map (e.symm : K →* K₀) c
  have hc₀ : Units.map (e : K₀ →* K) c₀ = c := Units.ext (e.apply_symm_apply c)
  obtain ⟨P₀, δ, hδ, hP₀_dens, hP₀_wit⟩ :=
    exists_positiveDensity_leepWadsworth_singular_zero S₀ c₀
  refine ⟨ev '' P₀, δ, hδ, hasDirichletDensity_image_equivOfRingEquiv e hP₀_dens, ?_⟩
  rintro _ ⟨q₀, hq₀P, rfl⟩
  obtain ⟨b₀, hq₀S, hreal₀, hS₀, hq₀_val, hr₀_val⟩ := hP₀_wit q₀ hq₀P
  let b : Kˣ := Units.map (e : K₀ →* K) b₀
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    exact hq₀S (Finset.mem_map.mpr ⟨ev q₀, hmem, ev.symm_apply_apply q₀⟩)
  · intro w
    obtain ⟨w₀, rfl⟩ := ew.surjective w
    have hb_emb : embedding_of_isReal (ew w₀).property (b : K) =
      embedding_of_isReal w₀.property (b₀ : K₀) := by
      rw [← TauCeti.unitAtRealPlace_apply,
        TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ b₀,
        TauCeti.unitAtRealPlace_apply]
    have hc_emb : embedding_of_isReal (ew w₀).property (c : K) =
      embedding_of_isReal w₀.property (c₀ : K₀) := by
      rw [← hc₀, ← TauCeti.unitAtRealPlace_apply,
        TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ c₀,
        TauCeti.unitAtRealPlace_apply]
    rw [hb_emb, hc_emb]
    exact hreal₀ w₀
  · intro v hvS
    obtain ⟨v₀, rfl⟩ := ev.surjective v
    have hv₀S : v₀ ∈ S₀ := Finset.mem_map.mpr ⟨ev v₀, hvS, ev.symm_apply_apply v₀⟩
    have hquot_map : (((b * c⁻¹ : Kˣ) : K) - 1) = e (((b₀ * c₀⁻¹ : K₀ˣ) : K₀) - 1) := by
      rw [← hc₀, ← map_inv, ← map_mul]
      simp
    rw [hquot_map, valuation_equivOfRingEquiv_apply e v₀, dyadicSquareDepth_equivOfRingEquiv e v₀]
    exact hS₀ v₀ hv₀S
  · change (ev q₀).valuation K (e (b₀ : K₀)) = WithZero.exp (-1)
    rw [valuation_equivOfRingEquiv_apply e q₀]
    exact hq₀_val
  · intro r hrS hrq
    obtain ⟨r₀, rfl⟩ := ev.surjective r
    have hr₀S : r₀ ∉ S₀ := fun h ↦ hrS (by simpa [S₀, ev] using h)
    have hr₀q₀ : r₀ ≠ q₀ := fun h ↦ hrq (congrArg ev h)
    change (ev r₀).valuation K (e (b₀ : K₀)) = 1
    rw [valuation_equivOfRingEquiv_apply e r₀]
    exact hr₀_val r₀ hr₀S hr₀q₀

end PrivateHelpers

/-! ### Main Leep--Wadsworth theorems (single-unit, multi-place family, and local square-class) -/

section MainTheorems

variable {K : Type*} [Field K] [NumberField K]

/-- **Leep--Wadsworth prime approximation modulo squares with positive Dirichlet density
(single-unit version).** Let `K` be any number field, `S` a finite set of height-one primes of
`𝓞 K`, and `c : Kˣ` a global unit. There exists a set `P` of height-one primes of `𝓞 K` of
strictly positive Dirichlet density `δ > 0` such that every `q ∈ P` admits a global unit `b : Kˣ`
satisfying `IsLeepWadsworthSingleWitness S c q b`. -/
theorem exists_positiveDensity_leepWadsworth_single
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : Kˣ, IsLeepWadsworthSingleWitness S c q b := by
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_singular S c
  refine ⟨P, δ, hδ, hdens, fun q hq ↦ ?_⟩
  obtain ⟨b, hqS, hreal, hS, hq_val, hr_val⟩ := hP q hq
  refine ⟨b, hqS, toAdd_normalizedValuation_eq_one_of_valuation_eq_exp_neg_one hq_val,
    fun p hp ↦ ?_, hreal, fun v hv ↦ ?_⟩
  · have hpq : p ≠ q := fun h ↦ hp (by rw [h]; exact Set.mem_insert q _)
    have hpS : p ∉ S := fun h ↦ hp (Set.mem_insert_of_mem q h)
    rw [toAdd_normalizedValuation_eq_zero_of_valuation_eq_one (hr_val p hpS hpq)]
    exact Even.zero
  · have hsub := hS v hv
    rw [← div_eq_mul_inv] at hsub
    have hval1 := valuation_eq_one_of_valuation_sub_one_le_exp_neg_nat v (Nat.succ_pos _) hsub
    rw [v.mem_unitFiltration_adicCompletion_iff, v.valued_unitAtFinitePlace]
    refine ⟨hval1, ?_⟩
    rw [v.unitAtFinitePlace_apply, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
      valued_algebraMap_adicCompletion]
    exact hsub

/-- **Infinitely many Leep--Wadsworth primes (single-unit version).** For every finite set `S` of
height-one primes of `𝓞 K` and every global unit `c : Kˣ`, infinitely many primes `q` of `𝓞 K`
admit a global unit `b : Kˣ` satisfying `IsLeepWadsworthSingleWitness S c q b`. -/
theorem infinite_leepWadsworth_single
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ) :
    {q : HeightOneSpectrum (𝓞 K) | ∃ b : Kˣ, IsLeepWadsworthSingleWitness S c q b}.Infinite := by
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_single S c
  exact (hdens.infinite hδ.ne').mono hP

/-- **Existence of a Leep--Wadsworth prime and witness (single-unit version).** For every finite
set `S` of height-one primes of `𝓞 K` and every global unit `c : Kˣ`, there exist a prime `q` of
`𝓞 K` and a global unit `b : Kˣ` satisfying `IsLeepWadsworthSingleWitness S c q b`. -/
theorem exists_leepWadsworth_single
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ), IsLeepWadsworthSingleWitness S c q b := by
  obtain ⟨q, b, hqb⟩ := (infinite_leepWadsworth_single S c).nonempty
  exact ⟨q, b, hqb⟩

/-- **Leep--Wadsworth prime approximation modulo squares with positive Dirichlet density
(multi-place family version).** Let `K` be any number field, `S` a finite set of height-one primes
of `𝓞 K`, `γFin : ∀ v : S, (v.1.adicCompletion K)ˣ` prescribed local units on `S`, and
`γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ` prescribed real units at the real places of `K`.
There exists a set `P` of height-one primes of `𝓞 K` of strictly positive Dirichlet density `δ > 0`
such that every `q ∈ P` admits a global unit `b : Kˣ` satisfying
`IsLeepWadsworthFamilyWitness S γFin γReal q b`. -/
theorem exists_positiveDensity_leepWadsworth_family
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.val.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : Kˣ, IsLeepWadsworthFamilyWitness S γFin γReal q b := by
  let TReal : Finset {w : InfinitePlace K // w.IsReal} :=
    (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset
  obtain ⟨c, hcFin, hcReal⟩ :=
    TauCeti.GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places S TReal γFin
      (fun w ↦ γReal w.val)
  have hcFin' (v : S) : IsSquare (v.val.unitAtFinitePlace c / γFin v) :=
    Units.isSquare_coe_iff.mp (by simpa [Units.val_div_eq_div_val] using hcFin v)
  have hcReal' (w : {w : InfinitePlace K // w.IsReal}) :
      IsSquare (TauCeti.unitAtRealPlace w c / γReal w) := by
    have hw : w ∈ TReal := (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)
    exact Units.isSquare_coe_iff.mp (by simpa [Units.val_div_eq_div_val] using hcReal ⟨w, hw⟩)
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_single S c
  refine ⟨P, δ, hδ, hdens, fun q hq ↦ ?_⟩
  obtain ⟨b, hb⟩ := hP q hq
  exact ⟨b, hb.toFamilyWitness hcFin' hcReal'⟩

/-- **Infinitely many Leep--Wadsworth primes (multi-place family version).** For every finite set
`S` of height-one primes of `𝓞 K` and prescribed local units `(γFin, γReal)`, infinitely many
primes `q` of `𝓞 K` admit a global unit `b : Kˣ` satisfying
`IsLeepWadsworthFamilyWitness S γFin γReal q b`. -/
theorem infinite_leepWadsworth_family
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.val.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ) :
    {q : HeightOneSpectrum (𝓞 K) |
      ∃ b : Kˣ, IsLeepWadsworthFamilyWitness S γFin γReal q b}.Infinite := by
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_family S γFin γReal
  exact (hdens.infinite hδ.ne').mono hP

/-- **Existence of a Leep--Wadsworth prime and witness (multi-place family version).** For every
finite set `S` of height-one primes of `𝓞 K` and prescribed local units `(γFin, γReal)`, there
exist a prime `q` of `𝓞 K` and a global unit `b : Kˣ` satisfying
`IsLeepWadsworthFamilyWitness S γFin γReal q b`. -/
theorem exists_leepWadsworth_family
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (γFin : ∀ v : S, (v.val.adicCompletion K)ˣ)
    (γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (b : Kˣ),
      IsLeepWadsworthFamilyWitness S γFin γReal q b := by
  obtain ⟨q, b, hqb⟩ := (infinite_leepWadsworth_family S γFin γReal).nonempty
  exact ⟨q, b, hqb⟩

/-- **Leep--Wadsworth `S ∪ {q}`-singular local-square and real-sign realization theorem.**
For any number field `K`, any finite set `S` of height-one prime ideals of `𝓞 K`, and any global
unit `α ∈ Kˣ`, there exist a height-one prime `q ∉ S` and a global unit `γ ∈ Kˣ` such that:
1. `γ` and `α` have the same strict sign under every real embedding of `K`;
2. at every `v ∈ S`, `v(γ α⁻¹ - 1) ≤ exp(-(2 * dyadicLevel K_v + 1))`, so `γ α⁻¹` is a local
   square in `(v.adicCompletion K)ˣ` and `γ` and `α` represent the same local square class;
3. at `q`, `γ` has exact valuation `exp(-1)` (prime multiplicity `1`);
4. at every height-one prime `r ∉ S` with `r ≠ q`, `γ` has valuation `1` (multiplicity `0`). -/
theorem exists_prime_and_unit_localSquare_sign_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        0 < embedding_of_isReal w.property (γ : K) * embedding_of_isReal w.property (α : K)) ∧
      (∀ v ∈ S,
        v.valuation K (((γ * α⁻¹ : Kˣ) : K) - 1) ≤
          WithZero.exp
            (-((2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1 : ℕ) : ℤ)) ∧
        IsSquare (v.unitAtFinitePlace (γ * α⁻¹)) ∧
        TauCeti.squareClass (v.unitAtFinitePlace γ) =
          TauCeti.squareClass (v.unitAtFinitePlace α)) ∧
      (q.valuation K (γ : K) = WithZero.exp (-1) ∧
        FractionalIdeal.count K q
          (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 1) ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q →
        r.valuation K (γ : K) = 1 ∧
        FractionalIdeal.count K r
          (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_leepWadsworth_singular S α
  obtain ⟨q, hqP⟩ := (hdens.infinite hδ.ne').nonempty
  obtain ⟨γ, hqS, hreal, hS, hq_val, hr_val⟩ := hP q hqP
  refine ⟨q, γ, hqS, hreal, fun v hv ↦ ?_,
    ⟨hq_val, count_toPrincipalIdeal_of_valuation_eq_exp_neg q γ hq_val⟩,
    fun r hrS hrq ↦ ⟨hr_val r hrS hrq,
      count_toPrincipalIdeal_of_valuation_eq_exp_neg r γ (by simpa using hr_val r hrS hrq)⟩⟩
  have hbound : v.valuation K (((γ * α⁻¹ : Kˣ) : K) - 1) ≤
      WithZero.exp
        (-((2 * TauCeti.dyadicLevel (v.adicCompletion K) two_ne_zero + 1 : ℕ) : ℤ)) :=
    hS v hv
  have hsq : IsSquare (v.unitAtFinitePlace (γ * α⁻¹)) :=
    (isSquare_unitAtFinitePlace_of_valuation_sub_one_le v (γ * α⁻¹) hbound).2
  have hsc : TauCeti.squareClass (v.unitAtFinitePlace γ) =
      TauCeti.squareClass (v.unitAtFinitePlace α) := by
    refine squareClass_eq_of_isSquare_div ?_
    rwa [← map_div, div_eq_mul_inv]
  exact ⟨hbound, hsq, hsc⟩

/-- Given a finite set `S` of finite places of a number field `K` and a global unit `α ∈ Kˣ`,
there exist a height-one prime `q ∉ S` and `γ ∈ Kˣ` sharing the real signs of `α` at all real
places, satisfying `IsSquare (v.unitAtFinitePlace (γ * α⁻¹))` for every `v ∈ S`, having valuation
`exp(-1)` at `q`, and having valuation `1` at every prime outside `S ∪ {q}`. -/
theorem exists_prime_and_unit_isSquare_unitAtFinitePlace_sign_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        0 < embedding_of_isReal w.property (γ : K) * embedding_of_isReal w.property (α : K)) ∧
      (∀ v ∈ S, IsSquare (v.unitAtFinitePlace (γ * α⁻¹))) ∧
      q.valuation K (γ : K) = WithZero.exp (-1) ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q → r.valuation K (γ : K) = 1 := by
  obtain ⟨q, γ, hqS, hreal, hS, hq, hr⟩ := exists_prime_and_unit_localSquare_sign_eq S α
  exact ⟨q, γ, hqS, hreal, fun v hv ↦ (hS v hv).2.1, hq.1, fun r hrS hrq ↦ (hr r hrS hrq).1⟩

/-- Given a finite set `S` of finite places of a number field `K` and `α ∈ Kˣ`, there exist
`q ∉ S` and `γ ∈ Kˣ` agreeing with `α` in `TauCeti.SquareClassGroup` at every real place and every
finite place `v ∈ S`, with prime-ideal multiplicity `1` at `q` and `0` outside `S ∪ {q}`. -/
theorem exists_prime_and_unit_squareClass_eq_of_mem
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        TauCeti.squareClass (TauCeti.unitAtRealPlace w γ) =
          TauCeti.squareClass (TauCeti.unitAtRealPlace w α)) ∧
      (∀ v ∈ S,
        TauCeti.squareClass (v.unitAtFinitePlace γ) =
          TauCeti.squareClass (v.unitAtFinitePlace α)) ∧
      FractionalIdeal.count K q
        (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 1 ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q →
        FractionalIdeal.count K r
          (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  obtain ⟨q, γ, hqS, hreal, hS, hq, hr⟩ := exists_prime_and_unit_localSquare_sign_eq S α
  refine ⟨q, γ, hqS, fun w ↦ squareClass_eq_of_isSquare_div ?_, fun v hv ↦ (hS v hv).2.2,
    hq.2, fun r hrS hrq ↦ (hr r hrS hrq).2⟩
  rw [Units.isSquare_iff_pos, Units.val_div_eq_div_val, TauCeti.unitAtRealPlace_apply,
    TauCeti.unitAtRealPlace_apply]
  exact div_pos_iff.mpr ((mul_pos_iff.mp (hreal w)).imp id id)

/-- At the realized prime `q ∉ S`, the localized unit `q.unitAtFinitePlace γ` is a local
uniformizer of `q.adicCompletion K` and therefore not a local square (`¬ IsSquare`). -/
theorem exists_prime_and_unit_isUniformizer_and_squareClass_eq
    (S : Finset (HeightOneSpectrum (𝓞 K))) (α : Kˣ) :
    ∃ (q : HeightOneSpectrum (𝓞 K)) (γ : Kˣ),
      q ∉ S ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        TauCeti.squareClass (TauCeti.unitAtRealPlace w γ) =
          TauCeti.squareClass (TauCeti.unitAtRealPlace w α)) ∧
      (∀ v ∈ S,
        TauCeti.squareClass (v.unitAtFinitePlace γ) =
          TauCeti.squareClass (v.unitAtFinitePlace α)) ∧
      TauCeti.IsUniformizer (q.adicCompletion K) (q.unitAtFinitePlace γ) ∧
      ¬ IsSquare (q.unitAtFinitePlace γ) ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r ∉ S → r ≠ q → r.valuation K (γ : K) = 1 := by
  obtain ⟨q, γ, hqS, hreal, hS, hq, hr⟩ := exists_prime_and_unit_localSquare_sign_eq S α
  have hunif : TauCeti.IsUniformizer (q.adicCompletion K) (q.unitAtFinitePlace γ) :=
    (TauCeti.isUniformizer_def _).mpr
      (Multiplicative.toAdd.injective
        (toAdd_normalizedValuation_eq_one_of_valuation_eq_exp_neg_one hq.1))
  refine ⟨q, γ, hqS, fun w ↦ squareClass_eq_of_isSquare_div ?_, fun v hv ↦ (hS v hv).2.2,
    hunif, TauCeti.not_isSquare_of_isUniformizer hunif, fun r hrS hrq ↦ (hr r hrS hrq).1⟩
  rw [Units.isSquare_iff_pos, Units.val_div_eq_div_val, TauCeti.unitAtRealPlace_apply,
    TauCeti.unitAtRealPlace_apply]
  exact div_pos_iff.mpr ((mul_pos_iff.mp (hreal w)).imp id id)

end MainTheorems

/-! ### Concrete non-vacuity and explicit dyadic witness over `ℚ` -/

section RatWitnesses

/-- Concrete intended-domain non-vacuity over `ℚ`: for the dyadic singleton `S = {(2)}` and
`c = -3 ∈ ℚˣ`, a positive-Dirichlet-density set of rational primes admits single-unit
Leep--Wadsworth witnesses matching `-3` modulo `8`-adic squares at `2` and in sign at the
archimedean place. -/
theorem exists_positiveDensity_leepWadsworth_rat_dyadic_neg_three :
    ∃ (P : Set (HeightOneSpectrum (𝓞 ℚ))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, ∃ b : ℚˣ,
        IsLeepWadsworthSingleWitness
          {(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩}
          (Units.mk0 (-3 : ℚ) (by norm_num)) q b :=
  exists_positiveDensity_leepWadsworth_single _ _

/-- Explicit nontrivial dyadic witness over `ℚ`: at `S = {(2)}` and `c = -3 ∈ ℚˣ`, the distinct
global unit `b = -19 ∈ ℚˣ` (`b ≠ c`) and the prime `q = (19)` satisfy
`IsLeepWadsworthSingleWitness {(2)} (-3) (19) (-19)` since `(-19) / (-3) = 19 / 3 = 1 + 16 / 3`
lies in the `2`-adic unit filtration at depth `3 = 2 * 1 + 1`. -/
theorem isLeepWadsworthSingleWitness_rat_dyadic_neg_three_nineteen :
    let v₂ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
    let v₁₉ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨19, by decide⟩
    let c : ℚˣ := Units.mk0 (-3 : ℚ) (by norm_num)
    let b : ℚˣ := Units.mk0 (-19 : ℚ) (by norm_num)
    b ≠ c ∧ IsLeepWadsworthSingleWitness {v₂} c v₁₉ b := by
  set v₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  set v₁₉ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨19, by decide⟩
  set c : ℚˣ := Units.mk0 (-3 : ℚ) (by norm_num)
  set b : ℚˣ := Units.mk0 (-19 : ℚ) (by norm_num)
  have hgen2 : Rat.HeightOneSpectrum.natGenerator v₂ = 2 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
  have hgen19 : Rat.HeightOneSpectrum.natGenerator v₁₉ = 19 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
  refine ⟨fun hbc ↦ by have h := congrArg Units.val hbc; norm_num [b, c] at h, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(19) ∉ {(2)}`.
    rw [Finset.mem_singleton]
    intro h
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator h
    rw [hgen19, hgen2] at hgen
    omega
  · -- `ord_{19}(-19) = 1`.
    have hval19 : v₁₉.valuation ℚ (-19 : ℚ) = WithZero.exp (-1 : ℤ) := by
      rw [Valuation.map_neg]
      simpa [hgen19] using Rat.HeightOneSpectrum.valuation_natGenerator v₁₉
    exact toAdd_normalizedValuation_eq_one_of_valuation_eq_exp_neg_one hval19
  · -- For every `p ∉ {(19), (2)}`, `ord_p(-19) = 0` is even.
    intro p hp
    have hp_ne_19 : p ≠ v₁₉ := fun h ↦ hp (by rw [h]; exact Set.mem_insert v₁₉ _)
    have hval1 : p.valuation ℚ (-19 : ℚ) = 1 := by
      rw [Valuation.map_neg, show (19 : ℚ) = (Rat.HeightOneSpectrum.natGenerator v₁₉ : ℚ) by
        rw [hgen19]; norm_num]
      exact Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hp_ne_19
    rw [toAdd_normalizedValuation_eq_zero_of_valuation_eq_one hval1]
    exact Even.zero
  · -- Real place of `ℚ`: `(-19) * (-3) = 57 > 0`.
    intro w
    have hb_emb : embedding_of_isReal w.property (b : ℚ) = -19 := by
      change embedding_of_isReal w.property (-19 : ℚ) = -19
      simp
    have hc_emb : embedding_of_isReal w.property (c : ℚ) = -3 := by
      change embedding_of_isReal w.property (-3 : ℚ) = -3
      simp
    rw [hb_emb, hc_emb]
    norm_num
  · -- At `v₂`, `dyadicLevel = 1` and `b / c = 19 / 3 = 1 + 2^4 / 3 ∈ U(ℚ_2, 3)`.
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    have hval2 : v₂.valuation ℚ (2 : ℚ) = WithZero.exp (-1 : ℤ) := by
      simpa [hgen2] using Rat.HeightOneSpectrum.valuation_natGenerator v₂
    set v₃ : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
    have hgen3 : Rat.HeightOneSpectrum.natGenerator v₃ = 3 :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
    have hv₂_ne_v₃ : v₂ ≠ v₃ := fun h ↦ by
      have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
      rw [hgen2, hgen3] at hg
      omega
    have hv₂_ne_v₁₉ : v₂ ≠ v₁₉ := fun h ↦ by
      have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
      rw [hgen2, hgen19] at hg
      omega
    have hval3 : v₂.valuation ℚ (3 : ℚ) = 1 := by
      rw [show (3 : ℚ) = (Rat.HeightOneSpectrum.natGenerator v₃ : ℚ) by rw [hgen3]; norm_num]
      exact Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hv₂_ne_v₃
    have hval19 : v₂.valuation ℚ (19 : ℚ) = 1 := by
      rw [show (19 : ℚ) = (Rat.HeightOneSpectrum.natGenerator v₁₉ : ℚ) by rw [hgen19]; norm_num]
      exact Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hv₂_ne_v₁₉
    have hdyad : TauCeti.dyadicLevel (v₂.adicCompletion ℚ) two_ne_zero = 1 := by
      rw [TauCeti.dyadicLevel_def]
      apply Nat.cast_injective (R := ℤ)
      rw [← TauCeti.toAdd_normalizedValuation_natCast (v₂.adicCompletion ℚ) 2 two_ne_zero]
      have h2u : Units.mk0 ((2 : ℕ) : v₂.adicCompletion ℚ) two_ne_zero =
          v₂.unitAtFinitePlace (Units.mk0 (2 : ℚ) two_ne_zero) := Units.ext (by simp [map_ofNat])
      have hexp :
          WithZero.exp (TauCeti.normalizedValuation (v₂.adicCompletion ℚ)
              (Units.mk0 ((2 : ℕ) : v₂.adicCompletion ℚ) two_ne_zero)).toAdd =
            WithZero.exp (1 : ℤ) := by
        rw [h2u, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd,
          coe_normalizedValuation_unitAtFinitePlace, Units.val_mk0, hval2,
          ← WithZero.exp_neg, neg_neg]
      exact WithZero.exp_injective hexp
    rw [hdyad, v₂.mem_unitFiltration_adicCompletion_iff, v₂.valued_unitAtFinitePlace]
    have hbc_val : ((b / c : ℚˣ) : ℚ) = (19 : ℚ) / 3 := by norm_num [b, c]
    refine ⟨?_, ?_⟩
    · rw [hbc_val, Valuation.map_div, hval19, hval3, div_one]
    · let d : ℚˣ := Units.mk0 ((2 : ℚ) ^ 4 / 3) (by norm_num)
      have hsub_map : (v₂.unitAtFinitePlace (b / c) : v₂.adicCompletion ℚ) - 1 =
          (v₂.unitAtFinitePlace d : v₂.adicCompletion ℚ) := by
        rw [v₂.unitAtFinitePlace_apply, v₂.unitAtFinitePlace_apply, hbc_val, Units.val_mk0]
        simp only [map_div₀, map_pow, map_ofNat]
        norm_num
      rw [hsub_map, v₂.valued_unitAtFinitePlace, Units.val_mk0,
        Valuation.map_div, map_pow, hval2, hval3, div_one, ← WithZero.exp_nsmul]
      exact WithZero.exp_le_exp.mpr (by norm_num)

end RatWitnesses

end PaperLib.NumberField
