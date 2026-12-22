module

public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Algebraic and Robustly Semi-Algebraic Uniform Hypergraphs

This module develops the real algebraic and combinatorial complexity theory of **semi-algebraic**
and **robustly semi-algebraic** finite `r`-uniform hypergraphs on `TauCeti.UniformHypergraph`:

1. **Boolean combinations of uniform hypergraphs** (`boolCombHypergraph`, `IsBoolComb`): arbitrary
   Boolean combinations `BoolComb(F, φ)` of finite families `F : Fin k → UniformHypergraph r V`,
   complement closure, and equivalence pushforward.
2. **Semi-algebraic and robustly semi-algebraic hypergraphs** (`semiAlgEval`, `semiAlgSignVec`,
   `semiAlgHypergraph`, `IsSemiAlgOrder`, `IsSemiAlg`, `IsRobustSemiAlgWitness`,
   `IsRobustSemiAlgOrder`, `IsRobustSemiAlg`): hypergraphs defined on sorted `r`-tuples by sign
   patterns of `m` real polynomials in `r * d` variables of total degree at most `D`, both with
   respect to a fixed linear order and up to a bijection onto `Fin (Fintype.card V)`.
3. **Parameter monotonicity, order-embedding heredity, complementation, isomorphism invariance, and
   single-polynomial decomposition**: `IsSemiAlgOrder.mono`, `IsSemiAlg.mono`,
   `IsRobustSemiAlgOrder.mono`, `IsRobustSemiAlg.mono`, `IsSemiAlgOrder.of_strictMono`,
   `IsSemiAlg.induceSubtype`, `IsRobustSemiAlg.induceSubtype`, `isSemiAlg_compl_iff`,
   `isRobustSemiAlg_compl_iff`, `Iso.isSemiAlg_iff`, `Iso.isRobustSemiAlg_iff`, and decomposition of
   complexity `(d, D, m)` into a Boolean combination of `2 * m` hypergraphs of complexity
   `(d, D, 1)` (`IsSemiAlgOrder.exists_isBoolComb_two_mul`).
4. **Epsilon perturbation to robust semi-algebraic graphs** (`IsSemiAlgOrder.isRobustSemiAlgOrder`,
   `IsSemiAlg.isRobustSemiAlg`): every `2`-uniform hypergraph of semi-algebraic complexity
   `(d, D, m)` is robustly semi-algebraic of complexity `(d, D, 2 * m)`.
5. **Non-vacuity and separation witnesses** on `Fin 3`: concrete `2`-uniform hypergraph separating
   complexity `(1, 1, 1)` from `(d, D, 0)` and separating robust from non-robust polynomial
   witnesses.

## Main declarations

- `TauCeti.UniformHypergraph.boolCombHypergraph`, `IsBoolComb`
- `TauCeti.UniformHypergraph.semiAlgEval`, `semiAlgSignVec`, `semiAlgHypergraph`,
  `IsSemiAlgOrder`, `IsSemiAlg`, `IsSemiLinearOrder`, `IsSemiLinear`
- `TauCeti.UniformHypergraph.IsRobustSemiAlgWitness`, `IsRobustSemiAlgOrder`, `IsRobustSemiAlg`
- `TauCeti.UniformHypergraph.exists_boolComb_strictNeg_of_semiAlgHypergraph`,
  `IsSemiAlgOrder.exists_isBoolComb_two_mul`
- `TauCeti.UniformHypergraph.IsSemiAlgOrder.isRobustSemiAlgOrder`,
  `TauCeti.UniformHypergraph.IsSemiAlg.isRobustSemiAlg`
- `TauCeti.UniformHypergraph.singlePairFin3`,
  `TauCeti.UniformHypergraph.exists_nontrivial_isSemiAlg_witnesses`,
  `TauCeti.UniformHypergraph.exists_nontrivial_isRobustSemiAlgWitness_witnesses`

## References

* Zhihan Jin, István Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*,
  arXiv:2208.01010 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MvPolynomial SignType

namespace TauCeti.UniformHypergraph

/-! ### 1. Boolean combinations of uniform hypergraphs -/

section BoolComb

variable {r k : ℕ} {U V : Type*}

/-- The **Boolean combination** `boolCombHypergraph F φ` of an indexed family
`F : Fin k → UniformHypergraph r V` of `r`-uniform hypergraphs on a finite vertex type `V` under a
Boolean function `φ : (Fin k → Bool) → Bool`: an `r`-element subset `e ⊆ V` is an edge iff
`φ (fun ℓ ↦ decide (e ∈ (F ℓ).edges)) = true`. -/
noncomputable def boolCombHypergraph [Fintype V] (F : Fin k → UniformHypergraph r V)
    (φ : (Fin k → Bool) → Bool) : UniformHypergraph r V := by
  classical
  exact ⟨(univ.powersetCard r).filter
      (fun e ↦ φ (fun ℓ ↦ @decide (e ∈ (F ℓ).edges) (Classical.propDecidable _)) = true),
    fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

@[simp, grind =] lemma mem_boolCombHypergraph_edges_iff [Fintype V]
    {F : Fin k → UniformHypergraph r V} {φ : (Fin k → Bool) → Bool} {e : Finset V} :
    e ∈ (boolCombHypergraph F φ).edges ↔
      #e = r ∧ φ (fun ℓ ↦ @decide (e ∈ (F ℓ).edges) (Classical.propDecidable _)) = true := by
  classical
  change e ∈ (univ.powersetCard r).filter
      (fun e ↦ φ (fun ℓ ↦ @decide (e ∈ (F ℓ).edges) (Classical.propDecidable _)) = true) ↔ _
  simp [mem_filter, mem_powersetCard]

/-- Membership in `(boolCombHypergraph F φ).edges` under `[DecidableEq V]` without classical
decidability coercions. -/
lemma mem_boolCombHypergraph_edges_iff' [Fintype V] [DecidableEq V]
    {F : Fin k → UniformHypergraph r V} {φ : (Fin k → Bool) → Bool} {e : Finset V} :
    e ∈ (boolCombHypergraph F φ).edges ↔
      #e = r ∧ φ (fun ℓ ↦ decide (e ∈ (F ℓ).edges)) = true := by
  rw [mem_boolCombHypergraph_edges_iff]
  have hfun : (fun ℓ ↦ @decide (e ∈ (F ℓ).edges) (Classical.propDecidable _)) =
      (fun ℓ ↦ decide (e ∈ (F ℓ).edges)) := by
    funext ℓ
    exact decide_eq_decide.mpr Iff.rfl
  rw [hfun]

/-- Definitional unfolding of `(boolCombHypergraph F φ).edges` under `[DecidableEq V]`. -/
lemma edges_boolCombHypergraph [Fintype V] [DecidableEq V] (F : Fin k → UniformHypergraph r V)
    (φ : (Fin k → Bool) → Bool) :
    (boolCombHypergraph F φ).edges =
      (univ.powersetCard r).filter (fun e ↦ φ (fun ℓ ↦ decide (e ∈ (F ℓ).edges)) = true) := by
  ext e
  rw [mem_boolCombHypergraph_edges_iff', mem_filter, mem_powersetCard]
  simp only [subset_univ, true_and]

/-- An `r`-uniform hypergraph `H` on `V` is a **Boolean combination** of the indexed family
`F : Fin k → UniformHypergraph r V` if `H = boolCombHypergraph F φ` for some
`φ : (Fin k → Bool) → Bool`. -/
def IsBoolComb [Fintype V] (H : UniformHypergraph r V) (F : Fin k → UniformHypergraph r V) :
    Prop :=
  ∃ φ : (Fin k → Bool) → Bool, H = boolCombHypergraph F φ

lemma isBoolComb_def [Fintype V] (H : UniformHypergraph r V) (F : Fin k → UniformHypergraph r V) :
    H.IsBoolComb F ↔ ∃ φ : (Fin k → Bool) → Bool, H = boolCombHypergraph F φ :=
  Iff.rfl

/-- Complementation of a Boolean combination negates the combining Boolean function. -/
theorem compl_boolCombHypergraph [Fintype V] [DecidableEq V] (F : Fin k → UniformHypergraph r V)
    (φ : (Fin k → Bool) → Bool) :
    (boolCombHypergraph F φ).edgeCompl = boolCombHypergraph F (fun b ↦ !φ b) := by
  ext e
  by_cases her : #e = r <;> simp [mem_edgeCompl_edges_iff, her]

/-- Complementation preserves being a Boolean combination of `F`. -/
theorem IsBoolComb.compl [Fintype V] [DecidableEq V] {H : UniformHypergraph r V}
    {F : Fin k → UniformHypergraph r V} (h : H.IsBoolComb F) : H.edgeCompl.IsBoolComb F := by
  rcases h with ⟨φ, rfl⟩
  exact ⟨fun b ↦ !φ b, compl_boolCombHypergraph F φ⟩

/-- Pushing forward a Boolean combination along `ψ : U ≃ V` commutes with `mapEquiv`. -/
theorem mapEquiv_boolCombHypergraph [Fintype U] [Fintype V] (ψ : U ≃ V)
    (F : Fin k → UniformHypergraph r U) (φ : (Fin k → Bool) → Bool) :
    (boolCombHypergraph F φ).mapEquiv ψ = boolCombHypergraph (fun ℓ ↦ (F ℓ).mapEquiv ψ) φ := by
  ext e
  rw [mem_mapEquiv_edges_iff, mem_boolCombHypergraph_edges_iff, mem_boolCombHypergraph_edges_iff,
    card_map]
  refine and_congr_right fun _ ↦ ?_
  have hfun : (fun ℓ ↦ @decide (e.map ψ.symm.toEmbedding ∈ (F ℓ).edges)
        (Classical.propDecidable _)) =
      (fun ℓ ↦ @decide (e ∈ ((F ℓ).mapEquiv ψ).edges) (Classical.propDecidable _)) := by
    funext ℓ
    exact decide_eq_decide.mpr mem_mapEquiv_edges_iff.symm
  rw [hfun]

end BoolComb

/-! ### 2. Semi-algebraic and robustly semi-algebraic uniform hypergraphs -/

section SemiAlgebraicDefs

variable {r d D m : ℕ} {V W : Type*}

/-- Evaluate a real polynomial `f : MvPolynomial (Fin r × Fin d) ℝ` on an `r`-tuple of vertices
`v : Fin r → V` via a point configuration `P : V → Fin d → ℝ`. -/
noncomputable def semiAlgEval (P : V → Fin d → ℝ) (f : MvPolynomial (Fin r × Fin d) ℝ)
    (v : Fin r → V) : ℝ :=
  MvPolynomial.eval (fun p : Fin r × Fin d ↦ P (v p.1) p.2) f

lemma semiAlgEval_def (P : V → Fin d → ℝ) (f : MvPolynomial (Fin r × Fin d) ℝ) (v : Fin r → V) :
    semiAlgEval P f v = MvPolynomial.eval (fun p : Fin r × Fin d ↦ P (v p.1) p.2) f :=
  rfl

@[simp, grind =] lemma semiAlgEval_C (P : V → Fin d → ℝ) (c : ℝ) (v : Fin r → V) :
    semiAlgEval P (C c) v = c := by
  simp [semiAlgEval]

@[simp, grind =] lemma semiAlgEval_X (P : V → Fin d → ℝ) (p : Fin r × Fin d) (v : Fin r → V) :
    semiAlgEval P (X p) v = P (v p.1) p.2 := by
  simp [semiAlgEval]

@[simp, grind =] lemma semiAlgEval_add (P : V → Fin d → ℝ)
    (f g : MvPolynomial (Fin r × Fin d) ℝ) (v : Fin r → V) :
    semiAlgEval P (f + g) v = semiAlgEval P f v + semiAlgEval P g v := by
  simp [semiAlgEval]

@[simp, grind =] lemma semiAlgEval_neg (P : V → Fin d → ℝ) (f : MvPolynomial (Fin r × Fin d) ℝ)
    (v : Fin r → V) :
    semiAlgEval P (-f) v = -semiAlgEval P f v := by
  simp [semiAlgEval]

@[simp, grind =] lemma semiAlgEval_sub (P : V → Fin d → ℝ)
    (f g : MvPolynomial (Fin r × Fin d) ℝ) (v : Fin r → V) :
    semiAlgEval P (f - g) v = semiAlgEval P f v - semiAlgEval P g v := by
  simp [semiAlgEval]

/-- The sign vector `(sign (f_0(P(v))), ..., sign (f_{m-1}(P(v)))) : Fin m → SignType` of an
`m`-tuple of polynomials evaluated on `v : Fin r → V`. -/
noncomputable def semiAlgSignVec (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (v : Fin r → V) : Fin m → SignType :=
  fun j ↦ SignType.sign (semiAlgEval P (f j) v)

lemma semiAlgSignVec_def (P : V → Fin d → ℝ) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (v : Fin r → V) :
    semiAlgSignVec P f v = fun j ↦ SignType.sign (semiAlgEval P (f j) v) :=
  rfl

@[simp, grind =] lemma semiAlgSignVec_apply (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (v : Fin r → V) (j : Fin m) :
    semiAlgSignVec P f v j = SignType.sign (semiAlgEval P (f j) v) :=
  rfl

/-- The **semi-algebraic `r`-uniform hypergraph** `semiAlgHypergraph P f Φ` on a finite linearly
ordered vertex type `V` determined by a point configuration `P : V → Fin d → ℝ`, polynomials
`f : Fin m → MvPolynomial (Fin r × Fin d) ℝ`, and a sign-pattern predicate
`Φ : (Fin m → SignType) → Bool`: an `r`-element subset `e ⊆ V` is an edge iff `Φ` evaluates to
`true` on the sign vector of `f` at the strictly increasing enumeration `e.orderEmbOfFin he` of
`e`. -/
noncomputable def semiAlgHypergraph [Fintype V] [LinearOrder V] (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Φ : (Fin m → SignType) → Bool) :
    UniformHypergraph r V :=
  ⟨(univ.powersetCard r).attach.filter
      (fun e ↦ Φ (semiAlgSignVec P f (e.val.orderEmbOfFin (mem_powersetCard.mp e.property).2)) =
          true)
      |>.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun _ he ↦ by
      rcases mem_map.mp he with ⟨⟨e, he_card⟩, _, rfl⟩
      exact (mem_powersetCard.mp he_card).2⟩

/-- Membership in `(semiAlgHypergraph P f Φ).edges` for an `r`-element finset `e ⊆ V`. -/
@[simp, grind =] lemma mem_semiAlgHypergraph_edges_iff [Fintype V] [LinearOrder V]
    {P : V → Fin d → ℝ} {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} {e : Finset V} :
    e ∈ (semiAlgHypergraph P f Φ).edges ↔
      ∃ he : #e = r, Φ (semiAlgSignVec P f (e.orderEmbOfFin he)) = true := by
  simp only [semiAlgHypergraph, mem_map, mem_filter, mem_attach, Function.Embedding.coeFn_mk,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨e', he'_mem, hΦ, rfl⟩
    exact ⟨(mem_powersetCard.mp he'_mem).2, hΦ⟩
  · rintro ⟨he, hΦ⟩
    have he_mem : e ∈ univ.powersetCard r := mem_powersetCard.mpr ⟨subset_univ e, he⟩
    exact ⟨e, he_mem, hΦ, rfl⟩

/-- Explicit edge membership test for `semiAlgHypergraph P f Φ` when `#e = r` is already known. -/
lemma mem_semiAlgHypergraph_edges_of_card [Fintype V] [LinearOrder V]
    {P : V → Fin d → ℝ} {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} {e : Finset V} (he : #e = r) :
    e ∈ (semiAlgHypergraph P f Φ).edges ↔
      Φ (semiAlgSignVec P f (e.orderEmbOfFin he)) = true := by
  rw [mem_semiAlgHypergraph_edges_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

/-- Edge membership in `semiAlgHypergraph P f Φ` evaluated on the image of a strictly increasing
tuple `v : Fin r → V`. -/
lemma image_mem_semiAlgHypergraph_edges_of_strictMono [Fintype V] [LinearOrder V]
    {P : V → Fin d → ℝ} {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Φ : (Fin m → SignType) → Bool} {v : Fin r → V} (hv : StrictMono v) :
    univ.image v ∈ (semiAlgHypergraph P f Φ).edges ↔ Φ (semiAlgSignVec P f v) = true := by
  have hcard : #(univ.image v) = r := by
    rw [card_image_of_injective univ hv.injective, card_fin]
  rw [mem_semiAlgHypergraph_edges_of_card hcard]
  have hemb : (univ.image v).orderEmbOfFin hcard = v :=
    (orderEmbOfFin_unique hcard (fun i ↦ mem_image_of_mem v (mem_univ i)) hv).symm
  rw [hemb]

/-- An `r`-uniform hypergraph `H` on a finite linearly ordered vertex type `V` is **semi-algebraic
of complexity `(d, D, m)`** with respect to the given linear order if `H = semiAlgHypergraph P f Φ`
for some point configuration `P : V → Fin d → ℝ`, polynomials `f_j` each of total degree at most
`D`, and sign-pattern predicate `Φ : (Fin m → SignType) → Bool`. -/
def IsSemiAlgOrder [Fintype V] [LinearOrder V] (d D m : ℕ) (H : UniformHypergraph r V) : Prop :=
  ∃ (P : V → Fin d → ℝ) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool),
    (∀ j, (f j).totalDegree ≤ D) ∧ H = semiAlgHypergraph P f Φ

lemma isSemiAlgOrder_def [Fintype V] [LinearOrder V] (d D m : ℕ) (H : UniformHypergraph r V) :
    H.IsSemiAlgOrder d D m ↔
      ∃ (P : V → Fin d → ℝ) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
        (Φ : (Fin m → SignType) → Bool),
        (∀ j, (f j).totalDegree ≤ D) ∧ H = semiAlgHypergraph P f Φ :=
  Iff.rfl

/-- An `r`-uniform hypergraph `H` on an arbitrary finite vertex type `W` is **semi-algebraic of
complexity `(d, D, m)`** if there exists a bijection `σ : W ≃ Fin (Fintype.card W)` whose
pushforward `H.mapEquiv σ` is semi-algebraic of complexity `(d, D, m)` with respect to the standard
order on `Fin (Fintype.card W)`. -/
def IsSemiAlg [Fintype W] (d D m : ℕ) (H : UniformHypergraph r W) : Prop :=
  ∃ σ : W ≃ Fin (Fintype.card W), (H.mapEquiv σ).IsSemiAlgOrder d D m

lemma isSemiAlg_def [Fintype W] (d D m : ℕ) (H : UniformHypergraph r W) :
    H.IsSemiAlg d D m ↔ ∃ σ : W ≃ Fin (Fintype.card W), (H.mapEquiv σ).IsSemiAlgOrder d D m :=
  Iff.rfl

/-- An `r`-uniform hypergraph `H` on a finite linearly ordered vertex type `V` is **semi-linear of
complexity `(d, m)`** with respect to the given order if it is semi-algebraic of complexity
`(d, 1, m)`. -/
def IsSemiLinearOrder [Fintype V] [LinearOrder V] (d m : ℕ) (H : UniformHypergraph r V) : Prop :=
  H.IsSemiAlgOrder d 1 m

lemma isSemiLinearOrder_def [Fintype V] [LinearOrder V] (d m : ℕ) (H : UniformHypergraph r V) :
    H.IsSemiLinearOrder d m ↔ H.IsSemiAlgOrder d 1 m := Iff.rfl

@[simp, grind =] lemma isSemiLinearOrder_iff [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} : H.IsSemiLinearOrder d m ↔ H.IsSemiAlgOrder d 1 m := Iff.rfl

/-- An `r`-uniform hypergraph `H` on a finite vertex type `W` is **semi-linear of complexity
`(d, m)`** if it is semi-algebraic of complexity `(d, 1, m)`. -/
def IsSemiLinear [Fintype W] (d m : ℕ) (H : UniformHypergraph r W) : Prop :=
  H.IsSemiAlg d 1 m

lemma isSemiLinear_def [Fintype W] (d m : ℕ) (H : UniformHypergraph r W) :
    H.IsSemiLinear d m ↔ H.IsSemiAlg d 1 m := Iff.rfl

@[simp, grind =] lemma isSemiLinear_iff [Fintype W] {H : UniformHypergraph r W} :
    H.IsSemiLinear d m ↔ H.IsSemiAlg d 1 m := Iff.rfl

/-- A `2`-uniform polynomial witness `(P, f)` on `V` is **robust** if every polynomial `f j` is
nonzero at `(P u, P v)` for all vertices `u, v : V` (including `u = v`). -/
def IsRobustSemiAlgWitness (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin 2 × Fin d) ℝ) : Prop :=
  ∀ (j : Fin m) (u v : V), semiAlgEval P (f j) ![u, v] ≠ 0

lemma isRobustSemiAlgWitness_def (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin 2 × Fin d) ℝ) :
    IsRobustSemiAlgWitness P f ↔ ∀ (j : Fin m) (u v : V), semiAlgEval P (f j) ![u, v] ≠ 0 :=
  Iff.rfl

/-- A `2`-uniform hypergraph `H` on a finite linearly ordered vertex type `V` is **robustly
semi-algebraic of complexity `(d, D, m)`** with respect to the given order if it is realized by a
robust witness `(P, f)` of total degree at most `D` and some `Φ`. -/
def IsRobustSemiAlgOrder [Fintype V] [LinearOrder V] (d D m : ℕ) (H : UniformHypergraph 2 V) :
    Prop :=
  ∃ (P : V → Fin d → ℝ) (f : Fin m → MvPolynomial (Fin 2 × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool),
    (∀ j, (f j).totalDegree ≤ D) ∧ IsRobustSemiAlgWitness P f ∧ H = semiAlgHypergraph P f Φ

lemma isRobustSemiAlgOrder_def [Fintype V] [LinearOrder V] (d D m : ℕ)
    (H : UniformHypergraph 2 V) :
    H.IsRobustSemiAlgOrder d D m ↔
      ∃ (P : V → Fin d → ℝ) (f : Fin m → MvPolynomial (Fin 2 × Fin d) ℝ)
        (Φ : (Fin m → SignType) → Bool),
        (∀ j, (f j).totalDegree ≤ D) ∧ IsRobustSemiAlgWitness P f ∧
          H = semiAlgHypergraph P f Φ :=
  Iff.rfl

/-- A `2`-uniform hypergraph `H` on an arbitrary finite vertex type `W` is **robustly
semi-algebraic of complexity `(d, D, m)`** if some bijection `σ : W ≃ Fin (Fintype.card W)` pushes
`H` forward to a `2`-uniform hypergraph robustly semi-algebraic of complexity `(d, D, m)` with
respect to the standard order. -/
def IsRobustSemiAlg [Fintype W] (d D m : ℕ) (H : UniformHypergraph 2 W) : Prop :=
  ∃ σ : W ≃ Fin (Fintype.card W), (H.mapEquiv σ).IsRobustSemiAlgOrder d D m

lemma isRobustSemiAlg_def [Fintype W] (d D m : ℕ) (H : UniformHypergraph 2 W) :
    H.IsRobustSemiAlg d D m ↔
      ∃ σ : W ≃ Fin (Fintype.card W), (H.mapEquiv σ).IsRobustSemiAlgOrder d D m :=
  Iff.rfl

/-- Every robustly semi-algebraic `2`-uniform hypergraph on an ordered vertex set is
semi-algebraic of the same complexity. -/
theorem IsRobustSemiAlgOrder.isSemiAlgOrder [Fintype V] [LinearOrder V] {H : UniformHypergraph 2 V}
    (h : H.IsRobustSemiAlgOrder d D m) : H.IsSemiAlgOrder d D m := by
  rcases h with ⟨P, f, Φ, hdeg, _, rfl⟩
  exact ⟨P, f, Φ, hdeg, rfl⟩

/-- Every robustly semi-algebraic `2`-uniform hypergraph is semi-algebraic of the same
complexity. -/
theorem IsRobustSemiAlg.isSemiAlg [Fintype W] {H : UniformHypergraph 2 W}
    (h : H.IsRobustSemiAlg d D m) : H.IsSemiAlg d D m := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ, hσ.isSemiAlgOrder⟩

end SemiAlgebraicDefs

/-! ### 3. Parameter monotonicity, heredity, complementation, isomorphism, and decomposition -/

section ClosureAndMonotonicity

variable {r d d' D D' m m' : ℕ} {U V W : Type*}

/-- Parameter monotonicity for `IsSemiAlgOrder`: increasing `d`, `D`, or `m` preserves
order-fixed semi-algebraic complexity. -/
theorem IsSemiAlgOrder.mono [Fintype V] [LinearOrder V] {H : UniformHypergraph r V}
    (hd : d ≤ d') (hD : D ≤ D') (hm : m ≤ m') (h : H.IsSemiAlgOrder d D m) :
    H.IsSemiAlgOrder d' D' m' := by
  rcases h with ⟨P, f, Φ, hdeg, rfl⟩
  let P' : V → Fin d' → ℝ := fun v c ↦ if hc : c.val < d then P v ⟨c.val, hc⟩ else 0
  let ι : Fin r × Fin d → Fin r × Fin d' := fun p ↦ (p.1, Fin.castLE hd p.2)
  let f' : Fin m' → MvPolynomial (Fin r × Fin d') ℝ :=
    fun j ↦ if hj : j.val < m then MvPolynomial.rename ι (f ⟨j.val, hj⟩) else 1
  let Φ' : (Fin m' → SignType) → Bool := fun s ↦ Φ (fun j ↦ s (Fin.castLE hm j))
  have heval_lt : ∀ (j : Fin m') (hj : j.val < m) (w : Fin r → V),
      semiAlgEval P' (MvPolynomial.rename ι (f ⟨j.val, hj⟩)) w =
          semiAlgEval P (f ⟨j.val, hj⟩) w := by
    intro j hj w
    simp only [semiAlgEval_def, MvPolynomial.eval_rename]
    refine congrArg (fun g ↦ MvPolynomial.eval g (f ⟨j.val, hj⟩)) ?_
    funext p
    simp [ι, P', p.2.isLt]
  refine ⟨P', f', Φ', fun j ↦ ?_, ?_⟩
  · by_cases hj : j.val < m
    · simp only [f', hj, ↓reduceDIte]
      exact (MvPolynomial.totalDegree_rename_le ι _).trans ((hdeg ⟨j.val, hj⟩).trans hD)
    · simp [f', hj]
  · ext e; simp only [mem_semiAlgHypergraph_edges_iff]; refine exists_congr fun he ↦ ?_
    simp only [Φ']
    have hvec : (fun j : Fin m ↦ semiAlgSignVec P' f' (e.orderEmbOfFin he) (Fin.castLE hm j)) =
        semiAlgSignVec P f (e.orderEmbOfFin he) := by
      funext j
      have hj : (Fin.castLE hm j).val < m := j.isLt
      simp only [semiAlgSignVec_apply]
      have hf : f' (Fin.castLE hm j) = MvPolynomial.rename ι (f j) := by
        dsimp only [f']; split_ifs
        exact congrArg (fun x ↦ MvPolynomial.rename ι (f x)) (Fin.ext rfl)
      rw [hf]
      have heval : semiAlgEval P' (MvPolynomial.rename ι (f j)) (e.orderEmbOfFin he) =
          semiAlgEval P (f j) (e.orderEmbOfFin he) := by
        simpa [Fin.ext_iff] using heval_lt (Fin.castLE hm j) hj (e.orderEmbOfFin he)
      rw [heval]
    rw [hvec]

/-- Parameter monotonicity for `IsSemiAlg` on arbitrary finite vertex types. -/
theorem IsSemiAlg.mono [Fintype W] {H : UniformHypergraph r W}
    (hd : d ≤ d') (hD : D ≤ D') (hm : m ≤ m') (h : H.IsSemiAlg d D m) :
    H.IsSemiAlg d' D' m' := by
  rcases h with ⟨σ, hσ⟩; exact ⟨σ, hσ.mono hd hD hm⟩

/-- Parameter monotonicity for `IsRobustSemiAlgOrder` on `2`-uniform hypergraphs. -/
theorem IsRobustSemiAlgOrder.mono [Fintype V] [LinearOrder V] {H : UniformHypergraph 2 V}
    (hd : d ≤ d') (hD : D ≤ D') (hm : m ≤ m') (h : H.IsRobustSemiAlgOrder d D m) :
    H.IsRobustSemiAlgOrder d' D' m' := by
  rcases h with ⟨P, f, Φ, hdeg, hrob, rfl⟩
  let P' : V → Fin d' → ℝ := fun v c ↦ if hc : c.val < d then P v ⟨c.val, hc⟩ else 0
  let ι : Fin 2 × Fin d → Fin 2 × Fin d' := fun p ↦ (p.1, Fin.castLE hd p.2)
  let f' : Fin m' → MvPolynomial (Fin 2 × Fin d') ℝ :=
    fun j ↦ if hj : j.val < m then MvPolynomial.rename ι (f ⟨j.val, hj⟩) else 1
  let Φ' : (Fin m' → SignType) → Bool := fun s ↦ Φ (fun j ↦ s (Fin.castLE hm j))
  have heval_lt : ∀ (j : Fin m') (hj : j.val < m) (w : Fin 2 → V),
      semiAlgEval P' (MvPolynomial.rename ι (f ⟨j.val, hj⟩)) w =
          semiAlgEval P (f ⟨j.val, hj⟩) w := by
    intro j hj w; simp only [semiAlgEval_def, MvPolynomial.eval_rename]
    refine congrArg (fun g ↦ MvPolynomial.eval g (f ⟨j.val, hj⟩)) (funext fun p ↦ ?_)
    simp [ι, P', p.2.isLt]
  refine ⟨P', f', Φ', fun j ↦ ?_, fun j u v ↦ ?_, ?_⟩
  · by_cases hj : j.val < m
    · simp only [f', hj, ↓reduceDIte]
      exact (MvPolynomial.totalDegree_rename_le ι _).trans ((hdeg ⟨j.val, hj⟩).trans hD)
    · simp [f', hj]
  · by_cases hj : j.val < m
    · simp only [f', hj, ↓reduceDIte, heval_lt j hj]; exact hrob ⟨j.val, hj⟩ u v
    · simp [f', hj, semiAlgEval_def]
  · ext e; simp only [mem_semiAlgHypergraph_edges_iff]; refine exists_congr fun he ↦ ?_
    simp only [Φ']
    have hvec : (fun j : Fin m ↦ semiAlgSignVec P' f' (e.orderEmbOfFin he) (Fin.castLE hm j)) =
        semiAlgSignVec P f (e.orderEmbOfFin he) := by
      funext j
      have hj : (Fin.castLE hm j).val < m := j.isLt
      simp only [semiAlgSignVec_apply]
      have hf : f' (Fin.castLE hm j) = MvPolynomial.rename ι (f j) := by
        dsimp only [f']; split_ifs
        exact congrArg (fun x ↦ MvPolynomial.rename ι (f x)) (Fin.ext rfl)
      rw [hf]
      have heval : semiAlgEval P' (MvPolynomial.rename ι (f j)) (e.orderEmbOfFin he) =
          semiAlgEval P (f j) (e.orderEmbOfFin he) := by
        simpa [Fin.ext_iff] using heval_lt (Fin.castLE hm j) hj (e.orderEmbOfFin he)
      rw [heval]
    rw [hvec]

/-- Parameter monotonicity for `IsRobustSemiAlg` on arbitrary finite vertex types. -/
theorem IsRobustSemiAlg.mono [Fintype W] {H : UniformHypergraph 2 W}
    (hd : d ≤ d') (hD : D ≤ D') (hm : m ≤ m') (h : H.IsRobustSemiAlg d D m) :
    H.IsRobustSemiAlg d' D' m' := by
  rcases h with ⟨σ, hσ⟩; exact ⟨σ, hσ.mono hd hD hm⟩

/-- Strict monotone maps commute with `Finset.orderEmbOfFin`. -/
lemma orderEmbOfFin_map_of_strictMono [LinearOrder U] [LinearOrder V] {ι : U → V}
    (hι : StrictMono ι) (e : Finset U) {n : ℕ} (he : #e = n) :
    ((e.map ⟨ι, hι.injective⟩).orderEmbOfFin (by simpa using he) : Fin n → V) =
      ι ∘ e.orderEmbOfFin he := by
  symm
  apply orderEmbOfFin_unique (by simpa using he)
  · intro i
    exact mem_map.mpr ⟨e.orderEmbOfFin he i, orderEmbOfFin_mem e he i, rfl⟩
  · exact hι.comp (e.orderEmbOfFin he).strictMono

/-- Pulling back a `semiAlgHypergraph` along a strictly monotone map `ι : U → V` agrees on all
`r`-subsets with mapping edges along `ι`. -/
theorem mem_semiAlgHypergraph_edges_of_strictMono [Fintype U] [LinearOrder U] [Fintype V]
    [LinearOrder V] {ι : U → V} (hι : StrictMono ι) (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Φ : (Fin m → SignType) → Bool)
    (e : Finset U) :
    e ∈ (semiAlgHypergraph (P ∘ ι) f Φ).edges ↔
      e.map ⟨ι, hι.injective⟩ ∈ (semiAlgHypergraph P f Φ).edges := by
  simp only [mem_semiAlgHypergraph_edges_iff, card_map]
  refine exists_congr fun he ↦ ?_
  rw [orderEmbOfFin_map_of_strictMono hι e he]
  rfl

/-- Pulling back along a strictly monotone induced embedding preserves `IsSemiAlgOrder`. -/
theorem IsSemiAlgOrder.of_strictMono [Fintype U] [LinearOrder U] [Fintype V] [LinearOrder V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} {ι : U → V} (hι : StrictMono ι)
    (hmem : ∀ e : Finset U, #e = r → (e ∈ F.edges ↔ e.map ⟨ι, hι.injective⟩ ∈ H.edges))
    (hH : H.IsSemiAlgOrder d D m) : F.IsSemiAlgOrder d D m := by
  rcases hH with ⟨P, f, Φ, hdeg, rfl⟩
  refine ⟨P ∘ ι, f, Φ, hdeg, ?_⟩
  ext e
  by_cases her : #e = r
  · rw [hmem e her, mem_semiAlgHypergraph_edges_of_strictMono hι]
  · constructor <;> intro h
    · exact absurd (F.edge_card e h) her
    · rcases mem_semiAlgHypergraph_edges_iff.mp h with ⟨hc, _⟩
      exact absurd hc her

/-- Pulling back along a strictly monotone induced embedding preserves `IsRobustSemiAlgOrder`. -/
theorem IsRobustSemiAlgOrder.of_strictMono [Fintype U] [LinearOrder U] [Fintype V] [LinearOrder V]
    {F : UniformHypergraph 2 U} {H : UniformHypergraph 2 V} {ι : U → V} (hι : StrictMono ι)
    (hmem : ∀ e : Finset U, #e = 2 → (e ∈ F.edges ↔ e.map ⟨ι, hι.injective⟩ ∈ H.edges))
    (hH : H.IsRobustSemiAlgOrder d D m) : F.IsRobustSemiAlgOrder d D m := by
  rcases hH with ⟨P, f, Φ, hdeg, hrob, rfl⟩
  refine ⟨P ∘ ι, f, Φ, hdeg, fun j u v ↦ ?_, ?_⟩
  · have heval : semiAlgEval (P ∘ ι) (f j) ![u, v] = semiAlgEval P (f j) ![ι u, ι v] := by
      simp only [semiAlgEval_def]
      refine congrArg (fun g ↦ MvPolynomial.eval g (f j)) ?_
      funext p
      rcases p with ⟨i, c⟩
      fin_cases i <;> rfl
    rw [heval]
    exact hrob j (ι u) (ι v)
  · ext e
    by_cases her : #e = 2
    · rw [hmem e her, mem_semiAlgHypergraph_edges_of_strictMono hι]
    · constructor <;> intro h
      · exact absurd (F.edge_card e h) her
      · rcases mem_semiAlgHypergraph_edges_iff.mp h with ⟨hc, _⟩
        exact absurd hc her

/-- Helper constructing a strictly monotone embedding between canonical `Fin` cardinalities from a
subtype predicate `p : W → Prop` and an ambient enumeration `σ : W ≃ Fin (Fintype.card W)`. -/
lemma exists_fin_strictMono_of_subtype [Fintype W] (p : W → Prop) [DecidablePred p]
    (σ : W ≃ Fin (Fintype.card W)) :
    ∃ (σ' : {w : W // p w} ≃ Fin (Fintype.card {w : W // p w}))
      (ι : Fin (Fintype.card {w : W // p w}) → Fin (Fintype.card W)),
      StrictMono ι ∧ ∀ x : {w : W // p w}, ι (σ' x) = σ x.val := by
  let S : Finset (Fin (Fintype.card W)) :=
    univ.map ((Function.Embedding.subtype p).trans σ.toEmbedding)
  have hS_card : #S = Fintype.card {w : W // p w} := by
    simp [S]
  let iso : Fin (Fintype.card {w : W // p w}) ≃o S := S.orderIsoOfFin hS_card
  have hmem_S : ∀ x : {w : W // p w}, σ x.val ∈ S := fun x ↦
    mem_map.mpr ⟨x, mem_univ x, rfl⟩
  let eSub : {w : W // p w} ≃ S :=
    { toFun := fun x ↦ ⟨σ x.val, hmem_S x⟩
      invFun := fun y ↦ by
        have hy : ∃ x : {w : W // p w}, σ x.val = y.val := by
          rcases mem_map.mp y.property with ⟨x, _, hx⟩
          exact ⟨x, hx⟩
        exact ⟨σ.symm y.val, by
          rcases hy with ⟨x, hx⟩
          have hxeq : σ.symm y.val = x.val := by rw [← hx, σ.symm_apply_apply]
          rw [hxeq]
          exact x.property⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.val) }
  refine ⟨eSub.trans iso.symm.toEquiv, S.orderEmbOfFin hS_card,
    (S.orderEmbOfFin hS_card).strictMono, fun x ↦ ?_⟩
  change ↑(iso (iso.symm (eSub x))) = σ x.val
  rw [iso.apply_symm_apply]
  rfl

/-- Pullback identity between `σ'` and `σ` on subtype edge finsets. -/
lemma map_subtype_edge_eq [Fintype W] {p : W → Prop} [DecidablePred p]
    {σ : W ≃ Fin (Fintype.card W)}
    {σ' : {w : W // p w} ≃ Fin (Fintype.card {w : W // p w})}
    {ι : Fin (Fintype.card {w : W // p w}) → Fin (Fintype.card W)}
    (hι : StrictMono ι) (hcomm : ∀ x : {w : W // p w}, ι (σ' x) = σ x.val)
    (e : Finset (Fin (Fintype.card {v : W // p v}))) :
    (e.map ⟨ι, hι.injective⟩).map σ.symm.toEmbedding =
      (e.map σ'.symm.toEmbedding).map (Function.Embedding.subtype p) := by
  ext w
  simp only [mem_map, Function.Embedding.coeFn_mk, Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨(σ'.symm i).val, (σ'.symm i).property, ⟨i, hi, rfl⟩, ?_⟩
    have hc := hcomm (σ'.symm i)
    rw [σ'.apply_symm_apply] at hc
    rw [hc, σ.symm_apply_apply]
  · rintro ⟨w, hw, ⟨i, hi, hwi⟩, rfl⟩
    refine ⟨ι i, ⟨i, hi, rfl⟩, ?_⟩
    have hval : (σ'.symm i).val = w := congrArg Subtype.val hwi
    have hx : σ'.symm i = ⟨w, hw⟩ := Subtype.ext hval
    have hc := hcomm ⟨w, hw⟩
    rw [← hx, σ'.apply_symm_apply] at hc
    rw [hc, σ.symm_apply_apply, hval]

/-- Subtype-induced subhypergraph heredity for `IsSemiAlg`. -/
theorem IsSemiAlg.induceSubtype [Fintype W] {H : UniformHypergraph r W} (p : W → Prop)
    [DecidablePred p] (hH : H.IsSemiAlg d D m) : (H.subtypeInduce p).IsSemiAlg d D m := by
  rcases hH with ⟨σ, hσ⟩
  rcases exists_fin_strictMono_of_subtype p σ with ⟨σ', ι, hι, hcomm⟩
  refine ⟨σ', IsSemiAlgOrder.of_strictMono hι (fun e _ ↦ ?_) hσ⟩
  rw [mem_mapEquiv_edges_iff, mem_induceSubtype_edges_iff, mem_mapEquiv_edges_iff,
    map_subtype_edge_eq hι hcomm]

/-- Subtype-induced subhypergraph heredity for `IsRobustSemiAlg`. -/
theorem IsRobustSemiAlg.induceSubtype [Fintype W] {H : UniformHypergraph 2 W} (p : W → Prop)
    [DecidablePred p] (hH : H.IsRobustSemiAlg d D m) :
    (H.subtypeInduce p).IsRobustSemiAlg d D m := by
  rcases hH with ⟨σ, hσ⟩
  rcases exists_fin_strictMono_of_subtype p σ with ⟨σ', ι, hι, hcomm⟩
  refine ⟨σ', IsRobustSemiAlgOrder.of_strictMono hι (fun e _ ↦ ?_) hσ⟩
  rw [mem_mapEquiv_edges_iff, mem_induceSubtype_edges_iff, mem_mapEquiv_edges_iff,
    map_subtype_edge_eq hι hcomm]

/-- Complementation of `semiAlgHypergraph P f Φ` negates `Φ`. -/
theorem compl_semiAlgHypergraph [Fintype V] [LinearOrder V] (P : V → Fin d → ℝ)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Φ : (Fin m → SignType) → Bool) :
    (semiAlgHypergraph P f Φ).edgeCompl = semiAlgHypergraph P f (fun s ↦ !Φ s) := by
  ext e
  by_cases her : #e = r
  · simp [mem_edgeCompl_edges_iff, mem_semiAlgHypergraph_edges_of_card her, her]
  · simp [mem_edgeCompl_edges_iff, her]

/-- Complementation preserves `IsSemiAlgOrder`. -/
theorem IsSemiAlgOrder.compl [Fintype V] [LinearOrder V] {H : UniformHypergraph r V}
    (h : H.IsSemiAlgOrder d D m) : H.edgeCompl.IsSemiAlgOrder d D m := by
  rcases h with ⟨P, f, Φ, hdeg, rfl⟩
  exact ⟨P, f, fun s ↦ !Φ s, hdeg, compl_semiAlgHypergraph P f Φ⟩

/-- Complementation equivalence for `IsSemiAlgOrder`. -/
@[simp, grind =] theorem isSemiAlgOrder_compl_iff [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} : H.edgeCompl.IsSemiAlgOrder d D m ↔ H.IsSemiAlgOrder d D m :=
  ⟨fun h ↦ edgeCompl_edgeCompl H ▸ h.compl, IsSemiAlgOrder.compl⟩

/-- Complementation equivalence for `IsSemiAlg`. -/
@[simp, grind =] theorem isSemiAlg_compl_iff [Fintype W] [DecidableEq W]
    {H : UniformHypergraph r W} : H.edgeCompl.IsSemiAlg d D m ↔ H.IsSemiAlg d D m := by
  simp only [isSemiAlg_def, mapEquiv_compl, isSemiAlgOrder_compl_iff]

/-- Complementation preserves `IsRobustSemiAlgOrder`. -/
theorem IsRobustSemiAlgOrder.compl [Fintype V] [LinearOrder V] {H : UniformHypergraph 2 V}
    (h : H.IsRobustSemiAlgOrder d D m) : H.edgeCompl.IsRobustSemiAlgOrder d D m := by
  rcases h with ⟨P, f, Φ, hdeg, hrob, rfl⟩
  exact ⟨P, f, fun s ↦ !Φ s, hdeg, hrob, compl_semiAlgHypergraph P f Φ⟩

/-- Complementation equivalence for `IsRobustSemiAlgOrder`. -/
@[simp, grind =] theorem isRobustSemiAlgOrder_compl_iff [Fintype V] [LinearOrder V]
    {H : UniformHypergraph 2 V} :
    H.edgeCompl.IsRobustSemiAlgOrder d D m ↔ H.IsRobustSemiAlgOrder d D m :=
  ⟨fun h ↦ edgeCompl_edgeCompl H ▸ h.compl, IsRobustSemiAlgOrder.compl⟩

/-- Complementation equivalence for `IsRobustSemiAlg`. -/
@[simp, grind =] theorem isRobustSemiAlg_compl_iff [Fintype W] [DecidableEq W]
    {H : UniformHypergraph 2 W} : H.edgeCompl.IsRobustSemiAlg d D m ↔ H.IsRobustSemiAlg d D m := by
  simp only [isRobustSemiAlg_def, mapEquiv_compl, isRobustSemiAlgOrder_compl_iff]

/-- Helper identifying pushforwards along `ψ.toEquiv` for an isomorphism `ψ : F.Iso H`. -/
lemma mapEquiv_eq_of_iso {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (ψ : F.Iso H) : F.mapEquiv ψ.toEquiv = H := by
  ext e
  rw [mem_mapEquiv_edges_iff]
  by_cases her : #e = r
  · have he' : #(e.map ψ.toEquiv.symm.toEmbedding) = r := by simpa using her
    rw [ψ.mem_edges_iff he']
    have hmap : (e.map ψ.toEquiv.symm.toEmbedding).map ψ.toEquiv.toEmbedding = e := by
      ext v
      simp
    rw [hmap]
  · constructor <;> intro h
    · have hc := F.edge_card _ h
      rw [card_map] at hc
      exact absurd hc her
    · exact absurd (H.edge_card e h) her

/-- Strict monotonicity of `finCongr h`. -/
lemma strictMono_finCongr {a b : ℕ} (h : a = b) : StrictMono (finCongr h) := by
  intro i j hij
  exact hij

/-- Helper transporting `Fin`-enumerated pushforwards across an isomorphism `ψ : F.Iso H`. -/
lemma exists_fin_pushforward_of_iso [Fintype U] [Fintype V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (ψ : F.Iso H) (σ : U ≃ Fin (Fintype.card U)) :
    ∃ (τ : V ≃ Fin (Fintype.card V)) (hcard : Fintype.card U = Fintype.card V),
      H.mapEquiv τ = (F.mapEquiv σ).mapEquiv (finCongr hcard) := by
  have hcard : Fintype.card U = Fintype.card V := Fintype.card_congr ψ.toEquiv
  let τ : V ≃ Fin (Fintype.card V) := ψ.toEquiv.symm.trans (σ.trans (finCongr hcard))
  refine ⟨τ, hcard, ?_⟩
  rw [← mapEquiv_eq_of_iso ψ, mapEquiv_trans, mapEquiv_trans]
  refine congrArg (fun e ↦ F.mapEquiv e) (Equiv.ext fun x ↦ ?_)
  change τ (ψ.toEquiv x) = (finCongr hcard) (σ x)
  simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Isomorphism invariance of `IsSemiAlg`. -/
theorem Iso.isSemiAlg_iff [Fintype U] [Fintype V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (ψ : F.Iso H) :
    F.IsSemiAlg d D m ↔ H.IsSemiAlg d D m := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · rcases exists_fin_pushforward_of_iso ψ σ with ⟨τ, hcard, heq⟩
    exact ⟨τ, heq ▸ IsSemiAlgOrder.of_strictMono (strictMono_finCongr hcard.symm)
      (fun e _ ↦ by rw [mem_mapEquiv_edges_iff]; rfl) hσ⟩
  · rcases exists_fin_pushforward_of_iso ψ.symm τ with ⟨σ, hcard, heq⟩
    exact ⟨σ, heq ▸ IsSemiAlgOrder.of_strictMono (strictMono_finCongr hcard.symm)
      (fun e _ ↦ by rw [mem_mapEquiv_edges_iff]; rfl) hτ⟩

/-- Isomorphism invariance of `IsRobustSemiAlg`. -/
theorem Iso.isRobustSemiAlg_iff [Fintype U] [Fintype V] {F : UniformHypergraph 2 U}
    {H : UniformHypergraph 2 V} (ψ : F.Iso H) :
    F.IsRobustSemiAlg d D m ↔ H.IsRobustSemiAlg d D m := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · rcases exists_fin_pushforward_of_iso ψ σ with ⟨τ, hcard, heq⟩
    exact ⟨τ, heq ▸ IsRobustSemiAlgOrder.of_strictMono (strictMono_finCongr hcard.symm)
      (fun e _ ↦ by rw [mem_mapEquiv_edges_iff]; rfl) hσ⟩
  · rcases exists_fin_pushforward_of_iso ψ.symm τ with ⟨σ, hcard, heq⟩
    exact ⟨σ, heq ▸ IsRobustSemiAlgOrder.of_strictMono (strictMono_finCongr hcard.symm)
      (fun e _ ↦ by rw [mem_mapEquiv_edges_iff]; rfl) hτ⟩

/-- Total degree of `-p` is bounded by `p.totalDegree`. -/
private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  have hsmul : (-p : MvPolynomial σ ℝ) = (-1 : ℝ) • p := by simp
  rw [hsmul]
  exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) p

/-- Recovering `SignType.sign t` from the strict-negativity Booleans `decide (t < 0)` and
`decide (-t < 0)`. -/
private lemma sign_from_neg_bits (t : ℝ) :
    (if decide (t < 0) then (-1 : SignType) else if decide (-t < 0) then 1 else 0) =
      SignType.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnt : ¬ (-t < 0) := by linarith
    simp [ht, _root_.sign_neg ht]
  · simp
  · have hnt : ¬ (t < 0) := by linarith
    have hpt : -t < 0 := by linarith
    simp [hnt, hpt, _root_.sign_pos ht]

/-- Explicit decomposition of `semiAlgHypergraph P f Φ` as a Boolean combination of `2 * m`
strict-negativity hypergraphs determined by `f_j` and `-f_j`. -/
theorem exists_boolComb_strictNeg_of_semiAlgHypergraph [Fintype V] [LinearOrder V]
    (P : V → Fin d → ℝ) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Φ : (Fin m → SignType) → Bool) :
    ∃ (g : Fin (2 * m) → MvPolynomial (Fin r × Fin d) ℝ) (φ : (Fin (2 * m) → Bool) → Bool),
      (∀ ℓ, (g ℓ).totalDegree ≤ Finset.univ.sup (fun j ↦ (f j).totalDegree)) ∧
      (∀ j : Fin m, g ⟨2 * j.val, by omega⟩ = f j ∧ g ⟨2 * j.val + 1, by omega⟩ = -f j) ∧
      semiAlgHypergraph P f Φ =
        boolCombHypergraph
          (fun ℓ ↦ semiAlgHypergraph P (fun _ : Fin 1 ↦ g ℓ) (fun s ↦ decide (s 0 = -1))) φ := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨Fin.elim0, fun _ ↦ Φ Fin.elim0, fun ℓ ↦ Fin.elim0 ℓ, fun j ↦ Fin.elim0 j, ?_⟩
    ext e
    by_cases her : #e = r
    · rw [mem_semiAlgHypergraph_edges_of_card her, mem_boolCombHypergraph_edges_iff]
      simp only [her, true_and]
      have hvec : semiAlgSignVec P f (e.orderEmbOfFin her) = Fin.elim0 := by
        funext j
        exact Fin.elim0 j
      rw [hvec]
    · simp [her]
  · let g : Fin (2 * m) → MvPolynomial (Fin r × Fin d) ℝ := fun ℓ ↦
      if hpar : ℓ.val % 2 = 0 then f ⟨ℓ.val / 2, by omega⟩ else -f ⟨ℓ.val / 2, by omega⟩
    let φ : (Fin (2 * m) → Bool) → Bool := fun b ↦
      Φ (fun j ↦ if b ⟨2 * j.val, by omega⟩ then -1 else if b ⟨2 * j.val +
          1, by omega⟩ then 1 else 0)
    have hsup : ∀ j : Fin m, (f j).totalDegree ≤ Finset.univ.sup (fun i ↦ (f i).totalDegree) :=
      fun j ↦ Finset.le_sup (f := fun i ↦ (f i).totalDegree) (mem_univ j)
    refine ⟨g, φ, fun ℓ ↦ ?_, fun j ↦ ?_, ?_⟩
    · dsimp only [g]
      split_ifs with hpar
      · exact hsup ⟨ℓ.val / 2, by omega⟩
      · exact (totalDegree_neg_le _).trans (hsup ⟨ℓ.val / 2, by omega⟩)
    · constructor
      · have h0 : (2 * j.val) % 2 = 0 := by omega
        have hdiv : (2 * j.val) / 2 = j.val := by omega
        simp only [g, h0, ↓reduceDIte]
        congr 1
        exact Fin.ext hdiv
      · have h1 : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
        have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
        simp only [g, h1, ↓reduceDIte, neg_inj]
        congr 1
        exact Fin.ext hdiv
    · ext e
      by_cases her : #e = r
      · rw [mem_semiAlgHypergraph_edges_of_card her, mem_boolCombHypergraph_edges_iff]
        simp only [her, true_and, φ]
        have hvec :
            (fun j : Fin m ↦
              if (@decide (e ∈ (semiAlgHypergraph P (fun _ : Fin 1 ↦ g ⟨2 * j.val, by omega⟩)
                    (fun s ↦ decide (s 0 = -1))).edges) (Classical.propDecidable _)) = true
              then (-1 : SignType)
              else if (@decide
                    (e ∈ (semiAlgHypergraph P (fun _ : Fin 1 ↦ g ⟨2 * j.val + 1, by omega⟩)
                      (fun s ↦ decide (s 0 = -1))).edges) (Classical.propDecidable _)) = true
              then 1 else 0) =
            semiAlgSignVec P f (e.orderEmbOfFin her) := by
          funext j
          have h0 : (2 * j.val) % 2 = 0 := by omega
          have hdiv0 : (2 * j.val) / 2 = j.val := by omega
          have h1 : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
          have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
          have hg0 : g ⟨2 * j.val, by omega⟩ = f j := by
            simp only [g, h0, ↓reduceDIte]
            exact congrArg f (Fin.ext hdiv0)
          have hg1 : g ⟨2 * j.val + 1, by omega⟩ = -f j := by
            simp only [g, h1, ↓reduceDIte, neg_inj]
            exact congrArg f (Fin.ext hdiv1)
          have hmem0 : e ∈ (semiAlgHypergraph P (fun _ : Fin 1 ↦ g ⟨2 * j.val, by omega⟩)
                (fun s ↦ decide (s 0 = -1))).edges ↔
              semiAlgEval P (f j) (e.orderEmbOfFin her) < 0 := by
            rw [mem_semiAlgHypergraph_edges_of_card her, decide_eq_true_eq, semiAlgSignVec_apply,
              _root_.sign_eq_neg_one_iff]
            have heval0 : semiAlgEval P (g ⟨2 * j.val, by omega⟩) (e.orderEmbOfFin her) =
                semiAlgEval P (f j) (e.orderEmbOfFin her) := by
              change semiAlgEval P (g ⟨2 * j.val, by omega⟩) (e.orderEmbOfFin her) =
                semiAlgEval P (f j) (e.orderEmbOfFin her)
              rw [hg0]
            exact Iff.trans (by rw [heval0]) Iff.rfl
          have hmem1 : e ∈ (semiAlgHypergraph P (fun _ : Fin 1 ↦ g ⟨2 * j.val + 1, by omega⟩)
                (fun s ↦ decide (s 0 = -1))).edges ↔
              -semiAlgEval P (f j) (e.orderEmbOfFin her) < 0 := by
            rw [mem_semiAlgHypergraph_edges_of_card her, decide_eq_true_eq, semiAlgSignVec_apply,
              _root_.sign_eq_neg_one_iff]
            have heval1 : semiAlgEval P (g ⟨2 * j.val + 1, by omega⟩) (e.orderEmbOfFin her) =
                -semiAlgEval P (f j) (e.orderEmbOfFin her) := by
              change semiAlgEval P (g ⟨2 * j.val + 1, by omega⟩) (e.orderEmbOfFin her) =
                -semiAlgEval P (f j) (e.orderEmbOfFin her)
              rw [hg1, semiAlgEval_neg]
            exact Iff.trans (by rw [heval1]) Iff.rfl
          have hb0 : @decide (e ∈ (semiAlgHypergraph P (fun _ : Fin 1 ↦ g ⟨2 * j.val, by omega⟩)
                (fun s ↦ decide (s 0 = -1))).edges) (Classical.propDecidable _) =
              decide (semiAlgEval P (f j) (e.orderEmbOfFin her) < 0) :=
            decide_eq_decide.mpr hmem0
          have hb1 : @decide (e ∈ (semiAlgHypergraph P (fun _ : Fin 1 ↦ g ⟨2 * j.val + 1, by omega⟩)
                (fun s ↦ decide (s 0 = -1))).edges) (Classical.propDecidable _) =
              decide (-semiAlgEval P (f j) (e.orderEmbOfFin her) < 0) :=
            decide_eq_decide.mpr hmem1
          rw [hb0, hb1, sign_from_neg_bits]
          rfl
        rw [hvec]
      · simp [her]

/-- Every `r`-uniform hypergraph of order-fixed semi-algebraic complexity `(d, D, m)` is a Boolean
combination of `2 * m` hypergraphs of order-fixed semi-algebraic complexity `(d, D, 1)`. -/
theorem IsSemiAlgOrder.exists_isBoolComb_two_mul [Fintype V] [LinearOrder V]
    {H : UniformHypergraph r V} (h : H.IsSemiAlgOrder d D m) :
    ∃ F : Fin (2 * m) → UniformHypergraph r V,
      (∀ ℓ, (F ℓ).IsSemiAlgOrder d D 1) ∧ H.IsBoolComb F := by
  rcases h with ⟨P, f, Φ, hdeg, rfl⟩
  rcases exists_boolComb_strictNeg_of_semiAlgHypergraph P f Φ with ⟨g, φ, _, hg_pair, hEq⟩
  refine ⟨fun ℓ ↦ semiAlgHypergraph P (fun _ : Fin 1 ↦ g ℓ) (fun s ↦ decide (s 0 = -1)),
    fun ℓ ↦ ?_, φ, hEq⟩
  refine ⟨P, fun _ : Fin 1 ↦ g ℓ, fun s ↦ decide (s 0 = -1), fun _ ↦ ?_, rfl⟩
  have hm : 0 < m := by
    have hlt : ℓ.val < 2 * m := ℓ.isLt
    omega
  let j : Fin m := ⟨ℓ.val / 2, by omega⟩
  rcases hg_pair j with ⟨hg0, hg1⟩
  by_cases hpar : ℓ.val % 2 = 0
  · have hℓ : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = ℓ := Fin.ext (by dsimp [j]; omega)
    rw [← hℓ, hg0]
    exact hdeg j
  · have hℓ : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = ℓ := Fin.ext (by dsimp [j]; omega)
    rw [← hℓ, hg1]
    exact (totalDegree_neg_le _).trans (hdeg j)

end ClosureAndMonotonicity

/-! ### 4. Epsilon perturbation to robust semi-algebraic graphs -/

section RobustPerturbation

variable {d D m : ℕ} {V W : Type*}

/-- Recovering `SignType.sign t` from `(SignType.sign (t + ε), SignType.sign (t - ε))` whenever
`0 < ε` and either `t = 0` or `ε < |t|`. -/
private lemma sign_from_eps_pair {t ε : ℝ} (hε : 0 < ε) (hsep : t ≠ 0 → ε < |t|) :
    (if SignType.sign (t + ε) = 1 ∧ SignType.sign (t - ε) = 1 then (1 : SignType)
      else if SignType.sign (t + ε) = -1 ∧ SignType.sign (t - ε) = -1 then -1 else 0) =
      SignType.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hlt : ε < -t := by simpa [abs_of_neg ht] using hsep ht.ne
    have h1 : t + ε < 0 := by linarith
    have h2 : t - ε < 0 := by linarith
    simp [_root_.sign_neg ht, _root_.sign_neg h1, _root_.sign_neg h2]
  · have h1 : (0 : ℝ) + ε > 0 := by linarith
    have h2 : (0 : ℝ) - ε < 0 := by linarith
    have hs1 : SignType.sign ((0 : ℝ) + ε) = 1 := _root_.sign_pos h1
    have hs2 : SignType.sign ((0 : ℝ) - ε) = -1 := _root_.sign_neg h2
    simp only [zero_add, zero_sub] at hs1 hs2
    simp [hs1, hs2]
  · have hlt : ε < t := by simpa [abs_of_pos ht] using hsep ht.ne'
    have h1 : t + ε > 0 := by linarith
    have h2 : t - ε > 0 := by linarith
    simp [_root_.sign_pos ht, _root_.sign_pos h1, _root_.sign_pos h2]

/-- Total degree of `f + C c` is at most `f.totalDegree`. -/
private lemma totalDegree_add_C_le {σ : Type*} (f : MvPolynomial σ ℝ) (c : ℝ) :
    (f + MvPolynomial.C c).totalDegree ≤ f.totalDegree := by
  have hdeg : (MvPolynomial.C c : MvPolynomial σ ℝ).totalDegree = 0 := MvPolynomial.totalDegree_C c
  exact (MvPolynomial.totalDegree_add f (MvPolynomial.C c)).trans (by simp [hdeg])

/-- Total degree of `f - C c` is at most `f.totalDegree`. -/
private lemma totalDegree_sub_C_le {σ : Type*} (f : MvPolynomial σ ℝ) (c : ℝ) :
    (f - MvPolynomial.C c).totalDegree ≤ f.totalDegree := by
  have hsub : f - MvPolynomial.C c = f + MvPolynomial.C (-c) := by simp [sub_eq_add_neg]
  rw [hsub]
  exact totalDegree_add_C_le f (-c)

/-- **Epsilon perturbation lemma** (`lem:hg_robust_perturbation`): every `2`-uniform hypergraph on
a finite linearly ordered vertex set `V` that is semi-algebraic of complexity `(d, D, m)` is
robustly semi-algebraic of complexity `(d, D, 2 * m)` with respect to the same order. -/
theorem IsSemiAlgOrder.isRobustSemiAlgOrder [Fintype V] [LinearOrder V]
    {H : UniformHypergraph 2 V} (h : H.IsSemiAlgOrder d D m) :
    H.IsRobustSemiAlgOrder d D (2 * m) := by
  classical
  rcases h with ⟨P, f, Φ, hdeg, rfl⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨P, Fin.elim0, fun _ ↦ Φ Fin.elim0, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, ?_⟩
    ext e
    by_cases he : #e = 2
    · rw [mem_semiAlgHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
      have hvec : semiAlgSignVec P f (e.orderEmbOfFin he) = Fin.elim0 := by
        funext j
        exact Fin.elim0 j
      rw [hvec]
    · simp [he]
  · let vals : Finset ℝ :=
      ((univ ×ˢ univ ×ˢ univ : Finset (Fin m × V × V)).image
        (fun x ↦ |semiAlgEval P (f x.1) ![x.2.1, x.2.2]|)).filter (· ≠ 0)
    have hvals_pos : ∀ x ∈ vals, 0 < x := by
      intro x hx
      rcases mem_filter.mp hx with ⟨himg, hne⟩
      rcases mem_image.mp himg with ⟨⟨j, u, v⟩, _, rfl⟩
      exact lt_of_le_of_ne (abs_nonneg _) hne.symm
    have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ (j : Fin m) (u v : V),
        semiAlgEval P (f j) ![u, v] ≠ 0 → ε < |semiAlgEval P (f j) ![u, v]| := by
      by_cases hne : vals.Nonempty
      · refine ⟨vals.min' hne / 2, half_pos (hvals_pos _ (vals.min'_mem hne)), fun j u v hnz ↦ ?_⟩
        have hmem : |semiAlgEval P (f j) ![u, v]| ∈ vals :=
          mem_filter.mpr ⟨mem_image.mpr ⟨(j, u, v), mem_univ _, rfl⟩, abs_ne_zero.mpr hnz⟩
        have hle : vals.min' hne ≤ |semiAlgEval P (f j) ![u, v]| := vals.min'_le _ hmem
        have hmpos : 0 < vals.min' hne := hvals_pos _ (vals.min'_mem hne)
        linarith
      · refine ⟨1, zero_lt_one, fun j u v hnz ↦
          False.elim (hne ⟨|semiAlgEval P (f j) ![u, v]|, ?_⟩)⟩
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(j, u, v), mem_univ _, rfl⟩, abs_ne_zero.mpr hnz⟩
    rcases hε_exists with ⟨ε, hε_pos, hε_lt⟩
    let g : Fin (2 * m) → MvPolynomial (Fin 2 × Fin d) ℝ := fun ℓ ↦
      if ℓ.val % 2 = 0 then f ⟨ℓ.val / 2, by omega⟩ + MvPolynomial.C ε
      else f ⟨ℓ.val / 2, by omega⟩ - MvPolynomial.C ε
    let Φ' : (Fin (2 * m) → SignType) → Bool := fun s ↦
      Φ (fun j ↦
        if s ⟨2 * j.val, by omega⟩ = 1 ∧ s ⟨2 * j.val + 1, by omega⟩ = 1 then 1
        else if s ⟨2 * j.val, by omega⟩ = -1 ∧ s ⟨2 * j.val + 1, by omega⟩ = -1 then -1 else 0)
    have hnz_shift : ∀ (t : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        (t ≠ 0 → ε < |t|) → t + sgn * ε ≠ 0 := by
      intro t sgn hsgn hsep
      by_cases h0 : t = 0
      · subst h0; rcases hsgn with rfl | rfl <;> linarith
      · have hlt := hsep h0
        rcases lt_trichotomy t 0 with hn | hz | hp
        · rw [abs_of_neg hn] at hlt; rcases hsgn with rfl | rfl <;> linarith
        · exact absurd hz h0
        · rw [abs_of_pos hp] at hlt; rcases hsgn with rfl | rfl <;> linarith
    refine ⟨P, g, Φ', fun ℓ ↦ ?_, fun ℓ u v ↦ ?_, ?_⟩
    · dsimp only [g]; split_ifs
      · exact (totalDegree_add_C_le _ _).trans (hdeg _)
      · exact (totalDegree_sub_C_le _ _).trans (hdeg _)
    · dsimp only [g]; split_ifs
      · simp only [semiAlgEval_add, semiAlgEval_C]
        simpa using hnz_shift _ 1 (Or.inl rfl) (hε_lt _ u v)
      · rw [semiAlgEval_sub, semiAlgEval_C, sub_eq_add_neg]
        simpa using hnz_shift _ (-1) (Or.inr rfl) (hε_lt _ u v)
    · ext e
      by_cases he : #e = 2
      · rw [mem_semiAlgHypergraph_edges_of_card he, mem_semiAlgHypergraph_edges_of_card he]
        simp only [Φ']
        have hvec : (fun j : Fin m ↦
            if semiAlgSignVec P g (e.orderEmbOfFin he) ⟨2 * j.val, by omega⟩ = 1 ∧
                semiAlgSignVec P g (e.orderEmbOfFin he) ⟨2 * j.val + 1, by omega⟩ = 1 then
              (1 : SignType)
            else if semiAlgSignVec P g (e.orderEmbOfFin he) ⟨2 * j.val, by omega⟩ = -1 ∧
                semiAlgSignVec P g (e.orderEmbOfFin he) ⟨2 * j.val + 1, by omega⟩ = -1 then -1
            else 0) = semiAlgSignVec P f (e.orderEmbOfFin he) := by
          funext j
          have hpar0 : (2 * j.val) % 2 = 0 := by omega
          have hdiv0 : (2 * j.val) / 2 = j.val := by omega
          have hpar1 : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
          have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
          have hg0 : g ⟨2 * j.val, by omega⟩ = f j + MvPolynomial.C ε := by
            simp only [g, hpar0, ↓reduceIte]
            exact congrArg (fun p ↦ f p + MvPolynomial.C ε) (Fin.ext hdiv0)
          have hg1 : g ⟨2 * j.val + 1, by omega⟩ = f j - MvPolynomial.C ε := by
            simp only [g, hpar1, ↓reduceIte]
            exact congrArg (fun p ↦ f p - MvPolynomial.C ε) (Fin.ext hdiv1)
          have hw : (e.orderEmbOfFin he : Fin 2 → V) =
              ![e.orderEmbOfFin he 0, e.orderEmbOfFin he 1] := by
            funext i; fin_cases i <;> rfl
          have hsep : semiAlgEval P (f j) (e.orderEmbOfFin he) ≠ 0 →
              ε < |semiAlgEval P (f j) (e.orderEmbOfFin he)| := by
            intro hnz; rw [hw] at hnz ⊢
            exact hε_lt j (e.orderEmbOfFin he 0) (e.orderEmbOfFin he 1) hnz
          simp only [semiAlgSignVec_apply, hg0, hg1, semiAlgEval_add, semiAlgEval_sub,
            semiAlgEval_C]
          exact sign_from_eps_pair hε_pos hsep
        rw [hvec]
      · simp [he]

/-- **Epsilon perturbation theorem on arbitrary finite vertex types**
(`lem:hg_robust_perturbation`): every `2`-uniform hypergraph of semi-algebraic complexity
`(d, D, m)` is robustly semi-algebraic of complexity `(d, D, 2 * m)`. -/
theorem IsSemiAlg.isRobustSemiAlg [Fintype W] {H : UniformHypergraph 2 W}
    (h : H.IsSemiAlg d D m) : H.IsRobustSemiAlg d D (2 * m) := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ, hσ.isRobustSemiAlgOrder⟩

end RobustPerturbation

/-! ### 5. Concrete non-vacuity and separation witnesses on `Fin 3` -/

section Witnesses

/-- Concrete `2`-uniform hypergraph on `Fin 3` with unique edge `{0, 1}`. -/
def singlePairFin3 : UniformHypergraph 2 (Fin 3) :=
  ⟨{({0, 1} : Finset (Fin 3))}, fun e he ↦ by
    rw [mem_singleton] at he; subst he; decide⟩

@[simp, grind =] lemma mem_singlePairFin3_edges_iff {e : Finset (Fin 3)} :
    e ∈ singlePairFin3.edges ↔ e = ({0, 1} : Finset (Fin 3)) :=
  mem_singleton

/-- Exhaustive enumeration of `2`-element subsets of `Fin 3`. -/
lemma fin3_pair_cases (e : Finset (Fin 3)) (he : #e = 2) :
    e = ({0, 1} : Finset (Fin 3)) ∨ e = ({0, 2} : Finset (Fin 3)) ∨
      e = ({1, 2} : Finset (Fin 3)) := by
  revert e he; decide

/-- Strictly increasing enumeration of `{a, b} : Finset (Fin 3)` when `a < b`. -/
lemma orderEmbOfFin_pair_fin3 {a b : Fin 3} (hab : a < b)
    (he : #({a, b} : Finset (Fin 3)) = 2) :
    (({a, b} : Finset (Fin 3)).orderEmbOfFin he : Fin 2 → Fin 3) = ![a, b] := by
  symm
  apply orderEmbOfFin_unique he
  · intro i; fin_cases i <;> simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- `singlePairFin3` is robustly semi-algebraic of complexity `(1, 1, 1)` on `Fin 3`. -/
theorem singlePairFin3_isRobustSemiAlgOrder :
    singlePairFin3.IsRobustSemiAlgOrder 1 1 1 := by
  let P : Fin 3 → Fin 1 → ℝ := fun v _ ↦ (v : ℝ)
  let f : Fin 1 → MvPolynomial (Fin 2 × Fin 1) ℝ :=
    fun _ ↦ MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) - MvPolynomial.C (3 / 2 : ℝ)
  let Φ : (Fin 1 → SignType) → Bool := fun s ↦ decide (s 0 = -1)
  refine ⟨P, f, Φ, fun _ ↦ ?_, fun _ u v ↦ ?_, ?_⟩
  · refine (totalDegree_sub_C_le _ _).trans ((MvPolynomial.totalDegree_add _ _).trans ?_)
    simp [MvPolynomial.totalDegree_X]
  · fin_cases u <;> fin_cases v <;> simp [semiAlgEval_def, f, P] <;> norm_num
  · ext e
    by_cases he : #e = 2
    · rw [mem_singlePairFin3_edges_iff, mem_semiAlgHypergraph_edges_of_card he]
      simp only [Φ, decide_eq_true_eq, semiAlgSignVec_apply, _root_.sign_eq_neg_one_iff]
      rcases fin3_pair_cases e he with rfl | rfl | rfl
      · rw [orderEmbOfFin_pair_fin3 (by decide : (0 : Fin 3) < 1) he]
        simp [semiAlgEval_def, f, P]; norm_num
      · rw [orderEmbOfFin_pair_fin3 (by decide : (0 : Fin 3) < 2) he]
        have hne : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
        simp [semiAlgEval_def, f, P, hne]; norm_num
      · rw [orderEmbOfFin_pair_fin3 (by decide : (1 : Fin 3) < 2) he]
        have hne : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
        simp [semiAlgEval_def, f, P, hne]; norm_num
    · constructor <;> intro hmem
      · exact absurd (singlePairFin3.edge_card e hmem) he
      · rcases mem_semiAlgHypergraph_edges_iff.mp hmem with ⟨hc, _⟩
        exact absurd hc he

/-- No hypergraph with zero defining polynomials (`m = 0`) can distinguish two `r`-subsets: it
must be either empty or complete. -/
theorem empty_or_complete_of_isSemiAlgOrder_zero {V : Type*} [Fintype V] [LinearOrder V]
    {r d D : ℕ} {H : UniformHypergraph r V} (h : H.IsSemiAlgOrder d D 0) :
    (∀ e : Finset V, #e = r → e ∉ H.edges) ∨ (∀ e : Finset V, #e = r → e ∈ H.edges) := by
  rcases h with ⟨P, f, Φ, _, rfl⟩
  by_cases hΦ : Φ Fin.elim0 = true
  · right; intro e he; rw [mem_semiAlgHypergraph_edges_of_card he]
    have hvec : semiAlgSignVec P f (e.orderEmbOfFin he) = Fin.elim0 := funext fun j ↦ Fin.elim0 j
    rw [hvec, hΦ]
  · left; intro e he; rw [mem_semiAlgHypergraph_edges_of_card he]
    have hvec : semiAlgSignVec P f (e.orderEmbOfFin he) = Fin.elim0 := funext fun j ↦ Fin.elim0 j
    rw [hvec]; exact hΦ

/-- `singlePairFin3` is not semi-algebraic of complexity `(d, D, 0)` for any `d, D : ℕ`. -/
theorem not_isSemiAlg_zero_singlePairFin3 (d D : ℕ) :
    ¬ singlePairFin3.IsSemiAlg d D 0 := by
  rintro ⟨σ, hσ⟩
  rcases empty_or_complete_of_isSemiAlgOrder_zero hσ with hemp | hcomp
  · have hmem : ({0, 1} : Finset (Fin 3)).map σ.toEmbedding ∈
        (singlePairFin3.mapEquiv σ).edges := by
      rw [mem_mapEquiv_edges_iff]
      have hmap : (({0, 1} : Finset (Fin 3)).map σ.toEmbedding).map σ.symm.toEmbedding =
          ({0, 1} : Finset (Fin 3)) := by ext v; simp
      rw [hmap, mem_singlePairFin3_edges_iff]
    exact hemp _ (by simp) hmem
  · have hmem : ({0, 2} : Finset (Fin 3)).map σ.toEmbedding ∈
        (singlePairFin3.mapEquiv σ).edges := hcomp _ (by simp)
    rw [mem_mapEquiv_edges_iff] at hmem
    have hmap : (({0, 2} : Finset (Fin 3)).map σ.toEmbedding).map σ.symm.toEmbedding =
        ({0, 2} : Finset (Fin 3)) := by ext v; simp
    rw [hmap, mem_singlePairFin3_edges_iff] at hmem
    exact absurd hmem (by decide)

/-- `[Nontrivial]` non-vacuity and separation witness for `IsSemiAlg` and `IsRobustSemiAlg`:
`singlePairFin3` satisfies both with complexity `(1, 1, 1)` while failing `IsSemiAlg d D 0` for
all `d, D`. -/
theorem exists_nontrivial_isSemiAlg_witnesses :
    ∃ H : UniformHypergraph 2 (Fin 3),
      H.IsSemiAlg 1 1 1 ∧ H.IsRobustSemiAlg 1 1 1 ∧ ∀ d D, ¬ H.IsSemiAlg d D 0 := by
  let σ₀ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  have hsm : StrictMono σ₀.symm := strictMono_finCongr (Fintype.card_fin 3)
  have hmem : ∀ e : Finset (Fin (Fintype.card (Fin 3))), #e = 2 →
      (e ∈ (singlePairFin3.mapEquiv σ₀).edges ↔
        e.map ⟨σ₀.symm, hsm.injective⟩ ∈ singlePairFin3.edges) :=
    fun _ _ ↦ mem_mapEquiv_edges_iff
  have hrob : (singlePairFin3.mapEquiv σ₀).IsRobustSemiAlgOrder 1 1 1 :=
    IsRobustSemiAlgOrder.of_strictMono hsm hmem singlePairFin3_isRobustSemiAlgOrder
  exact ⟨singlePairFin3, ⟨σ₀, hrob.isSemiAlgOrder⟩, ⟨σ₀, hrob⟩,
    not_isSemiAlg_zero_singlePairFin3⟩

/-- Positive and negative witnesses for `IsRobustSemiAlgWitness` on `Fin 3`:
`x_0 - y_0` vanishes on diagonal pairs `(0, 0)` whereas `x_0 - y_0 + 1/2` is robust on `Fin 3`. -/
theorem exists_nontrivial_isRobustSemiAlgWitness_witnesses :
    ∃ (P : Fin 3 → Fin 1 → ℝ) (f_bad f_good : Fin 1 → MvPolynomial (Fin 2 × Fin 1) ℝ),
      ¬ IsRobustSemiAlgWitness P f_bad ∧ IsRobustSemiAlgWitness P f_good := by
  let P : Fin 3 → Fin 1 → ℝ := fun v _ ↦ (v : ℝ)
  let f_bad : Fin 1 → MvPolynomial (Fin 2 × Fin 1) ℝ :=
    fun _ ↦ MvPolynomial.X (0, 0) - MvPolynomial.X (1, 0)
  let f_good : Fin 1 → MvPolynomial (Fin 2 × Fin 1) ℝ :=
    fun _ ↦ MvPolynomial.X (0, 0) - MvPolynomial.X (1, 0) + MvPolynomial.C (1 / 2 : ℝ)
  refine ⟨P, f_bad, f_good, ?_, ?_⟩
  · intro hrob
    have h0 := hrob 0 0 0
    simp [semiAlgEval_def, f_bad, P] at h0
  · intro j u v
    fin_cases u <;> fin_cases v <;> simp [semiAlgEval_def, f_good, P] <;> norm_num

end Witnesses

end TauCeti.UniformHypergraph
