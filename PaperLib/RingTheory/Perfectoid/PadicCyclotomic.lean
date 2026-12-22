/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.ZMod
public import PaperLib.RingTheory.Perfectoid.PadicCyclotomicTower
public import PaperLib.RingTheory.Perfectoid.TiltField
public import PaperLib.RingTheory.Valuation.Defectless

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Analysis.Normed.Field.RootsOfUnity
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.RootsOfUnity.Henselian

/-!
# The Completed `p`-Adic Cyclotomic Perfectoid Field

This module constructs the completed full cyclotomic `p`-adic field
`PerfectoidField.PadicCyclotomic p` — the `p`-adic completion inside `ℂ_[p]` of the extension
`ℚ_[p](μ_∞)` generated over `ℚ_[p]` by all roots of unity in `PadicAlgCl p` — and establishes its
perfectoid structure, its algebraically closed residue field over `𝔽_p`, and the exact prime
divisibility characterization of the value of `p` in its value group.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PerfectoidField.padicCyclotomicRawSubfield`: the image of `ℚ_[p](μ_∞)` inside `ℂ_[p]`.
* `PerfectoidField.padicCyclotomicSubfield`: the topological closure of `ℚ_[p](μ_∞)` inside
  `ℂ_[p]`.
* `PerfectoidField.PadicCyclotomic`: the completed cyclotomic field `ℚ_[p](μ_∞)^∧`, equipped with
  canonical `NontriviallyNormedField`, `IsUltrametricDist`, `CompleteSpace`, `CharZero`, and
  `TauCeti.Perfectoid.IsPerfectoidField` instances.
* `PerfectoidField.PadicCyclotomic.toComplex`: canonical inclusion `PadicCyclotomic p → ℂ_[p]`.
* `PerfectoidField.PadicCyclotomic.ofAlg` and `PerfectoidField.PadicCyclotomic.ofAlgRingHom`:
  isometric embedding `PadicCyclotomicAlg p →+* PadicCyclotomic p`.
* `PerfectoidField.PadicCyclotomic.valNatP`: the canonical value `v_p(p)` in
  `(valuationSubring (PadicCyclotomic p)).ValueGroupˣ`.

## Main results

* `PerfectoidField.PadicCyclotomic.norm_p_eq` and
  `PerfectoidField.PadicCyclotomic.exists_ofAlg_norm_sub_lt`: `‖p‖ = p⁻¹` and density of
  `ℚ_[p](μ_∞)` inside `PadicCyclotomic p`.
* `PerfectoidField.PadicCyclotomic.instIsPerfectoidField`: `PadicCyclotomic p` is a perfectoid
  field at `p`.
* `PerfectoidField.PadicCyclotomic.isAlgebraic_residueField` and
  `PerfectoidField.PadicCyclotomic.isAlgClosed_residueField`: the residue field of
  `valuationSubring (PadicCyclotomic p)` is an algebraic closure of `𝔽_p`.
* `PerfectoidField.PadicCyclotomic.exists_pow_eq_valNatP_of_dvd_pred`: whenever `q ≠ 0` divides
  `p - 1`, `v_p(p)` is a `q`-th power in `(valuationSubring (PadicCyclotomic p)).ValueGroupˣ`.
* `PerfectoidField.PadicCyclotomic.exists_sq_eq_valNatP_three`: explicit `p = 3, q = 2` example
  showing that `v_3(3)` is a square in `(valuationSubring (PadicCyclotomic 3)).ValueGroupˣ`.
* `PerfectoidField.PadicCyclotomic.not_exists_pow_eq_valNatP` and
  `PerfectoidField.PadicCyclotomic.not_isDivisibleValueGroup`: for every prime `q` with `q ≠ p`
  and `¬ (q ∣ p - 1)`, `v_p(p)` is not a `q`-th power in the value group of `PadicCyclotomic p`,
  and hence the value group is not divisible.

## References

* P. Scholze, *Perfectoid Spaces*, Publ. Math. Inst. Hautes Études Sci. **116** (2012), 245–313,
  `doi:10.1007/s10240-012-0042-x`.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften **322**,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/978-3-662-03983-0`, ISBN 3-540-65399-6.
* J.-P. Serre, *Corps locaux*, 2nd ed., Publications de l'Université de Nancago **VIII**, Hermann,
  Paris, 1968.
* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).

## Tags

perfectoid field, p-adic numbers, cyclotomic extension, residue field, value group
-/

public section

noncomputable section

open Polynomial IsLocalRing TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped IntermediateField Topology

namespace PerfectoidField

private lemma norm_sub_le_max {R : Type*} [SeminormedRing R] [IsUltrametricDist R] (a b : R) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

private lemma real_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

/-- The image of `PadicCyclotomicAlg p` inside `ℂ_[p]` as a subfield. -/
@[expose] def padicCyclotomicRawSubfield (p : ℕ) [Fact p.Prime] : Subfield ℂ_[p] :=
  (PadicCyclotomicAlg p).toSubfield.map (algebraMap (PadicAlgCl p) ℂ_[p])

/-- The topological closure of `ℚ_[p](μ_∞)` inside `ℂ_[p]`. -/
@[expose] def padicCyclotomicSubfield (p : ℕ) [Fact p.Prime] : Subfield ℂ_[p] :=
  (padicCyclotomicRawSubfield p).topologicalClosure

/-- The completed `p`-adic cyclotomic field `ℚ_[p](μ_∞)^∧` inside `ℂ_[p]`. -/
@[expose] def PadicCyclotomic (p : ℕ) [Fact p.Prime] : Type :=
  ↥(padicCyclotomicSubfield p)

namespace PadicCyclotomic

/-- The canonical normed field structure on `PadicCyclotomic p` induced from `ℂ_[p]`. -/
instance instNormedField (p : ℕ) [Fact p.Prime] :
    NormedField (PadicCyclotomic p) :=
  SubfieldClass.toNormedField (padicCyclotomicSubfield p)

/-- `PadicCyclotomic p` is nontrivially normed (as `‖(p : PadicCyclotomic p)⁻¹‖ = p > 1`). -/
instance instNontriviallyNormedField (p : ℕ) [Fact p.Prime] :
    NontriviallyNormedField (PadicCyclotomic p) where
  toNormedField := instNormedField p
  non_trivial := by
    refine ⟨((p : PadicCyclotomic p))⁻¹, ?_⟩
    have hnorm : ‖((p : PadicCyclotomic p))⁻¹‖ = (‖(p : ℂ_[p])‖)⁻¹ := by
      rw [norm_inv]
      rfl
    rw [hnorm, PadicComplex.norm_p, inv_inv]
    exact_mod_cast (Fact.out : p.Prime).one_lt

/-- The metric on `PadicCyclotomic p` inherited from `ℂ_[p]` is ultrametric. -/
instance instIsUltrametricDist (p : ℕ) [Fact p.Prime] :
    IsUltrametricDist (PadicCyclotomic p) where
  dist_triangle_max x y z :=
    IsUltrametricDist.dist_triangle_max x.val y.val z.val

/-- `PadicCyclotomic p` is complete, being a closed subfield of `ℂ_[p]`. -/
instance instCompleteSpace (p : ℕ) [Fact p.Prime] : CompleteSpace (PadicCyclotomic p) := by
  have : IsClosed (padicCyclotomicSubfield p : Set ℂ_[p]) :=
    (padicCyclotomicRawSubfield p).isClosed_topologicalClosure
  change CompleteSpace ↥(padicCyclotomicSubfield p)
  exact IsClosed.completeSpace_coe

/-- `PadicCyclotomic p` has characteristic zero. -/
instance instCharZero (p : ℕ) [Fact p.Prime] : CharZero (PadicCyclotomic p) :=
  ⟨fun a b hab ↦ Nat.cast_injective (R := ℚ_[p]) <|
    (algebraMap ℚ_[p] ℂ_[p]).injective <| by
      have h1 : (a : PadicCyclotomic p).val = (b : PadicCyclotomic p).val :=
          congrArg Subtype.val hab
      have h2 : (a : ℂ_[p]) = (b : ℂ_[p]) := h1
      simpa using h2⟩

section ToComplex

variable {p : ℕ} [Fact p.Prime]

/-- Coercion to `ℂ_[p]`. -/
@[expose] def toComplex (x : PadicCyclotomic p) : ℂ_[p] := x.val

/-- `toComplex` preserves norms. -/
@[simp]
theorem norm_toComplex (x : PadicCyclotomic p) : ‖toComplex x‖ = ‖x‖ := rfl

/-- `toComplex` preserves subtraction. -/
@[simp]
theorem toComplex_sub (x y : PadicCyclotomic p) :
    toComplex (x - y) = toComplex x - toComplex y := rfl

/-- `toComplex` preserves natural-number casts. -/
@[simp]
theorem toComplex_natCast (n : ℕ) :
    toComplex (n : PadicCyclotomic p) = (n : ℂ_[p]) := rfl

end ToComplex

/-- The norm of `(p : PadicCyclotomic p)` equals `(p : ℝ)⁻¹`. -/
@[simp]
theorem norm_p_eq (p : ℕ) [Fact p.Prime] : ‖(p : PadicCyclotomic p)‖ = (p : ℝ)⁻¹ := by
  rw [← norm_toComplex, toComplex_natCast, PadicComplex.norm_p]

section OfAlgDef

variable {p : ℕ} [Fact p.Prime]

/-- Isometric embedding of `PadicCyclotomicAlg p` into its completion `PadicCyclotomic p`. -/
@[expose] def ofAlg (x : PadicCyclotomicAlg p) : PadicCyclotomic p :=
  ⟨algebraMap (PadicAlgCl p) ℂ_[p] (x : PadicAlgCl p),
    (padicCyclotomicRawSubfield p).le_topologicalClosure ⟨(x : PadicAlgCl p), x.property, rfl⟩⟩

end OfAlgDef

/-- `ofAlg` as a ring homomorphism. -/
@[expose] def ofAlgRingHom (p : ℕ) [Fact p.Prime] : PadicCyclotomicAlg p →+* PadicCyclotomic p where
  toFun := ofAlg
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

section OfAlgLemmas

variable {p : ℕ} [Fact p.Prime]

/-- `ofAlgRingHom p` applies as `ofAlg`. -/
@[simp]
theorem ofAlgRingHom_apply (x : PadicCyclotomicAlg p) : ofAlgRingHom p x = ofAlg x := rfl

/-- `ofAlg` maps `0` to `0`. -/
@[simp]
theorem ofAlg_zero : ofAlg (0 : PadicCyclotomicAlg p) = 0 := (ofAlgRingHom p).map_zero

/-- `ofAlg` maps `1` to `1`. -/
@[simp]
theorem ofAlg_one : ofAlg (1 : PadicCyclotomicAlg p) = 1 := (ofAlgRingHom p).map_one

/-- `ofAlg` preserves addition. -/
@[simp]
theorem ofAlg_add (x y : PadicCyclotomicAlg p) : ofAlg (x + y) = ofAlg x + ofAlg y :=
  (ofAlgRingHom p).map_add x y

/-- `ofAlg` preserves negation. -/
@[simp]
theorem ofAlg_neg (x : PadicCyclotomicAlg p) : ofAlg (-x) = -ofAlg x :=
  (ofAlgRingHom p).map_neg x

/-- `ofAlg` preserves multiplication. -/
@[simp]
theorem ofAlg_mul (x y : PadicCyclotomicAlg p) : ofAlg (x * y) = ofAlg x * ofAlg y :=
  (ofAlgRingHom p).map_mul x y

/-- `ofAlg` preserves subtraction. -/
@[simp]
theorem ofAlg_sub (x y : PadicCyclotomicAlg p) : ofAlg (x - y) = ofAlg x - ofAlg y :=
  (ofAlgRingHom p).map_sub x y

/-- `ofAlg` preserves natural-number powers. -/
@[simp]
theorem ofAlg_pow (x : PadicCyclotomicAlg p) (n : ℕ) : ofAlg (x ^ n) = (ofAlg x) ^ n :=
  (ofAlgRingHom p).map_pow x n

/-- `ofAlg` is norm-preserving. -/
@[simp]
theorem norm_ofAlg (x : PadicCyclotomicAlg p) : ‖ofAlg x‖ = ‖(x : PadicAlgCl p)‖ := by
  rw [← norm_toComplex]
  change ‖algebraMap (PadicAlgCl p) ℂ_[p] (x : PadicAlgCl p)‖ = _
  rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]

/-- `ofAlg` has dense image in `PadicCyclotomic p`. -/
theorem exists_ofAlg_norm_sub_lt (y : PadicCyclotomic p) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : PadicCyclotomicAlg p, ‖y - ofAlg x‖ < ε := by
  have hy : toComplex y ∈ closure (padicCyclotomicRawSubfield p : Set ℂ_[p]) := y.property
  rw [Metric.mem_closure_iff] at hy
  obtain ⟨u, hu, hdist⟩ := hy ε hε
  rcases hu with ⟨z, hz, rfl⟩
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [← norm_toComplex, toComplex_sub]
  change ‖toComplex y - algebraMap (PadicAlgCl p) ℂ_[p] z‖ < ε
  simpa [dist_eq_norm] using hdist

/-- Embedding a root of unity `ζ ∈ PadicAlgCl p` (`0 < n`, `ζ ^ n = 1`) into `PadicCyclotomic p`. -/
private def ofRoot (ζ : PadicAlgCl p) {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) :
    PadicCyclotomic p :=
  ofAlg ⟨ζ, IntermediateField.subset_adjoin ℚ_[p] _ ⟨n, hn, hζ⟩⟩

/-- Norm of `ofRoot ζ hn hζ - 1` equals `‖ζ - 1‖`. -/
private lemma norm_ofRoot_sub_one (ζ : PadicAlgCl p) {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) :
    ‖ofRoot ζ hn hζ - 1‖ = ‖ζ - 1‖ := by
  dsimp only [ofRoot]
  rw [← ofAlg_one, ← ofAlg_sub, norm_ofAlg]
  rfl

end OfAlgLemmas

/-- Norm of `p` in `PadicAlgCl p`. -/
private lemma norm_natCast_p_padicAlgCl (p : ℕ) [Fact p.Prime] :
    ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  change ‖((p : ℚ_[p]) : PadicAlgCl p)‖ = (p : ℝ)⁻¹
  rw [PadicAlgCl.norm_extends, Padic.norm_p]

/-! ### 1. Perfectoidness of `PadicCyclotomic p` -/

/-- The subring of integral elements of `PadicCyclotomic p` that are `p`-th powers modulo `p`. -/
private def pthPowerModPSubring (p : ℕ) [Fact p.Prime] :
    Subring (PadicCyclotomic p) where
  carrier := {u : PadicCyclotomic p | ‖u‖ ≤ 1 ∧
    ∃ y : PadicCyclotomic p, ‖y‖ ≤ 1 ∧ ‖u - y ^ p‖ ≤ ‖(p : PadicCyclotomic p)‖}
  zero_mem' := ⟨by simp, 0, by simp, by
    rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, norm_zero]
    exact norm_nonneg _⟩
  one_mem' := ⟨by simp, 1, by simp, by
    rw [one_pow, sub_self, norm_zero]
    exact norm_nonneg _⟩
  neg_mem' := by
    rintro u ⟨hu1, y, hy1, huy⟩
    refine ⟨by simpa using hu1, -y, by simpa using hy1, ?_⟩
    by_cases hp2 : p = 2
    · subst hp2
      have hsplit : -u - (-y) ^ 2 = (u - y ^ 2) - (2 : PadicCyclotomic 2) * u := by ring
      rw [hsplit]
      refine (norm_sub_le_max _ _).trans (max_le huy ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hu1
    · have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
      have hneg : -u - (-y) ^ p = -(u - y ^ p) := by
        rw [hodd.neg_pow]
        ring
      rw [hneg, norm_neg]
      exact huy
  mul_mem' := by
    rintro u₁ u₂ ⟨hu₁, y₁, hy₁, h₁⟩ ⟨hu₂, y₂, hy₂, h₂⟩
    refine ⟨by rw [norm_mul]; exact real_mul_le_one hu₁ (norm_nonneg _) hu₂,
      y₁ * y₂, by rw [norm_mul]; exact real_mul_le_one hy₁ (norm_nonneg _) hy₂, ?_⟩
    have hsplit : u₁ * u₂ - (y₁ * y₂) ^ p = (u₁ - y₁ ^ p) * u₂ + y₁ ^ p * (u₂ - y₂ ^ p) := by
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu₂).trans h₁
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy₁)).trans h₂
  add_mem' := by
    rintro u₁ u₂ ⟨hu₁, y₁, hy₁, h₁⟩ ⟨hu₂, y₂, hy₂, h₂⟩
    have hp : p.Prime := Fact.out
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu₁ hu₂),
      y₁ + y₂, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy₁ hy₂), ?_⟩
    have hbinom : (y₁ + y₂) ^ p = y₁ ^ p + y₂ ^ p +
        ∑ i ∈ (Finset.range p).erase 0,
          y₁ ^ i * y₂ ^ (p - i) * (p.choose i : PadicCyclotomic p) := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_one, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
      simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, one_mul, mul_one, Nat.cast_one]
      abel
    have hdiff : (u₁ + u₂) - (y₁ + y₂) ^ p =
        (u₁ - y₁ ^ p) + (u₂ - y₂ ^ p) -
        ∑ i ∈ (Finset.range p).erase 0,
          y₁ ^ i * y₂ ^ (p - i) * (p.choose i : PadicCyclotomic p) := by
      rw [hbinom]
      abel
    rw [hdiff]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i hi ↦ ?_
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      have hip : i < p := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp hi0 hip
      rw [hq, Nat.cast_mul, ← mul_assoc, mul_comm (y₁ ^ i * y₂ ^ (p - i)) (p : PadicCyclotomic p),
        mul_assoc, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hq1 : ‖(q : PadicCyclotomic p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ q
      exact real_mul_le_one
        (real_mul_le_one (pow_le_one₀ (norm_nonneg _) hy₁) (by positivity)
          (pow_le_one₀ (norm_nonneg _) hy₂))
        (norm_nonneg _) hq1

section OfRootMem

variable {p : ℕ} [Fact p.Prime]

/-- Every root of unity in `PadicAlgCl p` maps into `pthPowerModPSubring p`. -/
private theorem ofRoot_mem_pthPowerModPSubring {ζ : PadicAlgCl p} {n : ℕ} (hn : 0 < n)
    (hζ : ζ ^ n = 1) : ofRoot ζ hn hζ ∈ pthPowerModPSubring p := by
  have hp : p.Prime := Fact.out
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq ζ hp.pos
  have hξ_pow : ξ ^ (n * p) = 1 := by rw [mul_comm, pow_mul, hξ, hζ]
  let y : PadicCyclotomic p := ofRoot ξ (Nat.mul_pos hn hp.pos) hξ_pow
  have hy_pow : y ^ p = ofRoot ζ hn hζ := by
    dsimp only [y, ofRoot]
    change ofAlgRingHom p _ ^ p = ofAlgRingHom p _
    rw [← map_pow]
    congr 1
    ext
    exact hξ
  have hy_norm : ‖y‖ ≤ 1 := by
    dsimp only [y, ofRoot]
    rw [norm_ofAlg]
    have hord : IsOfFinOrder ξ :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n * p, Nat.mul_pos hn hp.pos, hξ_pow⟩
    exact hord.norm_eq_one.le
  have hζ_norm : ‖ofRoot ζ hn hζ‖ ≤ 1 := by
    rw [← hy_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hy_norm
  refine ⟨hζ_norm, y, hy_norm, ?_⟩
  rw [hy_pow, sub_self, norm_zero]
  exact norm_nonneg _

/-- Every element of `ℤ[ζ_m, ζ_{p^(k+1)}]` maps into `pthPowerModPSubring p`. -/
private lemma mem_pthPowerModPSubring_of_mem_closure {m k : ℕ} (hm : 0 < m)
    {ζm ζp : PadicAlgCl p} (hζm : ζm ^ m = 1) (hζp : ζp ^ (p ^ (k + 1)) = 1)
    {u : PadicAlgCl p} (hu : u ∈ Subring.closure ({ζm, ζp} : Set (PadicAlgCl p))) :
    ∃ hu_alg : u ∈ PadicCyclotomicAlg p, ofAlg ⟨u, hu_alg⟩ ∈ pthPowerModPSubring p := by
  have hp : p.Prime := Fact.out
  let S : Subring (PadicAlgCl p) :=
    ((pthPowerModPSubring p).comap (ofAlgRingHom p)).map
      (PadicCyclotomicAlg p).toSubfield.toSubring.subtype
  have hle : Subring.closure ({ζm, ζp} : Set (PadicAlgCl p)) ≤ S := by
    refine Subring.closure_le.mpr fun z hz ↦ ?_
    rcases Set.mem_insert_iff.mp hz with hz1 | hzs
    · rw [hz1]
      exact ⟨⟨ζm, IntermediateField.subset_adjoin _ _ ⟨m, hm, hζm⟩⟩,
        ofRoot_mem_pthPowerModPSubring hm hζm, rfl⟩
    · rw [Set.mem_singleton_iff.mp hzs]
      exact ⟨⟨ζp, IntermediateField.subset_adjoin _ _ ⟨p ^ (k + 1), pow_pos hp.pos _, hζp⟩⟩,
        ofRoot_mem_pthPowerModPSubring (pow_pos hp.pos _) hζp, rfl⟩
  rcases hle hu with ⟨⟨u', hu_alg⟩, hmem, hu_eq⟩
  change u' = u at hu_eq
  subst hu_eq
  exact ⟨hu_alg, hmem⟩

end OfRootMem

/-- The completed `p`-adic cyclotomic field `ℚ_[p](μ_∞)^∧` is a perfectoid field at `p`. -/
instance instIsPerfectoidField (p : ℕ) [Fact p.Prime] :
    IsPerfectoidField p (PadicCyclotomic p) := by
  have hp : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_gt1
  rw [isPerfectoidField_iff, surjective_pow_modP_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Step 1: norms accumulate arbitrarily close to `1` via `(ζ_{p^(m+1)} - 1)⁻¹`.
    intro ε hε
    have hε0 : 0 < ε := zero_lt_one.trans hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hp_pos) (inv_lt_one_of_one_lt₀ hε)
    obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_padicAlgCl p (pow_pos hp.pos (m + 1))
    let e₀ := p ^ m * (p - 1)
    have he₀_pos : 0 < e₀ := Nat.mul_pos (pow_pos hp.pos m) (Nat.sub_pos_of_lt hp.one_lt)
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let u : PadicCyclotomic p := ofRoot ζp (pow_pos hp.pos (m + 1)) hζp.pow_eq_one - 1
    have hu_pow : ‖u‖ ^ e₀ = (p : ℝ)⁻¹ := by
      have htot := hζp.norm_sub_one_pow_totient
      have htot_eq : (p ^ (m + 1)).totient = e₀ := by
        rw [Nat.totient_prime_pow hp (Nat.succ_pos m)]
        rfl
      rw [htot_eq, Polynomial.eval_one_cyclotomic_prime_pow m] at htot
      rw [norm_ofRoot_sub_one, htot, norm_natCast_p_padicAlgCl]
    have hu_pos : 0 < ‖u‖ := by
      by_contra! hle
      have h0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, zero_pow he₀_pos.ne'] at hu_pow
      exact (inv_pos.mpr hp_pos).ne hu_pow
    refine ⟨u⁻¹, ?_, ?_⟩
    · rw [norm_inv, one_lt_inv₀ hu_pos]
      by_contra! hge
      have h1 : 1 ≤ ‖u‖ ^ e₀ := one_le_pow₀ hge
      rw [hu_pow] at h1
      exact (inv_lt_one_of_one_lt₀ hp_gt1).not_ge h1
    · rw [norm_inv, inv_lt_comm₀ hu_pos hε0]
      by_contra! hle
      have hm_le : m ≤ e₀ :=
        (Nat.lt_pow_self hp.one_lt).le.trans
          (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt))
      have hpow_le : (ε⁻¹) ^ e₀ ≤ (ε⁻¹) ^ m :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hε0.le) (inv_le_one_of_one_le₀ hε.le) hm_le
      have hle2 : (p : ℝ)⁻¹ ≤ (ε⁻¹) ^ e₀ :=
        hu_pow ▸ pow_le_pow_left₀ hu_pos.le hle e₀
      exact hm.not_ge (hle2.trans hpow_le)
  · -- Step 2: `‖p‖ < 1`.
    rw [norm_p_eq]
    exact inv_lt_one_of_one_lt₀ hp_gt1
  · -- Step 3: Frobenius surjects on `O_K / p` by density + cyclotomic tower approximation.
    intro xPB
    let xK : PadicCyclotomic p := xPB
    have hx_le1 : ‖xK‖ ≤ 1 :=
      isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp xPB.property)
    obtain ⟨x₀, hx₀_dist⟩ := exists_ofAlg_norm_sub_lt xK (inv_pos.mpr hp_pos)
    have hx₀_le1 : ‖(x₀ : PadicAlgCl p)‖ ≤ 1 := by
      rw [← norm_ofAlg]
      have hsub : ofAlg x₀ = xK - (xK - ofAlg x₀) := by ring
      rw [hsub]
      exact (norm_sub_le_max _ _).trans
        (max_le hx_le1 (hx₀_dist.le.trans (inv_lt_one_of_one_lt₀ hp_gt1).le))
    obtain ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, hx₀_mem⟩ :=
      exists_tower_of_mem_padicCyclotomicAlg x₀
    obtain ⟨-, htower_approx⟩ := full_cyclotomic_tower_step hm hpm k hζm hζp
    obtain ⟨⟨w, hw_mem, hw_dist⟩, -⟩ :=
      htower_approx ⟨(x₀ : PadicAlgCl p), hx₀_mem⟩ hx₀_le1
    obtain ⟨hw_alg, hw_pth⟩ :=
      mem_pthPowerModPSubring_of_mem_closure hm hζm.pow_eq_one hζp.pow_eq_one hw_mem
    obtain ⟨-, y, hy_le1, hy_dist⟩ := hw_pth
    refine ⟨⟨y, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hy_le1)⟩, ?_⟩
    rw [powerBoundedSubring.dvd_iff_norm_le]
    change ‖xK - y ^ p‖ ≤ ‖(p : PadicCyclotomic p)‖
    have hsplit : xK - y ^ p =
        (xK - ofAlg x₀) + (ofAlg x₀ - ofAlg ⟨w, hw_alg⟩) +
        (ofAlg ⟨w, hw_alg⟩ - y ^ p) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy_dist)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_p_eq]
      exact hx₀_dist.le
    · rw [norm_p_eq, ← ofAlg_sub, norm_ofAlg]
      exact hw_dist

/-! ### 2. Residue Field of `PadicCyclotomic p`: Algebraic Closure of `𝔽_p` -/

/-- The residue field of `valuationSubring (PadicCyclotomic p)` has characteristic `p`. -/
instance instCharPResidueField (p : ℕ) [Fact p.Prime] :
    CharP (ResidueField (valuationSubring (PadicCyclotomic p))) p :=
  charP_residueField p (PadicCyclotomic p)

/-- Canonical `𝔽_p`-algebra structure on the residue field of `PadicCyclotomic p`. -/
instance instAlgebraZModResidueField (p : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (ResidueField (valuationSubring (PadicCyclotomic p))) :=
  ZMod.algebra _ p

/-- Elements of `ℤ[ζ_m]` lie in `PadicCyclotomicAlg p`, are integral, and have integral residue
over `ZMod p`. -/
private lemma integral_residue_of_mem_closure (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    {ζm : PadicAlgCl p} (hζm : ζm ^ m = 1) {u : PadicAlgCl p}
    (hu : u ∈ Subring.closure ({ζm} : Set (PadicAlgCl p))) :
    ∃ (hu_alg : u ∈ PadicCyclotomicAlg p) (h1 : ‖ofAlg ⟨u, hu_alg⟩‖ ≤ 1),
      IsIntegral (ZMod p) (residue (valuationSubring (PadicCyclotomic p))
        ⟨ofAlg ⟨u, hu_alg⟩, mem_valuationSubring_iff.mpr h1⟩) := by
  let OK := valuationSubring (PadicCyclotomic p)
  let κ := ResidueField OK
  let S : Subring (PadicAlgCl p) :=
    ((((integralClosure (ZMod p) κ).toSubring.comap (residue OK)).map OK.subtype).comap
      (ofAlgRingHom p)).map (PadicCyclotomicAlg p).toSubfield.toSubring.subtype
  have hle : Subring.closure ({ζm} : Set (PadicAlgCl p)) ≤ S := by
    refine Subring.closure_le.mpr fun z hz ↦ ?_
    rw [Set.mem_singleton_iff.mp hz]
    have hζ_mem : ζm ∈ PadicCyclotomicAlg p :=
      IntermediateField.subset_adjoin _ _ ⟨m, hm, hζm⟩
    have hζ_norm1 : ‖ζm‖ = 1 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hζm⟩).norm_eq_one
    have hζ_le1 : ‖ofAlg ⟨ζm, hζ_mem⟩‖ ≤ 1 := by rw [norm_ofAlg, hζ_norm1]
    refine ⟨⟨ζm, hζ_mem⟩, ⟨⟨ofAlg ⟨ζm, hζ_mem⟩, mem_valuationSubring_iff.mpr hζ_le1⟩, ?_, rfl⟩,
      rfl⟩
    have hpow : (residue OK ⟨ofAlg ⟨ζm, hζ_mem⟩, mem_valuationSubring_iff.mpr hζ_le1⟩) ^ m = 1 := by
      rw [← map_pow]
      have h1 : (⟨ofAlg ⟨ζm, hζ_mem⟩, mem_valuationSubring_iff.mpr hζ_le1⟩ : OK) ^ m = 1 := by
        apply Subtype.ext
        change (ofAlg ⟨ζm, hζ_mem⟩) ^ m = 1
        rw [← ofAlg_pow, show (⟨ζm, hζ_mem⟩ : PadicCyclotomicAlg p) ^ m = 1 from Subtype.ext hζm,
          ofAlg_one]
      rw [h1, map_one]
    exact ⟨X ^ m - 1, by simpa using monic_X_pow_sub_C (1 : ZMod p) hm.ne', by simp [hpow]⟩
  rcases hle hu with ⟨⟨u', hu_alg⟩, ⟨uOK, huOK_int, huOK_eq⟩, hu_eq⟩
  change u' = u at hu_eq
  subst hu_eq
  have h1 : ‖ofAlg ⟨u', hu_alg⟩‖ ≤ 1 := by
    have hcoe : (uOK : PadicCyclotomic p) = ofAlg ⟨u', hu_alg⟩ := huOK_eq
    rw [← hcoe]
    exact mem_valuationSubring_iff.mp uOK.property
  refine ⟨hu_alg, h1, ?_⟩
  have hsub : (⟨ofAlg ⟨u', hu_alg⟩, mem_valuationSubring_iff.mpr h1⟩ : OK) = uOK :=
    Subtype.ext huOK_eq.symm
  rw [hsub]
  exact huOK_int

/-- The residue field of `valuationSubring (PadicCyclotomic p)` is algebraic over `𝔽_p`. -/
instance isAlgebraic_residueField (p : ℕ) [Fact p.Prime] :
    Algebra.IsAlgebraic (ZMod p) (ResidueField (valuationSubring (PadicCyclotomic p))) := by
  let OK := valuationSubring (PadicCyclotomic p)
  constructor
  intro α
  obtain ⟨xOK, rfl⟩ := IsLocalRing.residue_surjective (R := OK) α
  let xK : PadicCyclotomic p := xOK
  -- Step 1: approximate `xOK` modulo `m_K` by an element of `ℤ[ζ_m]` (`p ∤ m`).
  obtain ⟨x₀, hx₀_dist⟩ := exists_ofAlg_norm_sub_lt xK (by norm_num : (0 : ℝ) < 1 / 2)
  have hx₀_lt1 : ‖xK - ofAlg x₀‖ < 1 := by linarith
  have hx₀_le1 : ‖(x₀ : PadicAlgCl p)‖ ≤ 1 := by
    rw [← norm_ofAlg]
    have hsub : ofAlg x₀ = xK - (xK - ofAlg x₀) := by ring
    rw [hsub]
    exact (norm_sub_le_max _ _).trans
      (max_le (mem_valuationSubring_iff.mp xOK.property) hx₀_lt1.le)
  obtain ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, hx₀_mem⟩ :=
    exists_tower_of_mem_padicCyclotomicAlg x₀
  obtain ⟨-, htower_approx⟩ := full_cyclotomic_tower_step hm hpm k hζm hζp
  obtain ⟨-, ⟨w₀, hw₀_mem, hw₀_lt1⟩⟩ :=
    htower_approx ⟨(x₀ : PadicAlgCl p), hx₀_mem⟩ hx₀_le1
  -- Step 2: deduce integrality of the residue of `w₀` over `ZMod p`.
  obtain ⟨hw₀_alg, hw₀_le1, hwI⟩ := integral_residue_of_mem_closure p hm hζm.pow_eq_one hw₀_mem
  let wOK : OK := ⟨ofAlg ⟨w₀, hw₀_alg⟩, mem_valuationSubring_iff.mpr hw₀_le1⟩
  have hres_eq : residue OK xOK = residue OK wOK := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      mem_maximalIdeal_valuationSubring_iff]
    change ‖xK - ofAlg ⟨w₀, hw₀_alg⟩‖ < 1
    have hsplit : xK - ofAlg ⟨w₀, hw₀_alg⟩ =
        (xK - ofAlg x₀) + (ofAlg x₀ - ofAlg ⟨w₀, hw₀_alg⟩) := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx₀_lt1 ?_)
    rw [← ofAlg_sub, norm_ofAlg]
    exact hw₀_lt1
  rw [hres_eq]
  exact hwI.isAlgebraic

/-- For every `N ≥ 1` with `¬ (p ∣ N)`, the residue field of `valuationSubring (PadicCyclotomic p)`
contains a primitive `N`-th root of unity. -/
private theorem exists_isPrimitiveRoot_residueField {p : ℕ} [Fact p.Prime] {N : ℕ}
    (hN : 1 ≤ N) (hpN : ¬ p ∣ N) :
    ∃ ζbar : ResidueField (valuationSubring (PadicCyclotomic p)), IsPrimitiveRoot ζbar N := by
  let OK := valuationSubring (PadicCyclotomic p)
  let κ := ResidueField OK
  have : HenselianLocalRing OK := henselianLocalRing_valuationSubring (PadicCyclotomic p)
  have hN_unit : IsUnit (N : OK) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    intro h0
    exact hpN ((CharP.cast_eq_zero_iff κ p N).mp h0)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicAlgCl p hN
  have hζ_norm1 : ‖ζ‖ = 1 := (hζ.isOfFinOrder (by omega)).norm_eq_one
  let ζOK : OK := ⟨ofRoot ζ hN hζ.pow_eq_one,
    mem_valuationSubring_iff.mpr (by rw [ofRoot, norm_ofAlg, hζ_norm1])⟩
  have hζOK_pow : ζOK ^ N = 1 := by
    apply Subtype.ext
    change (ofRoot ζ hN hζ.pow_eq_one) ^ N = 1
    dsimp only [ofRoot]
    rw [← ofAlg_pow]
    have heq : (⟨ζ, IntermediateField.subset_adjoin ℚ_[p] _ ⟨N, hN, hζ.pow_eq_one⟩⟩ :
        PadicCyclotomicAlg p) ^ N = 1 := Subtype.ext hζ.pow_eq_one
    rw [heq, ofAlg_one]
  have : NeZero N := ⟨by omega⟩
  let uOK : rootsOfUnity N OK := rootsOfUnity.mkOfPowEq ζOK hζOK_pow
  let uBar : rootsOfUnity N κ := TauCeti.rootsOfUnityEquivResidueField hN_unit uOK
  refine ⟨((uBar : κˣ) : κ), ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by
    have h1 := (mem_rootsOfUnity' N (uBar : κˣ)).mp uBar.property
    exact_mod_cast h1, fun l hl ↦ ?_⟩
  have huBar_l : uBar ^ l = 1 := by
    ext
    simpa using hl
  have huOK_l : uOK ^ l = 1 :=
    (TauCeti.rootsOfUnityEquivResidueField hN_unit).injective
      (by rw [map_pow, map_one]; exact huBar_l)
  have hζ_l : ζ ^ l = 1 := by
    have h1 : ((uOK ^ l : rootsOfUnity N OK) : OKˣ).val = (1 : OK) := by
      rw [huOK_l]
      rfl
    have h2 : ζOK ^ l = 1 := by simpa [uOK] using h1
    have h3 : (ofRoot ζ hN hζ.pow_eq_one) ^ l = 1 := congrArg Subtype.val h2
    have h4 : ofAlgRingHom p (⟨ζ,
        IntermediateField.subset_adjoin ℚ_[p] _ ⟨N, hN, hζ.pow_eq_one⟩⟩ ^ l) =
        ofAlgRingHom p 1 := by
      simpa [ofRoot, map_pow] using h3
    have h5 : (⟨ζ, IntermediateField.subset_adjoin ℚ_[p] _ ⟨N, hN, hζ.pow_eq_one⟩⟩ :
        PadicCyclotomicAlg p) ^ l = 1 :=
      (ofAlgRingHom p).injective h4
    exact congrArg Subtype.val h5
  exact hζ.dvd_of_pow_eq_one l hζ_l

/-- Every monic irreducible divisor of `X ^ (N + 1) - X` over a field containing a primitive
`N`-th root of unity (`N ≥ 1`) has a root. -/
private lemma exists_root_of_dvd_X_pow_sub_X {κ : Type*} [Field κ]
    {N : ℕ} (hN : 1 ≤ N) {ζbar : κ} (hζbar : IsPrimitiveRoot ζbar N)
    {f : κ[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_dvd : f ∣ (X ^ (N + 1) - X : κ[X])) :
    ∃ z : κ, Polynomial.eval z f = 0 := by
  classical
  let Rpow : Finset κ := (Finset.range N).image (fun i ↦ ζbar ^ i)
  have hcard_Rpow : Rpow.card = N :=
    (Finset.card_image_of_injOn fun _ hi _ hj hij ↦ hζbar.injOn_pow hi hj hij).trans
      (Finset.card_range N)
  have h0_not_mem : (0 : κ) ∉ Rpow := by
    simp only [Rpow, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro i _ h0
    exact pow_ne_zero i (hζbar.ne_zero (by omega : N ≠ 0)) h0
  let R : Finset κ := insert (0 : κ) Rpow
  have hcard_R : R.card = N + 1 := by
    rw [Finset.card_insert_of_notMem h0_not_mem, hcard_Rpow]
  let Psplit : κ[X] := ∏ z ∈ R, (X - Polynomial.C z)
  have hPsplit_mon : Psplit.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z
  have hPsplit_deg : Psplit.natDegree = N + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z]
    simp [hcard_R]
  have hroots : ∀ z ∈ R, Polynomial.IsRoot (X ^ (N + 1) - X : κ[X]) z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simp [zero_pow (by omega : N + 1 ≠ 0)]
    · rcases Finset.mem_image.mp hz' with ⟨i, _, rfl⟩
      simp only [IsRoot.def, eval_sub, eval_pow, eval_X]
      rw [pow_succ, ← pow_mul, mul_comm i N, pow_mul, hζbar.pow_eq_one, one_pow, one_mul, sub_self]
  have hprod_dvd : Psplit ∣ (X ^ (N + 1) - X : κ[X]) :=
    Finset.prod_dvd_of_coprime
      (fun z₁ _ z₂ _ hne ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne)
      (fun z hz ↦ Polynomial.dvd_iff_isRoot.mpr (hroots z hz))
  have hX_mon : (X ^ (N + 1) - X : κ[X]).Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < N + 1))
  have hX_deg : (X ^ (N + 1) - X : κ[X]).natDegree = N + 1 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega),
      Polynomial.natDegree_X_pow]
  have hsplit_eq : (X ^ (N + 1) - X : κ[X]) = Psplit :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hPsplit_mon hX_mon hprod_dvd
      (by rw [hX_deg, hPsplit_deg])
  rw [hsplit_eq] at hf_dvd
  have hdvd_mem : ∀ T : Finset κ, f ∣ ∏ z ∈ T, (X - Polynomial.C z) →
      ∃ z ∈ T, f ∣ (X - Polynomial.C z) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro hdvd0
      rw [Finset.prod_empty] at hdvd0
      exact absurd (isUnit_of_dvd_one hdvd0) hf_irr.not_isUnit
    · intro a s has ih hdvds
      rw [Finset.prod_insert has] at hdvds
      rcases (Irreducible.prime hf_irr).2.2 _ _ hdvds with hfa | hfs
      · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · obtain ⟨z, hzs, hfz⟩ := ih hfs
        exact ⟨z, Finset.mem_insert_of_mem hzs, hfz⟩
  obtain ⟨z, -, hfz⟩ := hdvd_mem R hf_dvd
  have hdeg_le : (X - Polynomial.C z).natDegree ≤ f.natDegree := by
    rw [natDegree_X_sub_C]
    exact hf_irr.natDegree_pos
  have hf_eq : X - Polynomial.C z = f :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf_mon (monic_X_sub_C z) hfz hdeg_le
  exact ⟨z, by rw [← hf_eq]; simp⟩

/-- **Algebraic Closure of the Residue Field of `PadicCyclotomic p`.**
The residue field of `valuationSubring (PadicCyclotomic p)` is algebraically closed. -/
instance isAlgClosed_residueField (p : ℕ) [Fact p.Prime] :
    IsAlgClosed (ResidueField (valuationSubring (PadicCyclotomic p))) := by
  let κ := ResidueField (valuationSubring (PadicCyclotomic p))
  have hp : p.Prime := Fact.out
  refine IsAlgClosed.of_exists_root κ fun f hf_mon hf_irr ↦ ?_
  classical
  -- Step 1: adjoin the coefficients of `f` to `ZMod p` to get a finite subfield `𝔽 ⊆ κ`.
  let S : Finset κ := (Finset.range (f.natDegree + 1)).image f.coeff
  let 𝔽 : IntermediateField (ZMod p) κ := IntermediateField.adjoin (ZMod p) (↑S : Set κ)
  have hS_int : ∀ c ∈ (↑S : Set κ), IsIntegral (ZMod p) c :=
    fun c _ ↦ Algebra.IsIntegral.isIntegral c
  have : Finite (↑S : Set κ) := S.finite_toSet
  have : FiniteDimensional (ZMod p) 𝔽 := IntermediateField.finiteDimensional_adjoin hS_int
  have : Finite 𝔽 := Module.finite_of_finite (ZMod p)
  let : Fintype 𝔽 := Fintype.ofFinite 𝔽
  have hf_mem : ∀ i : ℕ, f.coeff i ∈ 𝔽 := by
    intro i
    by_cases hi : i < f.natDegree + 1
    · exact IntermediateField.subset_adjoin (ZMod p) (↑S : Set κ)
        (Finset.mem_image_of_mem f.coeff (Finset.mem_range.mpr hi))
    · rw [f.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact 𝔽.zero_mem
  let f₀ : 𝔽[X] := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C ⟨f.coeff i, hf_mem i⟩ * X ^ i
  have hf_map : f₀.map (algebraMap 𝔽 κ) = f := by
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hf₀_mon : f₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg_eq : f₀.natDegree = f.natDegree := by
      rw [← hf_map, Polynomial.natDegree_map_eq_of_injective (algebraMap 𝔽 κ).injective f₀]
    apply (algebraMap 𝔽 κ).injective
    rw [map_one, ← Polynomial.coeff_map, hdeg_eq, hf_map]
    exact hf_mon.leadingCoeff
  have hf₀_irr : Irreducible f₀ := by
    refine ⟨fun hu ↦ hf_irr.not_isUnit (hf_map ▸ hu.map (Polynomial.mapRingHom (algebraMap 𝔽 κ))),
      fun a b hab ↦ ?_⟩
    have hmap : f = a.map (algebraMap 𝔽 κ) * b.map (algebraMap 𝔽 κ) := by
      rw [← hf_map, hab, Polynomial.map_mul]
    rcases hf_irr.isUnit_or_isUnit hmap with hua | hub
    · left
      have hdeg0 : a.natDegree = 0 := by
        rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap 𝔽 κ).injective a]
        exact Polynomial.natDegree_eq_zero_of_isUnit hua
      have ha0 : a ≠ 0 := fun h0 ↦ hf₀_mon.ne_zero (by simp [hab, h0])
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact isUnit_C.mpr (IsUnit.mk0 _ (fun h0 ↦ ha0
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])))
    · right
      have hdeg0 : b.natDegree = 0 := by
        rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap 𝔽 κ).injective b]
        exact Polynomial.natDegree_eq_zero_of_isUnit hub
      have hb0 : b ≠ 0 := fun h0 ↦ hf₀_mon.ne_zero (by simp [hab, h0])
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact isUnit_C.mpr (IsUnit.mk0 _ (fun h0 ↦ hb0
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])))
  -- Step 2: `f` divides `X ^ qE - X` where `qE = |AdjoinRoot f₀| = p ^ r`.
  let : Fact (Irreducible f₀) := ⟨hf₀_irr⟩
  let Efin := AdjoinRoot f₀
  have : Module.Finite 𝔽 Efin := (AdjoinRoot.powerBasis hf₀_irr.ne_zero).finite
  have : Finite Efin := Module.finite_of_finite 𝔽
  let : Fintype Efin := Fintype.ofFinite Efin
  have : CharP 𝔽 p := (Algebra.charP_iff 𝔽 κ p).mpr inferInstance
  have : CharP Efin p := (Algebra.charP_iff 𝔽 Efin p).mp inferInstance
  obtain ⟨r, -, hcard⟩ := FiniteField.card Efin p
  let qE : ℕ := p ^ (r : ℕ)
  have hqE_ge2 : 2 ≤ qE :=
    le_trans hp.two_le (Nat.le_self_pow r.ne_zero p)
  let N : ℕ := qE - 1
  have hN_pos : 1 ≤ N := by omega
  have hqE_eq : N + 1 = qE := by omega
  have hpN : ¬ p ∣ N := by
    intro hdvd
    have hp_dvd_qE : p ∣ qE := dvd_pow_self p r.ne_zero
    rw [← hqE_eq] at hp_dvd_qE
    exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp hp_dvd_qE)
  have hf₀_dvd : f₀ ∣ (X ^ (N + 1) - X : 𝔽[X]) := by
    rw [hqE_eq, ← AdjoinRoot.mk_eq_zero]
    change (AdjoinRoot.root f₀) ^ qE - AdjoinRoot.root f₀ = 0
    dsimp only [qE]
    rw [← hcard, FiniteField.pow_card, sub_self]
  have hf_dvd : f ∣ (X ^ (N + 1) - X : κ[X]) := by
    simpa [hf_map] using Polynomial.map_dvd (algebraMap 𝔽 κ) hf₀_dvd
  -- Step 3: lift a primitive `N`-th root of unity into `κ` to split `X ^ (N + 1) - X`.
  obtain ⟨ζbar, hζbar⟩ := exists_isPrimitiveRoot_residueField hN_pos hpN
  exact exists_root_of_dvd_X_pow_sub_X hN_pos hζbar hf_mon hf_irr hf_dvd

/-! ### 3. Value Group Divisibility and the `q ∣ (p - 1)` Dichotomy -/

/-- The canonical value `v_p(p)` of `p` in `(valuationSubring (PadicCyclotomic p)).ValueGroupˣ`. -/
@[expose] def valNatP (p : ℕ) [Fact p.Prime] :
    (valuationSubring (PadicCyclotomic p)).ValueGroupˣ :=
  Units.mk0 ((valuationSubring (PadicCyclotomic p)).valuation (p : PadicCyclotomic p))
    (((valuationSubring (PadicCyclotomic p)).valuation.ne_zero_iff).mpr
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- Coercion of `valNatP p` to `ValueGroup` is the valuation of `(p : PadicCyclotomic p)`. -/
@[simp]
theorem coe_valNatP (p : ℕ) [Fact p.Prime] :
    ((valNatP p : (valuationSubring (PadicCyclotomic p)).ValueGroupˣ) :
      (valuationSubring (PadicCyclotomic p)).ValueGroup) =
      (valuationSubring (PadicCyclotomic p)).valuation (p : PadicCyclotomic p) :=
  rfl

/-- **Divisibility of `v_p(p)` by Divisors of `p - 1`.**
Whenever `q ≠ 0` divides `p - 1`, `v_p(p)` is a `q`-th power in
`(valuationSubring (PadicCyclotomic p)).ValueGroupˣ`: specifically, `δ = v_p((ζ_p - 1)^((p-1)/q))`
satisfies `δ ^ q = v_p(p)`. -/
theorem exists_pow_eq_valNatP_of_dvd_pred {p q : ℕ} [Fact p.Prime]
    (hq0 : q ≠ 0) (hq_dvd : q ∣ p - 1) :
    ∃ δ : (valuationSubring (PadicCyclotomic p)).ValueGroupˣ, δ ^ q = valNatP p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := mod_cast hp.pos
  obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_padicAlgCl p hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  let u : PadicCyclotomic p := ofRoot ζp hp.pos hζp.pow_eq_one - 1
  have hu_pow : ‖u‖ ^ (p - 1) = ‖(p : PadicCyclotomic p)‖ := by
    have htot := hζp.norm_sub_one_pow_prime_sub_one
    rw [norm_ofRoot_sub_one, htot, norm_natCast_p_padicAlgCl, norm_p_eq]
  obtain ⟨s, hs⟩ := hq_dvd
  let y : PadicCyclotomic p := u ^ s
  have hy_pow_norm : ‖y ^ q‖ = ‖(p : PadicCyclotomic p)‖ := by
    rw [norm_pow, norm_pow, ← pow_mul, mul_comm s q, ← hs, hu_pow]
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq0, norm_zero, norm_p_eq] at hy_pow_norm
    exact (inv_pos.mpr hp_pos).ne hy_pow_norm
  let A := valuationSubring (PadicCyclotomic p)
  let δ : A.ValueGroupˣ := Units.mk0 (A.valuation y) ((A.valuation.ne_zero_iff).mpr hy_ne)
  refine ⟨δ, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, coe_valNatP]
  dsimp only [δ]
  rw [Units.val_mk0, ← map_pow]
  exact valuation_eq_valuation_iff.mpr hy_pow_norm

/-- In `PadicCyclotomic 3`, although `2 ≠ 3` are distinct primes, `v_3(3)` is a square
(`2 ∣ v_3(3)`) in the value group because `2 ∣ 3 - 1`. -/
theorem exists_sq_eq_valNatP_three :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ δ : (valuationSubring (PadicCyclotomic 3)).ValueGroupˣ, δ ^ 2 = valNatP 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact exists_pow_eq_valNatP_of_dvd_pred (by decide) (by decide)

/-- **Sharp Non-Divisibility of `v_p(p)` for Primes `q ∤ p(p - 1)`.**
For every prime `q` with `q ≠ p` and `¬ (q ∣ p - 1)`, `v_p(p)` is not a `q`-th power in
`(valuationSubring (PadicCyclotomic p)).ValueGroupˣ`. -/
theorem not_exists_pow_eq_valNatP {p q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hqp : q ≠ p) (hq_ndvd : ¬ q ∣ p - 1) :
    ¬ ∃ δ : (valuationSubring (PadicCyclotomic p)).ValueGroupˣ, δ ^ q = valNatP p := by
  have hp : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.one_lt
  -- Step 1: lift a putative `q`-th root `δ` to `y : PadicCyclotomic p` with `‖y‖ ^ q = p⁻¹`.
  rintro ⟨δ, hδ⟩
  let A := valuationSubring (PadicCyclotomic p)
  obtain ⟨y, hy⟩ := A.valuation_surjective (δ : A.ValueGroup)
  have hy_ne : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact Units.ne_zero δ hy.symm
  have hy_val_pow : A.valuation (y ^ q) = A.valuation (p : PadicCyclotomic p) := by
    rw [map_pow, hy, ← Units.val_pow_eq_pow_val, hδ, coe_valNatP]
  have hy_norm_pow : ‖y‖ ^ q = (p : ℝ)⁻¹ := by
    rw [← norm_pow, valuation_eq_valuation_iff.mp hy_val_pow, norm_p_eq]
  -- Step 2: approximate `y` by `x₀ ∈ PadicCyclotomicAlg p` of the exact same norm.
  obtain ⟨x₀, hx₀_lt⟩ := exists_ofAlg_norm_sub_lt y (norm_pos_iff.mpr hy_ne)
  have hx₀_norm : ‖(x₀ : PadicAlgCl p)‖ = ‖y‖ := by
    rw [← norm_ofAlg]
    have hsplit : ofAlg x₀ = y + (ofAlg x₀ - y) := by ring
    have hlt_max : ‖y + (ofAlg x₀ - y)‖ = ‖y‖ := by
      have hlt : ‖ofAlg x₀ - y‖ < ‖y‖ := by rwa [norm_sub_rev]
      exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne').trans (max_eq_left hlt.le)
    rw [hsplit, hlt_max]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, ZeroMemClass.coe_zero, norm_zero] at hx₀_norm
    exact hy_ne (norm_eq_zero.mp hx₀_norm.symm)
  -- Step 3: apply the finite cyclotomic tower norm formula and compare `p`-exponents.
  obtain ⟨m, k, ζm, ζp, hm, hpm, hζm, hζp, hx₀_mem⟩ :=
    exists_tower_of_mem_padicCyclotomicAlg x₀
  obtain ⟨htower_norm, -⟩ := full_cyclotomic_tower_step hm hpm k hζm hζp
  obtain ⟨r, hr⟩ := htower_norm ⟨(x₀ : PadicAlgCl p), hx₀_mem⟩
    (fun h0 ↦ hx₀_ne (Subtype.ext
      (by simpa using congrArg (fun z : ↥ℚ_[p]⟮ζm, ζp⟯ ↦ (z : PadicAlgCl p)) h0)))
  change ‖(x₀ : PadicAlgCl p)‖ ^ (p ^ k * (p - 1)) = (p : ℝ) ^ r at hr
  rw [hx₀_norm] at hr
  let e₀ : ℕ := p ^ k * (p - 1)
  have heq_real : (p : ℝ) ^ ((q : ℤ) * r) = (p : ℝ) ^ (-(e₀ : ℤ)) := by
    calc
      (p : ℝ) ^ ((q : ℤ) * r)
          = ((p : ℝ) ^ r) ^ q := by rw [mul_comm, zpow_mul, zpow_natCast]
      _ = (‖y‖ ^ e₀) ^ q := by rw [hr]
      _ = (‖y‖ ^ q) ^ e₀ := by rw [← pow_mul, mul_comm e₀ q, pow_mul]
      _ = ((p : ℝ)⁻¹) ^ e₀ := by rw [hy_norm_pow]
      _ = (p : ℝ) ^ (-(e₀ : ℤ)) := by rw [inv_pow, ← zpow_natCast (p : ℝ) e₀, ← zpow_neg]
  have hexp : (q : ℤ) * r = -(e₀ : ℤ) :=
    zpow_right_injective₀ (zero_lt_one.trans hp_gt1) hp_gt1.ne' heq_real
  have hdvd_int : (q : ℤ) ∣ (e₀ : ℤ) := ⟨-r, by linarith⟩
  have hdvd_nat : q ∣ p ^ k * (p - 1) := Int.ofNat_dvd.mp hdvd_int
  rcases hq.dvd_mul.mp hdvd_nat with hdvd_pow | hdvd_pred
  · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd_pow))
  · exact hq_ndvd hdvd_pred

/-- Whenever `q` is a prime with `q ≠ p` and `¬ (q ∣ p - 1)` (for example `q = 5` when `p = 3`, or
`q = 3` when `p = 2`), the value group of `PadicCyclotomic p` is not `q`-divisible, and in
particular not divisible. -/
theorem not_isDivisibleValueGroup {p q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hqp : q ≠ p) (hq_ndvd : ¬ q ∣ p - 1) :
    ¬ (valuationSubring (PadicCyclotomic p)).IsDivisibleValueGroup := by
  intro hdiv
  exact not_exists_pow_eq_valNatP hq hqp hq_ndvd
    (hdiv q hq.ne_zero (valNatP p))

end PadicCyclotomic

end PerfectoidField
