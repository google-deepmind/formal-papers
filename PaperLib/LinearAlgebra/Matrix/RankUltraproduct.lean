module

public import PaperLib.LinearAlgebra.Matrix.NormRank
public import PaperLib.GroupTheory.Sofic.Ultraproduct
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.Filter.FilterProduct
public import TauCeti.Order.Filter.Germ
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Metric Matrix Ultraproducts, Unit Lifting, and Conjugacy Equivalence

This module develops the metric ultraproduct of finite-dimensional matrix algebras
`Matrix (Fin (n k)) (Fin (n k)) K` over a field `K` along an ultrafilter `ω : Ultrafilter ℕ`:

1. **Rank ultralimits and the null two-sided ideal** (`Matrix.Ultraproduct.seqNormRank`,
   `Matrix.Ultraproduct.nullIdeal`): defines the coordinatewise rank ultralimit along
   `ω : Ultrafilter ℕ` on `Matrix.Ultraproduct.MatrixSeq n K` and constructs the two-sided null
   ideal of sequences with vanishing rank ultralimit, closed under addition, negation, two-sided
   multiplication, and scalar multiplication by sequences representing elements of the ultrapower
   field `Filter.Germ (ω : Filter ℕ) K`.
2. **Metric matrix ultraproduct** (`Matrix.Ultraproduct`): equips
   `Matrix.Ultraproduct.MatrixSeq n K ⧸ Matrix.Ultraproduct.nullIdeal ω n K` with its unital
   ring structure, compatible algebra structures over `K` and over the ultrapower field
   `Filter.Germ (ω : Filter ℕ) K`, the descended rank function `Matrix.Ultraproduct.normRank`
   (shown to satisfy `Ring.IsRankFunction` whenever `∀ᶠ k in (ω : Filter ℕ), 0 < n k`), and its
   induced metric topological ring structure.
3. **Unit lifting and conjugacy equivalence**: proves that every unit of
   `Matrix.Ultraproduct ω n K` lifts to a sequence in `∀ k, GL (Fin (n k)) K` via rank normal
   form, characterizes asymptotic algebra homomorphisms
   (`Matrix.Ultraproduct.IsAsymptoticAlgHom`), and establishes the diagonalization conjugacy
   equivalence over finitely generated `K`-algebras along free ultrafilters `ω.IsFree`.

## Main declarations

- `Matrix.Ultraproduct.MatrixSeq`, `Matrix.Ultraproduct.seqNormRank`,
  `Matrix.Ultraproduct.nullIdeal`, `Matrix.Ultraproduct.nullIdeal_smul_mem_pi`: coordinatewise
  matrix families, rank ultralimits, and the two-sided null ideal.
- `Matrix.Ultraproduct`, `Matrix.Ultraproduct.mk`, `Matrix.Ultraproduct.instRing`,
  `Matrix.Ultraproduct.instAlgebraUltrapower`, `Matrix.Ultraproduct.instAlgebraBase`,
  `Matrix.Ultraproduct.normRank`, `Matrix.Ultraproduct.isRankFunction_normRank`,
  `Matrix.Ultraproduct.instMetricSpace`, `Matrix.Ultraproduct.instIsTopologicalRing`: metric matrix
  ultraproduct, ultrapower-field algebra structure, rank function, and metric topology.
- `Matrix.Ultraproduct.liftGLHom`, `Matrix.Ultraproduct.exists_gl_mk_eq_unit`,
  `Matrix.Ultraproduct.IsAsymptoticAlgHom`, `Matrix.Ultraproduct.IsAsymptoticAlgHom.toAlgHom`,
  `Matrix.Ultraproduct.exists_unit_conj_mk_eq_iff`: unit lifting and diagonalization conjugacy
  equivalence.

## References

* Benjamin Bachner, *Linear sofic representations of amenable algebras*, arXiv:2602.05039 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

namespace Ultraproduct

/-- Coordinatewise sequence type `∏ k, M_{n_k}(K)` along `n : ℕ → ℕ` over a field `K`. -/
abbrev MatrixSeq (n : ℕ → ℕ) (K : Type*) : Type _ :=
  ∀ k : ℕ, Matrix (Fin (n k)) (Fin (n k)) K

section SeqNormRank

variable {K : Type*} [Field K] {n : ℕ → ℕ}

/-- The coordinatewise rank ultralimit
$\mathrm{rk}_\omega(x) = \lim_{k \to \omega} \mathrm{normRank}(x_k)$ on `MatrixSeq n K` along an
ultrafilter `ω : Ultrafilter ℕ`. -/
noncomputable def seqNormRank (ω : Ultrafilter ℕ) (x : MatrixSeq n K) : ℝ :=
  (ω : Filter ℕ).limUnder (fun k ↦ (x k).normRank)

/-- Definitional unfolding of `Matrix.Ultraproduct.seqNormRank`. -/
theorem seqNormRank_def (ω : Ultrafilter ℕ) (x : MatrixSeq n K) :
    seqNormRank ω x = (ω : Filter ℕ).limUnder (fun k ↦ (x k).normRank) :=
  rfl

private lemma eventually_normRank_mem_Icc (ω : Ultrafilter ℕ) (x : MatrixSeq n K) :
    ∀ᶠ k in (ω : Filter ℕ), (x k).normRank ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall fun k ↦ (x k).normRank_mem_Icc

/-- Coordinatewise normalized ranks converge along `ω` to `seqNormRank ω x`. -/
theorem tendsto_seqNormRank (ω : Ultrafilter ℕ) (x : MatrixSeq n K) :
    Filter.Tendsto (fun k ↦ (x k).normRank) (ω : Filter ℕ) (nhds (seqNormRank ω x)) :=
  Ultrafilter.tendsto_limUnder_of_eventually_mem_Icc ω (eventually_normRank_mem_Icc ω x)

/-- Every value `seqNormRank ω x` belongs to `Set.Icc (0 : ℝ) 1`. -/
theorem seqNormRank_mem_Icc (ω : Ultrafilter ℕ) (x : MatrixSeq n K) :
    seqNormRank ω x ∈ Set.Icc (0 : ℝ) 1 :=
  Ultrafilter.limUnder_mem_Icc_of_eventually_mem_Icc ω (eventually_normRank_mem_Icc ω x)

/-- Nonnegativity of `Matrix.Ultraproduct.seqNormRank`. -/
theorem seqNormRank_nonneg (ω : Ultrafilter ℕ) (x : MatrixSeq n K) : 0 ≤ seqNormRank ω x :=
  (seqNormRank_mem_Icc ω x).1

/-- Upper bound `seqNormRank ω x ≤ 1`. -/
theorem seqNormRank_le_one (ω : Ultrafilter ℕ) (x : MatrixSeq n K) : seqNormRank ω x ≤ 1 :=
  (seqNormRank_mem_Icc ω x).2

/-- Two matrix sequences that agree `ω`-eventually have the same rank ultralimit. -/
theorem seqNormRank_congr (ω : Ultrafilter ℕ) {x y : MatrixSeq n K}
    (h : ∀ᶠ k in (ω : Filter ℕ), x k = y k) : seqNormRank ω x = seqNormRank ω y :=
  Ultrafilter.limUnder_congr ω (h.mono fun _ hk ↦ congrArg Matrix.normRank hk)

/-- Eventual rank dominance implies dominance of rank ultralimits. -/
theorem seqNormRank_le_of_eventually_le (ω : Ultrafilter ℕ) {x y : MatrixSeq n K}
    (hle : ∀ᶠ k in (ω : Filter ℕ), (x k).normRank ≤ (y k).normRank) :
    seqNormRank ω x ≤ seqNormRank ω y :=
  Ultrafilter.limUnder_le_of_eventually_mem_Icc ω
    (eventually_normRank_mem_Icc ω x) (eventually_normRank_mem_Icc ω y) hle

/-- The zero sequence has rank ultralimit `0`. -/
@[simp, grind =]
theorem seqNormRank_zero (ω : Ultrafilter ℕ) : seqNormRank ω (0 : MatrixSeq n K) = 0 := by
  simp [seqNormRank_def]

/-- When `0 < n k` eventually along `ω`, the identity sequence has rank ultralimit `1`. -/
theorem seqNormRank_one (ω : Ultrafilter ℕ) (hn : ∀ᶠ k in (ω : Filter ℕ), 0 < n k) :
    seqNormRank ω (1 : MatrixSeq n K) = 1 := by
  have heq : (fun k ↦ ((1 : MatrixSeq n K) k).normRank) =ᶠ[ω] fun _ ↦ (1 : ℝ) :=
    hn.mono fun _ hk ↦ Matrix.normRank_one hk
  rw [seqNormRank_def, Ultrafilter.limUnder_congr ω heq, Ultrafilter.limUnder_const]

/-- Negation invariance of `Matrix.Ultraproduct.seqNormRank`. -/
@[simp, grind =]
theorem seqNormRank_neg (ω : Ultrafilter ℕ) (x : MatrixSeq n K) :
    seqNormRank ω (-x) = seqNormRank ω x := by
  simp [seqNormRank_def]

/-- Sequencewise scalar multiplication by `c : ℕ → K` cannot increase `seqNormRank`. -/
theorem seqNormRank_smul_le (ω : Ultrafilter ℕ) (c : ℕ → K) (x : MatrixSeq n K) :
    seqNormRank ω (fun k ↦ c k • x k) ≤ seqNormRank ω x :=
  seqNormRank_le_of_eventually_le ω
    (Filter.Eventually.of_forall fun k ↦ Matrix.normRank_smul_le (c k) (x k))

/-- If `c : ℕ → K` is `ω`-eventually nonzero, then `seqNormRank ω (fun k ↦ c k • x k)` equals
`seqNormRank ω x`. -/
theorem seqNormRank_smul_of_eventually_ne_zero (ω : Ultrafilter ℕ) {c : ℕ → K}
    (hc : ∀ᶠ k in (ω : Filter ℕ), c k ≠ 0) (x : MatrixSeq n K) :
    seqNormRank ω (fun k ↦ c k • x k) = seqNormRank ω x :=
  Ultrafilter.limUnder_congr ω (hc.mono fun k hk ↦ Matrix.normRank_smul hk (x k))

/-- Subadditivity of `Matrix.Ultraproduct.seqNormRank`. -/
theorem seqNormRank_add_le (ω : Ultrafilter ℕ) (x y : MatrixSeq n K) :
    seqNormRank ω (x + y) ≤ seqNormRank ω x + seqNormRank ω y := by
  rw [seqNormRank_def, seqNormRank_def, seqNormRank_def,
    ← Ultrafilter.limUnder_add ω (eventually_normRank_mem_Icc ω x)
      (eventually_normRank_mem_Icc ω y)]
  have hbdd : ∀ᶠ k in (ω : Filter ℕ),
      (x k).normRank + (y k).normRank ∈ Set.Icc (0 : ℝ) (1 + 1) :=
    Filter.Eventually.of_forall fun k ↦
      ⟨add_nonneg (x k).normRank_nonneg (y k).normRank_nonneg,
        add_le_add (x k).normRank_le_one (y k).normRank_le_one⟩
  exact Ultrafilter.limUnder_le_of_eventually_mem_Icc ω
    (eventually_normRank_mem_Icc ω (x + y)) hbdd
    (Filter.Eventually.of_forall fun k ↦ Matrix.normRank_add_le (x k) (y k))

/-- Difference bound `seqNormRank ω (x - y) ≤ seqNormRank ω x + seqNormRank ω y`. -/
theorem seqNormRank_sub_le (ω : Ultrafilter ℕ) (x y : MatrixSeq n K) :
    seqNormRank ω (x - y) ≤ seqNormRank ω x + seqNormRank ω y := by
  rw [sub_eq_add_neg]; exact (seqNormRank_add_le ω x (-y)).trans_eq (by rw [seqNormRank_neg])

/-- Left submultiplicativity `seqNormRank ω (x * y) ≤ seqNormRank ω x`. -/
theorem seqNormRank_mul_le_left (ω : Ultrafilter ℕ) (x y : MatrixSeq n K) :
    seqNormRank ω (x * y) ≤ seqNormRank ω x :=
  seqNormRank_le_of_eventually_le ω
    (Filter.Eventually.of_forall fun k ↦ Matrix.normRank_mul_le_left (x k) (y k))

/-- Right submultiplicativity `seqNormRank ω (x * y) ≤ seqNormRank ω y`. -/
theorem seqNormRank_mul_le_right (ω : Ultrafilter ℕ) (x y : MatrixSeq n K) :
    seqNormRank ω (x * y) ≤ seqNormRank ω y :=
  seqNormRank_le_of_eventually_le ω
    (Filter.Eventually.of_forall fun k ↦ Matrix.normRank_mul_le_right (x k) (y k))

/-- Sequencewise conjugation by invertible matrices preserves `seqNormRank`. -/
@[simp]
theorem seqNormRank_conj (ω : Ultrafilter ℕ) (g : ∀ k, GL (Fin (n k)) K) (x : MatrixSeq n K) :
    seqNormRank ω (fun k ↦ (g k).val * x k * ((g k : Matrix (Fin (n k)) (Fin (n k)) K))⁻¹) =
      seqNormRank ω x := by
  simp only [seqNormRank_def, Matrix.normRank_conj]

/-- Ultralimit quantitative approximate orthogonal-idempotent lower bound on `MatrixSeq n K`. -/
theorem seqNormRank_add_seqNormRank_le_add_error (ω : Ultrafilter ℕ) (e f : MatrixSeq n K) :
    seqNormRank ω e + seqNormRank ω f ≤
      seqNormRank ω (e + f) + seqNormRank ω (e * e - e) + seqNormRank ω (f * e) +
        seqNormRank ω (f * f - f) + seqNormRank ω (e * f) := by
  have h1 := (tendsto_seqNormRank ω e).add (tendsto_seqNormRank ω f)
  have h2 := ((((tendsto_seqNormRank ω (e + f)).add (tendsto_seqNormRank ω (e * e - e))).add
    (tendsto_seqNormRank ω (f * e))).add (tendsto_seqNormRank ω (f * f - f))).add
    (tendsto_seqNormRank ω (e * f))
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k ↦
    Matrix.normRank_add_normRank_le_normRank_add_error (e k) (f k))

end SeqNormRank

section NullIdeal

variable (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (K : Type*) [Field K]

/-- The two-sided null ideal of `MatrixSeq n K` along an ultrafilter `ω : Ultrafilter ℕ`,
consisting of all sequences `x` with `seqNormRank ω x = 0`. -/
noncomputable def nullIdeal :
    TwoSidedIdeal (MatrixSeq n K) :=
  TwoSidedIdeal.mk'
    {x : MatrixSeq n K | seqNormRank ω x = 0}
    (seqNormRank_zero ω)
    (fun {x y} hx hy ↦ le_antisymm
      ((seqNormRank_add_le ω x y).trans (by
        have hx0 : seqNormRank ω x = 0 := hx
        have hy0 : seqNormRank ω y = 0 := hy
        linarith))
      (seqNormRank_nonneg ω _))
    (fun {x} hx ↦ by simpa only [Set.mem_ofPred_eq, seqNormRank_neg] using hx)
    (fun {x y} hy ↦ le_antisymm
      ((seqNormRank_mul_le_right ω x y).trans (by have hy0 : seqNormRank ω y = 0 := hy; linarith))
      (seqNormRank_nonneg ω _))
    (fun {x y} hx ↦ le_antisymm
      ((seqNormRank_mul_le_left ω x y).trans (by have hx0 : seqNormRank ω x = 0 := hx; linarith))
      (seqNormRank_nonneg ω _))

end NullIdeal

section NullIdealDefs

variable {K : Type*} [Field K] {n : ℕ → ℕ}

/-- Membership characterization for `Matrix.Ultraproduct.nullIdeal`. -/
@[simp, grind =]
theorem mem_nullIdeal_iff (ω : Ultrafilter ℕ) {x : MatrixSeq n K} :
    x ∈ nullIdeal ω n K ↔ seqNormRank ω x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- `0` belongs to `Matrix.Ultraproduct.nullIdeal`. -/
theorem nullIdeal_zero_mem (ω : Ultrafilter ℕ) : (0 : MatrixSeq n K) ∈ nullIdeal ω n K :=
  (nullIdeal ω n K).zero_mem

/-- Addition closure of `Matrix.Ultraproduct.nullIdeal`. -/
theorem nullIdeal_add_mem (ω : Ultrafilter ℕ) {x y : MatrixSeq n K}
    (hx : x ∈ nullIdeal ω n K) (hy : y ∈ nullIdeal ω n K) : x + y ∈ nullIdeal ω n K :=
  (nullIdeal ω n K).add_mem hx hy

/-- Negation closure of `Matrix.Ultraproduct.nullIdeal`. -/
theorem nullIdeal_neg_mem (ω : Ultrafilter ℕ) {x : MatrixSeq n K}
    (hx : x ∈ nullIdeal ω n K) : -x ∈ nullIdeal ω n K :=
  (nullIdeal ω n K).neg_mem hx

/-- Left multiplication closure of `Matrix.Ultraproduct.nullIdeal`. -/
theorem nullIdeal_mul_mem_left (ω : Ultrafilter ℕ) (x : MatrixSeq n K) {y : MatrixSeq n K}
    (hy : y ∈ nullIdeal ω n K) : x * y ∈ nullIdeal ω n K :=
  (nullIdeal ω n K).mul_mem_left x y hy

/-- Right multiplication closure of `Matrix.Ultraproduct.nullIdeal`. -/
theorem nullIdeal_mul_mem_right (ω : Ultrafilter ℕ) {x : MatrixSeq n K}
    (hx : x ∈ nullIdeal ω n K) (y : MatrixSeq n K) : x * y ∈ nullIdeal ω n K :=
  (nullIdeal ω n K).mul_mem_right x y hx

/-- Closure of `Matrix.Ultraproduct.nullIdeal` under pointwise scaling by any sequence `c : ℕ → K`
representing an element of `Filter.Germ (ω : Filter ℕ) K`. -/
theorem nullIdeal_smul_mem_pi (ω : Ultrafilter ℕ) (c : ℕ → K) {x : MatrixSeq n K}
    (hx : x ∈ nullIdeal ω n K) : (fun k ↦ c k • x k) ∈ nullIdeal ω n K := by
  rw [mem_nullIdeal_iff] at hx ⊢
  exact le_antisymm ((seqNormRank_smul_le ω c x).trans hx.le) (seqNormRank_nonneg ω _)

/-- Closure of `Matrix.Ultraproduct.nullIdeal` under constant `K`-scalar multiplication. -/
theorem nullIdeal_smul_mem (ω : Ultrafilter ℕ) (c : K) {x : MatrixSeq n K}
    (hx : x ∈ nullIdeal ω n K) : (c • x) ∈ nullIdeal ω n K :=
  nullIdeal_smul_mem_pi ω (fun _ ↦ c) hx

/-- Sequences `c₁, c₂ : ℕ → K` defining the same germ in `Filter.Germ (ω : Filter ℕ) K` scale
any `x : MatrixSeq n K` to sequences differing in `nullIdeal ω n K`. -/
theorem sub_smul_mem_nullIdeal_of_germ_eq (ω : Ultrafilter ℕ) {c₁ c₂ : ℕ → K}
    (hc : (c₁ : Filter.Germ (ω : Filter ℕ) K) = c₂) (x : MatrixSeq n K) :
    (fun k ↦ c₁ k • x k - c₂ k • x k) ∈ nullIdeal ω n K := by
  rw [Filter.Germ.coe_eq] at hc
  rw [mem_nullIdeal_iff]
  have heq : ∀ᶠ k in (ω : Filter ℕ), c₁ k • x k - c₂ k • x k = (0 : MatrixSeq n K) k :=
    hc.mono fun k hk ↦ by simp [hk]
  exact (seqNormRank_congr ω heq).trans (seqNormRank_zero ω)

end NullIdealDefs

end Ultraproduct

/-! ### 3. The Metric Matrix Ultraproduct `Matrix.Ultraproduct ω n K` -/

/-- The metric matrix ultraproduct $\prod_{k \to \omega}^{\mathrm{rk}} M_{n_k}(K) =
(\prod_k M_{n_k}(K)) / \mathcal{N}_\omega$, a unital associative algebra over the ultrapower
field `Filter.Germ (ω : Filter ℕ) K` equipped with a canonical rank/metric structure. -/
def Ultraproduct (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (K : Type*) [Field K] : Type _ :=
  Ultraproduct.MatrixSeq n K ⧸ Ultraproduct.nullIdeal ω n K

namespace Ultraproduct

section RingAndAlgebra

variable {K : Type*} [Field K] {ω : Ultrafilter ℕ} {n : ℕ → ℕ}

/-- Unital ring structure on `Matrix.Ultraproduct ω n K`. -/
noncomputable instance instRing : Ring (Ultraproduct ω n K) :=
  TwoSidedIdeal.Quotient.ring (nullIdeal ω n K)

/-- Quotient ring homomorphism `MatrixSeq n K →+* Matrix.Ultraproduct ω n K`. -/
noncomputable def mk : MatrixSeq n K →+* Ultraproduct ω n K :=
  TwoSidedIdeal.Quotient.mkRingHom (nullIdeal ω n K)

/-- Evaluation of `Matrix.Ultraproduct.mk` as `TwoSidedIdeal.Quotient.mk`. -/
theorem mk_apply (x : MatrixSeq n K) :
    (mk x : Ultraproduct ω n K) = TwoSidedIdeal.Quotient.mk (nullIdeal ω n K) x :=
  congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom (nullIdeal ω n K)) x

/-- Surjectivity of `Matrix.Ultraproduct.mk`. -/
theorem mk_surjective : Function.Surjective (mk : MatrixSeq n K → Ultraproduct ω n K) :=
  fun y ↦ by
    obtain ⟨x, hx⟩ := TwoSidedIdeal.Quotient.mk_surjective (nullIdeal ω n K) y
    exact ⟨x, (mk_apply x).trans hx⟩

/-- Quotient induction principle for `Matrix.Ultraproduct`. -/
theorem ind {motive : Ultraproduct ω n K → Prop}
    (h : ∀ x : MatrixSeq n K, motive (mk x)) (a : Ultraproduct ω n K) : motive a :=
  TwoSidedIdeal.Quotient.induction_on a fun x ↦ by rw [← mk_apply]; exact h x

/-- Two-variable quotient induction principle for `Matrix.Ultraproduct`. -/
theorem ind₂ {motive : Ultraproduct ω n K → Ultraproduct ω n K → Prop}
    (h : ∀ x y : MatrixSeq n K, motive (mk x) (mk y)) (a b : Ultraproduct ω n K) :
    motive a b := by
  induction a using ind; induction b using ind; exact h _ _

/-- Three-variable quotient induction principle for `Matrix.Ultraproduct`. -/
theorem ind₃
    {motive : Ultraproduct ω n K → Ultraproduct ω n K → Ultraproduct ω n K → Prop}
    (h : ∀ x y z : MatrixSeq n K, motive (mk x) (mk y) (mk z))
    (a b c : Ultraproduct ω n K) : motive a b c := by
  induction a using ind; induction b using ind; induction c using ind; exact h _ _ _

/-- Universal quantification over `Matrix.Ultraproduct` reduces to representatives in `MatrixSeq`.
-/
protected theorem «forall» {p : Ultraproduct ω n K → Prop} :
    (∀ a : Ultraproduct ω n K, p a) ↔ ∀ x : MatrixSeq n K, p (mk x) :=
  ⟨fun h x ↦ h (mk x), fun h a ↦ ind h a⟩

/-- Vanishing in `Matrix.Ultraproduct ω n K` is equivalent to membership in `nullIdeal ω n K`. -/
@[simp, grind =]
theorem mk_eq_zero_iff {x : MatrixSeq n K} :
    (mk x : Ultraproduct ω n K) = 0 ↔ seqNormRank ω x = 0 := by
  rw [mk_apply]
  exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := nullIdeal ω n K)).trans (mem_nullIdeal_iff ω)

/-- Equality in `Matrix.Ultraproduct ω n K` is equivalent to vanishing rank ultralimit of the
difference. -/
@[simp, grind =]
theorem mk_eq_mk_iff {x y : MatrixSeq n K} :
    (mk x : Ultraproduct ω n K) = mk y ↔ seqNormRank ω (x - y) = 0 := by
  rw [mk_apply, mk_apply]
  exact (TwoSidedIdeal.Quotient.eq (I := nullIdeal ω n K)).trans (mem_nullIdeal_iff ω)

end RingAndAlgebra

section GermRingHom

variable (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (K : Type*) [Field K]

/-- Central embedding of the ultrapower field `Filter.Germ (ω : Filter ℕ) K` into
`Matrix.Ultraproduct ω n K` via coordinatewise scalar matrices. -/
noncomputable def germRingHom :
    Filter.Germ (ω : Filter ℕ) K →+* Ultraproduct ω n K where
  toFun c := Quotient.liftOn' c
    (fun f ↦ mk (fun k ↦ Matrix.scalar (Fin (n k)) (f k)))
    fun f g hfg ↦ by
      rw [mk_eq_mk_iff]
      have heq : ∀ᶠ k in (ω : Filter ℕ),
          ((fun k ↦ Matrix.scalar (Fin (n k)) (f k)) -
            fun k ↦ Matrix.scalar (Fin (n k)) (g k)) k = (0 : MatrixSeq n K) k :=
        hfg.mono fun k hk ↦ by simp [hk]
      exact (seqNormRank_congr ω heq).trans (seqNormRank_zero ω)
  map_one' := by
    change (mk (fun k ↦ Matrix.scalar (Fin (n k)) 1) : Ultraproduct ω n K) = 1
    rw [← map_one mk]
    exact congrArg mk (funext fun k ↦ map_one (Matrix.scalar (Fin (n k))))
  map_mul' a b := Filter.Germ.inductionOn₂ a b fun f g ↦ by
    rw [← Filter.Germ.coe_mul]
    change (mk (fun k ↦ Matrix.scalar (Fin (n k)) (f k * g k)) : Ultraproduct ω n K) =
      mk (fun k ↦ Matrix.scalar (Fin (n k)) (f k)) *
        mk (fun k ↦ Matrix.scalar (Fin (n k)) (g k))
    rw [← map_mul mk]
    exact congrArg mk (funext fun k ↦ map_mul (Matrix.scalar (Fin (n k))) (f k) (g k))
  map_zero' := by
    change (mk (fun k ↦ Matrix.scalar (Fin (n k)) 0) : Ultraproduct ω n K) = 0
    rw [← map_zero mk]
    exact congrArg mk (funext fun k ↦ map_zero (Matrix.scalar (Fin (n k))))
  map_add' a b := Filter.Germ.inductionOn₂ a b fun f g ↦ by
    rw [← Filter.Germ.coe_add]
    change (mk (fun k ↦ Matrix.scalar (Fin (n k)) (f k + g k)) : Ultraproduct ω n K) =
      mk (fun k ↦ Matrix.scalar (Fin (n k)) (f k)) +
        mk (fun k ↦ Matrix.scalar (Fin (n k)) (g k))
    rw [← map_add mk]
    exact congrArg mk (funext fun k ↦ map_add (Matrix.scalar (Fin (n k))) (f k) (g k))

end GermRingHom

section RingAndAlgebra2

variable {K : Type*} [Field K] {ω : Ultrafilter ℕ} {n : ℕ → ℕ}

/-- Evaluation of `Matrix.Ultraproduct.germRingHom` on a germ `(f : Filter.Germ (ω : Filter ℕ) K)`.
-/
@[simp, grind =]
theorem germRingHom_coe (f : ℕ → K) :
    germRingHom ω n K (f : Filter.Germ (ω : Filter ℕ) K) =
      mk (fun k ↦ Matrix.scalar (Fin (n k)) (f k)) :=
  rfl

/-- Central algebra structure on `Matrix.Ultraproduct ω n K` over the ultrapower field
`Filter.Germ (ω : Filter ℕ) K`. -/
noncomputable instance instAlgebraUltrapower :
    Algebra (Filter.Germ (ω : Filter ℕ) K) (Ultraproduct ω n K) where
  algebraMap := germRingHom ω n K
  smul c x := germRingHom ω n K c * x
  commutes' c x := by
    induction c using Filter.Germ.inductionOn with | _ f =>
    induction x using ind with | _ y =>
    change germRingHom ω n K (f : Filter.Germ (ω : Filter ℕ) K) * mk y =
      mk y * germRingHom ω n K (f : Filter.Germ (ω : Filter ℕ) K)
    rw [germRingHom_coe, ← map_mul mk, ← map_mul mk]
    exact congrArg mk (funext fun k ↦ Matrix.scalar_comm (f k) (Commute.all _) (y k))
  smul_def' _ _ := rfl

/-- Base-field `K`-algebra structure on `Matrix.Ultraproduct ω n K` inherited from `MatrixSeq n K`.
-/
noncomputable instance instAlgebraBase : Algebra K (Ultraproduct ω n K) :=
  TwoSidedIdeal.Quotient.algebra (nullIdeal ω n K)

/-- Evaluation of `algebraMap K (Matrix.Ultraproduct ω n K)` via `Matrix.Ultraproduct.mk`. -/
@[simp]
theorem algebraMap_apply (r : K) :
    algebraMap K (Ultraproduct ω n K) r = mk (algebraMap K (MatrixSeq n K) r) := by
  rw [mk_apply]
  exact TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk (nullIdeal ω n K) _

/-- Compatibility tower
`IsScalarTower K (Filter.Germ (ω : Filter ℕ) K) (Matrix.Ultraproduct ω n K)`. -/
instance instIsScalarTowerBaseUltrapower :
    IsScalarTower K (Filter.Germ (ω : Filter ℕ) K) (Ultraproduct ω n K) :=
  IsScalarTower.of_algebraMap_eq' <| RingHom.ext fun r ↦ by
    rw [RingHom.comp_apply, algebraMap_apply]
    change mk (algebraMap K (MatrixSeq n K) r) =
      germRingHom ω n K (algebraMap K (Filter.Germ (ω : Filter ℕ) K) r)
    rw [Filter.Germ.algebraMap_eq, germRingHom_coe]
    rfl

/-- Evaluation of scalar multiplication by `Filter.Germ (ω : Filter ℕ) K` on quotient
representatives. -/
@[simp, grind =]
theorem coe_smul_mk (f : ℕ → K) (x : MatrixSeq n K) :
    (f : Filter.Germ (ω : Filter ℕ) K) • (mk x : Ultraproduct ω n K) =
      mk (fun k ↦ f k • x k) := by
  change germRingHom ω n K (f : Filter.Germ (ω : Filter ℕ) K) * mk x = mk (fun k ↦ f k • x k)
  rw [germRingHom_coe, ← map_mul mk]
  exact congrArg mk (funext fun k ↦ (Algebra.smul_def (f k) (x k)).symm)

/-- Evaluation of base-field `K`-scalar multiplication on quotient representatives. -/
@[simp, grind =]
theorem smul_mk (c : K) (x : MatrixSeq n K) :
    c • (mk x : Ultraproduct ω n K) = mk (c • x) := by
  rw [Algebra.smul_def, algebraMap_apply, ← map_mul mk]
  exact congrArg mk (Algebra.smul_def c x).symm

/-- Quotient `K`-algebra homomorphism `MatrixSeq n K →ₐ[K] Matrix.Ultraproduct ω n K`. -/
noncomputable def mkₐ : MatrixSeq n K →ₐ[K] Ultraproduct ω n K where
  __ := mk
  commutes' r := (algebraMap_apply r).symm

/-- Underlying function of `Matrix.Ultraproduct.mkₐ`. -/
@[simp, grind =]
theorem coe_mkₐ : ⇑(mkₐ (ω := ω) (n := n) (K := K)) = mk :=
  rfl

end RingAndAlgebra2

section NormRankAndMetric

variable {K : Type*} [Field K] {ω : Ultrafilter ℕ} {n : ℕ → ℕ}

/-- Two matrix sequences whose difference lies in `nullIdeal ω n K` have the same rank
ultralimit. -/
theorem seqNormRank_eq_of_sub_mem {x y : MatrixSeq n K}
    (h : x - y ∈ nullIdeal ω n K) : seqNormRank ω x = seqNormRank ω y := by
  rw [mem_nullIdeal_iff] at h
  have h1 : seqNormRank ω x ≤ seqNormRank ω y :=
    (congrArg (seqNormRank ω) (sub_add_cancel x y).symm).le.trans
      ((seqNormRank_add_le ω (x - y) y).trans (by rw [h, zero_add]))
  have h2 : seqNormRank ω y ≤ seqNormRank ω x := by
    have hneg : seqNormRank ω (y - x) = 0 := by rw [← neg_sub x y, seqNormRank_neg, h]
    exact (congrArg (seqNormRank ω) (sub_add_cancel y x).symm).le.trans
      ((seqNormRank_add_le ω (y - x) x).trans (by rw [hneg, zero_add]))
  exact le_antisymm h1 h2

/-- The normalized rank function on `Matrix.Ultraproduct ω n K`, descended from `seqNormRank`. -/
noncomputable def normRank (x : Ultraproduct ω n K) : ℝ :=
  Quotient.liftOn x (seqNormRank ω) fun _ _ h ↦
    seqNormRank_eq_of_sub_mem ((TwoSidedIdeal.quotientRel_def).mp h)

/-- Definitional unfolding of `Matrix.Ultraproduct.normRank`. -/
theorem normRank_def (x : Ultraproduct ω n K) :
    x.normRank = Quotient.liftOn x (seqNormRank ω) fun _ _ h ↦
      seqNormRank_eq_of_sub_mem ((TwoSidedIdeal.quotientRel_def).mp h) :=
  rfl

/-- Evaluation of `Matrix.Ultraproduct.normRank` on quotient representatives `mk x`. -/
@[simp, grind =]
theorem normRank_mk (x : MatrixSeq n K) : (mk x : Ultraproduct ω n K).normRank =
    seqNormRank ω x := by
  rw [normRank_def, mk_apply, ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
  rfl

/-- Every value `x.normRank` lies in `Set.Icc (0 : ℝ) 1`. -/
theorem normRank_mem_Icc (x : Ultraproduct ω n K) : x.normRank ∈ Set.Icc (0 : ℝ) 1 := by
  induction x using ind with | _ a => rw [normRank_mk]; exact seqNormRank_mem_Icc ω a

/-- Nonnegativity of `Matrix.Ultraproduct.normRank`. -/
theorem normRank_nonneg (x : Ultraproduct ω n K) : 0 ≤ x.normRank :=
  (normRank_mem_Icc x).1

/-- Upper bound `x.normRank ≤ 1` for `Matrix.Ultraproduct.normRank`. -/
theorem normRank_le_one (x : Ultraproduct ω n K) : x.normRank ≤ 1 :=
  (normRank_mem_Icc x).2

/-- The zero element of `Matrix.Ultraproduct ω n K` has normalized rank `0`. -/
@[simp, grind =]
theorem normRank_zero : (0 : Ultraproduct ω n K).normRank = 0 := by
  rw [← map_zero mk, normRank_mk, seqNormRank_zero]

/-- When `0 < n k` eventually along `ω`, `1 : Matrix.Ultraproduct ω n K` has normalized rank `1`.
-/
theorem normRank_one (hn : ∀ᶠ k in (ω : Filter ℕ), 0 < n k) :
    (1 : Ultraproduct ω n K).normRank = 1 := by
  rw [← map_one mk, normRank_mk, seqNormRank_one ω hn]

/-- Faithfulness: `x.normRank = 0 ↔ x = 0` on `Matrix.Ultraproduct ω n K`. -/
@[simp, grind =]
theorem normRank_eq_zero_iff {x : Ultraproduct ω n K} : x.normRank = 0 ↔ x = 0 := by
  induction x using ind with | _ a => rw [normRank_mk, mk_eq_zero_iff]

/-- Every nonzero element of `Matrix.Ultraproduct ω n K` has strictly positive normalized rank. -/
theorem normRank_pos_of_ne_zero {x : Ultraproduct ω n K} (hx : x ≠ 0) : 0 < x.normRank :=
  lt_of_le_of_ne x.normRank_nonneg fun h ↦ hx (normRank_eq_zero_iff.mp h.symm)

/-- Negation invariance of `Matrix.Ultraproduct.normRank`. -/
@[simp, grind =]
theorem normRank_neg (x : Ultraproduct ω n K) : (-x).normRank = x.normRank := by
  induction x using ind with | _ a => rw [← map_neg mk, normRank_mk, normRank_mk, seqNormRank_neg]

/-- Nonzero ultrapower scalar multiplication preserves `Matrix.Ultraproduct.normRank`. -/
theorem normRank_smul {c : Filter.Germ (ω : Filter ℕ) K} (hc : c ≠ 0)
    (x : Ultraproduct ω n K) : (c • x).normRank = x.normRank := by
  induction c using Filter.Germ.inductionOn with | _ f =>
  induction x using ind with | _ a =>
  have hf : ∀ᶠ k in (ω : Filter ℕ), f k ≠ 0 := by
    refine (ω.em fun k ↦ f k = 0).resolve_left fun h0 ↦ hc ?_
    exact Filter.Germ.coe_eq.2 h0
  rw [coe_smul_mk, normRank_mk, normRank_mk, seqNormRank_smul_of_eventually_ne_zero ω hf]

/-- Ultrapower scalar multiplication cannot increase `Matrix.Ultraproduct.normRank`. -/
theorem normRank_smul_le (c : Filter.Germ (ω : Filter ℕ) K) (x : Ultraproduct ω n K) :
    (c • x).normRank ≤ x.normRank := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [normRank_nonneg]
  · rw [normRank_smul hc]

/-- Nonzero base-field scalar multiplication preserves `Matrix.Ultraproduct.normRank`. -/
theorem normRank_smul_base {c : K} (hc : c ≠ 0) (x : Ultraproduct ω n K) :
    (c • x).normRank = x.normRank := by
  have hc' : algebraMap K (Filter.Germ (ω : Filter ℕ) K) c ≠ 0 := by
    intro h0
    exact hc ((Filter.Germ.const_inj (l := (ω : Filter ℕ))).mp h0)
  rw [← algebraMap_smul (Filter.Germ (ω : Filter ℕ) K) c x]
  exact normRank_smul hc' x

/-- Subadditivity of `Matrix.Ultraproduct.normRank`. -/
theorem normRank_add_le (x y : Ultraproduct ω n K) :
    (x + y).normRank ≤ x.normRank + y.normRank := by
  induction x, y using ind₂ with | _ a b =>
  rw [← map_add mk, normRank_mk, normRank_mk, normRank_mk]
  exact seqNormRank_add_le ω a b

/-- Difference bound `(x - y).normRank ≤ x.normRank + y.normRank`. -/
theorem normRank_sub_le (x y : Ultraproduct ω n K) :
    (x - y).normRank ≤ x.normRank + y.normRank := by
  rw [sub_eq_add_neg]
  exact (normRank_add_le x (-y)).trans_eq (by rw [normRank_neg])

/-- Reverse triangle inequality for `Matrix.Ultraproduct.normRank`. -/
theorem abs_normRank_sub_le (x y : Ultraproduct ω n K) :
    |x.normRank - y.normRank| ≤ (x - y).normRank := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h : x.normRank ≤ (x - y).normRank + y.normRank := by
      simpa only [sub_add_cancel] using normRank_add_le (x - y) y
    linarith
  · have h : y.normRank ≤ (y - x).normRank + x.normRank := by
      simpa only [sub_add_cancel] using normRank_add_le (y - x) x
    rw [← neg_sub x y, normRank_neg] at h
    linarith

/-- Left submultiplicativity `(x * y).normRank ≤ x.normRank` on `Matrix.Ultraproduct ω n K`. -/
theorem normRank_mul_le_left (x y : Ultraproduct ω n K) :
    (x * y).normRank ≤ x.normRank := by
  induction x, y using ind₂ with | _ a b =>
  rw [← map_mul mk, normRank_mk, normRank_mk]
  exact seqNormRank_mul_le_left ω a b

/-- Right submultiplicativity `(x * y).normRank ≤ y.normRank` on `Matrix.Ultraproduct ω n K`. -/
theorem normRank_mul_le_right (x y : Ultraproduct ω n K) :
    (x * y).normRank ≤ y.normRank := by
  induction x, y using ind₂ with | _ a b =>
  rw [← map_mul mk, normRank_mk, normRank_mk]
  exact seqNormRank_mul_le_right ω a b

/-- Conjugation by any unit `M : (Matrix.Ultraproduct ω n K)ˣ` preserves
`Matrix.Ultraproduct.normRank`. -/
@[simp, grind =]
theorem normRank_conj (M : (Ultraproduct ω n K)ˣ) (x : Ultraproduct ω n K) :
    (M.val * x * M⁻¹.val).normRank = x.normRank := by
  refine le_antisymm ?_ ?_
  · exact (normRank_mul_le_left _ _).trans (normRank_mul_le_right _ _)
  · calc
      x.normRank = (M⁻¹.val * (M.val * x * M⁻¹.val) * M.val).normRank := by
        simp [mul_assoc]
      _ ≤ (M.val * x * M⁻¹.val).normRank :=
        (normRank_mul_le_left _ _).trans (normRank_mul_le_right _ _)

/-- Orthogonal idempotents in `Matrix.Ultraproduct ω n K` have additive normalized rank. -/
theorem normRank_add_eq_of_isIdempotentElem {e f : Ultraproduct ω n K}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = 0) (hfe : f * e = 0) :
    (e + f).normRank = e.normRank + f.normRank := by
  induction e, f using ind₂ with | _ a b =>
  have h1 : seqNormRank ω (a * a - a) = 0 :=
    mk_eq_zero_iff.mp (by simpa only [map_sub, map_mul, sub_eq_zero] using he.eq)
  have h2 : seqNormRank ω (b * b - b) = 0 :=
    mk_eq_zero_iff.mp (by simpa only [map_sub, map_mul, sub_eq_zero] using hf.eq)
  have h3 : seqNormRank ω (a * b) = 0 := mk_eq_zero_iff.mp (by simpa only [map_mul] using hef)
  have h4 : seqNormRank ω (b * a) = 0 := mk_eq_zero_iff.mp (by simpa only [map_mul] using hfe)
  have hge := seqNormRank_add_seqNormRank_le_add_error ω a b
  rw [h1, h2, h3, h4, add_zero, add_zero, add_zero, add_zero] at hge
  rw [← map_add mk, normRank_mk, normRank_mk, normRank_mk]
  exact le_antisymm (seqNormRank_add_le ω a b) hge

/-- Under `∀ᶠ k in (ω : Filter ℕ), 0 < n k`, `Matrix.Ultraproduct.normRank` is a pseudo-rank
function on `Matrix.Ultraproduct ω n K`. -/
theorem isPseudoRankFunction_normRank (hn : ∀ᶠ k in (ω : Filter ℕ), 0 < n k) :
    Ring.IsPseudoRankFunction (Ultraproduct.normRank (ω := ω) (n := n) (K := K)) :=
  ⟨normRank_mem_Icc, normRank_one hn,
    fun x y ↦ ⟨normRank_mul_le_left x y, normRank_mul_le_right x y⟩,
    fun _ _ he hf hef hfe ↦ normRank_add_eq_of_isIdempotentElem he hf hef hfe, normRank_add_le⟩

/-- Under `∀ᶠ k in (ω : Filter ℕ), 0 < n k`, `Matrix.Ultraproduct.normRank` is a rank function on
`Matrix.Ultraproduct ω n K`. -/
theorem isRankFunction_normRank (hn : ∀ᶠ k in (ω : Filter ℕ), 0 < n k) :
    Ring.IsRankFunction (Ultraproduct.normRank (ω := ω) (n := n) (K := K)) :=
  ⟨isPseudoRankFunction_normRank hn, fun _ hx ↦ normRank_pos_of_ne_zero hx⟩

/-- `Matrix.Ultraproduct ω n K` is nontrivial if and only if `0 < n k` eventually along `ω`. -/
theorem nontrivial_iff : Nontrivial (Ultraproduct ω n K) ↔
    ∀ᶠ k in (ω : Filter ℕ), 0 < n k := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · have h10 : (1 : Ultraproduct ω n K) ≠ 0 := one_ne_zero
    have hpos : 0 < (1 : Ultraproduct ω n K).normRank := normRank_pos_of_ne_zero h10
    rw [← map_one mk, normRank_mk] at hpos
    have htend := (tendsto_seqNormRank ω (1 : MatrixSeq n K)).eventually (lt_mem_nhds hpos)
    filter_upwards [htend] with k hk
    by_contra hk0
    have hk_eq : n k = 0 := Nat.eq_zero_of_not_pos hk0
    have hz : ((1 : MatrixSeq n K) k).normRank = 0 := by
      simp [Matrix.normRank_def, hk_eq]
    linarith
  · exact ⟨⟨1, 0, fun h ↦ by
      have hr := congrArg Ultraproduct.normRank h
      rw [normRank_one hn, normRank_zero] at hr
      exact one_ne_zero hr⟩⟩

/-- If `0 < n k` eventually along `ω`, then `Matrix.Ultraproduct ω n K` is nontrivial. -/
theorem nontrivial_of_eventually_pos (hn : ∀ᶠ k in (ω : Filter ℕ), 0 < n k) :
    Nontrivial (Ultraproduct ω n K) :=
  nontrivial_iff.mpr hn

/-- Rank metric `dist x y = (x - y).normRank` on `Matrix.Ultraproduct ω n K`. -/
noncomputable instance instMetricSpace : MetricSpace (Ultraproduct ω n K) where
  dist x y := (x - y).normRank
  dist_self x := by simp
  dist_comm x y := by rw [← neg_sub y x, normRank_neg]
  dist_triangle x y z := by
    calc
      (x - z).normRank = ((x - y) + (y - z)).normRank := by rw [sub_add_sub_cancel]
      _ ≤ (x - y).normRank + (y - z).normRank := normRank_add_le (x - y) (y - z)
  eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp (normRank_eq_zero_iff.mp h)

/-- Definitional unfolding of `dist` on `Matrix.Ultraproduct ω n K`. -/
theorem dist_def (x y : Ultraproduct ω n K) : dist x y = (x - y).normRank :=
  rfl

/-- Characterization of `dist x y` as `(x - y).normRank`. -/
@[simp, grind =]
theorem dist_eq_normRank_sub (x y : Ultraproduct ω n K) : dist x y = (x - y).normRank :=
  rfl

/-- `Matrix.Ultraproduct ω n K` has diameter at most `1`. -/
theorem dist_le_one (x y : Ultraproduct ω n K) : dist x y ≤ 1 :=
  normRank_le_one (x - y)

/-- Left multiplication contracts rank distance: `dist (z * x) (z * y) ≤ dist x y`. -/
theorem dist_mul_left_le (z x y : Ultraproduct ω n K) : dist (z * x) (z * y) ≤ dist x y := by
  rw [dist_def, dist_def, ← mul_sub]
  exact normRank_mul_le_right z (x - y)

/-- Right multiplication contracts rank distance: `dist (x * z) (y * z) ≤ dist x y`. -/
theorem dist_mul_right_le (x y z : Ultraproduct ω n K) : dist (x * z) (y * z) ≤ dist x y := by
  rw [dist_def, dist_def, ← sub_mul]
  exact normRank_mul_le_left (x - y) z

/-- Product distance bound `dist (x₁ * x₂) (y₁ * y₂) ≤ dist x₁ y₁ + dist x₂ y₂`. -/
theorem dist_mul_le_add (x₁ x₂ y₁ y₂ : Ultraproduct ω n K) :
    dist (x₁ * x₂) (y₁ * y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := by
  calc
    dist (x₁ * x₂) (y₁ * y₂) ≤ dist (x₁ * x₂) (x₁ * y₂) + dist (x₁ * y₂) (y₁ * y₂) :=
      dist_triangle _ _ _
    _ ≤ dist x₂ y₂ + dist x₁ y₁ :=
      add_le_add (dist_mul_left_le x₁ x₂ y₂) (dist_mul_right_le x₁ y₁ y₂)
    _ = dist x₁ y₁ + dist x₂ y₂ := add_comm _ _

/-- Conjugation by a unit preserves rank distance on `Matrix.Ultraproduct ω n K`. -/
theorem dist_conj (M : (Ultraproduct ω n K)ˣ) (x y : Ultraproduct ω n K) :
    dist (M.val * x * M⁻¹.val) (M.val * y * M⁻¹.val) = dist x y := by
  rw [dist_def, dist_def,
    show M.val * x * M⁻¹.val - M.val * y * M⁻¹.val = M.val * (x - y) * M⁻¹.val by
    rw [mul_sub, sub_mul], normRank_conj]

/-- When `0 < n k` eventually along `ω`, `instMetricSpace` agrees in distance with
`Ring.metricSpaceOfIsRankFunction (isRankFunction_normRank hn)`. -/
theorem metricSpaceOfIsRankFunction_dist_eq (hn : ∀ᶠ k in (ω : Filter ℕ), 0 < n k)
    (x y : Ultraproduct ω n K) :
    @Dist.dist (Ultraproduct ω n K)
      (Ring.metricSpaceOfIsRankFunction (isRankFunction_normRank hn)).toDist x y = dist x y :=
  rfl

/-- `Matrix.Ultraproduct ω n K` is a topological ring under its rank metric topology. -/
instance instIsTopologicalRing : IsTopologicalRing (Ultraproduct ω n K) := by
  refine IsTopologicalSemiring.toIsTopologicalRing { continuous_add := ?_, continuous_mul := ?_ }
  · refine continuous_iff_continuousAt.mpr fun p ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmem : Metric.ball p.1 (ε / 2) ×ˢ Metric.ball p.2 (ε / 2) ∈ nhds p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod
        (Metric.ball_mem_nhds p.1 (half_pos hε)) (Metric.ball_mem_nhds p.2 (half_pos hε))
    refine Filter.mem_of_superset hmem fun q hq ↦ ?_
    have hq1 : dist q.1 p.1 < ε / 2 := Metric.mem_ball.mp hq.1
    have hq2 : dist q.2 p.2 < ε / 2 := Metric.mem_ball.mp hq.2
    calc
      dist (q.1 + q.2) (p.1 + p.2) = ((q.1 - p.1) + (q.2 - p.2)).normRank := by
        rw [dist_def, show (q.1 + q.2) - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) by abel]
      _ ≤ (q.1 - p.1).normRank + (q.2 - p.2).normRank := normRank_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hq1 hq2
      _ = ε := add_halves ε
  · refine continuous_iff_continuousAt.mpr fun p ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmem : Metric.ball p.1 (ε / 2) ×ˢ Metric.ball p.2 (ε / 2) ∈ nhds p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod
        (Metric.ball_mem_nhds p.1 (half_pos hε)) (Metric.ball_mem_nhds p.2 (half_pos hε))
    refine Filter.mem_of_superset hmem fun q hq ↦ ?_
    have hq1 : dist q.1 p.1 < ε / 2 := Metric.mem_ball.mp hq.1
    have hq2 : dist q.2 p.2 < ε / 2 := Metric.mem_ball.mp hq.2
    exact (dist_mul_le_add q.1 q.2 p.1 p.2).trans_lt (by linarith)

end NormRankAndMetric

/-! ### 4. Unit Lifting, Asymptotic Homomorphisms, and Conjugacy Equivalence -/

section UnitLifting

variable {K : Type*} [Field K] {ω : Ultrafilter ℕ} {n : ℕ → ℕ}

/-- Group homomorphism mapping a sequence of invertible matrices `∀ k, GL (Fin (n k)) K` to a
unit of `Matrix.Ultraproduct ω n K`. -/
noncomputable def liftGLHom : (∀ k, GL (Fin (n k)) K) →* (Ultraproduct ω n K)ˣ :=
  (Units.map mk.toMonoidHom).comp
    (MulEquiv.piUnits (M := fun k ↦ Matrix (Fin (n k)) (Fin (n k)) K)).symm.toMonoidHom

/-- Value of `Matrix.Ultraproduct.liftGLHom` in `Matrix.Ultraproduct ω n K`. -/
@[simp, grind =]
theorem val_liftGLHom (M : ∀ k, GL (Fin (n k)) K) :
    (liftGLHom (ω := ω) M).val = mk (fun k ↦ (M k).val) :=
  rfl

/-- Value of `(Matrix.Ultraproduct.liftGLHom M)⁻¹` in `Matrix.Ultraproduct ω n K`. -/
@[simp, grind =]
theorem val_inv_liftGLHom (M : ∀ k, GL (Fin (n k)) K) :
    (liftGLHom (ω := ω) M)⁻¹.val = mk (fun k ↦ (M k)⁻¹.val) :=
  rfl

/-- Every unit `u : (Matrix.Ultraproduct ω n K)ˣ` lifts along `liftGLHom` to a sequence of
invertible matrices `M : ∀ k, GL (Fin (n k)) K`. -/
theorem exists_liftGLHom_eq (u : (Ultraproduct ω n K)ˣ) :
    ∃ M : ∀ k, GL (Fin (n k)) K, liftGLHom (ω := ω) M = u := by
  classical
  obtain ⟨A, hA⟩ := mk_surjective u.val
  obtain ⟨B, hB⟩ := mk_surjective u⁻¹.val
  have hAB : seqNormRank ω (A * B - 1) = 0 :=
    mk_eq_zero_iff.mp (by rw [map_sub, map_mul, map_one, hA, hB, u.mul_inv, sub_self])
  have hstep : ∀ k : ℕ, ∃ M_k : GL (Fin (n k)) K,
      (M_k.val - A k).normRank ≤ (A k * B k - 1).normRank := by
    intro k
    obtain ⟨V, U, e, hV, hU, hform⟩ := Matrix.exists_rank_normal_form (A k)
    let v : GL (Fin (n k)) K := hV.unit
    let w : GL (Fin (n k)) K := hU.unit
    let M_k : GL (Fin (n k)) K := v⁻¹ * w⁻¹
    refine ⟨M_k, ?_⟩
    have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    have hU_unit : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
    let d := Fintype.card (Fin (n k)) - (A k).rank
    have hVMU : V * M_k.val * U =
        (Matrix.fromBlocks (1 : Matrix (Fin (A k).rank) (Fin (A k).rank) K) 0 0
          (1 : Matrix (Fin d) (Fin d) K)).submatrix e e := by
      have h1 : V * M_k.val * U = 1 := by
        calc
          V * M_k.val * U = v.val * (v⁻¹.val * w⁻¹.val) * w.val := by
            simp only [M_k, Units.val_mul, v, w, IsUnit.unit_spec]
          _ = (v * (v⁻¹ * w⁻¹) * w).val := by
            simp only [Units.val_mul]
          _ = 1 := by simp
      rw [h1, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    have hVMAU : V * (M_k.val - A k) * U =
        (Matrix.fromBlocks (0 : Matrix (Fin (A k).rank) (Fin (A k).rank) K) 0 0
          (1 : Matrix (Fin d) (Fin d) K)).submatrix e e := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hVMU, hform]
      ext i j
      simp only [Matrix.sub_apply, Matrix.submatrix_apply]
      rcases e i <;> rcases e j <;> simp
    have hrank_diff : (M_k.val - A k).rank ≤ n k - (A k).rank := by
      have hr1 : (M_k.val - A k).rank = (V * (M_k.val - A k) * U).rank := by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det U (V * (M_k.val - A k)) hU_unit,
          Matrix.rank_mul_eq_right_of_isUnit_det V (M_k.val - A k) hV_unit]
      rw [hr1, hVMAU, Matrix.rank_submatrix]
      have hprod : Matrix.fromBlocks (0 : Matrix (Fin (A k).rank) (Fin (A k).rank) K) 0 0
          (1 : Matrix (Fin d) (Fin d) K) =
          Matrix.fromRows (0 : Matrix (Fin (A k).rank) (Fin d) K) 1 *
            Matrix.fromCols (0 : Matrix (Fin d) (Fin (A k).rank) K) 1 := by
        rw [Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.one_mul]
      rw [hprod]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_card_width _).trans_eq (by dsimp [d]; simp))
    have hrank_one : n k ≤ (A k).rank + (A k * B k - 1).rank := by
      have h1 : (1 : Matrix (Fin (n k)) (Fin (n k)) K) = A k * B k + (1 - A k * B k) := by abel
      have hr : n k ≤ (A k * B k).rank + (1 - A k * B k).rank := by
        calc
          n k = (1 : Matrix (Fin (n k)) (Fin (n k)) K).rank := by
            rw [Matrix.rank_one, Fintype.card_fin]
          _ = (A k * B k + (1 - A k * B k)).rank := by rw [← h1]
          _ ≤ (A k * B k).rank + (1 - A k * B k).rank := Matrix.rank_add_le _ _
      rw [← neg_sub (A k * B k) 1, Matrix.rank_neg] at hr
      exact hr.trans (Nat.add_le_add_right (Matrix.rank_mul_le_left (A k) (B k)) _)
    rw [Matrix.normRank_def, Matrix.normRank_def]
    exact div_le_div_of_nonneg_right (mod_cast (by omega : (M_k.val - A k).rank ≤ _))
      (Nat.cast_nonneg (n k))
  choose M hM using hstep
  refine ⟨M, Units.ext ?_⟩
  rw [val_liftGLHom, ← hA, mk_eq_mk_iff]
  exact le_antisymm ((seqNormRank_le_of_eventually_le ω (Filter.Eventually.of_forall hM)).trans
    hAB.le) (seqNormRank_nonneg ω _)

/-- Every unit `u : (Matrix.Ultraproduct ω n K)ˣ` admits a coordinatewise invertible lift
`M : ∀ k, GL (Fin (n k)) K` satisfying `mk (fun k ↦ (M k).1) = u.1` and
`mk (fun k ↦ (M k)⁻¹.1) = u⁻¹.1`. -/
theorem exists_gl_mk_eq_unit (u : (Ultraproduct ω n K)ˣ) :
    ∃ M : ∀ k, GL (Fin (n k)) K,
      mk (fun k ↦ (M k).val) = u.val ∧ mk (fun k ↦ (M k)⁻¹.val) = u⁻¹.val := by
  obtain ⟨M, rfl⟩ := exists_liftGLHom_eq u
  exact ⟨M, rfl, rfl⟩

end UnitLifting

section AsymptoticAlgHomAndConjugacy

variable {K : Type*} [Field K] {ω : Ultrafilter ℕ} {n : ℕ → ℕ}
variable {A : Type*} [Ring A] [Algebra K A]

/-- A sequence of `K`-linear maps `φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` is an
*asymptotic algebra homomorphism* along `ω` if its unitality and multiplicativity defects have
vanishing rank ultralimit along `ω`. -/
def IsAsymptoticAlgHom (ω : Ultrafilter ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) : Prop :=
  seqNormRank ω (fun k ↦ φ k 1 - 1) = 0 ∧
    ∀ a b : A, seqNormRank ω (fun k ↦ φ k (a * b) - φ k a * φ k b) = 0

/-- Definitional unfolding of `Matrix.Ultraproduct.IsAsymptoticAlgHom`. -/
theorem isAsymptoticAlgHom_def (ω : Ultrafilter ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsAsymptoticAlgHom ω φ =
      (seqNormRank ω (fun k ↦ φ k 1 - 1) = 0 ∧
        ∀ a b : A, seqNormRank ω (fun k ↦ φ k (a * b) - φ k a * φ k b) = 0) :=
  rfl

/-- Logical characterization of `Matrix.Ultraproduct.IsAsymptoticAlgHom`. -/
@[simp, grind =]
theorem isAsymptoticAlgHom_iff (ω : Ultrafilter ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsAsymptoticAlgHom ω φ ↔
      seqNormRank ω (fun k ↦ φ k 1 - 1) = 0 ∧
        ∀ a b : A, seqNormRank ω (fun k ↦ φ k (a * b) - φ k a * φ k b) = 0 :=
  Iff.rfl

private lemma seqNormRank_eq_zero_iff_forall_pos {x : MatrixSeq n K} :
    seqNormRank ω x = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (ω : Filter ℕ), (x k).normRank < ε := by
  refine ⟨fun hx ε hε ↦ ?_, fun h ↦ ?_⟩
  · have htend := tendsto_seqNormRank ω x
    rw [hx] at htend; exact htend.eventually (gt_mem_nhds hε)
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (seqNormRank_nonneg ω x)
    rw [zero_add]
    exact le_of_tendsto (tendsto_seqNormRank ω x) ((h ε hε).mono fun _ hk ↦ hk.le)

/-- `ε`-threshold characterization of `Matrix.Ultraproduct.IsAsymptoticAlgHom`. -/
theorem isAsymptoticAlgHom_iff_forall_pos (ω : Ultrafilter ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsAsymptoticAlgHom ω φ ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in (ω : Filter ℕ), (φ k 1 - 1).normRank < ε) ∧
        ∀ a b : A, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ k in (ω : Filter ℕ), (φ k (a * b) - φ k a * φ k b).normRank < ε := by
  simp only [isAsymptoticAlgHom_iff, seqNormRank_eq_zero_iff_forall_pos]

/-- Every sequence of `K`-algebra homomorphisms `φ : ∀ k, A →ₐ[K] Matrix (Fin (n k)) (Fin (n k)) K`
is an asymptotic algebra homomorphism along `ω`. -/
theorem isAsymptoticAlgHom_of_algHom (ω : Ultrafilter ℕ)
    (φ : ∀ k, A →ₐ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsAsymptoticAlgHom ω (fun k ↦ (φ k).toLinearMap) := by
  refine ⟨?_, fun a b ↦ ?_⟩
  · rw [show (fun k ↦ (φ k).toLinearMap 1 - 1) = 0 from funext fun k ↦ by simp]
    exact seqNormRank_zero ω
  · rw [show (fun k ↦ (φ k).toLinearMap (a * b) - (φ k).toLinearMap a * (φ k).toLinearMap b) = 0
      from funext fun k ↦ by simp]
    exact seqNormRank_zero ω

/-- The unital `K`-algebra homomorphism `A →ₐ[K] Matrix.Ultraproduct ω n K` induced by an
asymptotic algebra homomorphism `φ`. -/
noncomputable def IsAsymptoticAlgHom.toAlgHom
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K} (hφ : IsAsymptoticAlgHom ω φ) :
    A →ₐ[K] Ultraproduct ω n K where
  toFun a := mk (fun k ↦ φ k a)
  map_one' := by rw [← map_one (mk (ω := ω)), mk_eq_mk_iff]; exact hφ.1
  map_mul' a b := by rw [← map_mul (mk (ω := ω)), mk_eq_mk_iff]; exact hφ.2 a b
  map_zero' := by
    rw [show (fun k ↦ φ k 0) = (0 : MatrixSeq n K) from funext fun k ↦ map_zero (φ k), map_zero]
  map_add' a b := by
    rw [show (fun k ↦ φ k (a + b)) = (fun k ↦ φ k a) + fun k ↦ φ k b from
      funext fun k ↦ map_add (φ k) a b, map_add]
  commutes' r := by
    have hr : (fun k ↦ φ k (algebraMap K A r)) = r • fun k ↦ φ k 1 :=
      funext fun k ↦ by rw [Algebra.algebraMap_eq_smul_one, map_smul]; rfl
    have h1 : (mk (fun k ↦ φ k 1) : Ultraproduct ω n K) = 1 := by
      rw [← map_one (mk (ω := ω)), mk_eq_mk_iff]; exact hφ.1
    change mk (fun k ↦ φ k (algebraMap K A r)) = algebraMap K (Ultraproduct ω n K) r
    rw [hr, ← smul_mk, h1, Algebra.smul_def, mul_one]

/-- Evaluation of `Matrix.Ultraproduct.IsAsymptoticAlgHom.toAlgHom`. -/
@[simp, grind =]
theorem IsAsymptoticAlgHom.toAlgHom_apply
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K} (hφ : IsAsymptoticAlgHom ω φ) (a : A) :
    hφ.toAlgHom a = mk (fun k ↦ φ k a) :=
  rfl

/-- `IsAsymptoticAlgHom ω φ` holds if and only if `a ↦ mk (fun k ↦ φ k a)` defines a unital
`K`-algebra homomorphism `A →ₐ[K] Matrix.Ultraproduct ω n K`. -/
theorem isAsymptoticAlgHom_iff_exists_algHom
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsAsymptoticAlgHom ω φ ↔
      ∃ Φ : A →ₐ[K] Ultraproduct ω n K, ∀ a : A, Φ a = mk (fun k ↦ φ k a) := by
  refine ⟨fun h ↦ ⟨h.toAlgHom, fun _ ↦ rfl⟩, fun ⟨Φ, hΦ⟩ ↦ ⟨?_, fun a b ↦ ?_⟩⟩
  · have h1 : (mk (ω := ω) (fun k ↦ φ k 1) : Ultraproduct ω n K) =
        mk (1 : MatrixSeq n K) := by
      rw [← hΦ 1, map_one, map_one]
    exact mk_eq_mk_iff.mp h1
  · have hm : (mk (ω := ω) (fun k ↦ φ k (a * b)) : Ultraproduct ω n K) =
        mk ((fun k ↦ φ k a) * fun k ↦ φ k b) := by
      rw [map_mul (mk (ω := ω)), ← hΦ a, ← hΦ b, ← hΦ (a * b), map_mul]
    exact mk_eq_mk_iff.mp hm

/-- Conjugating a `K`-algebra homomorphism `Ψ : A →ₐ[K] Matrix.Ultraproduct ω n K` by a unit `M`
yields a `K`-algebra homomorphism `A →ₐ[K] Matrix.Ultraproduct ω n K`. -/
noncomputable def conjAlgHom (M : (Ultraproduct ω n K)ˣ)
    (Ψ : A →ₐ[K] Ultraproduct ω n K) : A →ₐ[K] Ultraproduct ω n K where
  toFun a := M.val * Ψ a * M⁻¹.val
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul]
    calc
      M.val * (Ψ a * Ψ b) * M⁻¹.val = M.val * Ψ a * (M⁻¹.val * M.val) * Ψ b * M⁻¹.val := by
        simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, mul_assoc]
      _ = (M.val * Ψ a * M⁻¹.val) * (M.val * Ψ b * M⁻¹.val) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [map_add, mul_add, add_mul]
  commutes' r := by
    simp only [AlgHom.commutes]
    rw [← Algebra.commutes r M.val, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]

/-- Evaluation of `Matrix.Ultraproduct.conjAlgHom`. -/
@[simp, grind =]
theorem conjAlgHom_apply (M : (Ultraproduct ω n K)ˣ)
    (Ψ : A →ₐ[K] Ultraproduct ω n K) (a : A) :
    conjAlgHom M Ψ a = M.val * Ψ a * M⁻¹.val :=
  rfl

/-- Forward direction of the conjugacy criterion: ultraproduct conjugacy implies eventual uniform
approximate conjugacy on every finite subset `S : Finset A`. -/
theorem conj_eventually_normRank_lt {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    {M : (Ultraproduct ω n K)ˣ}
    (hconj : ∀ a : A, (mk (fun k ↦ φ k a) : Ultraproduct ω n K) =
      M.val * mk (fun k ↦ ψ k a) * M⁻¹.val)
    (S : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in (ω : Filter ℕ), ∃ M_k : GL (Fin (n k)) K,
      ∀ s ∈ S, (φ k s - M_k.val * ψ k s * M_k⁻¹.val).normRank < ε := by
  obtain ⟨M_seq, hM1, hM2⟩ := exists_gl_mk_eq_unit M
  have hev : ∀ s : S, ∀ᶠ k in (ω : Filter ℕ),
      (φ k s.val - (M_seq k).val * ψ k s.val * (M_seq k)⁻¹.val).normRank < ε := by
    intro ⟨s, _⟩
    have h0 : seqNormRank ω (fun k ↦ φ k s - (M_seq k).val * ψ k s * (M_seq k)⁻¹.val) = 0 := by
      rw [← mk_eq_zero_iff (ω := ω)]
      have hsub : (mk (ω := ω) fun k ↦ φ k s - (M_seq k).val * ψ k s * (M_seq k)⁻¹.val) =
          mk (ω := ω) (fun k ↦ φ k s) -
            mk (ω := ω) (fun k ↦ (M_seq k).val) * mk (ω := ω) (fun k ↦ ψ k s) *
              mk (ω := ω) (fun k ↦ (M_seq k)⁻¹.val) := by
        rw [← map_mul (mk (ω := ω)), ← map_mul (mk (ω := ω)), ← map_sub (mk (ω := ω))]; rfl
      rw [hsub, hM1, hM2, hconj s, sub_self]
    exact seqNormRank_eq_zero_iff_forall_pos.mp h0 ε hε
  filter_upwards [Filter.eventually_all.mpr hev] with k hk
  exact ⟨M_seq k, fun s hs ↦ hk ⟨s, hs⟩⟩

/-- Free-ultrafilter diagonalization over `ε = 1 / (m + 1)`: if for every `ε > 0` there is
eventually along `ω` a conjugating matrix `M_k ∈ GL (Fin (n k)) K` making all differences on `S`
have normalized rank `< ε`, then there exists a single sequence `M : ∀ k, GL (Fin (n k)) K`
yielding exact conjugacy in `Matrix.Ultraproduct ω n K` on every `s ∈ S`. -/
theorem exists_gl_seq_of_forall_pos (hω : ω.IsFree)
    (φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) (S : Finset A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (ω : Filter ℕ), ∃ M_k : GL (Fin (n k)) K,
      ∀ s ∈ S, (φ k s - M_k.val * ψ k s * M_k⁻¹.val).normRank < ε) :
    ∃ M : (Ultraproduct ω n K)ˣ, ∀ s ∈ S,
      (mk (fun k ↦ φ k s) : Ultraproduct ω n K) = M.val * mk (fun k ↦ ψ k s) * M⁻¹.val := by
  classical
  let P : ℕ → ℕ → Prop := fun m k ↦ ∃ M_k : GL (Fin (n k)) K,
    ∀ s ∈ S, (φ k s - M_k.val * ψ k s * M_k⁻¹.val).normRank < 1 / ((m : ℝ) + 1)
  let F : ℕ → Finset ℕ := fun k ↦ (Finset.range (k + 1)).filter (fun m ↦ P m k)
  let M_seq : ∀ k, GL (Fin (n k)) K := fun k ↦
    if hne : (F k).Nonempty then
      Classical.choose (Finset.mem_filter.mp ((F k).max'_mem hne)).2
    else 1
  refine ⟨liftGLHom M_seq, fun s hs ↦ ?_⟩
  rw [val_liftGLHom, val_inv_liftGLHom]
  have h0 : seqNormRank ω (fun k ↦ φ k s - (M_seq k).val * ψ k s * (M_seq k)⁻¹.val) = 0 := by
    rw [seqNormRank_eq_zero_iff_forall_pos]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [happrox (1 / ((m : ℝ) + 1)) (by positivity),
      hω.le_atTop (Filter.eventually_ge_atTop m)] with k hPk hmk
    have hmem : m ∈ F k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPk⟩
    have hne : (F k).Nonempty := ⟨m, hmem⟩
    have hle_max : m ≤ (F k).max' hne := Finset.le_max' (F k) m hmem
    have hspec := Classical.choose_spec (Finset.mem_filter.mp ((F k).max'_mem hne)).2 s hs
    have hM_eq : M_seq k = Classical.choose (Finset.mem_filter.mp ((F k).max'_mem hne)).2 := by
      dsimp only [M_seq]; split_ifs; rfl
    have hinv_le : (1 : ℝ) / (((F k).max' hne : ℕ) + 1 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    rw [hM_eq]
    exact hspec.trans_le (hinv_le.trans hm.le)
  have hmk0 : (mk (ω := ω) fun k ↦ φ k s - (M_seq k).val * ψ k s * (M_seq k)⁻¹.val) = 0 :=
    mk_eq_zero_iff.mpr h0
  have hsub : (mk (ω := ω) (fun k ↦ φ k s) : Ultraproduct ω n K) -
      mk (ω := ω) (fun k ↦ (M_seq k).val) * mk (ω := ω) (fun k ↦ ψ k s) *
        mk (ω := ω) (fun k ↦ (M_seq k)⁻¹.val) = 0 := by
    rw [← map_mul (mk (ω := ω)), ← map_mul (mk (ω := ω)), ← map_sub (mk (ω := ω))]; exact hmk0
  exact sub_eq_zero.mp hsub

/-- **Unit-lifting conjugacy equivalence** over a finitely generated `K`-algebra `A` along a free
ultrafilter `ω : Ultrafilter ℕ`: two asymptotic `K`-algebra homomorphisms `φ, ψ` into
`Matrix (Fin (n k)) (Fin (n k)) K` are conjugate in `Matrix.Ultraproduct ω n K` if and only if
they are `ω`-eventually `ε`-close up to `GL (Fin (n k)) K`-conjugation on the generating set `S`
for every `ε > 0`. -/
theorem exists_unit_conj_mk_eq_iff (hω : ω.IsFree)
    {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticAlgHom ω φ) (hψ : IsAsymptoticAlgHom ω ψ)
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) :
    (∃ M : (Ultraproduct ω n K)ˣ, ∀ a : A,
      (mk (fun k ↦ φ k a) : Ultraproduct ω n K) = M.val * mk (fun k ↦ ψ k a) * M⁻¹.val) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (ω : Filter ℕ), ∃ M_k : GL (Fin (n k)) K,
      ∀ s ∈ S, (φ k s - M_k.val * ψ k s * M_k⁻¹.val).normRank < ε := by
  refine ⟨fun ⟨M, hM⟩ _ hε ↦ conj_eventually_normRank_lt hM S hε, fun happrox ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_gl_seq_of_forall_pos hω φ ψ S happrox
  have hext : hφ.toAlgHom = conjAlgHom M hψ.toAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hS fun s hs ↦ by
      simpa only [IsAsymptoticAlgHom.toAlgHom_apply, conjAlgHom_apply] using
        hM s (Finset.mem_coe.mp hs)
  refine ⟨M, fun a ↦ ?_⟩
  simpa only [IsAsymptoticAlgHom.toAlgHom_apply, conjAlgHom_apply] using DFunLike.congr_fun hext a

/-- Set-based variant of `Matrix.Ultraproduct.exists_unit_conj_mk_eq_iff` for a finite generating
subset `S : Set A`. -/
theorem exists_unit_conj_mk_eq_iff_finite (hω : ω.IsFree)
    {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticAlgHom ω φ) (hψ : IsAsymptoticAlgHom ω ψ)
    {S : Set A} (hS_fin : S.Finite) (hS : Algebra.adjoin K S = ⊤) :
    (∃ M : (Ultraproduct ω n K)ˣ, ∀ a : A,
      (mk (fun k ↦ φ k a) : Ultraproduct ω n K) = M.val * mk (fun k ↦ ψ k a) * M⁻¹.val) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (ω : Filter ℕ), ∃ M_k : GL (Fin (n k)) K,
      ∀ s ∈ S, (φ k s - M_k.val * ψ k s * M_k⁻¹.val).normRank < ε := by
  have hS' : Algebra.adjoin K (hS_fin.toFinset : Set A) = ⊤ := by
    simpa only [Set.Finite.coe_toFinset] using hS
  simpa only [Set.Finite.mem_toFinset] using exists_unit_conj_mk_eq_iff hω hφ hψ hS'

/-- Specialization of `Matrix.Ultraproduct.exists_unit_conj_mk_eq_iff` to sequences of exact
`K`-algebra homomorphisms `φ ψ : ∀ k, A →ₐ[K] Matrix (Fin (n k)) (Fin (n k)) K`. -/
theorem exists_unit_conj_mk_algHom_eq_iff (hω : ω.IsFree)
    (φ ψ : ∀ k, A →ₐ[K] Matrix (Fin (n k)) (Fin (n k)) K)
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) :
    (∃ M : (Ultraproduct ω n K)ˣ, ∀ a : A,
      (mk (fun k ↦ φ k a) : Ultraproduct ω n K) = M.val * mk (fun k ↦ ψ k a) * M⁻¹.val) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (ω : Filter ℕ), ∃ M_k : GL (Fin (n k)) K,
      ∀ s ∈ S, (φ k s - M_k.val * ψ k s * M_k⁻¹.val).normRank < ε :=
  exists_unit_conj_mk_eq_iff hω (isAsymptoticAlgHom_of_algHom ω φ)
    (isAsymptoticAlgHom_of_algHom ω ψ) hS

end AsymptoticAlgHomAndConjugacy

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Sharpness witness: for `n _ = 0`, `Matrix.Ultraproduct ω (fun _ ↦ 0) K` is trivial and its
`normRank` is not a rank function. -/
theorem not_nontrivial_matrixUltraproduct_zero (ω : Ultrafilter ℕ) (K : Type*) [Field K] :
    ¬ Nontrivial (Ultraproduct ω (fun _ ↦ 0) K) ∧
      ¬ Ring.IsRankFunction (Ultraproduct.normRank (ω := ω) (n := fun _ ↦ 0) (K := K)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (nontrivial_iff.mp h).exists; exact Nat.lt_irrefl 0 hk
  · have h1 : (1 : Ultraproduct ω (fun _ ↦ 0) K).normRank = 1 := Ring.N_one h.1
    have h0 : (1 : Ultraproduct ω (fun _ ↦ 0) K).normRank = 0 := by
      rw [← map_one mk, normRank_mk, seqNormRank_def]
      rw [show (fun k ↦ ((1 : MatrixSeq (fun _ ↦ 0) K) k).normRank) = fun _ ↦ (0 : ℝ) from
        funext fun k ↦ Matrix.normRank_of_zero 1, Ultrafilter.limUnder_const]
    linarith

private lemma seqNormRank_eq_zero_of_le_div {K : Type*} [Field K] {n : ℕ → ℕ} (ω : Ultrafilter ℕ)
    (hω : ω.IsFree) (hn : ∀ k, k + 1 ≤ n k) (C : ℝ) (hC : 0 ≤ C) (x : MatrixSeq n K)
    (hx : ∀ k, (x k).normRank ≤ C / (n k : ℝ)) : seqNormRank ω x = 0 := by
  have hbound : Filter.Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Filter.Tendsto (fun k : ℕ ↦ C / (n k : ℝ)) (ω : Filter ℕ) (nhds 0) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ by positivity) fun k ↦ div_le_div_of_nonneg_left hC (by positivity)
        (by exact_mod_cast hn k)).mono_left hω.le_atTop
  rw [seqNormRank_eq_zero_iff_forall_pos]
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with k hk
  exact (hx k).trans_lt hk

private noncomputable def blockDiagEmbedRingHom {K : Type*} [Field K] (k : ℕ) :
    Matrix (Fin 2) (Fin 2) K →+*
      Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) K :=
  (Matrix.reindexAlgEquiv K K
    (finProdFinEquiv : Fin 2 × Fin (k + 1) ≃ Fin (2 * (k + 1)))).toRingHom.comp
    ((Matrix.blockDiagonalRingHom (Fin 2) (Fin (k + 1)) K).comp
      (RingHom.pi fun _ : Fin (k + 1) ↦ RingHom.id _))

private lemma blockDiagEmbedRingHom_apply {K : Type*} [Field K] (k : ℕ)
    (A : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2 × Fin (k + 1)) :
    blockDiagEmbedRingHom (K := K) k A (finProdFinEquiv i) (finProdFinEquiv j) =
      if i.2 = j.2 then A i.1 j.1 else 0 := by
  change Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.blockDiagonal (fun _ : Fin (k + 1) ↦ A)) (finProdFinEquiv i) (finProdFinEquiv j) =
    if i.2 = j.2 then A i.1 j.1 else 0
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact Matrix.blockDiagonal_apply _ i j

private noncomputable def blockDiagEmbed {K : Type*} [Field K] (k : ℕ) :
    Matrix (Fin 2) (Fin 2) K →ₐ[K]
      Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) K :=
  { blockDiagEmbedRingHom k with
    commutes' r := by
      have h1 : algebraMap K (Matrix (Fin 2) (Fin 2) K) r = r • 1 :=
        Algebra.algebraMap_eq_smul_one r
      have h2 : algebraMap K (Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) K) r = r • 1 :=
        Algebra.algebraMap_eq_smul_one r
      change blockDiagEmbedRingHom (K := K) k (algebraMap K _ r) = algebraMap K _ r
      rw [h1, h2]
      ext a b
      obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective a
      obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective b
      rw [blockDiagEmbedRingHom_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, finProdFinEquiv.apply_eq_iff_eq]
      by_cases hij : i = j
      · subst hij; simp
      · have hcond : ¬ (i.2 = j.2 ∧ i.1 = j.1) := fun ⟨h2, h1⟩ ↦ hij (Prod.ext h1 h2)
        simp only [hij, ↓reduceIte, mul_zero]
        split_ifs with h2 h1
        · exact absurd ⟨h2, h1⟩ hcond
        · simp
        · rfl }

private lemma blockDiagEmbed_apply {K : Type*} [Field K] (k : ℕ) (A : Matrix (Fin 2) (Fin 2) K)
    (i j : Fin 2 × Fin (k + 1)) :
    blockDiagEmbed (K := K) k A (finProdFinEquiv i) (finProdFinEquiv j) =
      if i.2 = j.2 then A i.1 j.1 else 0 :=
  blockDiagEmbedRingHom_apply k A i j

private noncomputable def rankOnePert {K : Type*} [Field K] (k : ℕ) :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) K where
  toFun A := Matrix.single (finProdFinEquiv ((0 : Fin 2), (0 : Fin (k + 1))))
    (finProdFinEquiv ((1 : Fin 2), (0 : Fin (k + 1)))) (A 0 0)
  map_add' A B := by
    ext i j; simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.single_apply]
    split_ifs <;> simp

private lemma normRank_rankOnePert_le {K : Type*} [Field K] (k : ℕ)
    (A : Matrix (Fin 2) (Fin 2) K) :
    (rankOnePert (K := K) k A).normRank ≤ (1 : ℝ) / ((2 * (k + 1) : ℕ) : ℝ) := by
  rw [Matrix.normRank_def]
  refine div_le_div_of_nonneg_right (mod_cast ?_) (Nat.cast_nonneg _)
  let i₀ : Fin (2 * (k + 1)) := finProdFinEquiv ((0 : Fin 2), (0 : Fin (k + 1)))
  refine (Matrix.rank_le_card_of_support_subset
    (rankOnePert (K := K) k A) {i₀} fun i hi ↦ ?_).trans_eq (Finset.card_singleton _)
  rw [Finset.coe_singleton, Set.mem_singleton_iff]
  by_contra hne; apply hi; ext j
  simp only [Matrix.row_apply, rankOnePert, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply]
  split_ifs with h0
  · exact False.elim (hne h0.1.symm)
  · rfl

private lemma normRank_add3_le {K : Type*} [Field K] {m : ℕ}
    (X Y Z : Matrix (Fin m) (Fin m) K) :
    (X + Y + Z).normRank ≤ X.normRank + Y.normRank + Z.normRank :=
  (Matrix.normRank_add_le (X + Y) Z).trans (add_le_add_left (Matrix.normRank_add_le X Y) _)

private lemma normRank_pert_mul_defect_aux {K : Type*} [Field K] {m : ℕ}
    (E : Matrix (Fin 2) (Fin 2) K →ₐ[K] Matrix (Fin m) (Fin m) K)
    (P : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin m) (Fin m) K)
    {C : ℝ} (hP : ∀ x, (P x).normRank ≤ C) (a b : Matrix (Fin 2) (Fin 2) K) :
    ((E (a * b) + P (a * b)) - (E a + P a) * (E b + P b)).normRank ≤
      C + (C + C + C) := by
  let t₁ := E a * P b
  let t₂ := P a * E b
  let t₃ := P a * P b
  have hdiff : (E (a * b) + P (a * b)) - (E a + P a) * (E b + P b) =
      P (a * b) - (t₁ + t₂ + t₃) := by
    rw [map_mul, _root_.add_mul, _root_.mul_add, _root_.mul_add]; dsimp [t₁, t₂, t₃]; abel
  rw [hdiff]
  have h1 := Matrix.normRank_sub_le (P (a * b)) (t₁ + t₂ + t₃)
  have ht₁ : t₁.normRank ≤ (P b).normRank := Matrix.normRank_mul_le_right (E a) (P b)
  have ht₂ : t₂.normRank ≤ (P a).normRank := Matrix.normRank_mul_le_left (P a) (E b)
  have ht₃ : t₃.normRank ≤ (P a).normRank := Matrix.normRank_mul_le_left (P a) (P b)
  have hsum : (t₁ + t₂ + t₃).normRank ≤ C + C + C :=
    (normRank_add3_le t₁ t₂ t₃).trans
      (add_le_add (add_le_add (ht₁.trans (hP b)) (ht₂.trans (hP a))) (ht₃.trans (hP a)))
  exact h1.trans (add_le_add (hP (a * b)) hsum)

private lemma rankOnePert_one_mul_single_ne {K : Type*} [Field K] :
    ((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0)
        (1 * Matrix.single 1 0 1) ≠
      ((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0) 1 *
        ((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0)
          (Matrix.single 1 0 1) := by
  let i₀ : Fin (2 * (0 + 1)) := finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))
  let i₁ : Fin (2 * (0 + 1)) := finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))
  let b : Matrix (Fin 2) (Fin 2) K := Matrix.single 1 0 1
  have hb00 : b 0 0 = 0 := by simp [b]
  have hb10 : b 1 0 = 1 := by simp [b]
  have hp0 : rankOnePert (K := K) 0 b = 0 := by
    ext i j; simp [rankOnePert, hb00, Matrix.single_apply]
  have hlhs :
      (((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0) (1 * b)) i₀ i₀ = 0 := by
    simp only [one_mul, LinearMap.add_apply, AlgHom.toLinearMap_apply, hp0, add_zero]
    simpa [i₀, hb00] using blockDiagEmbed_apply 0 b (0, 0) (0, 0)
  have hrhs :
      (((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0) 1 *
        ((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0) b) i₀ i₀ = 1 := by
    have hmul :
        (blockDiagEmbed (K := K) 0 1 + rankOnePert (K := K) 0 1) *
          (blockDiagEmbed (K := K) 0 b + rankOnePert (K := K) 0 b) =
        blockDiagEmbed 0 b + rankOnePert 0 1 * blockDiagEmbed 0 b := by
      have h1 : (blockDiagEmbed (K := K) 0 1 : Matrix _ _ K) = 1 := map_one (blockDiagEmbed 0)
      rw [hp0, add_zero, _root_.add_mul, h1, one_mul]
    have hrew :
        (((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0) 1 *
          ((blockDiagEmbed (K := K) 0).toLinearMap + rankOnePert (K := K) 0) b) =
        (blockDiagEmbed (K := K) 0 1 + rankOnePert (K := K) 0 1) *
          (blockDiagEmbed (K := K) 0 b + rankOnePert (K := K) 0 b) := rfl
    rw [hrew, hmul, Matrix.add_apply]
    have hemb0 : blockDiagEmbed (K := K) 0 b i₀ i₀ = 0 := by
      simpa [i₀, hb00] using blockDiagEmbed_apply 0 b (0, 0) (0, 0)
    have hmul1 : (rankOnePert (K := K) 0 1 * blockDiagEmbed (K := K) 0 b) i₀ i₀ = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
      · have hp1 : rankOnePert (K := K) 0 1 i₀ i₁ = 1 := by simp [rankOnePert, i₀, i₁]
        have he10 : blockDiagEmbed (K := K) 0 b i₁ i₀ = 1 := by
          simpa [i₀, i₁, hb10] using blockDiagEmbed_apply 0 b (1, 0) (0, 0)
        rw [hp1, he10, mul_one]
      · intro j _ hj
        have hpj : rankOnePert (K := K) 0 1 i₀ j = 0 := by
          simp only [rankOnePert, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply]
          split_ifs with h
          · exact False.elim (hj h.2.symm)
          · rfl
        rw [hpj, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hemb0, hmul1, zero_add]
  intro heq
  have h00 := congr_arg (fun M : Matrix (Fin (2 * (0 + 1))) (Fin (2 * (0 + 1))) K ↦ M i₀ i₀) heq
  rw [hlhs, hrhs] at h00
  exact zero_ne_one h00

/-- Non-vacuity witness: along the free ultrafilter `Filter.hyperfilter ℕ` and dimensions `n k =
2 * (k + 1)`, perturbing the `(k + 1)`-fold diagonal embedding of `Matrix (Fin 2) (Fin 2) K`
by a single rank-`1` off-diagonal matrix yields a non-exact asymptotic `K`-algebra homomorphism. -/
theorem exists_nonexact_isAsymptoticAlgHom (K : Type*) [Field K] :
    ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ)
      (φ : ∀ k, Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
      ω.IsFree ∧ IsAsymptoticAlgHom ω φ ∧ ∃ k a b, φ k (a * b) ≠ φ k a * φ k b := by
  let ω : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let n : ℕ → ℕ := fun k ↦ 2 * (k + 1)
  let φ : ∀ k, Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K :=
    fun k ↦ (blockDiagEmbed (K := K) k).toLinearMap + rankOnePert (K := K) k
  have hω : ω.IsFree := Ultrafilter.isFree_hyperfilter ℕ
  have hn : ∀ k, k + 1 ≤ n k := fun k ↦ by dsimp [n]; omega
  refine ⟨ω, n, φ, hω, ⟨?_, fun a b ↦ ?_⟩, 0, 1, Matrix.single 1 0 1, ?_⟩
  · refine seqNormRank_eq_zero_of_le_div ω hω hn 1 zero_le_one _ fun k ↦ ?_
    rw [show φ k 1 - 1 = rankOnePert k 1 by simp [φ, map_one]]
    exact normRank_rankOnePert_le k 1
  · refine seqNormRank_eq_zero_of_le_div ω hω hn 4 (by norm_num) _ fun k ↦ ?_
    have hle := normRank_pert_mul_defect_aux (blockDiagEmbed (K := K) k) (rankOnePert (K := K) k)
      (normRank_rankOnePert_le (K := K) k) a b
    exact hle.trans_eq (by dsimp [n]; ring)
  · exact rankOnePert_one_mul_single_ne

end Witnesses

end Ultraproduct

end Matrix
