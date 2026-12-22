module

public import PaperLib.Analysis.SequenceSpace.Hahn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Iterated Sequence Differences and Nakano Modulus Functions

This module develops two foundational components for lacunary statistical convergence and modulus
summability:

1. **Iterated sequence difference operators (`PaperLib.Function.seqDiff`,
   `PaperLib.Function.iterSeqDiff`)**: the forward difference `(Δ x)_k = x_k - x_{k + 1}` (aliased
   to `SequenceSpace.forwardDiff`) and its `m`-fold iterate `Δ^m x = seqDiff^[m] x` on any type `E`
   equipped with subtraction `[Sub E]`, together with finite-stencil locality
   (`PaperLib.Function.iterSeqDiff_eq_of_forall_add_le`) and general linearity laws
   (`PaperLib.Function.seqDiff_add_of`, `PaperLib.Function.iterSeqDiff_add_of`,
   `PaperLib.Function.seqDiff_smul_of`, `PaperLib.Function.iterSeqDiff_smul_of`) applicable both to
   additive commutative groups/modules and to subtraction spaces without cancellation such as fuzzy
   numbers, as well as the standard specializations `PaperLib.Function.iterSeqDiff_add` and
   `PaperLib.Function.iterSeqDiff_smul`.
2. **Nakano modulus functions (`PaperLib.IsModulusFun`, `PaperLib.ModulusFun`)**: the predicate
   `PaperLib.IsModulusFun` and bundled `FunLike` structure `PaperLib.ModulusFun` for functions
   `f : ℝ → ℝ` on `[0, ∞)` that are nonnegative, vanish solely at `0`, are subadditive and
   nondecreasing on `[0, ∞)`, and tend to `0` along `𝓝[>] 0`. We establish global uniform
   continuity and continuity on `[0, ∞)` via the modulus-of-continuity bound
   `|f x - f y| ≤ f |x - y|`, construct the standard positive witnesses `PaperLib.ModulusFun.id`,
   `PaperLib.ModulusFun.rpow`, `PaperLib.ModulusFun.bddRational`, and `PaperLib.ModulusFun.trunc`,
   and prove the negative counterexample `PaperLib.not_isModulusFun_sq`.

## Main declarations

* `PaperLib.Function.seqDiff`, `PaperLib.Function.seqDiff_def`, `PaperLib.Function.seqDiff_apply`,
  `PaperLib.Function.iterSeqDiff`, `PaperLib.Function.iterSeqDiff_def`,
  `PaperLib.Function.iterSeqDiff_zero`, `PaperLib.Function.iterSeqDiff_succ`,
  `PaperLib.Function.iterSeqDiff_succ'`, `PaperLib.Function.iterSeqDiff_one`,
  `PaperLib.Function.iterSeqDiff_eq_of_forall_add_le`, `PaperLib.Function.seqDiff_add_of`,
  `PaperLib.Function.iterSeqDiff_add_of`, `PaperLib.Function.seqDiff_smul_of`,
  `PaperLib.Function.iterSeqDiff_smul_of`, `PaperLib.Function.seqDiff_add`,
  `PaperLib.Function.iterSeqDiff_add`, `PaperLib.Function.seqDiff_smul`,
  `PaperLib.Function.iterSeqDiff_smul`: iterated sequence difference operator and its locality and
  algebraic linearity API.
* `PaperLib.IsModulusFun`, `PaperLib.isModulusFun_def`, `PaperLib.isModulusFun_iff`,
  `PaperLib.ModulusFun`, `PaperLib.ModulusFun.instFunLike`, `PaperLib.ModulusFun.coe_mk`,
  `PaperLib.ModulusFun.toFun_eq_coe`, `PaperLib.ModulusFun.isModulusFun`,
  `PaperLib.ModulusFun.ofIsModulusFun`, `PaperLib.ModulusFun.ofIsModulusFun_apply`: predicate and
  bundled structure for Nakano modulus functions.
* `PaperLib.ModulusFun.nonneg`, `PaperLib.ModulusFun.map_zero`, `PaperLib.ModulusFun.eq_zero_iff`,
  `PaperLib.ModulusFun.pos_of_pos`, `PaperLib.ModulusFun.map_add_le`,
  `PaperLib.ModulusFun.monotoneOn`, `PaperLib.ModulusFun.mono`,
  `PaperLib.ModulusFun.tendsto_zero_nhdsGT`, `PaperLib.ModulusFun.tendsto_zero_nhdsWithin_Ici`,
  `PaperLib.ModulusFun.abs_sub_le`, `PaperLib.ModulusFun.uniformContinuousOn_Ici_zero`,
  `PaperLib.ModulusFun.continuousOn_Ici_zero`: order, continuity, and uniform continuity API.
* `PaperLib.ModulusFun.id`, `PaperLib.ModulusFun.id_apply`, `PaperLib.ModulusFun.rpow`,
  `PaperLib.ModulusFun.rpow_apply_of_nonneg`, `PaperLib.ModulusFun.bddRational`,
  `PaperLib.ModulusFun.bddRational_apply_of_nonneg`, `PaperLib.ModulusFun.bddRational_lt_one`,
  `PaperLib.ModulusFun.bddRational_le_one`, `PaperLib.ModulusFun.trunc`,
  `PaperLib.ModulusFun.trunc_apply_of_nonneg`, `PaperLib.ModulusFun.trunc_le_one`,
  `PaperLib.not_isModulusFun_sq`: standard modulus families and counterexample.

## References

* Ivor J. Maddox, *Sequence spaces defined by a modulus*, Mathematical Proceedings of the
  Cambridge Philosophical Society (1986), `doi:10.1017/s0305004100065968`.
* William H. Ruckle, *FK Spaces in Which the Sequence of Coordinate Vectors is Bounded*,
  Canadian Journal of Mathematics (1973), `doi:10.4153/cjm-1973-102-9`.
* John A. Fridy and Cihan Orhan, *Lacunary statistical convergence*, Pacific Journal of
  Mathematics (1993), `doi:10.2140/pjm.1993.160.43`.
* Johann Boos and Peter Cass, *Classical and Modern Methods in Summability*, Oxford University
  Press, Oxford (2000), `doi:10.1093/oso/9780198501657.001.0001`.
* Hıfsı Altınok, Damla Yağdıran, *Lacunary statistical convergence of order beta in difference
  sequences of fuzzy numbers*, arXiv:1509.04529 (2015) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Function

/-! ### Iterated sequence difference operator -/

/-- First-order forward sequence difference `(seqDiff x) k = x k - x (k + 1)` on any type
equipped with subtraction, aliased to `SequenceSpace.forwardDiff`. -/
abbrev seqDiff {E : Type*} [Sub E] (x : ℕ → E) (k : ℕ) : E :=
  SequenceSpace.forwardDiff x k

/-- Definitional expansion of `PaperLib.Function.seqDiff`. -/
theorem seqDiff_def {E : Type*} [Sub E] (x : ℕ → E) :
    seqDiff x = fun k ↦ x k - x (k + 1) :=
  SequenceSpace.forwardDiff_def x

/-- Pointwise evaluation of `PaperLib.Function.seqDiff`. -/
@[grind =]
theorem seqDiff_apply {E : Type*} [Sub E] (x : ℕ → E) (k : ℕ) :
    seqDiff x k = x k - x (k + 1) :=
  SequenceSpace.forwardDiff_apply x k

/-- Iterated `m`-th sequence difference operator `Δ^m x = seqDiff^[m] x`. -/
@[expose]
def iterSeqDiff {E : Type*} [Sub E] (m : ℕ) (x : ℕ → E) : ℕ → E :=
  seqDiff^[m] x

/-- Definitional expansion of `PaperLib.Function.iterSeqDiff`. -/
theorem iterSeqDiff_def {E : Type*} [Sub E] (m : ℕ) (x : ℕ → E) :
    iterSeqDiff m x = seqDiff^[m] x :=
  rfl

/-- Zeroth iterated sequence difference is the original sequence. -/
@[simp, grind =]
theorem iterSeqDiff_zero {E : Type*} [Sub E] (x : ℕ → E) :
    iterSeqDiff 0 x = x :=
  rfl

/-- Successor recurrence `iterSeqDiff (m + 1) x = seqDiff (iterSeqDiff m x)`. -/
@[simp, grind =]
theorem iterSeqDiff_succ {E : Type*} [Sub E] (m : ℕ) (x : ℕ → E) :
    iterSeqDiff (m + 1) x = seqDiff (iterSeqDiff m x) :=
  _root_.Function.iterate_succ_apply' seqDiff m x

/-- Commuted successor recurrence `iterSeqDiff (m + 1) x = iterSeqDiff m (seqDiff x)`. -/
theorem iterSeqDiff_succ' {E : Type*} [Sub E] (m : ℕ) (x : ℕ → E) :
    iterSeqDiff (m + 1) x = iterSeqDiff m (seqDiff x) :=
  rfl

/-- First iterated sequence difference coincides with `Function.seqDiff`. -/
@[simp]
theorem iterSeqDiff_one {E : Type*} [Sub E] (x : ℕ → E) :
    iterSeqDiff 1 x = seqDiff x :=
  rfl

/-- Finite-stencil locality: if two sequences `x` and `y` agree on `[k, k + m]`, then their
`m`-th iterated differences agree at `k`. -/
theorem iterSeqDiff_eq_of_forall_add_le {E : Type*} [Sub E] {m : ℕ} {x y : ℕ → E} {k : ℕ}
    (h : ∀ j ≤ m, x (k + j) = y (k + j)) :
    iterSeqDiff m x k = iterSeqDiff m y k := by
  induction m generalizing k with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    simp only [iterSeqDiff_succ, seqDiff_apply]
    have hk : iterSeqDiff m x k = iterSeqDiff m y k :=
      ih fun j hj ↦ h j (Nat.le_succ_of_le hj)
    have hk1 : iterSeqDiff m x (k + 1) = iterSeqDiff m y (k + 1) :=
      ih fun j hj ↦ by
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (Nat.add_le_add_right hj 1)
    rw [hk, hk1]

/-- Pointwise additivity of `Function.seqDiff` under the interchange law
`(a + b) - (c + d) = (a - c) + (b - d)`. -/
theorem seqDiff_add_of {E : Type*} [Add E] [Sub E]
    (hsub : ∀ a b c d : E, (a + b) - (c + d) = (a - c) + (b - d)) (x y : ℕ → E) :
    seqDiff (fun k ↦ x k + y k) = fun k ↦ seqDiff x k + seqDiff y k := by
  funext k
  exact hsub (x k) (y k) (x (k + 1)) (y (k + 1))

/-- Pointwise additivity of `Function.iterSeqDiff` under the interchange law
`(a + b) - (c + d) = (a - c) + (b - d)`. -/
theorem iterSeqDiff_add_of {E : Type*} [Add E] [Sub E]
    (hsub : ∀ a b c d : E, (a + b) - (c + d) = (a - c) + (b - d))
    (m : ℕ) (x y : ℕ → E) :
    iterSeqDiff m (fun k ↦ x k + y k) = fun k ↦ iterSeqDiff m x k + iterSeqDiff m y k := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterSeqDiff_succ, ih, seqDiff_add_of hsub]

/-- Scalar homogeneity of `Function.seqDiff` under `c • (a - b) = c • a - c • b`. -/
theorem seqDiff_smul_of {R E : Type*} [SMul R E] [Sub E]
    (hsmul : ∀ (c : R) (a b : E), c • (a - b) = c • a - c • b) (c : R) (x : ℕ → E) :
    seqDiff (fun k ↦ c • x k) = fun k ↦ c • seqDiff x k := by
  funext k
  exact (hsmul c (x k) (x (k + 1))).symm

/-- Scalar homogeneity of `Function.iterSeqDiff` under `c • (a - b) = c • a - c • b`. -/
theorem iterSeqDiff_smul_of {R E : Type*} [SMul R E] [Sub E]
    (hsmul : ∀ (c : R) (a b : E), c • (a - b) = c • a - c • b)
    (m : ℕ) (c : R) (x : ℕ → E) :
    iterSeqDiff m (fun k ↦ c • x k) = fun k ↦ c • iterSeqDiff m x k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterSeqDiff_succ, iterSeqDiff_succ, ih, seqDiff_smul_of hsmul]

/-- Additivity of `Function.seqDiff` in any additive commutative group. -/
theorem seqDiff_add {E : Type*} [AddCommGroup E] (x y : ℕ → E) :
    seqDiff (fun k ↦ x k + y k) = fun k ↦ seqDiff x k + seqDiff y k :=
  SequenceSpace.forwardDiff_add x y

/-- Additivity of `Function.iterSeqDiff` in any additive commutative group. -/
theorem iterSeqDiff_add {E : Type*} [AddCommGroup E] (m : ℕ) (x y : ℕ → E) :
    iterSeqDiff m (fun k ↦ x k + y k) = fun k ↦ iterSeqDiff m x k + iterSeqDiff m y k :=
  iterSeqDiff_add_of add_sub_add_comm m x y

/-- Scalar homogeneity of `Function.seqDiff` in any module over a ring. -/
theorem seqDiff_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (c : R) (x : ℕ → E) :
    seqDiff (fun k ↦ c • x k) = fun k ↦ c • seqDiff x k :=
  SequenceSpace.forwardDiff_smul c x

/-- Scalar homogeneity of `Function.iterSeqDiff` in any module over a ring. -/
theorem iterSeqDiff_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (m : ℕ) (c : R) (x : ℕ → E) :
    iterSeqDiff m (fun k ↦ c • x k) = fun k ↦ c • iterSeqDiff m x k :=
  iterSeqDiff_smul_of smul_sub m c x

end Function

/-! ### Nakano modulus functions -/

open _root_.Filter
open scoped Topology

/-- Predicate characterizing Nakano modulus functions `f : ℝ → ℝ` on `[0, ∞)`: nonnegativity,
vanishing solely at `0`, subadditivity, monotonicity on `[0, ∞)`, and right-hand limit `0` at
`0`. -/
@[expose]
def IsModulusFun (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
  (∀ x : ℝ, 0 ≤ x → (f x = 0 ↔ x = 0)) ∧
  (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y) ∧
  MonotoneOn f (Set.Ici 0) ∧
  Filter.Tendsto f (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsModulusFun`. -/
theorem isModulusFun_def (f : ℝ → ℝ) :
    IsModulusFun f =
      ((∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      (∀ x : ℝ, 0 ≤ x → (f x = 0 ↔ x = 0)) ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y) ∧
      MonotoneOn f (Set.Ici 0) ∧
      Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) :=
  rfl

/-- Characterization equivalence for `IsModulusFun`. -/
@[grind =]
theorem isModulusFun_iff {f : ℝ → ℝ} :
    IsModulusFun f ↔
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      (∀ x : ℝ, 0 ≤ x → (f x = 0 ↔ x = 0)) ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y) ∧
      MonotoneOn f (Set.Ici 0) ∧
      Filter.Tendsto f (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- A bundled Nakano modulus function on `[0, ∞)`. -/
@[ext]
structure ModulusFun where
  /-- Construct a bundled `ModulusFun` from its underlying map and defining properties. -/
  mk ::
  /-- Underlying real-valued function. -/
  toFun : ℝ → ℝ
  /-- Nonnegativity on `[0, ∞)`. -/
  nonneg' : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ toFun x
  /-- Vanishing solely at `0` on `[0, ∞)`. -/
  eq_zero_iff' : ∀ ⦃x : ℝ⦄, 0 ≤ x → (toFun x = 0 ↔ x = 0)
  /-- Subadditivity on `[0, ∞)`. -/
  add_le' : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → toFun (x + y) ≤ toFun x + toFun y
  /-- Nondecreasing monotonicity on `[0, ∞)`. -/
  monotoneOn' : MonotoneOn toFun (Set.Ici 0)
  /-- Right-hand limit `0` at `0`. -/
  tendsto_zero' : Filter.Tendsto toFun (𝓝[>] 0) (𝓝 0)

namespace ModulusFun

/-- Bundled Nakano modulus functions coerce to real functions `ℝ → ℝ`. -/
instance instFunLike : FunLike ModulusFun ℝ ℝ where
  coe := ModulusFun.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercing `ModulusFun.mk` to `ℝ → ℝ` recovers the underlying function. -/
@[simp]
theorem coe_mk (f : ℝ → ℝ) (hnonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ f x)
    (heq : ∀ ⦃x : ℝ⦄, 0 ≤ x → (f x = 0 ↔ x = 0))
    (hadd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f (x + y) ≤ f x + f y)
    (hmono : MonotoneOn f (Set.Ici 0)) (htend : Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ⇑(mk f hnonneg heq hadd hmono htend) = f :=
  rfl

/-- Coercing a bundled `ModulusFun` to `ℝ → ℝ` agrees with `toFun`. -/
@[simp]
theorem toFun_eq_coe (f : ModulusFun) : f.toFun = f :=
  rfl

/-- The underlying function of a `ModulusFun` satisfies `IsModulusFun`. -/
theorem isModulusFun (f : ModulusFun) : IsModulusFun f :=
  ⟨f.nonneg', f.eq_zero_iff', f.add_le', f.monotoneOn', f.tendsto_zero'⟩

/-- Package a function satisfying `IsModulusFun` into a `ModulusFun`. -/
def ofIsModulusFun (f : ℝ → ℝ) (hf : IsModulusFun f) : ModulusFun where
  toFun := f
  nonneg' _ hx := hf.1 _ hx
  eq_zero_iff' _ hx := hf.2.1 _ hx
  add_le' _ _ hx hy := hf.2.2.1 _ _ hx hy
  monotoneOn' := hf.2.2.2.1
  tendsto_zero' := hf.2.2.2.2

/-- Pointwise evaluation of `ModulusFun.ofIsModulusFun`. -/
@[simp]
theorem ofIsModulusFun_apply (f : ℝ → ℝ) (hf : IsModulusFun f) (x : ℝ) :
    ofIsModulusFun f hf x = f x := by
  rfl

/-- Nonnegativity of `f x` for `0 ≤ x`. -/
theorem nonneg (f : ModulusFun) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  f.nonneg' hx

/-- Any modulus function maps `0` to `0`. -/
@[simp]
theorem map_zero (f : ModulusFun) : f 0 = 0 :=
  (f.eq_zero_iff' le_rfl).mpr rfl

/-- For `0 ≤ x`, `f x = 0 ↔ x = 0`. -/
theorem eq_zero_iff (f : ModulusFun) {x : ℝ} (hx : 0 ≤ x) : f x = 0 ↔ x = 0 :=
  f.eq_zero_iff' hx

/-- Strict positivity `0 < f x` for `0 < x`. -/
theorem pos_of_pos (f : ModulusFun) {x : ℝ} (hx : 0 < x) : 0 < f x :=
  lt_of_le_of_ne (f.nonneg hx.le) fun h ↦ hx.ne' ((f.eq_zero_iff hx.le).mp h.symm)

/-- Subadditivity `f (x + y) ≤ f x + f y` for `0 ≤ x` and `0 ≤ y`. -/
theorem map_add_le (f : ModulusFun) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f (x + y) ≤ f x + f y :=
  f.add_le' hx hy

/-- Monotonicity of `f` on `[0, ∞)`. -/
theorem monotoneOn (f : ModulusFun) : MonotoneOn f (Set.Ici 0) :=
  f.monotoneOn'

/-- Order monotonicity `f x ≤ f y` for `0 ≤ x ≤ y`. -/
theorem mono (f : ModulusFun) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y :=
  f.monotoneOn' hx (hx.trans hxy) hxy

/-- Right-hand convergence `f x → 0` along `𝓝[>] 0`. -/
theorem tendsto_zero_nhdsGT (f : ModulusFun) : Filter.Tendsto f (𝓝[>] 0) (𝓝 0) :=
  f.tendsto_zero'

/-- Right-hand convergence `f x → 0` along `𝓝[Set.Ici 0] 0`. -/
theorem tendsto_zero_nhdsWithin_Ici (f : ModulusFun) :
    Filter.Tendsto f (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  have hset : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext x
    simp [le_iff_eq_or_lt, eq_comm]
  rw [hset, nhdsWithin_insert, tendsto_sup]
  exact ⟨by simpa [f.map_zero] using tendsto_pure_nhds f 0, f.tendsto_zero_nhdsGT⟩

private lemma abs_sub_le_of_le (f : ModulusFun) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |f a - f b| ≤ f |a - b| := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hfa : f a ≤ f b := f.mono ha hab
  have hfb : f b ≤ f a + f (b - a) := by
    simpa only [add_sub_cancel] using f.map_add_le ha hsub
  rw [abs_sub_comm a b, abs_of_nonneg hsub, abs_sub_comm (f a) (f b),
    abs_of_nonneg (sub_nonneg.mpr hfa)]
  linarith

/-- Modulus-of-continuity bound `|f x - f y| ≤ f |x - y|` for all `x, y ≥ 0`. -/
theorem abs_sub_le (f : ModulusFun) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |f x - f y| ≤ f |x - y| := by
  rcases le_total x y with hxy | hyx
  · exact abs_sub_le_of_le f hx hxy
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
    exact abs_sub_le_of_le f hy hyx

/-- Every Nakano modulus function is uniformly continuous on `[0, ∞)`. -/
theorem uniformContinuousOn_Ici_zero (f : ModulusFun) : UniformContinuousOn f (Set.Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp f.tendsto_zero_nhdsWithin_Ici ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hz : |x - y| ∈ Set.Ici (0 : ℝ) := abs_nonneg _
  have hzd : dist |x - y| 0 < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hxy
  have hf_lt : f |x - y| < ε := by
    have h0 := hball hz hzd
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (f.nonneg hz)] at h0
  exact (f.abs_sub_le hx hy).trans_lt hf_lt

/-- Every Nakano modulus function is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici_zero (f : ModulusFun) : ContinuousOn f (Set.Ici 0) :=
  f.uniformContinuousOn_Ici_zero.continuousOn

/-! ### Standard modulus families -/

/-- The identity map `x ↦ x` as a Nakano modulus function. -/
def id : ModulusFun where
  toFun := _root_.id
  nonneg' _ hx := hx
  eq_zero_iff' _ _ := Iff.rfl
  add_le' _ _ _ _ := le_rfl
  monotoneOn' := monotone_id.monotoneOn _
  tendsto_zero' := tendsto_id.mono_left nhdsWithin_le_nhds

/-- Pointwise evaluation of `ModulusFun.id`. -/
@[simp]
theorem id_apply (x : ℝ) : ModulusFun.id x = x := by
  rfl

/-- The concave fractional power modulus `x ↦ (max 0 x) ^ p` for `0 < p ≤ 1`. -/
noncomputable def rpow (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : ModulusFun where
  toFun x := (max 0 x) ^ p
  nonneg' x _ := Real.rpow_nonneg (le_max_left 0 x) p
  eq_zero_iff' x hx := by
    rw [max_eq_right hx, Real.rpow_eq_zero_iff_of_nonneg hx]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp0.ne'⟩⟩
  add_le' x y hx hy := by
    rw [max_eq_right (add_nonneg hx hy), max_eq_right hx, max_eq_right hy]
    exact Real.rpow_add_le_add_rpow hx hy hp0.le hp1
  monotoneOn' x hx y _ hxy := by
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hx0.trans hxy
    dsimp only
    rw [max_eq_right hx0, max_eq_right hy0]
    exact Real.rpow_le_rpow hx0 hxy hp0.le
  tendsto_zero' := by
    have ht : Filter.Tendsto (fun x : ℝ ↦ max 0 x) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.max continuous_id).tendsto' 0 0 (max_self 0)).mono_left
        nhdsWithin_le_nhds
    exact ht.rpow_const_nhds_zero hp0

/-- Pointwise evaluation of `ModulusFun.rpow` on `[0, ∞)`. -/
@[simp]
theorem rpow_apply_of_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    rpow p hp0 hp1 x = x ^ p := by
  change max 0 x ^ p = x ^ p
  rw [max_eq_right hx]

/-- The bounded rational modulus `x ↦ max 0 x / (1 + max 0 x)`. -/
noncomputable def bddRational : ModulusFun where
  toFun x := max 0 x / (1 + max 0 x)
  nonneg' x _ := div_nonneg (le_max_left 0 x) (by linarith [le_max_left (0 : ℝ) x])
  eq_zero_iff' x hx := by
    rw [max_eq_right hx, div_eq_zero_iff]
    exact ⟨fun h ↦ h.elim _root_.id (fun h1 ↦ False.elim (by linarith)), fun h ↦ Or.inl h⟩
  add_le' x y hx hy := by
    rw [max_eq_right (add_nonneg hx hy), max_eq_right hx, max_eq_right hy]
    have h1 : x / (1 + (x + y)) ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx (by linarith) (by linarith)
    have h2 : y / (1 + (x + y)) ≤ y / (1 + y) :=
      div_le_div_of_nonneg_left hy (by linarith) (by linarith)
    calc (x + y) / (1 + (x + y))
        = x / (1 + (x + y)) + y / (1 + (x + y)) := add_div _ _ _
      _ ≤ x / (1 + x) + y / (1 + y) := add_le_add h1 h2
  monotoneOn' x hx y hy hxy := by
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    dsimp only
    rw [max_eq_right hx0, max_eq_right hy0, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  tendsto_zero' := by
    have h0 : max (0 : ℝ) 0 / (1 + max (0 : ℝ) 0) = 0 := by simp
    have hcont : Continuous fun x : ℝ ↦ max 0 x / (1 + max 0 x) :=
      (continuous_const.max continuous_id).div
        (continuous_const.add (continuous_const.max continuous_id))
        fun x ↦ by linarith [le_max_left (0 : ℝ) x]
    exact (hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds

/-- Pointwise evaluation of `ModulusFun.bddRational` on `[0, ∞)`. -/
@[simp]
theorem bddRational_apply_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    bddRational x = x / (1 + x) := by
  change max 0 x / (1 + max 0 x) = x / (1 + x)
  rw [max_eq_right hx]

/-- Strict upper bound `ModulusFun.bddRational x < 1` for all `x : ℝ`. -/
theorem bddRational_lt_one (x : ℝ) : bddRational x < 1 := by
  change max 0 x / (1 + max 0 x) < 1
  exact (div_lt_one (by linarith [le_max_left (0 : ℝ) x])).mpr (by linarith)

/-- Uniform upper bound `ModulusFun.bddRational x ≤ 1` for all `x : ℝ`. -/
theorem bddRational_le_one (x : ℝ) : bddRational x ≤ 1 :=
  (bddRational_lt_one x).le

/-- The bounded truncation modulus `x ↦ min (max 0 x) 1`. -/
noncomputable def trunc : ModulusFun where
  toFun x := min (max 0 x) 1
  nonneg' x _ := le_min (le_max_left 0 x) zero_le_one
  eq_zero_iff' x hx := by
    rw [max_eq_right hx]
    constructor
    · intro h
      by_contra hx0
      have hmin : 0 < min x 1 := lt_min (lt_of_le_of_ne hx (Ne.symm hx0)) zero_lt_one
      linarith
    · rintro rfl
      simp
  add_le' x y hx hy := by
    rw [max_eq_right (add_nonneg hx hy), max_eq_right hx, max_eq_right hy]
    have hminx : 0 ≤ min x 1 := le_min hx zero_le_one
    have hminy : 0 ≤ min y 1 := le_min hy zero_le_one
    rcases le_total x 1 with hx1 | hx1
    · rcases le_total y 1 with hy1 | hy1
      · exact (min_le_left _ _).trans (by rw [min_eq_left hx1, min_eq_left hy1])
      · exact (min_le_right _ _).trans (by rw [min_eq_right hy1]; linarith)
    · exact (min_le_right _ _).trans (by rw [min_eq_right hx1]; linarith)
  monotoneOn' x hx y hy hxy := by
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    dsimp only
    rw [max_eq_right hx0, max_eq_right hy0]
    exact min_le_min hxy le_rfl
  tendsto_zero' := by
    have h0 : min (max (0 : ℝ) 0) 1 = 0 := by simp
    have hcont : Continuous fun x : ℝ ↦ min (max 0 x) 1 :=
      (continuous_const.max continuous_id).min continuous_const
    exact (hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds

/-- Pointwise evaluation of `ModulusFun.trunc` on `[0, ∞)`. -/
@[simp]
theorem trunc_apply_of_nonneg {x : ℝ} (hx : 0 ≤ x) : trunc x = min x 1 := by
  change min (max 0 x) 1 = min x 1
  rw [max_eq_right hx]

/-- Uniform upper bound `ModulusFun.trunc x ≤ 1` for all `x : ℝ`. -/
theorem trunc_le_one (x : ℝ) : trunc x ≤ 1 :=
  min_le_right _ _

end ModulusFun

/-- The squaring function `x ↦ x ^ 2` fails subadditivity and is not a Nakano modulus
function. -/
theorem not_isModulusFun_sq : ¬ IsModulusFun (fun x : ℝ ↦ x ^ 2) := by
  rintro ⟨_, _, hadd, _, _⟩
  have h := hadd 1 1 zero_le_one zero_le_one
  norm_num at h

end PaperLib
