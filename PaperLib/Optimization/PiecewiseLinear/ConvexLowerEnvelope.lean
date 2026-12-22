module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Lower Envelopes and Nonnegative Monotone Convex Piecewise-Linear Functions

This module develops the one-dimensional convex-analytic theory of finite max-affine functions,
nonnegative monotone convex piecewise-linear functions, and the greatest convex minorant meet
operation under standard Lean axioms (Rockafellar, *Convex Analysis*, §§5, 12, 23–24):

1. **Finite max-affine evaluation (`Optimization.maxAffineEval`)**: pointwise supremum of finitely
   many affine functions `x ↦ a k * x + b k` over a nonempty `Finset`, with upper-bound
   characterization, attainment, monotonicity for nonnegative slopes, convexity, and continuity.
2. **Nonnegative monotone convex piecewise-linear cone (`Optimization.IsMonoConvexPWL`)**:
   regularity (`nonneg`, `monotone`, `convexOn`, `continuous`) and closure under zero, nonnegative
   constants, addition, finite sums, nonnegative scalar multiplication, binary maximum, hinge
   functions, nonnegative-slope affine precomposition, and functional composition.
3. **Convex lower envelope meet (`Optimization.convexLowerMeet`)**: greatest common affine-minorant
   envelope of `f₁, f₂ : ℝ → ℝ`, proving nonnegativity, pointwise minorization, commutativity,
   convexity, monotonicity inheritance, and the greatest convex minorant universal property
   (`le_convexLowerMeet_of_convexOn`) via monotone secant slopes.
4. **Semilattice carrier and affine-piece touch rigidity (`Optimization.NonnegConvexFun`)**:
   meet-semilattice structure on bundled nonnegative convex functions, affine rigidity across closed
   intervals around interior contact points (`convexLowerMeet_eq_affine_on_Icc_of_touch`), and an
   explicit hinge counterexample where the pointwise minimum fails convexity while
   `convexLowerMeet` recovers `x ↦ max x 0` globally (`not_convexOn_min_and_convexLowerMeet_eq`).

## Main declarations

- `Optimization.maxAffineEval`, `Optimization.maxAffineEval_le_iff`,
  `Optimization.monotone_maxAffineEval`, `Optimization.convexOn_maxAffineEval`,
  `Optimization.continuous_maxAffineEval`.
- `Optimization.IsMonoConvexPWL`, `Optimization.IsMonoConvexPWL.add`,
  `Optimization.IsMonoConvexPWL.smul_nonneg`, `Optimization.IsMonoConvexPWL.max`,
  `Optimization.isMonoConvexPWL_hinge`, `Optimization.IsMonoConvexPWL.comp_affine`,
  `Optimization.IsMonoConvexPWL.comp`, `Optimization.isMonoConvexPWL_finset_sum`.
- `Optimization.convexLowerMeet`, `Optimization.convexOn_convexLowerMeet`,
  `Optimization.monotone_convexLowerMeet`, `Optimization.le_convexLowerMeet_of_convexOn`,
  `Optimization.convexLowerMeet_self`, `Optimization.convexLowerMeet_mono`.
- `Optimization.NonnegConvexFun`, `Optimization.convexLowerMeet_eq_affine_on_Icc_of_touch`,
  `Optimization.not_convexOn_min_and_convexLowerMeet_eq`.

## References

* Léo Baty, Axel Parmentier, *Managing delay in tail assignment: from minimum turn time to
  stochastic routing at Air France*, arXiv:2602.10866 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Finite max-affine evaluation -/

/-- Pointwise evaluation `sup_{k ∈ K} (a k * x + b k)` of a nonempty finite family of real affine
functions on `ℝ`. -/
def maxAffineEval {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (a b : ι → ℝ) (x : ℝ) : ℝ :=
  K.sup' hK (fun k ↦ a k * x + b k)

/-- Unapplied definitional unfolding of `maxAffineEval`. -/
theorem maxAffineEval_def {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (a b : ι → ℝ) :
    maxAffineEval K hK a b = fun x ↦ K.sup' hK (fun k ↦ a k * x + b k) := by
  ext x; unfold maxAffineEval; rfl

/-- Pointwise definitional unfolding of `maxAffineEval`. -/
theorem maxAffineEval_apply {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (a b : ι → ℝ) (x : ℝ) :
    maxAffineEval K hK a b x = K.sup' hK (fun k ↦ a k * x + b k) := by
  unfold maxAffineEval; rfl

@[simp, grind =]
theorem maxAffineEval_le_iff {ι : Type*} {K : Finset ι} {hK : K.Nonempty} {a b : ι → ℝ}
    {x r : ℝ} : maxAffineEval K hK a b x ≤ r ↔ ∀ k ∈ K, a k * x + b k ≤ r :=
  Finset.sup'_le_iff hK (fun k ↦ a k * x + b k)

/-- Every affine branch indexed by `k ∈ K` minorizes `maxAffineEval K hK a b`. -/
theorem le_maxAffineEval_of_mem {ι : Type*} {K : Finset ι} (hK : K.Nonempty) (a b : ι → ℝ)
    (x : ℝ) {k : ι} (hk : k ∈ K) : a k * x + b k ≤ maxAffineEval K hK a b x :=
  Finset.le_sup' (fun i ↦ a i * x + b i) hk

/-- At every point `x : ℝ`, `maxAffineEval K hK a b x` is attained by some branch `k ∈ K`. -/
theorem exists_maxAffineEval_eq {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (a b : ι → ℝ)
    (x : ℝ) : ∃ k ∈ K, maxAffineEval K hK a b x = a k * x + b k := by
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' hK (fun k ↦ a k * x + b k)
  exact ⟨k, hk, heq⟩

/-- If every active slope `a k` (`k ∈ K`) is nonnegative, `maxAffineEval K hK a b` is monotone. -/
theorem monotone_maxAffineEval {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (a b : ι → ℝ)
    (ha : ∀ k ∈ K, 0 ≤ a k) : Monotone (maxAffineEval K hK a b) := fun _ y hxy ↦
  maxAffineEval_le_iff.mpr fun k hk ↦
    (add_le_add_left (mul_le_mul_of_nonneg_left hxy (ha k hk)) (b k)).trans
      (le_maxAffineEval_of_mem hK a b y hk)

/-- Any finite nonempty supremum of affine functions `maxAffineEval K hK a b` is convex on `ℝ`. -/
theorem convexOn_maxAffineEval {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (a b : ι → ℝ) :
    ConvexOn ℝ Set.univ (maxAffineEval K hK a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ maxAffineEval_le_iff.mpr fun k hk ↦ ?_⟩
  have hlin : a k * (u • x + v • y) + b k = u * (a k * x + b k) + v * (a k * y + b k) := by
    simp only [smul_eq_mul]
    calc a k * (u * x + v * y) + b k = a k * (u * x + v * y) + (u + v) * b k := by rw [huv, one_mul]
      _ = u * (a k * x + b k) + v * (a k * y + b k) := by ring
  rw [hlin]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_maxAffineEval_of_mem hK a b x hk) hu)
    (mul_le_mul_of_nonneg_left (le_maxAffineEval_of_mem hK a b y hk) hv)

/-- Every finite max-affine function `maxAffineEval K hK a b` is continuous on `ℝ`. -/
theorem continuous_maxAffineEval {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (a b : ι → ℝ) :
    Continuous (maxAffineEval K hK a b) :=
  continuousOn_univ.mp ((convexOn_maxAffineEval K hK a b).continuousOn isOpen_univ)

/-! ### Nonnegative monotone convex piecewise-linear functions -/

/-- A function `f : ℝ → ℝ` is nonnegative, monotone, convex, and piecewise-linear if `0 ≤ f x` for
all `x` and `f` admits a representation as a finite nonempty maximum of affine functions with
nonnegative slopes. -/
def IsMonoConvexPWL (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∃ (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ),
    (∀ k, 0 ≤ a k) ∧ ∀ x,
      f x = maxAffineEval Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a b x

/-- Definitional unfolding of `IsMonoConvexPWL`. -/
theorem isMonoConvexPWL_def (f : ℝ → ℝ) :
    IsMonoConvexPWL f = ((∀ x, 0 ≤ f x) ∧ ∃ (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ),
      (∀ k, 0 ≤ a k) ∧ ∀ x,
        f x = maxAffineEval Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a b x) := by
  unfold IsMonoConvexPWL; rfl

/-- Characterization of `IsMonoConvexPWL` as nonnegativity together with a finite
nonnegative-slope max-affine representation. -/
theorem isMonoConvexPWL_iff {f : ℝ → ℝ} :
    IsMonoConvexPWL f ↔ (∀ x, 0 ≤ f x) ∧ ∃ (n : ℕ) (hn : 0 < n) (a b : Fin n → ℝ),
      (∀ k, 0 ≤ a k) ∧ ∀ x,
        f x = maxAffineEval Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a b x :=
  Iff.rfl

/-- Pointwise nonnegativity of an `IsMonoConvexPWL` function. -/
theorem IsMonoConvexPWL.nonneg {f : ℝ → ℝ} (hf : IsMonoConvexPWL f) (x : ℝ) : 0 ≤ f x := hf.1 x

/-- Monotonicity of an `IsMonoConvexPWL` function. -/
theorem IsMonoConvexPWL.monotone {f : ℝ → ℝ} (hf : IsMonoConvexPWL f) : Monotone f := by
  obtain ⟨_, n, hn, a, b, ha, hfeq⟩ := hf
  rw [funext hfeq]; exact monotone_maxAffineEval _ _ a b fun k _ ↦ ha k

/-- Global convexity of an `IsMonoConvexPWL` function on `ℝ`. -/
theorem IsMonoConvexPWL.convexOn {f : ℝ → ℝ} (hf : IsMonoConvexPWL f) : ConvexOn ℝ Set.univ f := by
  obtain ⟨_, n, hn, a, b, _, hfeq⟩ := hf
  rw [funext hfeq]; exact convexOn_maxAffineEval _ _ a b

/-- Continuity of an `IsMonoConvexPWL` function on `ℝ`. -/
theorem IsMonoConvexPWL.continuous {f : ℝ → ℝ} (hf : IsMonoConvexPWL f) : Continuous f :=
  continuousOn_univ.mp (hf.convexOn.continuousOn isOpen_univ)

private lemma isMonoConvexPWL_of_equiv {ι : Type*} {n : ℕ} (hn : 0 < n) (e : Fin n ≃ ι)
    {f : ℝ → ℝ} (hnn : ∀ x, 0 ≤ f x) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hle : ∀ x i, a i * x + b i ≤ f x) (heq : ∀ x, ∃ i, f x = a i * x + b i) :
    IsMonoConvexPWL f := by
  refine ⟨hnn, n, hn, fun k ↦ a (e k), fun k ↦ b (e k), fun k ↦ ha (e k), fun x ↦ ?_⟩
  refine le_antisymm ?_ (maxAffineEval_le_iff.mpr fun k _ ↦ hle x (e k))
  obtain ⟨i, hi⟩ := heq x; rw [hi]
  simpa only [Equiv.apply_symm_apply] using le_maxAffineEval_of_mem
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun k ↦ a (e k)) (fun k ↦ b (e k)) x
    (Finset.mem_univ (e.symm i))

/-- Every nonnegative constant function `x ↦ c` (`0 ≤ c`) belongs to `IsMonoConvexPWL`. -/
theorem isMonoConvexPWL_const {c : ℝ} (hc : 0 ≤ c) : IsMonoConvexPWL (fun _ ↦ c) :=
  isMonoConvexPWL_of_equiv Nat.zero_lt_one (Equiv.refl (Fin 1)) (fun _ ↦ hc)
    (fun _ ↦ 0) (fun _ ↦ c) (fun _ ↦ le_rfl) (fun _ _ ↦ by simp) (fun _ ↦ ⟨0, by simp⟩)

/-- The identically zero function `0 : ℝ → ℝ` belongs to `IsMonoConvexPWL`. -/
theorem isMonoConvexPWL_zero : IsMonoConvexPWL 0 := isMonoConvexPWL_const le_rfl

/-- Pointwise addition preserves `IsMonoConvexPWL`. -/
theorem IsMonoConvexPWL.add {f g : ℝ → ℝ} (hf : IsMonoConvexPWL f) (hg : IsMonoConvexPWL g) :
    IsMonoConvexPWL (fun x ↦ f x + g x) := by
  obtain ⟨hf0, n, hn, a₁, b₁, ha₁, hfeq⟩ := hf
  obtain ⟨hg0, m, hm, a₂, b₂, ha₂, hgeq⟩ := hg
  refine isMonoConvexPWL_of_equiv (Nat.mul_pos hn hm) finProdFinEquiv.symm
    (fun x ↦ add_nonneg (hf0 x) (hg0 x)) (fun p ↦ a₁ p.1 + a₂ p.2) (fun p ↦ b₁ p.1 + b₂ p.2)
    (fun p ↦ add_nonneg (ha₁ p.1) (ha₂ p.2)) (fun x p ↦ ?_) (fun x ↦ ?_)
  · linarith [hfeq x, hgeq x,
      le_maxAffineEval_of_mem (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a₁ b₁ x
        (Finset.mem_univ p.1),
      le_maxAffineEval_of_mem (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) a₂ b₂ x
        (Finset.mem_univ p.2)]
  · obtain ⟨i, _, hi⟩ := exists_maxAffineEval_eq Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a₁ b₁ x
    obtain ⟨j, _, hj⟩ := exists_maxAffineEval_eq Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) a₂ b₂ x
    exact ⟨(i, j), by rw [hfeq x, hgeq x, hi, hj]; ring⟩

/-- Nonnegative scalar multiplication preserves `IsMonoConvexPWL`. -/
theorem IsMonoConvexPWL.smul_nonneg {f : ℝ → ℝ} (hf : IsMonoConvexPWL f) {c : ℝ} (hc : 0 ≤ c) :
    IsMonoConvexPWL (fun x ↦ c * f x) := by
  obtain ⟨hf0, n, hn, a, b, ha, hfeq⟩ := hf
  refine isMonoConvexPWL_of_equiv hn (Equiv.refl (Fin n))
    (fun x ↦ mul_nonneg hc (hf0 x)) (fun k ↦ c * a k) (fun k ↦ c * b k)
    (fun k ↦ mul_nonneg hc (ha k)) (fun x k ↦ ?_) (fun x ↦ ?_)
  · have hk : a k * x + b k ≤ f x := by
      rw [hfeq x]; exact le_maxAffineEval_of_mem _ a b x (Finset.mem_univ k)
    calc c * a k * x + c * b k = c * (a k * x + b k) := by ring
      _ ≤ c * f x := mul_le_mul_of_nonneg_left hk hc
  · obtain ⟨k, _, hk⟩ := exists_maxAffineEval_eq Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a b x
    exact ⟨k, by rw [hfeq x, hk]; ring⟩

/-- Pointwise binary maximum preserves `IsMonoConvexPWL`. -/
theorem IsMonoConvexPWL.max {f g : ℝ → ℝ} (hf : IsMonoConvexPWL f) (hg : IsMonoConvexPWL g) :
    IsMonoConvexPWL (fun x ↦ max (f x) (g x)) := by
  obtain ⟨hf0, n, hn, a₁, b₁, ha₁, hfeq⟩ := hf
  obtain ⟨_, m, hm, a₂, b₂, ha₂, hgeq⟩ := hg
  refine isMonoConvexPWL_of_equiv (Nat.add_pos_left hn m) finSumFinEquiv.symm
    (fun x ↦ (hf0 x).trans (le_max_left _ _)) (Sum.elim a₁ a₂) (Sum.elim b₁ b₂)
    (fun s ↦ Sum.casesOn s ha₁ ha₂) (fun x s ↦ ?_) (fun x ↦ ?_)
  · cases s with
    | inl i =>
      refine le_trans ?_ (le_max_left (f x) (g x))
      rw [hfeq x]; exact le_maxAffineEval_of_mem _ a₁ b₁ x (Finset.mem_univ i)
    | inr j =>
      refine le_trans ?_ (le_max_right (f x) (g x))
      rw [hgeq x]; exact le_maxAffineEval_of_mem _ a₂ b₂ x (Finset.mem_univ j)
  · rcases le_total (f x) (g x) with hfg | hgf
    · obtain ⟨j, _, hj⟩ := exists_maxAffineEval_eq Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) a₂ b₂ x
      exact ⟨Sum.inr j, by rw [max_eq_right hfg, hgeq x, hj]; rfl⟩
    · obtain ⟨i, _, hi⟩ := exists_maxAffineEval_eq Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a₁ b₁ x
      exact ⟨Sum.inl i, by rw [max_eq_left hgf, hfeq x, hi]; rfl⟩

/-- Every nonnegative-slope hinge function `x ↦ max (a * x + d) 0` (`0 ≤ a`) belongs to
`IsMonoConvexPWL`. -/
theorem isMonoConvexPWL_hinge (a d : ℝ) (ha : 0 ≤ a) :
    IsMonoConvexPWL (fun x ↦ max (a * x + d) 0) := by
  refine isMonoConvexPWL_of_equiv Nat.zero_lt_two (Equiv.refl (Fin 2))
    (fun _ ↦ le_max_right _ _) ![a, 0] ![d, 0]
    (fun k ↦ by fin_cases k <;> simp [ha]) (fun _ k ↦ by fin_cases k <;> simp) (fun x ↦ ?_)
  rcases le_total (a * x + d) 0 with hle | hge
  · exact ⟨1, by simp [max_eq_right hle]⟩
  · exact ⟨0, by simp [max_eq_left hge]⟩

/-- Precomposing an `IsMonoConvexPWL` function with an affine map `x ↦ c * x + d` of nonnegative
slope `0 ≤ c` preserves `IsMonoConvexPWL`. -/
theorem IsMonoConvexPWL.comp_affine {f : ℝ → ℝ} (hf : IsMonoConvexPWL f) {c : ℝ} (hc : 0 ≤ c)
    (d : ℝ) : IsMonoConvexPWL (fun x ↦ f (c * x + d)) := by
  obtain ⟨hf0, n, hn, a, b, ha, hfeq⟩ := hf
  refine isMonoConvexPWL_of_equiv hn (Equiv.refl (Fin n))
    (fun x ↦ hf0 (c * x + d)) (fun k ↦ a k * c) (fun k ↦ a k * d + b k)
    (fun k ↦ mul_nonneg (ha k) hc) (fun x k ↦ ?_) (fun x ↦ ?_)
  · have hk : a k * (c * x + d) + b k ≤ f (c * x + d) := by
      rw [hfeq (c * x + d)]; exact le_maxAffineEval_of_mem _ a b (c * x + d) (Finset.mem_univ k)
    linarith
  · obtain ⟨k, _, hk⟩ := exists_maxAffineEval_eq Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a b (c * x + d)
    exact ⟨k, by rw [hfeq (c * x + d), hk]; ring⟩

/-- Composition `g ∘ f` of two `IsMonoConvexPWL` functions belongs to `IsMonoConvexPWL`. -/
theorem IsMonoConvexPWL.comp {g f : ℝ → ℝ} (hg : IsMonoConvexPWL g) (hf : IsMonoConvexPWL f) :
    IsMonoConvexPWL (g ∘ f) := by
  obtain ⟨hg0, n, hn, a₁, b₁, ha₁, hgeq⟩ := hg
  obtain ⟨_, m, hm, a₂, b₂, ha₂, hfeq⟩ := hf
  refine isMonoConvexPWL_of_equiv (Nat.mul_pos hn hm) finProdFinEquiv.symm
    (fun x ↦ hg0 (f x)) (fun p ↦ a₁ p.1 * a₂ p.2) (fun p ↦ a₁ p.1 * b₂ p.2 + b₁ p.1)
    (fun p ↦ mul_nonneg (ha₁ p.1) (ha₂ p.2)) (fun x p ↦ ?_) (fun x ↦ ?_)
  · have hf_le : a₂ p.2 * x + b₂ p.2 ≤ f x := by
      rw [hfeq x]; exact le_maxAffineEval_of_mem _ a₂ b₂ x (Finset.mem_univ p.2)
    have hg_le : a₁ p.1 * f x + b₁ p.1 ≤ g (f x) := by
      rw [hgeq (f x)]; exact le_maxAffineEval_of_mem _ a₁ b₁ (f x) (Finset.mem_univ p.1)
    calc a₁ p.1 * a₂ p.2 * x + (a₁ p.1 * b₂ p.2 + b₁ p.1)
        = a₁ p.1 * (a₂ p.2 * x + b₂ p.2) + b₁ p.1 := by ring
      _ ≤ a₁ p.1 * f x + b₁ p.1 :=
          add_le_add_left (mul_le_mul_of_nonneg_left hf_le (ha₁ p.1)) (b₁ p.1)
      _ ≤ (g ∘ f) x := hg_le
  · obtain ⟨i, _, hi⟩ := exists_maxAffineEval_eq Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a₁ b₁ (f x)
    obtain ⟨j, _, hj⟩ := exists_maxAffineEval_eq Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) a₂ b₂ x
    exact ⟨(i, j), by rw [Function.comp_apply, hgeq (f x), hi, hfeq x, hj]; ring⟩

/-- Any finite sum of `IsMonoConvexPWL` functions belongs to `IsMonoConvexPWL`. -/
theorem isMonoConvexPWL_finset_sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsMonoConvexPWL (f i)) : IsMonoConvexPWL (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isMonoConvexPWL_const (le_refl (0 : ℝ))
  | insert a s has ih =>
    simpa only [Finset.sum_insert has] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Convex lower envelope meet and greatest convex minorant theorem -/

/-- Pointwise evaluation at `x` of the convex lower envelope of `min f₁ f₂`, defined as the
supremum of all common real affine minorants of `f₁` and `f₂`. -/
noncomputable def convexLowerMeet (f₁ f₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ a b : ℝ, (∀ y : ℝ, a * y + b ≤ min (f₁ y) (f₂ y)) ∧ r = a * x + b}

/-- Unapplied definitional unfolding of `convexLowerMeet`. -/
theorem convexLowerMeet_def (f₁ f₂ : ℝ → ℝ) :
    convexLowerMeet f₁ f₂ = fun x ↦
      sSup {r : ℝ | ∃ a b : ℝ, (∀ y : ℝ, a * y + b ≤ min (f₁ y) (f₂ y)) ∧ r = a * x + b} := by
  ext x; unfold convexLowerMeet; rfl

/-- Pointwise definitional unfolding of `convexLowerMeet`. -/
theorem convexLowerMeet_apply (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    convexLowerMeet f₁ f₂ x =
      sSup {r : ℝ | ∃ a b : ℝ, (∀ y : ℝ, a * y + b ≤ min (f₁ y) (f₂ y)) ∧ r = a * x + b} := by
  unfold convexLowerMeet; rfl

private lemma bddAbove_minorantSet (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    BddAbove {r : ℝ | ∃ a b : ℝ, (∀ y : ℝ, a * y + b ≤ min (f₁ y) (f₂ y)) ∧ r = a * x + b} :=
  ⟨min (f₁ x) (f₂ x), fun _ ⟨_, _, hab, hr⟩ ↦ hr ▸ hab x⟩

private lemma zero_mem_minorantSet {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (x : ℝ) :
    (0 : ℝ) ∈ {r : ℝ | ∃ a b : ℝ, (∀ y : ℝ, a * y + b ≤ min (f₁ y) (f₂ y)) ∧ r = a * x + b} :=
  ⟨0, 0, fun y ↦ by simp [hf₁ y, hf₂ y], by ring⟩

/-- Every common affine minorant `y ↦ a * y + b` of `f₁` and `f₂` minorizes `convexLowerMeet f₁ f₂`.
-/
theorem le_convexLowerMeet_of_affine_minorant {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hab : ∀ y : ℝ, a * y + b ≤ min (f₁ y) (f₂ y)) (x : ℝ) :
    a * x + b ≤ convexLowerMeet f₁ f₂ x :=
  le_csSup (bddAbove_minorantSet f₁ f₂ x) ⟨a, b, hab, rfl⟩

/-- Nonnegativity of `convexLowerMeet f₁ f₂` for nonnegative `f₁, f₂`. -/
theorem convexLowerMeet_nonneg {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (x : ℝ) : 0 ≤ convexLowerMeet f₁ f₂ x :=
  le_csSup (bddAbove_minorantSet f₁ f₂ x) (zero_mem_minorantSet hf₁ hf₂ x)

/-- `convexLowerMeet f₁ f₂` minorizes `min (f₁ x) (f₂ x)` pointwise for nonnegative `f₁, f₂`. -/
theorem convexLowerMeet_le_min {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (x : ℝ) : convexLowerMeet f₁ f₂ x ≤ min (f₁ x) (f₂ x) :=
  csSup_le ⟨0, zero_mem_minorantSet hf₁ hf₂ x⟩ fun _ ⟨_, _, hab, hr⟩ ↦ hr ▸ hab x

/-- `convexLowerMeet f₁ f₂` minorizes `f₁` pointwise for nonnegative `f₁, f₂`. -/
theorem convexLowerMeet_le_left {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (x : ℝ) : convexLowerMeet f₁ f₂ x ≤ f₁ x :=
  (convexLowerMeet_le_min hf₁ hf₂ x).trans (min_le_left _ _)

/-- `convexLowerMeet f₁ f₂` minorizes `f₂` pointwise for nonnegative `f₁, f₂`. -/
theorem convexLowerMeet_le_right {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (x : ℝ) : convexLowerMeet f₁ f₂ x ≤ f₂ x :=
  (convexLowerMeet_le_min hf₁ hf₂ x).trans (min_le_right _ _)

/-- Symmetry of the convex lower envelope meet `convexLowerMeet`. -/
theorem convexLowerMeet_comm (f₁ f₂ : ℝ → ℝ) : convexLowerMeet f₁ f₂ = convexLowerMeet f₂ f₁ := by
  funext x; simp only [convexLowerMeet_apply, min_comm]

/-- For nonnegative `f₁, f₂`, `convexLowerMeet f₁ f₂` is globally convex on `ℝ`. -/
theorem convexOn_convexLowerMeet {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y) :
    ConvexOn ℝ Set.univ (convexLowerMeet f₁ f₂) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ u v hu hv huv ↦ ?_⟩
  refine csSup_le ⟨0, zero_mem_minorantSet hf₁ hf₂ (u • x₁ + v • x₂)⟩ ?_
  rintro r ⟨a, b, hab, rfl⟩
  have hlin : a * (u • x₁ + v • x₂) + b = u * (a * x₁ + b) + v * (a * x₂ + b) := by
    simp only [smul_eq_mul]
    calc a * (u * x₁ + v * x₂) + b = a * (u * x₁ + v * x₂) + (u + v) * b := by rw [huv, one_mul]
      _ = u * (a * x₁ + b) + v * (a * x₂ + b) := by ring
  rw [hlin]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_convexLowerMeet_of_affine_minorant hab x₁) hu)
    (mul_le_mul_of_nonneg_left (le_convexLowerMeet_of_affine_minorant hab x₂) hv)

/-- If `f₁, f₂` are nonnegative and `f₁` is monotone, then `convexLowerMeet f₁ f₂` is monotone. -/
theorem monotone_convexLowerMeet {f₁ f₂ : ℝ → ℝ} (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (hm : Monotone f₁) : Monotone (convexLowerMeet f₁ f₂) := by
  intro x₁ x₂ hx
  refine csSup_le ⟨0, zero_mem_minorantSet hf₁ hf₂ x₁⟩ ?_
  rintro r ⟨a, b, hab, rfl⟩
  have ha : 0 ≤ a := by
    by_contra! ha_neg
    let y : ℝ := min (-1) ((f₁ 0 + 1 - b) / a)
    have hfy : f₁ y ≤ f₁ 0 := hm ((min_le_left _ _).trans (by norm_num))
    have hmul : a * ((f₁ 0 + 1 - b) / a) ≤ a * y :=
      mul_le_mul_of_nonpos_left (min_le_right _ _) ha_neg.le
    rw [mul_div_cancel₀ _ ha_neg.ne] at hmul
    linarith [(hab y).trans (min_le_left _ _)]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hx ha) b).trans
    (le_convexLowerMeet_of_affine_minorant hab x₂)

private lemma exists_affine_minorant_eq_of_convexOn {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h)
    (x₀ : ℝ) : ∃ a b : ℝ, (∀ y : ℝ, a * y + b ≤ h y) ∧ a * x₀ + b = h x₀ := by
  let S : Set ℝ := {q : ℝ | ∃ y < x₀, q = (h y - h x₀) / (y - x₀)}
  have hSne : S.Nonempty := ⟨(h (x₀ - 1) - h x₀) / (x₀ - 1 - x₀), x₀ - 1, by linarith, rfl⟩
  have hsec : ∀ {y z : ℝ}, y < x₀ → x₀ < z →
      (h y - h x₀) / (y - x₀) ≤ (h z - h x₀) / (z - x₀) := fun hy hz ↦
    hh.secant_mono trivial trivial trivial hy.ne hz.ne' (hy.trans hz).le
  have hSbdd : BddAbove S := ⟨(h (x₀ + 1) - h x₀) / (x₀ + 1 - x₀),
    fun _ ⟨_, hy, hq⟩ ↦ hq ▸ hsec hy (by linarith)⟩
  let s : ℝ := sSup S
  refine ⟨s, h x₀ - s * x₀, fun y ↦ ?_, by ring⟩
  rcases lt_trichotomy y x₀ with hy | rfl | hz
  · have hneg : y - x₀ < 0 := sub_neg.mpr hy
    have hmul := mul_le_mul_of_nonpos_right (le_csSup hSbdd ⟨y, hy, rfl⟩) hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at hmul; linarith
  · linarith
  · have hpos : 0 < y - x₀ := sub_pos.mpr hz
    have hmul := mul_le_mul_of_nonneg_right (csSup_le hSne fun _ ⟨_, hw, hq⟩ ↦ hq ▸ hsec hw hz)
      hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

/-- Greatest convex minorant universal property: any globally convex function `h : ℝ → ℝ`
minorizing both `f₁` and `f₂` minorizes `convexLowerMeet f₁ f₂` pointwise. -/
theorem le_convexLowerMeet_of_convexOn {f₁ f₂ h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h)
    (h₁ : ∀ y, h y ≤ f₁ y) (h₂ : ∀ y, h y ≤ f₂ y) (x : ℝ) :
    h x ≤ convexLowerMeet f₁ f₂ x := by
  obtain ⟨a, b, hab, hx⟩ := exists_affine_minorant_eq_of_convexOn hh x
  rw [← hx]
  exact le_convexLowerMeet_of_affine_minorant (fun y ↦ (hab y).trans (le_min (h₁ y) (h₂ y))) x

/-- Idempotence of `convexLowerMeet` on nonnegative globally convex functions. -/
theorem convexLowerMeet_self {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hnn : ∀ y, 0 ≤ f y) :
    convexLowerMeet f f = f :=
  funext fun x ↦ le_antisymm (convexLowerMeet_le_left hnn hnn x)
    (le_convexLowerMeet_of_convexOn hf (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) x)

/-- Pointwise monotonicity of `convexLowerMeet` in both function arguments. -/
theorem convexLowerMeet_mono {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y)
    (h₁ : ∀ y, f₁ y ≤ g₁ y) (h₂ : ∀ y, f₂ y ≤ g₂ y) (x : ℝ) :
    convexLowerMeet f₁ f₂ x ≤ convexLowerMeet g₁ g₂ x :=
  le_convexLowerMeet_of_convexOn (convexOn_convexLowerMeet hf₁ hf₂)
    (fun y ↦ (convexLowerMeet_le_left hf₁ hf₂ y).trans (h₁ y))
    (fun y ↦ (convexLowerMeet_le_right hf₁ hf₂ y).trans (h₂ y)) x

/-! ### Bundled nonnegative convex functions as a meet-semilattice -/

/-- Bundled nonnegative globally convex real-valued function on `ℝ`, equipped with the pointwise
partial order and greatest convex minorant meet operation `convexLowerMeet`. -/
@[ext]
structure NonnegConvexFun where
  /-- Underlying real-valued function on `ℝ`. -/
  toFun : ℝ → ℝ
  /-- Global convexity of `toFun` on `Set.univ`. -/
  convexOn' : ConvexOn ℝ Set.univ toFun
  /-- Pointwise nonnegativity of `toFun` on `ℝ`. -/
  nonneg' : ∀ x : ℝ, 0 ≤ toFun x

/-- Coercion of `NonnegConvexFun` to `ℝ → ℝ`. -/
instance instCoeFunNonnegConvexFun : CoeFun NonnegConvexFun (fun _ ↦ ℝ → ℝ) where
  coe := NonnegConvexFun.toFun

/-- Global convexity of a bundled `NonnegConvexFun`. -/
theorem NonnegConvexFun.convexOn (f : NonnegConvexFun) : ConvexOn ℝ Set.univ f := f.convexOn'

/-- Pointwise nonnegativity of a bundled `NonnegConvexFun`. -/
theorem NonnegConvexFun.nonneg (f : NonnegConvexFun) (x : ℝ) : 0 ≤ f x := f.nonneg' x

@[simp]
theorem NonnegConvexFun.mk_apply (f : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ f) (hn : ∀ x, 0 ≤ f x)
    (x : ℝ) : (NonnegConvexFun.mk f hc hn : ℝ → ℝ) x = f x := by rfl

/-- Pointwise partial order on `NonnegConvexFun`. -/
instance instPartialOrderNonnegConvexFun : PartialOrder NonnegConvexFun where
  le f g := ∀ x : ℝ, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := NonnegConvexFun.ext (funext fun x ↦ le_antisymm (hfg x) (hgf x))

/-- Pointwise characterization of the order on `NonnegConvexFun`. -/
theorem NonnegConvexFun.le_iff {f g : NonnegConvexFun} : f ≤ g ↔ ∀ x : ℝ, f x ≤ g x := Iff.rfl

/-- Meet-semilattice structure on `NonnegConvexFun` induced by `convexLowerMeet`. -/
noncomputable instance instSemilatticeInfNonnegConvexFun : SemilatticeInf NonnegConvexFun where
  inf f g :=
    { toFun := convexLowerMeet f g
      convexOn' := convexOn_convexLowerMeet f.nonneg' g.nonneg'
      nonneg' := convexLowerMeet_nonneg f.nonneg' g.nonneg' }
  inf_le_left f g x := convexLowerMeet_le_left f.nonneg' g.nonneg' x
  inf_le_right f g x := convexLowerMeet_le_right f.nonneg' g.nonneg' x
  le_inf f _ _ hfg hfh x := le_convexLowerMeet_of_convexOn f.convexOn' hfg hfh x

@[simp, grind =]
theorem NonnegConvexFun.coe_inf (f g : NonnegConvexFun) :
    ((f ⊓ g : NonnegConvexFun) : ℝ → ℝ) = convexLowerMeet f g := by rfl

/-- Pointwise evaluation of the meet `f ⊓ g` in `NonnegConvexFun`. -/
theorem NonnegConvexFun.inf_apply (f g : NonnegConvexFun) (x : ℝ) :
    (f ⊓ g : NonnegConvexFun) x = convexLowerMeet f g x := by rfl

/-! ### Interior affine-piece rigidity and non-convexity of the pointwise minimum -/

/-- If `f₁` agrees with an affine function `x ↦ a * x + b` on `[u, v]` and `convexLowerMeet f₁ f₂`
touches `f₁` at an interior point `x₀ ∈ (u, v)`, then `convexLowerMeet f₁ f₂` coincides with
`x ↦ a * x + b` across the entire closed interval `[u, v]`. -/
theorem convexLowerMeet_eq_affine_on_Icc_of_touch {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ y, 0 ≤ f₁ y) (hf₂ : ∀ y, 0 ≤ f₂ y) {u x₀ v a b : ℝ} (hu : u < x₀) (hv : x₀ < v)
    (haff : ∀ x ∈ Set.Icc u v, f₁ x = a * x + b)
    (htouch : convexLowerMeet f₁ f₂ x₀ = f₁ x₀) :
    ∀ x ∈ Set.Icc u v, convexLowerMeet f₁ f₂ x = a * x + b := by
  let g := convexLowerMeet f₁ f₂
  have hg : ConvexOn ℝ Set.univ g := convexOn_convexLowerMeet hf₁ hf₂
  have hg_le : ∀ x ∈ Set.Icc u v, g x ≤ a * x + b := fun x hx ↦
    (convexLowerMeet_le_left hf₁ hf₂ x).trans (haff x hx).le
  have hg_x₀ : g x₀ = a * x₀ + b := htouch.trans (haff x₀ ⟨hu.le, hv.le⟩)
  have huv : u ≤ v := (hu.trans hv).le
  intro x hx; apply le_antisymm (hg_le x hx)
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · nlinarith [hg.secant_mono_aux1 trivial trivial hlt hv, hg_le v ⟨huv, le_rfl⟩]
  · exact hg_x₀.ge
  · nlinarith [hg.secant_mono_aux1 trivial trivial hu hgt, hg_le u ⟨le_rfl, huv⟩]

/-- Explicit piecewise-linear witness pair `f₁ x = max (2 * x) 0` and `f₂ x = max x 1`: both belong
to `IsMonoConvexPWL`, their pointwise minimum fails convexity on `ℝ`, and their convex lower
envelope `convexLowerMeet f₁ f₂` equals `x ↦ max x 0` identically on `ℝ`. -/
theorem not_convexOn_min_and_convexLowerMeet_eq :
    IsMonoConvexPWL (fun x : ℝ ↦ max (2 * x) 0) ∧
    IsMonoConvexPWL (fun x : ℝ ↦ max x 1) ∧
    ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ min (max (2 * x) 0) (max x 1)) ∧
    convexLowerMeet (fun x : ℝ ↦ max (2 * x) 0) (fun x : ℝ ↦ max x 1) = fun x : ℝ ↦ max x 0 := by
  have hf₁ : IsMonoConvexPWL (fun x : ℝ ↦ max (2 * x) 0) := by
    simpa only [add_zero] using isMonoConvexPWL_hinge 2 0 (by norm_num)
  have hhinge1 : IsMonoConvexPWL (fun x : ℝ ↦ max x 0) := by
    simpa only [one_mul, add_zero] using isMonoConvexPWL_hinge 1 0 zero_le_one
  have hf₂ : IsMonoConvexPWL (fun x : ℝ ↦ max x 1) := by
    have hmax := hhinge1.max (isMonoConvexPWL_const zero_le_one)
    have heq : (fun x : ℝ ↦ max (max x 0) 1) = fun x ↦ max x 1 :=
      funext fun x ↦ by rw [max_assoc, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    rwa [heq] at hmax
  refine ⟨hf₁, hf₂, fun hconv ↦ ?_, funext fun x ↦ le_antisymm ?_ ?_⟩
  · have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    norm_num [smul_eq_mul] at hmid
  · let g := convexLowerMeet (fun y : ℝ ↦ max (2 * y) 0) (fun y : ℝ ↦ max y 1)
    have hg_conv : ConvexOn ℝ Set.univ g := convexOn_convexLowerMeet hf₁.nonneg hf₂.nonneg
    have hg_le₁ := convexLowerMeet_le_left hf₁.nonneg hf₂.nonneg
    have hg_le₂ := convexLowerMeet_le_right hf₁.nonneg hf₂.nonneg
    rcases le_or_gt x 0 with hx0 | hx0
    · exact (hg_le₁ x).trans ((max_eq_right (by linarith)).le.trans (le_max_right x 0))
    · rcases le_or_gt 1 x with hx1 | hx1
      · exact (hg_le₂ x).trans ((max_eq_left hx1).le.trans (le_max_left x 0))
      · have hcomb : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by simp [smul_eq_mul]
        have hcv := hg_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (by linarith : 0 ≤ 1 - x) hx0.le (by ring)
        rw [hcomb] at hcv; simp only [smul_eq_mul] at hcv
        have hg0 : g 0 ≤ 0 := by simpa using hg_le₁ 0
        have hg1 : g 1 ≤ 1 := by simpa using hg_le₂ 1
        have hgx : g x ≤ x := by
          nlinarith [convexLowerMeet_nonneg hf₁.nonneg hf₂.nonneg 0]
        exact hgx.trans (le_max_left x 0)
  · refine le_convexLowerMeet_of_convexOn hhinge1.convexOn (fun y ↦ ?_) (fun y ↦ ?_) x
    · rcases le_total y 0 with hy | hy
      · simp [max_eq_right hy]
      · exact max_le_max (by linarith) le_rfl
    · exact max_le_max le_rfl zero_le_one

end Optimization
