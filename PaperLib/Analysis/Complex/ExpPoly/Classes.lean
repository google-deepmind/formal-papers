module

public import PaperLib.Analysis.Complex.ExpPoly.Differential

/-!
# Complex Exponential Polynomials: Duality Classes and Ray Differential Subalgebra

This module defines the simple, dual, commensurable-frequency, and strongly dual classes of
complex exponential polynomials (`Complex.IsSimpleExpPoly`, `Complex.AreDualExpPoly`,
`Complex.HasCommensurableExpFreqs`, `Complex.AreStronglyDualExpPoly`) together with the ray
differential subalgebra `Complex.expRaySubalgebra`. It proves symmetry, derivative closure, the
explicit polynomial-in-exponential characterization of strong duality, product commensurability,
and the characterization of nowhere-vanishing elements of `Complex.expRaySubalgebra`.

## Main declarations

* `Complex.IsSimpleExpPoly`, `Complex.AreDualExpPoly`, `Complex.HasCommensurableExpFreqs`,
  `Complex.AreStronglyDualExpPoly`: exponential polynomial ray and commensurability predicates with
  `_def` and `@[simp, grind =] _iff` APIs, symmetry, and derivative preservation.
* `Complex.areStronglyDualExpPoly_iff_exists_sum_pow`: characterization of strong duality as
  nested expansions in powers of `Complex.exp (w₀ * z ^ q)` and `Complex.exp (-w₀ * z ^ q)`.
* `Complex.hasCommensurableExpFreqs_sub_mul_sub_of_areStronglyDualExpPoly`,
  `Complex.hasCommensurableExpFreqs_iterate_deriv_mul_of_areStronglyDualExpPoly`:
  commensurability of `(f - F₀) * (g - G₀)` and `deriv^[k] f * deriv^[ℓ] g` for strongly dual
  pairs.
* `Complex.expRaySubalgebra`: the `ℂ`-subalgebra `S_q(θ)` of `ℂ → ℂ`, closed under `deriv`,
  containing `Exp_{q - 1}`, and having zero-free elements of the form
  `Complex.exp (w * z ^ q + p.eval z)` with reciprocal in `Complex.expRaySubalgebra q (θ + π)`.

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Polynomial Real Set

namespace Complex

private lemma exp_real_add_pi_mul_I (θ : ℝ) :
    Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma exp_real_add_two_pi_mul_I (θ : ℝ) :
    Complex.exp (((θ + Real.pi + Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [exp_real_add_pi_mul_I, exp_real_add_pi_mul_I, neg_neg]

/-! ### Simple, Dual, Commensurable, and Strongly Dual Classes -/

/-- A complex exponential polynomial `f` is *simple* if `1 ≤ exactExpOrder f` and all top-order
frequencies `w ∈ expFreqSet (exactExpOrder f) f` lie on a single open ray
`{r * exp (θ * I) | r > 0}`. -/
def IsSimpleExpPoly (f : ℂ → ℂ) : Prop :=
  IsExpPoly f ∧ 1 ≤ exactExpOrder f ∧
    ∃ θ : ℝ, ∀ w ∈ expFreqSet (exactExpOrder f) f,
      ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Definitional expansion of `Complex.IsSimpleExpPoly`. -/
theorem isSimpleExpPoly_def (f : ℂ → ℂ) :
    IsSimpleExpPoly f ↔ IsExpPoly f ∧ 1 ≤ exactExpOrder f ∧
      ∃ θ : ℝ, ∀ w ∈ expFreqSet (exactExpOrder f) f,
        ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- Simplifier characterization of `Complex.IsSimpleExpPoly`. -/
@[simp, grind =]
theorem isSimpleExpPoly_iff (f : ℂ → ℂ) :
    IsSimpleExpPoly f ↔ IsExpPoly f ∧ 1 ≤ exactExpOrder f ∧
      ∃ θ : ℝ, ∀ w ∈ expFreqSet (exactExpOrder f) f,
        ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- Every simple exponential polynomial satisfies `IsExpPoly`. -/
theorem IsSimpleExpPoly.isExpPoly {f : ℂ → ℂ} (hf : IsSimpleExpPoly f) : IsExpPoly f :=
  (isSimpleExpPoly_def f).mp hf |>.1

/-- Every simple exponential polynomial has exact order at least `1`. -/
theorem IsSimpleExpPoly.one_le_exactExpOrder {f : ℂ → ℂ} (hf : IsSimpleExpPoly f) :
    1 ≤ exactExpOrder f :=
  (isSimpleExpPoly_def f).mp hf |>.2.1

/-- Simplicity is preserved by complex differentiation. -/
theorem IsSimpleExpPoly.deriv {f : ℂ → ℂ} (hf : IsSimpleExpPoly f) :
    IsSimpleExpPoly (deriv f) := by
  obtain ⟨hf_ep, hq, θ, hθ⟩ := (isSimpleExpPoly_def f).mp hf
  refine (isSimpleExpPoly_def (_root_.deriv f)).mpr ⟨hf_ep.deriv, ?_, θ, fun w hw ↦ ?_⟩
  · rwa [exactExpOrder_deriv_eq hf_ep]
  · rw [exactExpOrder_deriv_eq hf_ep, expFreqSet_deriv hq (isExpPolyOfOrderLe_exactExpOrder hf_ep)]
      at hw
    exact hθ w hw

/-- Two complex exponential polynomials `f` and `g` are *dual* if they share the same exact order
`q ≥ 1` and there exists `θ : ℝ` such that `expFreqSet q f` lies on the open ray `θ` while
`expFreqSet q g` lies on the opposite open ray `θ + π`. -/
def AreDualExpPoly (f g : ℂ → ℂ) : Prop :=
  IsExpPoly f ∧ IsExpPoly g ∧ 1 ≤ exactExpOrder f ∧ exactExpOrder f = exactExpOrder g ∧
    ∃ θ : ℝ,
      (∀ w ∈ expFreqSet (exactExpOrder f) f,
        ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∧
      (∀ lam ∈ expFreqSet (exactExpOrder g) g,
        ∃ r : ℝ, 0 < r ∧ lam = (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I))

/-- Definitional expansion of `Complex.AreDualExpPoly`. -/
theorem areDualExpPoly_def (f g : ℂ → ℂ) :
    AreDualExpPoly f g ↔
      IsExpPoly f ∧ IsExpPoly g ∧ 1 ≤ exactExpOrder f ∧ exactExpOrder f = exactExpOrder g ∧
        ∃ θ : ℝ,
          (∀ w ∈ expFreqSet (exactExpOrder f) f,
            ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∧
          (∀ lam ∈ expFreqSet (exactExpOrder g) g,
            ∃ r : ℝ, 0 < r ∧ lam = (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)) :=
  Iff.rfl

/-- Simplifier characterization of `Complex.AreDualExpPoly`. -/
@[simp, grind =]
theorem areDualExpPoly_iff (f g : ℂ → ℂ) :
    AreDualExpPoly f g ↔
      IsExpPoly f ∧ IsExpPoly g ∧ 1 ≤ exactExpOrder f ∧ exactExpOrder f = exactExpOrder g ∧
        ∃ θ : ℝ,
          (∀ w ∈ expFreqSet (exactExpOrder f) f,
            ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∧
          (∀ lam ∈ expFreqSet (exactExpOrder g) g,
            ∃ r : ℝ, 0 < r ∧ lam = (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)) :=
  Iff.rfl

/-- `Complex.AreDualExpPoly` is symmetric. -/
theorem AreDualExpPoly.symm {f g : ℂ → ℂ} (h : AreDualExpPoly f g) : AreDualExpPoly g f := by
  obtain ⟨hf, hg, hq, heq, θ, hθf, hθg⟩ := (areDualExpPoly_def f g).mp h
  refine (areDualExpPoly_def g f).mpr ⟨hg, hf, heq ▸ hq, heq.symm, θ + Real.pi, hθg,
    fun w hw ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := hθf w hw
  exact ⟨r, hr, by rw [exp_real_add_two_pi_mul_I]⟩

/-- The left component of a dual pair is simple. -/
theorem AreDualExpPoly.isSimpleExpPoly_left {f g : ℂ → ℂ} (h : AreDualExpPoly f g) :
    IsSimpleExpPoly f := by
  obtain ⟨hf, -, hq, -, θ, hθf, -⟩ := (areDualExpPoly_def f g).mp h
  exact (isSimpleExpPoly_def f).mpr ⟨hf, hq, θ, hθf⟩

/-- The right component of a dual pair is simple. -/
theorem AreDualExpPoly.isSimpleExpPoly_right {f g : ℂ → ℂ} (h : AreDualExpPoly f g) :
    IsSimpleExpPoly g :=
  h.symm.isSimpleExpPoly_left

/-- Duality is preserved under differentiating the left function. -/
theorem AreDualExpPoly.deriv_left {f g : ℂ → ℂ} (h : AreDualExpPoly f g) :
    AreDualExpPoly (deriv f) g := by
  obtain ⟨hf, hg, hq, heq, θ, hθf, hθg⟩ := (areDualExpPoly_def f g).mp h
  refine (areDualExpPoly_def (deriv f) g).mpr
    ⟨hf.deriv, hg, by rwa [exactExpOrder_deriv_eq hf],
      by rwa [exactExpOrder_deriv_eq hf], θ, fun w hw ↦ ?_, hθg⟩
  rw [exactExpOrder_deriv_eq hf, expFreqSet_deriv hq (isExpPolyOfOrderLe_exactExpOrder hf)] at hw
  exact hθf w hw

/-- Duality is preserved under differentiating the right function. -/
theorem AreDualExpPoly.deriv_right {f g : ℂ → ℂ} (h : AreDualExpPoly f g) :
    AreDualExpPoly f (deriv g) :=
  h.symm.deriv_left.symm

/-- A complex exponential polynomial `f` has *commensurable frequencies* if it is simple and
there exists `w₀ ≠ 0` such that every `w ∈ expFreqSet (exactExpOrder f) f` equals `(n : ℂ) * w₀`
for some `n ≥ 1`. -/
def HasCommensurableExpFreqs (f : ℂ → ℂ) : Prop :=
  IsSimpleExpPoly f ∧ ∃ w₀ : ℂ, w₀ ≠ 0 ∧
    ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀

/-- Definitional expansion of `Complex.HasCommensurableExpFreqs`. -/
theorem hasCommensurableExpFreqs_def (f : ℂ → ℂ) :
    HasCommensurableExpFreqs f ↔ IsSimpleExpPoly f ∧ ∃ w₀ : ℂ, w₀ ≠ 0 ∧
      ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀ :=
  Iff.rfl

/-- Simplifier characterization of `Complex.HasCommensurableExpFreqs`. -/
@[simp, grind =]
theorem hasCommensurableExpFreqs_iff (f : ℂ → ℂ) :
    HasCommensurableExpFreqs f ↔ IsSimpleExpPoly f ∧ ∃ w₀ : ℂ, w₀ ≠ 0 ∧
      ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀ :=
  Iff.rfl

/-- Every function with commensurable frequencies is simple. -/
theorem HasCommensurableExpFreqs.isSimpleExpPoly {f : ℂ → ℂ} (h : HasCommensurableExpFreqs f) :
    IsSimpleExpPoly f :=
  (hasCommensurableExpFreqs_def f).mp h |>.1

/-- Commensurable frequencies are preserved under differentiation. -/
theorem HasCommensurableExpFreqs.deriv {f : ℂ → ℂ} (h : HasCommensurableExpFreqs f) :
    HasCommensurableExpFreqs (deriv f) := by
  obtain ⟨hf_simp, w₀, hw₀, hcomm⟩ := (hasCommensurableExpFreqs_def f).mp h
  refine (hasCommensurableExpFreqs_def (_root_.deriv f)).mpr
    ⟨hf_simp.deriv, w₀, hw₀, fun w hw ↦ ?_⟩
  have hf_ep := hf_simp.isExpPoly
  have hq := hf_simp.one_le_exactExpOrder
  rw [exactExpOrder_deriv_eq hf_ep, expFreqSet_deriv hq (isExpPolyOfOrderLe_exactExpOrder hf_ep)]
    at hw
  exact hcomm w hw

private lemma isSimpleExpPoly_of_common_factor {f : ℂ → ℂ} (hf : IsExpPoly f)
    (hq : 1 ≤ exactExpOrder f) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hcomm : ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) :
    IsSimpleExpPoly f := by
  refine (isSimpleExpPoly_def f).mpr ⟨hf, hq, w₀.arg, fun w hw ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := hcomm w hw
  refine ⟨(n : ℝ) * ‖w₀‖, mul_pos (Nat.cast_pos.mpr hn) (norm_pos_iff.mpr hw₀), ?_⟩
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
  push_cast
  ring

/-- Two exponential polynomials `f` and `g` are *strongly dual* if they are dual and there exists
`w₀ ≠ 0` serving as a common factor for `f` and `-w₀` as a common factor for `g` such that all
pairwise sums `w + lam` (`w ∈ expFreqSet q f`, `lam ∈ expFreqSet q g`) lie on a single closed
ray `{r * exp (η * I) | 0 ≤ r}`. -/
def AreStronglyDualExpPoly (f g : ℂ → ℂ) : Prop :=
  AreDualExpPoly f g ∧ ∃ w₀ : ℂ, w₀ ≠ 0 ∧
    (∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∧
    (∀ lam ∈ expFreqSet (exactExpOrder g) g, ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ) * (-w₀)) ∧
    ∃ η : ℝ, ∀ w ∈ expFreqSet (exactExpOrder f) f,
      ∀ lam ∈ expFreqSet (exactExpOrder g) g,
        ∃ r : ℝ, 0 ≤ r ∧ w + lam = (r : ℂ) * Complex.exp ((η : ℂ) * Complex.I)

/-- Definitional expansion of `Complex.AreStronglyDualExpPoly`. -/
theorem areStronglyDualExpPoly_def (f g : ℂ → ℂ) :
    AreStronglyDualExpPoly f g ↔
      AreDualExpPoly f g ∧ ∃ w₀ : ℂ, w₀ ≠ 0 ∧
        (∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∧
        (∀ lam ∈ expFreqSet (exactExpOrder g) g, ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ) * (-w₀)) ∧
        ∃ η : ℝ, ∀ w ∈ expFreqSet (exactExpOrder f) f,
          ∀ lam ∈ expFreqSet (exactExpOrder g) g,
            ∃ r : ℝ, 0 ≤ r ∧ w + lam = (r : ℂ) * Complex.exp ((η : ℂ) * Complex.I) :=
  Iff.rfl

/-- Simplifier characterization of `Complex.AreStronglyDualExpPoly`. -/
@[simp, grind =]
theorem areStronglyDualExpPoly_iff (f g : ℂ → ℂ) :
    AreStronglyDualExpPoly f g ↔
      AreDualExpPoly f g ∧ ∃ w₀ : ℂ, w₀ ≠ 0 ∧
        (∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∧
        (∀ lam ∈ expFreqSet (exactExpOrder g) g, ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ) * (-w₀)) ∧
        ∃ η : ℝ, ∀ w ∈ expFreqSet (exactExpOrder f) f,
          ∀ lam ∈ expFreqSet (exactExpOrder g) g,
            ∃ r : ℝ, 0 ≤ r ∧ w + lam = (r : ℂ) * Complex.exp ((η : ℂ) * Complex.I) :=
  Iff.rfl

/-- `Complex.AreStronglyDualExpPoly` is symmetric. -/
theorem AreStronglyDualExpPoly.symm {f g : ℂ → ℂ} (h : AreStronglyDualExpPoly f g) :
    AreStronglyDualExpPoly g f := by
  obtain ⟨hdual, w₀, hw₀, hcf, hcg, η, hη⟩ := (areStronglyDualExpPoly_def f g).mp h
  refine (areStronglyDualExpPoly_def g f).mpr
    ⟨hdual.symm, -w₀, neg_ne_zero.mpr hw₀, hcg, ?_, η, fun lam hlam w hw ↦ ?_⟩
  · simpa using hcf
  · rw [add_comm]
    exact hη w hw lam hlam

/-- Strong duality implies duality. -/
theorem AreStronglyDualExpPoly.areDualExpPoly {f g : ℂ → ℂ} (h : AreStronglyDualExpPoly f g) :
    AreDualExpPoly f g :=
  (areStronglyDualExpPoly_def f g).mp h |>.1

/-- The left component of a strongly dual pair has commensurable frequencies. -/
theorem AreStronglyDualExpPoly.hasCommensurableExpFreqs_left {f g : ℂ → ℂ}
    (h : AreStronglyDualExpPoly f g) : HasCommensurableExpFreqs f := by
  obtain ⟨hdual, w₀, hw₀, hcf, -⟩ := (areStronglyDualExpPoly_def f g).mp h
  exact (hasCommensurableExpFreqs_def f).mpr ⟨hdual.isSimpleExpPoly_left, w₀, hw₀, hcf⟩

/-- The right component of a strongly dual pair has commensurable frequencies. -/
theorem AreStronglyDualExpPoly.hasCommensurableExpFreqs_right {f g : ℂ → ℂ}
    (h : AreStronglyDualExpPoly f g) : HasCommensurableExpFreqs g :=
  h.symm.hasCommensurableExpFreqs_left

/-- Strong duality is preserved under differentiating the left function. -/
theorem AreStronglyDualExpPoly.deriv_left {f g : ℂ → ℂ} (h : AreStronglyDualExpPoly f g) :
    AreStronglyDualExpPoly (deriv f) g := by
  obtain ⟨hdual, w₀, hw₀, hcf, hcg, η, hη⟩ := (areStronglyDualExpPoly_def f g).mp h
  obtain ⟨hf, -, hq, -⟩ := (areDualExpPoly_def f g).mp hdual
  have hfreq : expFreqSet (exactExpOrder (deriv f)) (deriv f) = expFreqSet (exactExpOrder f) f := by
    rw [exactExpOrder_deriv_eq hf, expFreqSet_deriv hq (isExpPolyOfOrderLe_exactExpOrder hf)]
  refine (areStronglyDualExpPoly_def (deriv f) g).mpr
    ⟨hdual.deriv_left, w₀, hw₀, fun w hw ↦ hcf w (hfreq ▸ hw), hcg, η,
      fun w hw lam hlam ↦ hη w (hfreq ▸ hw) lam hlam⟩

/-- Strong duality is preserved under differentiating the right function. -/
theorem AreStronglyDualExpPoly.deriv_right {f g : ℂ → ℂ} (h : AreStronglyDualExpPoly f g) :
    AreStronglyDualExpPoly f (deriv g) :=
  h.symm.deriv_left.symm

/-- Iterated differentiation preserves strong duality on both arguments. -/
theorem AreStronglyDualExpPoly.iterate_deriv {f g : ℂ → ℂ} (h : AreStronglyDualExpPoly f g)
    (k ℓ : ℕ) : AreStronglyDualExpPoly (deriv^[k] f) (deriv^[ℓ] g) := by
  have hleft : ∀ n : ℕ, AreStronglyDualExpPoly (deriv^[n] f) g := fun n ↦ by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv_left
  have hboth : ∀ n : ℕ, AreStronglyDualExpPoly (deriv^[k] f) (deriv^[n] g) := fun n ↦ by
    induction n with
    | zero => exact hleft k
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv_right
  exact hboth ℓ

/-! ### Polynomial-in-Exponential Characterization and Product Commensurability -/

private lemma ray_order_of_commensurable_dual {q : ℕ} {f g : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hcf : ∀ w ∈ expFreqSet q f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀)
    (hcg : ∀ lam ∈ expFreqSet q g, ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ) * (-w₀))
    {η : ℝ} (hη : ∀ w ∈ expFreqSet q f, ∀ lam ∈ expFreqSet q g,
      ∃ r : ℝ, 0 ≤ r ∧ w + lam = (r : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) :
    (∀ w ∈ expFreqSet q f, ∀ lam ∈ expFreqSet q g,
      ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ m ≤ n ∧ w = (n : ℂ) * w₀ ∧ lam = (m : ℂ) * (-w₀)) ∨
    (∀ w ∈ expFreqSet q f, ∀ lam ∈ expFreqSet q g,
      ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≤ m ∧ w = (n : ℂ) * w₀ ∧ lam = (m : ℂ) * (-w₀)) := by
  by_contra! hboth
  obtain ⟨⟨w₁, hw₁, lam₁, hlam₁, h1⟩, ⟨w₂, hw₂, lam₂, hlam₂, h2⟩⟩ := hboth
  obtain ⟨n₁, hn₁, rfl⟩ := hcf w₁ hw₁
  obtain ⟨m₁, hm₁, rfl⟩ := hcg lam₁ hlam₁
  obtain ⟨n₂, hn₂, rfl⟩ := hcf w₂ hw₂
  obtain ⟨m₂, hm₂, rfl⟩ := hcg lam₂ hlam₂
  have hij₁ : n₁ < m₁ := by
    by_contra! hle
    exact h1 n₁ m₁ hn₁ hm₁ hle rfl rfl
  have hij₂ : m₂ < n₂ := by
    by_contra! hle
    exact h2 n₂ m₂ hn₂ hm₂ hle rfl rfl
  obtain ⟨r₁, hr₁, hsum₁⟩ := hη _ hw₁ _ hlam₁
  obtain ⟨r₂, hr₂, hsum₂⟩ := hη _ hw₂ _ hlam₂
  let u : ℂ := w₀ * Complex.exp (-((η : ℂ) * Complex.I))
  have hu₁ : u = -((r₁ / (m₁ - n₁ : ℝ) : ℝ) : ℂ) := by
    have hdiff : ((n₁ : ℂ) * w₀ + (m₁ : ℂ) * (-w₀)) * Complex.exp (-((η : ℂ) * Complex.I)) =
        (r₁ : ℂ) := by
      rw [hsum₁, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hmul : -((m₁ - n₁ : ℝ) : ℂ) * u = (r₁ : ℂ) := by
      dsimp only [u]; push_cast; linear_combination hdiff
    have hnz : ((m₁ : ℂ) - (n₁ : ℂ)) ≠ 0 := by
      have hne : (m₁ : ℝ) - (n₁ : ℝ) ≠ 0 := by
        have : (n₁ : ℝ) < (m₁ : ℝ) := Nat.cast_lt.mpr hij₁; linarith
      exact_mod_cast hne
    push_cast at hmul ⊢
    have hdiv : -u = (r₁ : ℂ) / ((m₁ : ℂ) - (n₁ : ℂ)) :=
      (eq_div_iff hnz).mpr (by linear_combination hmul)
    rw [← hdiv, neg_neg]
  have hu₂ : u = ((r₂ / (n₂ - m₂ : ℝ) : ℝ) : ℂ) := by
    have hdiff : ((n₂ : ℂ) * w₀ + (m₂ : ℂ) * (-w₀)) * Complex.exp (-((η : ℂ) * Complex.I)) =
        (r₂ : ℂ) := by
      rw [hsum₂, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hmul : ((n₂ - m₂ : ℝ) : ℂ) * u = (r₂ : ℂ) := by
      dsimp only [u]; push_cast; linear_combination hdiff
    have hnz : ((n₂ : ℂ) - (m₂ : ℂ)) ≠ 0 := by
      have hne : (m₂ : ℝ) - (n₂ : ℝ) ≠ 0 := by
        have : (m₂ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hij₂; linarith
      intro h0
      apply hne
      have h0' : (m₂ : ℂ) - (n₂ : ℂ) = 0 := by linear_combination -h0
      exact_mod_cast h0'
    push_cast at hmul ⊢
    rw [eq_div_iff hnz]
    linear_combination hmul
  have hu_ne : u ≠ 0 := mul_ne_zero hw₀ (Complex.exp_ne_zero _)
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ fun h0 ↦ hu_ne (by simp [hu₁, h0.symm])
  have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂ fun h0 ↦ hu_ne (by simp [hu₂, h0.symm])
  have hre1 : u.re < 0 := by
    rw [hu₁, Complex.neg_re, Complex.ofReal_re]
    have : (0 : ℝ) < (m₁ : ℝ) - (n₁ : ℝ) := by
      have : (n₁ : ℝ) < (m₁ : ℝ) := Nat.cast_lt.mpr hij₁; linarith
    linarith [div_pos hr₁_pos this]
  have hre2 : 0 < u.re := by
    rw [hu₂, Complex.ofReal_re]
    have : (0 : ℝ) < (n₂ : ℝ) - (m₂ : ℝ) := by
      have : (m₂ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hij₂; linarith
    exact div_pos hr₂_pos this
  linarith

private lemma sum_range_succ_eq_sum_Icc (F : ℕ → ℂ → ℂ) (w₀ z : ℂ) (q m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j =
      F 0 z + ∑ j ∈ Finset.Icc 1 m, F j z * Complex.exp (((j : ℂ) * w₀) * z ^ q) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, add_comm]
  congr 1
  have hrng : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, _, heq⟩ ↦ by omega⟩
  rw [hrng, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← exp_natCast_mul]
  congr 2
  ring

private lemma sum_range_mul_cexp_pow_eq {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} (hf : IsExpPoly f)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) {m : ℕ}
    (hsub : ∀ w ∈ expFreqSet q f, ∃ j ∈ Finset.Icc 1 m, w = (j : ℂ) * w₀) (z : ℂ) :
    f z = ∑ j ∈ Finset.range (m + 1),
      expMultiplier q f ((j : ℂ) * w₀) z * Complex.exp (w₀ * z ^ q) ^ j := by
  let J : Finset ℕ := (Finset.Icc 1 m).filter (fun j : ℕ ↦ (j : ℂ) * w₀ ∈ expFreqSet q f)
  have hJ_img : J.image (fun j : ℕ ↦ (j : ℂ) * w₀) = expFreqSet q f := by
    ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    · intro hw
      obtain ⟨j, hj, rfl⟩ := hsub w hw
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hw⟩, rfl⟩
  have hJ_inj : Function.Injective (fun j : ℕ ↦ (j : ℂ) * w₀) := fun j₁ j₂ heq ↦
    Nat.cast_injective (mul_right_cancel₀ hw₀ heq)
  symm
  rw [sum_range_succ_eq_sum_Icc (fun j ↦ expMultiplier q f ((j : ℂ) * w₀)) w₀ z q m]
  have hclean : ∑ j ∈ J, expMultiplier q f ((j : ℂ) * w₀) z *
      Complex.exp (((j : ℂ) * w₀) * z ^ q) =
      ∑ j ∈ Finset.Icc 1 m, expMultiplier q f ((j : ℂ) * w₀) z *
        Complex.exp (((j : ℂ) * w₀) * z ^ q) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    have hj0 : (j : ℂ) * w₀ ≠ 0 := mul_ne_zero
      (Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hj).1])) hw₀
    have hM0 : expMultiplier q f ((j : ℂ) * w₀) = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hj, (mem_expFreqSet_iff hq).mpr ⟨hj0, hne⟩⟩)
    simp [hM0]
  have hsum_img : ∑ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀),
      expMultiplier q f w z * Complex.exp (w * z ^ q) =
      ∑ j ∈ J, expMultiplier q f ((j : ℂ) * w₀) z * Complex.exp (((j : ℂ) * w₀) * z ^ q) :=
    Finset.sum_image (fun a _ b _ h ↦ hJ_inj h)
  rw [← hclean, ← hsum_img, hJ_img]
  simpa using sum_expMultiplier_mul_cexp q hf z

private lemma expFreqSet_iff_of_sum_pow {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0) {m : ℕ} {F : ℕ → ℂ → ℂ} (hF_ep : ∀ j ≤ m, IsExpPolyOfOrderLe (q - 1) (F j))
    (hf_sum : ∀ z : ℂ, f z = ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j) :
    ∀ w : ℂ, w ∈ expFreqSet q f ↔ ∃ j ∈ Finset.Icc 1 m, F j ≠ 0 ∧ w = (j : ℂ) * w₀ := by
  classical
  let J : Finset ℕ := (Finset.Icc 1 m).filter fun j : ℕ ↦ F j ≠ 0
  have hJ_inj : Function.Injective fun j : ℕ ↦ (j : ℂ) * w₀ := fun a b h ↦
    Nat.cast_injective (mul_right_cancel₀ hw₀ h)
  let F' : ℂ → ℂ → ℂ := fun w z ↦ ∑ j ∈ J.filter (fun j : ℕ ↦ (j : ℂ) * w₀ = w), F j z
  have hf_repr : ∀ z : ℂ, f z = F 0 z +
      ∑ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), F' w z * Complex.exp (w * z ^ q) := fun z ↦ by
    rw [hf_sum z, sum_range_succ_eq_sum_Icc]
    congr 1
    rw [Finset.sum_image (fun a _ b _ h ↦ hJ_inj h)]
    refine (Finset.sum_subset (Finset.filter_subset (fun j : ℕ ↦ F j ≠ 0) (Finset.Icc 1 m))
      fun j hj hnot ↦ ?_).symm.trans ?_
    · have h0 : F j = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
      simp [h0]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfilt : J.filter (fun a : ℕ ↦ (a : ℂ) * w₀ = (j : ℂ) * w₀) = {j} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton, hJ_inj.eq_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨ha ▸ hj, ha⟩⟩
      dsimp only [F']
      rw [hfilt, Finset.sum_singleton]
  have h0_not : (0 : ℂ) ∉ J.image (fun j : ℕ ↦ (j : ℂ) * w₀) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j hj
    exact mul_ne_zero
      (Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1])) hw₀
  have hF'_ep : ∀ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), IsExpPolyOfOrderLe (q - 1) (F' w) :=
    fun _ _ ↦ IsExpPolyOfOrderLe.sum fun j hj ↦
      hF_ep j (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2
  have hF'_ne : ∀ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), F' w ≠ 0 := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hfilt : J.filter (fun a : ℕ ↦ (a : ℂ) * w₀ = (j : ℂ) * w₀) = {j} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, hJ_inj.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨ha ▸ hj, ha⟩⟩
    have hF'_eq : F' ((j : ℂ) * w₀) = F j := by
      ext z
      dsimp only [F']
      rw [hfilt, Finset.sum_singleton]
    rw [hF'_eq]
    exact (Finset.mem_filter.mp hj).2
  have hfreq_eq := (eq_zero_and_expFreqSet_eq_of_sum_eq hq h0_not (hF_ep 0 (Nat.zero_le m))
    hF'_ep hF'_ne hf_repr).2.1
  intro w
  rw [hfreq_eq, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, rfl⟩
  · rintro ⟨j, hj, hFj, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hFj⟩, rfl⟩

/-- Exact characterization of strong duality for `f, g` of exact exponential order `q ≥ 1` as
expansions in powers of `Complex.exp (w₀ * z ^ q)` and `Complex.exp (-w₀ * z ^ q)` with one-sided
index dominance. -/
theorem areStronglyDualExpPoly_iff_exists_sum_pow {q : ℕ} (hq : 1 ≤ q) {f g : ℂ → ℂ}
    (hf : IsExpPoly f) (hg : IsExpPoly g) (hfq : exactExpOrder f = q)
    (hgq : exactExpOrder g = q) :
    AreStronglyDualExpPoly f g ↔
      ∃ w₀ : ℂ, w₀ ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ ∃ F G : ℕ → ℂ → ℂ,
        (∀ j ≤ m, IsExpPolyOfOrderLe (q - 1) (F j)) ∧
        (∀ i ≤ m, IsExpPolyOfOrderLe (q - 1) (G i)) ∧
        (∀ z : ℂ, f z = ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j) ∧
        (∀ z : ℂ, g z = ∑ i ∈ Finset.range (m + 1), G i z * Complex.exp (-w₀ * z ^ q) ^ i) ∧
        (∃ j ∈ Finset.Icc 1 m, F j ≠ 0) ∧ (∃ i ∈ Finset.Icc 1 m, G i ≠ 0) ∧
        ((∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → i ≤ j) ∨
          (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → j ≤ i)) := by
  classical
  constructor
  · intro hstrong
    obtain ⟨_, w₀, hw₀, hcf, hcg, η, hη⟩ := (areStronglyDualExpPoly_def f g).mp hstrong
    rw [hfq] at hcf hη
    rw [hgq] at hcg hη
    have hWf_ne : (expFreqSet q f).Nonempty :=
      hfq ▸ expFreqSet_nonempty_of_exactExpOrder hf (by omega)
    have hWg_ne : (expFreqSet q g).Nonempty :=
      hgq ▸ expFreqSet_nonempty_of_exactExpOrder hg (by omega)
    have hcf' : ∀ w : ℂ, ∃ n : ℕ, w ∈ expFreqSet q f → 1 ≤ n ∧ w = (n : ℂ) * w₀ := fun w ↦ by
      by_cases hw : w ∈ expFreqSet q f
      · obtain ⟨n, hn, rfl⟩ := hcf w hw; exact ⟨n, fun _ ↦ ⟨hn, rfl⟩⟩
      · exact ⟨1, fun hw' ↦ absurd hw' hw⟩
    have hcg' : ∀ lam : ℂ, ∃ n : ℕ, lam ∈ expFreqSet q g → 1 ≤ n ∧ lam = (n : ℂ) * (-w₀) :=
      fun lam ↦ by
        by_cases hlam : lam ∈ expFreqSet q g
        · obtain ⟨n, hn, rfl⟩ := hcg lam hlam; exact ⟨n, fun _ ↦ ⟨hn, rfl⟩⟩
        · exact ⟨1, fun hlam' ↦ absurd hlam' hlam⟩
    choose nf hnf using hcf'
    choose ng hng using hcg'
    let m : ℕ := max ((expFreqSet q f).sup nf) ((expFreqSet q g).sup ng)
    have hm1 : 1 ≤ m := by
      obtain ⟨w₁, hw₁⟩ := hWf_ne
      exact le_trans (hnf w₁ hw₁).1 (le_trans (Finset.le_sup hw₁) (le_max_left _ _))
    let F : ℕ → ℂ → ℂ := fun j ↦ expMultiplier q f ((j : ℂ) * w₀)
    let G : ℕ → ℂ → ℂ := fun i ↦ expMultiplier q g ((i : ℂ) * (-w₀))
    have hf_ep : IsExpPolyOfOrderLe q f := hfq ▸ isExpPolyOfOrderLe_exactExpOrder hf
    have hg_ep : IsExpPolyOfOrderLe q g := hgq ▸ isExpPolyOfOrderLe_exactExpOrder hg
    have hf_sum : ∀ z : ℂ, f z =
        ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j :=
      sum_range_mul_cexp_pow_eq hq hf hw₀ fun w hw ↦ ⟨nf w, Finset.mem_Icc.mpr ⟨(hnf w hw).1,
        le_trans (Finset.le_sup hw) (le_max_left _ _)⟩, (hnf w hw).2⟩
    have hg_sum : ∀ z : ℂ, g z =
        ∑ i ∈ Finset.range (m + 1), G i z * Complex.exp (-w₀ * z ^ q) ^ i :=
      sum_range_mul_cexp_pow_eq hq hg (neg_ne_zero.mpr hw₀) fun lam hlam ↦
        ⟨ng lam, Finset.mem_Icc.mpr ⟨(hng lam hlam).1,
          le_trans (Finset.le_sup hlam) (le_max_right _ _)⟩, (hng lam hlam).2⟩
    have hF_ex : ∃ j ∈ Finset.Icc 1 m, F j ≠ 0 := by
      obtain ⟨w₁, hw₁⟩ := hWf_ne
      refine ⟨nf w₁, Finset.mem_Icc.mpr ⟨(hnf w₁ hw₁).1,
        le_trans (Finset.le_sup hw₁) (le_max_left _ _)⟩, ?_⟩
      dsimp only [F]; rw [← (hnf w₁ hw₁).2]; exact ((mem_expFreqSet_iff hq).mp hw₁).2
    have hG_ex : ∃ i ∈ Finset.Icc 1 m, G i ≠ 0 := by
      obtain ⟨lam₁, hlam₁⟩ := hWg_ne
      refine ⟨ng lam₁, Finset.mem_Icc.mpr ⟨(hng lam₁ hlam₁).1,
        le_trans (Finset.le_sup hlam₁) (le_max_right _ _)⟩, ?_⟩
      dsimp only [G]; rw [← (hng lam₁ hlam₁).2]; exact ((mem_expFreqSet_iff hq).mp hlam₁).2
    have hmem_FG : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 →
        (j : ℂ) * w₀ ∈ expFreqSet q f ∧ (i : ℂ) * (-w₀) ∈ expFreqSet q g :=
      fun i hi j hj hFj hGi ↦
        ⟨(mem_expFreqSet_iff hq).mpr ⟨mul_ne_zero (Nat.cast_ne_zero.mpr
            (by linarith [(Finset.mem_Icc.mp hj).1])) hw₀, hFj⟩,
          (mem_expFreqSet_iff hq).mpr ⟨mul_ne_zero (Nat.cast_ne_zero.mpr
            (by linarith [(Finset.mem_Icc.mp hi).1])) (neg_ne_zero.mpr hw₀), hGi⟩⟩
    have hord : (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → i ≤ j) ∨
        (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → j ≤ i) := by
      rcases ray_order_of_commensurable_dual hw₀ hcf hcg hη with hle | hge
      · refine Or.inl fun i hi j hj hFj hGi ↦ ?_
        obtain ⟨hw_mem, hlam_mem⟩ := hmem_FG i hi j hj hFj hGi
        obtain ⟨n', m', _, _, hmn, hwn, hlamm⟩ := hle _ hw_mem _ hlam_mem
        have hj_eq : j = n' := Nat.cast_injective (mul_right_cancel₀ hw₀ hwn)
        have hi_eq : i = m' := Nat.cast_injective (mul_right_cancel₀ (neg_ne_zero.mpr hw₀) hlamm)
        omega
      · refine Or.inr fun i hi j hj hFj hGi ↦ ?_
        obtain ⟨hw_mem, hlam_mem⟩ := hmem_FG i hi j hj hFj hGi
        obtain ⟨n', m', _, _, hnm, hwn, hlamm⟩ := hge _ hw_mem _ hlam_mem
        have hj_eq : j = n' := Nat.cast_injective (mul_right_cancel₀ hw₀ hwn)
        have hi_eq : i = m' := Nat.cast_injective (mul_right_cancel₀ (neg_ne_zero.mpr hw₀) hlamm)
        omega
    exact ⟨w₀, hw₀, m, hm1, F, G,
      fun j _ ↦ isExpPolyOfOrderLe_expMultiplier hq hf_ep _,
      fun i _ ↦ isExpPolyOfOrderLe_expMultiplier hq hg_ep _,
      hf_sum, hg_sum, hF_ex, hG_ex, hord⟩
  · rintro ⟨w₀, hw₀, m, -, F, G, hF_ep, hG_ep, hf_sum, hg_sum, -, -, hord⟩
    have hWf_iff := expFreqSet_iff_of_sum_pow hq hw₀ hF_ep hf_sum
    have hWg_iff := expFreqSet_iff_of_sum_pow hq (neg_ne_zero.mpr hw₀) hG_ep hg_sum
    have hcf : ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀ := by
      rw [hfq]
      intro w hw
      obtain ⟨j, hj, -, rfl⟩ := (hWf_iff w).mp hw
      exact ⟨j, (Finset.mem_Icc.mp hj).1, rfl⟩
    have hcg : ∀ lam ∈ expFreqSet (exactExpOrder g) g,
        ∃ n : ℕ, 1 ≤ n ∧ lam = (n : ℂ) * (-w₀) := by
      rw [hgq]
      intro lam hlam
      obtain ⟨i, hi, -, rfl⟩ := (hWg_iff lam).mp hlam
      exact ⟨i, (Finset.mem_Icc.mp hi).1, rfl⟩
    have hdual : AreDualExpPoly f g := by
      refine (areDualExpPoly_def f g).mpr ⟨hf, hg, hfq ▸ hq, hfq.trans hgq.symm, w₀.arg,
        fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
      · obtain ⟨j, hj, rfl⟩ := hcf w hw
        refine ⟨(j : ℝ) * ‖w₀‖, mul_pos (Nat.cast_pos.mpr hj) (norm_pos_iff.mpr hw₀), ?_⟩
        nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
        push_cast; ring
      · obtain ⟨i, hi, rfl⟩ := hcg lam hlam
        refine ⟨(i : ℝ) * ‖w₀‖, mul_pos (Nat.cast_pos.mpr (by omega)) (norm_pos_iff.mpr hw₀), ?_⟩
        rw [exp_real_add_pi_mul_I]
        nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
        push_cast; ring
    refine (areStronglyDualExpPoly_def f g).mpr ⟨hdual, w₀, hw₀, hcf, hcg, ?_⟩
    rcases hord with hle | hge
    · refine ⟨w₀.arg, fun w hw lam hlam ↦ ?_⟩
      rw [hfq] at hw; rw [hgq] at hlam
      obtain ⟨j, hj, hFj, rfl⟩ := (hWf_iff w).mp hw
      obtain ⟨i, hi, hGi, rfl⟩ := (hWg_iff lam).mp hlam
      have hij : i ≤ j := hle i hi j hj hFj hGi
      refine ⟨((j - i : ℕ) : ℝ) * ‖w₀‖, mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), ?_⟩
      calc (j : ℂ) * w₀ + (i : ℂ) * (-w₀)
          = ((j - i : ℕ) : ℂ) * w₀ := by push_cast [Nat.cast_sub hij]; ring
        _ = ((((j - i : ℕ) : ℝ) * ‖w₀‖ : ℝ) : ℂ) * Complex.exp ((w₀.arg : ℂ) * Complex.I) := by
          nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
          push_cast; ring
    · refine ⟨w₀.arg + Real.pi, fun w hw lam hlam ↦ ?_⟩
      rw [hfq] at hw; rw [hgq] at hlam
      obtain ⟨j, hj, hFj, rfl⟩ := (hWf_iff w).mp hw
      obtain ⟨i, hi, hGi, rfl⟩ := (hWg_iff lam).mp hlam
      have hji : j ≤ i := hge i hi j hj hFj hGi
      refine ⟨((i - j : ℕ) : ℝ) * ‖w₀‖, mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), ?_⟩
      calc (j : ℂ) * w₀ + (i : ℂ) * (-w₀)
          = ((i - j : ℕ) : ℂ) * (-w₀) := by push_cast [Nat.cast_sub hji]; ring
        _ = ((((i - j : ℕ) : ℝ) * ‖w₀‖ : ℝ) : ℂ) *
            Complex.exp (((w₀.arg + Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [exp_real_add_pi_mul_I]
          nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
          push_cast; ring

/-- For a strongly dual pair `f, g` of order `q ≥ 1` with degree-`0` multipliers
`F₀ := expMultiplier q f 0` and `G₀ := expMultiplier q g 0`, whenever `(f - F₀) * (g - G₀)` does
not lie in `Exp_{q - 1}`, it has commensurable frequencies with common factor `w₀` or `-w₀`. -/
theorem hasCommensurableExpFreqs_sub_mul_sub_of_areStronglyDualExpPoly {q : ℕ} (hq : 1 ≤ q)
    {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) (hfq : exactExpOrder f = q)
    (hgq : exactExpOrder g = q) (hstrong : AreStronglyDualExpPoly f g)
    (hnot : ¬ IsExpPolyOfOrderLe (q - 1)
      (fun z ↦ (f z - expMultiplier q f 0 z) * (g z - expMultiplier q g 0 z))) :
    HasCommensurableExpFreqs
        (fun z ↦ (f z - expMultiplier q f 0 z) * (g z - expMultiplier q g 0 z)) ∧
      ∃ w₀ : ℂ, w₀ ≠ 0 ∧
        (∀ w ∈ expFreqSet q f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∧
        (∀ lam ∈ expFreqSet q g, ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ) * (-w₀)) ∧
        ((∀ w ∈ expFreqSet q (fun z ↦ (f z - expMultiplier q f 0 z) *
            (g z - expMultiplier q g 0 z)), ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∨
          (∀ w ∈ expFreqSet q (fun z ↦ (f z - expMultiplier q f 0 z) *
            (g z - expMultiplier q g 0 z)), ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * (-w₀))) := by
  obtain ⟨_, w₀, hw₀, hcf, hcg, η, hη⟩ := (areStronglyDualExpPoly_def f g).mp hstrong
  rw [hfq] at hcf hη
  rw [hgq] at hcg hη
  let f₁ : ℂ → ℂ := fun z ↦ f z - expMultiplier q f 0 z
  let g₁ : ℂ → ℂ := fun z ↦ g z - expMultiplier q g 0 z
  let h : ℂ → ℂ := fun z ↦ f₁ z * g₁ z
  have hf_ep : IsExpPolyOfOrderLe q f := hfq ▸ isExpPolyOfOrderLe_exactExpOrder hf
  have hg_ep : IsExpPolyOfOrderLe q g := hgq ▸ isExpPolyOfOrderLe_exactExpOrder hg
  have hF0_ep : IsExpPolyOfOrderLe (q - 1) (expMultiplier q f 0) :=
    isExpPolyOfOrderLe_expMultiplier hq hf_ep 0
  have hG0_ep : IsExpPolyOfOrderLe (q - 1) (expMultiplier q g 0) :=
    isExpPolyOfOrderLe_expMultiplier hq hg_ep 0
  have hf₁_ep : IsExpPolyOfOrderLe q f₁ := hf_ep.sub (hF0_ep.mono (Nat.sub_le q 1))
  have hg₁_ep : IsExpPolyOfOrderLe q g₁ := hg_ep.sub (hG0_ep.mono (Nat.sub_le q 1))
  have hh_ep : IsExpPolyOfOrderLe q h := hf₁_ep.mul hg₁_ep
  have hh_ord : exactExpOrder h = q := by
    refine le_antisymm (exactExpOrder_le_of_isExpPolyOfOrderLe hh_ep) ?_
    by_contra! hlt
    exact hnot ((isExpPolyOfOrderLe_exactExpOrder hh_ep.isExpPoly).mono (by omega))
  have hsub_props : ∀ (u : ℂ → ℂ), IsExpPolyOfOrderLe q u →
      expMultiplier q (fun z ↦ u z - expMultiplier q u 0 z) 0 = 0 ∧
        expFreqSet q (fun z ↦ u z - expMultiplier q u 0 z) = expFreqSet q u := fun u hu ↦ by
    have hu0 : IsExpPolyOfOrderLe (q - 1) (expMultiplier q u 0) :=
      isExpPolyOfOrderLe_expMultiplier hq hu 0
    have hdecomp := eq_zero_and_expFreqSet_eq_of_sum_eq hq
      (f := fun z ↦ u z - expMultiplier q u 0 z) (zero_notMem_expFreqSet q u)
      (isExpPolyOfOrderLe_zero_fun (q - 1))
      (fun w _ ↦ isExpPolyOfOrderLe_expMultiplier hq hu w)
      (fun w hw ↦ ((mem_expFreqSet_iff hq).mp hw).2)
      (fun z ↦ by
        have hs := sum_expMultiplier_mul_cexp q hu.isExpPoly z
        simp only [Pi.zero_apply, zero_add]
        linear_combination -hs)
    exact ⟨hdecomp.2.2.1, hdecomp.2.1⟩
  obtain ⟨hf₁_0, hf₁_freq⟩ := hsub_props f hf_ep
  obtain ⟨hg₁_0, hg₁_freq⟩ := hsub_props g hg_ep
  have hfactor : (∀ w ∈ expFreqSet q h, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∨
      (∀ w ∈ expFreqSet q h, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * (-w₀)) := by
    have hmul := expFreqSet_mul_subset_of_expMultiplier_zero_eq_zero hq hf₁_ep hg₁_ep hf₁_0 hg₁_0
    rw [hf₁_freq, hg₁_freq] at hmul
    have hdiff_step : ∀ {a b : ℕ} {v : ℂ}, a ≤ b →
        (b : ℂ) * v + (a : ℂ) * (-v) ≠ 0 →
        ∃ d : ℕ, 1 ≤ d ∧ (b : ℂ) * v + (a : ℂ) * (-v) = (d : ℂ) * v := by
      intro a b v hab hne
      have heq : (b : ℂ) * v + (a : ℂ) * (-v) = ((b - a : ℕ) : ℂ) * v := by
        rw [Nat.cast_sub hab]; ring
      have hd : 1 ≤ b - a := by
        by_contra! hle
        have h0 : b - a = 0 := by omega
        rw [h0, Nat.cast_zero, zero_mul] at heq
        exact hne heq
      exact ⟨b - a, hd, heq⟩
    rcases ray_order_of_commensurable_dual hw₀ hcf hcg hη with hpos | hneg
    · refine Or.inl fun w hw ↦ ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := hmul w hw
      obtain ⟨n, m, _, _, hmn, rfl, rfl⟩ := hpos u hu v hv
      exact hdiff_step hmn (Finset.ne_of_mem_erase hw)
    · refine Or.inr fun w hw ↦ ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := hmul w hw
      obtain ⟨n, m, _, _, hnm, rfl, rfl⟩ := hneg u hu v hv
      have h' := hdiff_step hnm (v := -w₀) (by
        have hw0 : (n : ℂ) * w₀ + (m : ℂ) * (-w₀) ≠ 0 := Finset.ne_of_mem_erase hw
        simpa [add_comm, neg_neg] using hw0)
      simpa [add_comm, neg_neg] using h'
  refine ⟨?_, w₀, hw₀, hcf, hcg, hfactor⟩
  rcases hfactor with hfac | hfac
  · exact (hasCommensurableExpFreqs_def h).mpr ⟨isSimpleExpPoly_of_common_factor hh_ep.isExpPoly
      (hh_ord ▸ hq) hw₀ (hh_ord ▸ hfac), w₀, hw₀, hh_ord ▸ hfac⟩
  · exact (hasCommensurableExpFreqs_def h).mpr ⟨isSimpleExpPoly_of_common_factor hh_ep.isExpPoly
      (hh_ord ▸ hq) (neg_ne_zero.mpr hw₀) (hh_ord ▸ hfac), -w₀, neg_ne_zero.mpr hw₀, hh_ord ▸ hfac⟩

/-- Constant-`F₀, G₀` iterated-derivative commensurability: if `f, g` are strongly dual of exact
order `q ≥ 1` and have constant degree-`0` multipliers `expMultiplier q f 0` and
`expMultiplier q g 0`, then for all `k ≥ 1`, `ℓ ≥ 1`, whenever `deriv^[k] f * deriv^[ℓ] g`
does not lie in `Exp_{q - 1}`, it has commensurable frequencies with common factor `w₀` or `-w₀`. -/
theorem hasCommensurableExpFreqs_iterate_deriv_mul_of_areStronglyDualExpPoly {q : ℕ} (hq : 1 ≤ q)
    {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) (hfq : exactExpOrder f = q)
    (hgq : exactExpOrder g = q) (hstrong : AreStronglyDualExpPoly f g) {c₀ d₀ : ℂ}
    (hF₀ : expMultiplier q f 0 = fun _ ↦ c₀) (hG₀ : expMultiplier q g 0 = fun _ ↦ d₀)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hnot : ¬ IsExpPolyOfOrderLe (q - 1) (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z)) :
    HasCommensurableExpFreqs (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) ∧
      ∃ w₀ : ℂ, w₀ ≠ 0 ∧
        (∀ w ∈ expFreqSet q f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∧
        (∀ lam ∈ expFreqSet q g, ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ) * (-w₀)) ∧
        ((∀ w ∈ expFreqSet q (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z),
            ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) ∨
          (∀ w ∈ expFreqSet q (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z),
            ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * (-w₀))) := by
  have hf_ep : IsExpPolyOfOrderLe q f := hfq ▸ isExpPolyOfOrderLe_exactExpOrder hf
  have hg_ep : IsExpPolyOfOrderLe q g := hgq ▸ isExpPolyOfOrderLe_exactExpOrder hg
  have hfk_ep : IsExpPoly (deriv^[k] f) := by
    rw [← iteratedDeriv_eq_iterate]; exact hf.iteratedDeriv k
  have hgℓ_ep : IsExpPoly (deriv^[ℓ] g) := by
    rw [← iteratedDeriv_eq_iterate]; exact hg.iteratedDeriv ℓ
  have hiter_const : ∀ (n : ℕ) (c : ℂ), 1 ≤ n → deriv^[n] (fun _ : ℂ ↦ c) = 0 := fun n c hn ↦ by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    have hd : deriv (fun _ : ℂ ↦ c) = 0 := by ext; simp
    rw [Function.iterate_add_apply, Function.iterate_one, hd]
    induction n' with
    | zero => rfl
    | succ n' ih => rw [Function.iterate_succ_apply', ih]; ext; simp
  have hfk_0 : expMultiplier q (deriv^[k] f) 0 = 0 := by
    rw [expMultiplier_iterate_deriv_zero hq hf_ep k, hF₀]; exact hiter_const k c₀ hk
  have hgℓ_0 : expMultiplier q (deriv^[ℓ] g) 0 = 0 := by
    rw [expMultiplier_iterate_deriv_zero hq hg_ep ℓ, hG₀]; exact hiter_const ℓ d₀ hℓ
  have hsub_eq : (fun z ↦ (deriv^[k] f z - expMultiplier q (deriv^[k] f) 0 z) *
      (deriv^[ℓ] g z - expMultiplier q (deriv^[ℓ] g) 0 z)) =
      fun z ↦ deriv^[k] f z * deriv^[ℓ] g z := by
    ext z; simp [hfk_0, hgℓ_0]
  have hres := hasCommensurableExpFreqs_sub_mul_sub_of_areStronglyDualExpPoly hq hfk_ep hgℓ_ep
    ((exactExpOrder_iterate_deriv_eq hf k).trans hfq)
    ((exactExpOrder_iterate_deriv_eq hg ℓ).trans hgq)
    (hstrong.iterate_deriv k ℓ) (by rwa [hsub_eq])
  rw [hsub_eq, expFreqSet_iterate_deriv hq hf_ep k, expFreqSet_iterate_deriv hq hg_ep ℓ] at hres
  exact hres

/-! ### The Ray Differential Subalgebra `expRaySubalgebra` -/

/-- The ray class `S_q(θ)` as a `ℂ`-subalgebra of `ℂ → ℂ`, consisting of exponential polynomials
of order at most `q` whose degree-`q` frequencies lie on `{r * exp (θ * I) | r > 0}`. -/
noncomputable def expRaySubalgebra (q : ℕ) (θ : ℝ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ | IsExpPolyOfOrderLe q f ∧
    ∀ w ∈ expFreqSet q f, ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}
  mul_mem' {f g} hf hg := by
    refine ⟨hf.1.mul hg.1, ?_⟩
    rcases q with _ | k
    · rw [show (f * g) = fun z ↦ f z * g z from rfl,
        expFreqSet_zero_of_isExpPolyOfOrderLe (hf.1.mul hg.1)]
      simp
    · intro w hw
      have hq : 1 ≤ k + 1 := by omega
      obtain ⟨u, hu, v, hv, rfl⟩ := expFreqSet_mul_subset hq hf.1 hg.1 w hw
      have hu_ray : ∃ r₁ : ℝ, 0 ≤ r₁ ∧ u = (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact ⟨0, le_rfl, by simp⟩
        · obtain ⟨r₁, hr₁, rfl⟩ := hf.2 u hu'
          exact ⟨r₁, hr₁.le, rfl⟩
      have hv_ray : ∃ r₂ : ℝ, 0 ≤ r₂ ∧ v = (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨0, le_rfl, by simp⟩
        · obtain ⟨r₂, hr₂, rfl⟩ := hg.2 v hv'
          exact ⟨r₂, hr₂.le, rfl⟩
      obtain ⟨r₁, hr₁, rfl⟩ := hu_ray
      obtain ⟨r₂, hr₂, rfl⟩ := hv_ray
      have hsum_ne : r₁ + r₂ ≠ 0 := fun h0 ↦ by
        have hzero_w : (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
            (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
          have : (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
              (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
              ((r₁ + r₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, h0, Complex.ofReal_zero, zero_mul]
        rw [hzero_w] at hw
        exact zero_notMem_expFreqSet (k + 1) _ hw
      have hpos : 0 < r₁ + r₂ := lt_of_le_of_ne (add_nonneg hr₁ hr₂) hsum_ne.symm
      exact ⟨r₁ + r₂, hpos, by push_cast; ring⟩
  one_mem' := ⟨isExpPolyOfOrderLe_one_fun q, fun w hw ↦ by
    have h1 : (1 : ℂ → ℂ) = (Polynomial.C (1 : ℂ)).eval := by ext z; simp
    have h0 : IsExpPolyOfOrderLe 0 (1 : ℂ → ℂ) :=
      h1 ▸ isExpPolyOfOrderLe_polynomial_eval 0 (Polynomial.C 1)
    rcases q with _ | k
    · simp [expFreqSet_zero_of_isExpPolyOfOrderLe h0] at hw
    · simp [expFreqSet_eq_empty_of_isExpPolyOfOrderLe_pred (by omega : 1 ≤ k + 1)
        (h0.mono (Nat.zero_le _))] at hw⟩
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1, fun w hw ↦ ?_⟩
    rcases Finset.mem_union.mp (expFreqSet_add_subset q hf.1.isExpPoly hg.1.isExpPoly hw) with
      h1 | h2
    · exact hf.2 w h1
    · exact hg.2 w h2
  zero_mem' := ⟨isExpPolyOfOrderLe_zero_fun q, fun w hw ↦ by simp at hw⟩
  algebraMap_mem' c := ⟨isExpPolyOfOrderLe_const q c, fun w hw ↦ by
    have hc : (algebraMap ℂ (ℂ → ℂ) c) = (Polynomial.C c).eval := by ext z; simp
    have h0 : IsExpPolyOfOrderLe 0 (algebraMap ℂ (ℂ → ℂ) c) :=
      hc ▸ isExpPolyOfOrderLe_polynomial_eval 0 (Polynomial.C c)
    rcases q with _ | k
    · simp [expFreqSet_zero_of_isExpPolyOfOrderLe h0] at hw
    · simp [expFreqSet_eq_empty_of_isExpPolyOfOrderLe_pred (by omega : 1 ≤ k + 1)
        (h0.mono (Nat.zero_le _))] at hw⟩

/-- Carrier characterization of `Complex.expRaySubalgebra`. -/
theorem expRaySubalgebra_def (q : ℕ) (θ : ℝ) :
    (expRaySubalgebra q θ : Set (ℂ → ℂ)) =
      {f : ℂ → ℂ | IsExpPolyOfOrderLe q f ∧
        ∀ w ∈ expFreqSet q f, ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} :=
  rfl

/-- Membership characterization for `Complex.expRaySubalgebra`. -/
theorem mem_expRaySubalgebra {q : ℕ} {θ : ℝ} {f : ℂ → ℂ} :
    f ∈ expRaySubalgebra q θ ↔ IsExpPolyOfOrderLe q f ∧
      ∀ w ∈ expFreqSet q f, ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- Simplifier characterization of membership in `Complex.expRaySubalgebra`. -/
@[simp, grind =]
theorem mem_expRaySubalgebra_iff {q : ℕ} {θ : ℝ} {f : ℂ → ℂ} :
    f ∈ expRaySubalgebra q θ ↔ IsExpPolyOfOrderLe q f ∧
      ∀ w ∈ expFreqSet q f, ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- For `1 ≤ q`, every exponential polynomial of order at most `q - 1` belongs to
`Complex.expRaySubalgebra q θ`. -/
theorem isExpPolyOfOrderLe_pred_mem_expRaySubalgebra {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe (q - 1) f) : f ∈ expRaySubalgebra q θ := by
  refine mem_expRaySubalgebra_iff.mpr ⟨hf.mono (Nat.sub_le q 1), fun w hw ↦ ?_⟩
  simp [expFreqSet_eq_empty_of_isExpPolyOfOrderLe_pred hq hf] at hw

/-- For `1 ≤ q`, `expPolySubalgebra (q - 1) ≤ expRaySubalgebra q θ`. -/
theorem expPolySubalgebra_le_expRaySubalgebra {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) :
    expPolySubalgebra (q - 1) ≤ expRaySubalgebra q θ :=
  fun _ hf ↦ isExpPolyOfOrderLe_pred_mem_expRaySubalgebra hq θ (mem_expPolySubalgebra_iff.mp hf)

/-- `Complex.expRaySubalgebra q θ` is closed under complex differentiation. -/
theorem deriv_mem_expRaySubalgebra {q : ℕ} {θ : ℝ} {f : ℂ → ℂ} (hf : f ∈ expRaySubalgebra q θ) :
    deriv f ∈ expRaySubalgebra q θ := by
  obtain ⟨hf_ep, hf_ray⟩ := mem_expRaySubalgebra_iff.mp hf
  refine mem_expRaySubalgebra_iff.mpr ⟨hf_ep.deriv, fun w hw ↦ ?_⟩
  rcases q with _ | k
  · simp [expFreqSet_zero_of_isExpPolyOfOrderLe hf_ep.deriv] at hw
  · rw [expFreqSet_deriv (by omega : 1 ≤ k + 1) hf_ep] at hw
    exact hf_ray w hw

/-- `Complex.expRaySubalgebra q θ` is closed under iterated complex differentiation. -/
theorem iteratedDeriv_mem_expRaySubalgebra {q : ℕ} {θ : ℝ} {f : ℂ → ℂ}
    (hf : f ∈ expRaySubalgebra q θ) (k : ℕ) :
    iteratedDeriv k f ∈ expRaySubalgebra q θ := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact deriv_mem_expRaySubalgebra ih

private lemma expFreqSet_cexp_eval {q : ℕ} (hq : 1 ≤ q) (Q : ℂ[X]) :
    expFreqSet q (fun z ↦ Complex.exp (Q.eval z)) =
      if Q.coeff q = 0 then ∅ else {Q.coeff q} := by
  have hcoeff : (Q - Polynomial.C (Q.eval 0)).coeff q = Q.coeff q := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (by omega), sub_zero]
  have hne : Polynomial.C (Complex.exp (Q.eval 0)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Complex.exp_ne_zero _)
  rw [expFreqSet_def, expPolyCanonRepr_cexp_eval, Finsupp.support_single _ hne,
    Finset.image_singleton, hcoeff]
  split_ifs with h0
  · simp [h0]
  · exact Finset.erase_eq_of_notMem (by simp [Ne.symm h0])

/-- Every nowhere-vanishing element `u ∈ expRaySubalgebra q θ` (`1 ≤ q`) has the form
`u z = Complex.exp (w * z ^ q + p.eval z)` with `p.natDegree ≤ q - 1`, `w = 0` or `w` on the
open ray `θ`, reciprocal `(fun z ↦ (u z)⁻¹) ∈ expRaySubalgebra q (θ + Real.pi)`, and
`AreDualExpPoly u (fun z ↦ (u z)⁻¹)` whenever `w ≠ 0`. -/
theorem exists_eq_cexp_of_mem_expRaySubalgebra_of_ne_zero {q : ℕ} (hq : 1 ≤ q) {θ : ℝ}
    {u : ℂ → ℂ} (hu : u ∈ expRaySubalgebra q θ) (h0 : ∀ z : ℂ, u z ≠ 0) :
    ∃ w : ℂ, ∃ p : ℂ[X], p.natDegree ≤ q - 1 ∧
      (w = 0 ∨ ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∧
      (∀ z : ℂ, u z = Complex.exp (w * z ^ q + p.eval z)) ∧
      (fun z ↦ (u z)⁻¹) ∈ expRaySubalgebra q (θ + Real.pi) ∧
      (w ≠ 0 → AreDualExpPoly u (fun z ↦ (u z)⁻¹)) := by
  obtain ⟨hu_ep, hu_ray⟩ := mem_expRaySubalgebra_iff.mp hu
  obtain ⟨Q, hQdeg, hu_eq⟩ := hu_ep.exists_eq_cexp_polynomial_of_ne_zero h0
  let w : ℂ := Q.coeff q
  let p : ℂ[X] := Q - Polynomial.C w * Polynomial.X ^ q
  have hp_deg : p.natDegree ≤ q - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp only [p]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    have hnq : q ≤ n := by omega
    rcases eq_or_lt_of_le hnq with rfl | hgt
    · simp [w]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt hgt), hgt.ne']
  have hu_repr : ∀ z : ℂ, u z = Complex.exp (w * z ^ q + p.eval z) := fun z ↦ by
    rw [hu_eq z]
    dsimp only [p]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    congr 1
    ring
  have hu_fun : u = fun z ↦ Complex.exp (Q.eval z) := funext hu_eq
  have hu_freq : expFreqSet q u = if w = 0 then ∅ else {w} := by
    rw [hu_fun]; exact expFreqSet_cexp_eval hq Q
  have hw_ray : w = 0 ∨ ∃ r : ℝ, 0 < r ∧ w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · exact Or.inr (hu_ray w (by rw [hu_freq, ite_eq_right hw0]; exact Finset.mem_singleton_self w))
  let v : ℂ → ℂ := fun z ↦ (u z)⁻¹
  have hv_eq : ∀ z : ℂ, v z = Complex.exp ((-Q).eval z) := fun z ↦ by
    dsimp only [v]; rw [hu_eq z, ← Complex.exp_neg, Polynomial.eval_neg]
  have hv_fun : v = fun z ↦ Complex.exp ((-Q).eval z) := funext hv_eq
  have hv_ep : IsExpPolyOfOrderLe q v :=
    (isExpPolyOfOrderLe_cexp_eval (Q := -Q) (by simpa using hQdeg)).congr fun z ↦ (hv_eq z).symm
  have hv_freq : expFreqSet q v = if w = 0 then ∅ else {-w} := by
    rw [hv_fun, expFreqSet_cexp_eval hq (-Q)]; simp [w]
  have hv_mem : v ∈ expRaySubalgebra q (θ + Real.pi) := by
    refine mem_expRaySubalgebra_iff.mpr ⟨hv_ep, fun lam hlam ↦ ?_⟩
    rw [hv_freq] at hlam
    split_ifs at hlam with hw0
    · simp at hlam
    · rw [Finset.mem_singleton] at hlam
      subst hlam
      rcases hw_ray with hw0' | ⟨r, hr, hw_r⟩
      · exact absurd hw0' hw0
      · exact ⟨r, hr, by rw [hw_r, exp_real_add_pi_mul_I]; ring⟩
  refine ⟨w, p, hp_deg, hw_ray, hu_repr, hv_mem, fun hw0 ↦ ?_⟩
  have hu_ord : exactExpOrder u = q := by
    rw [hu_fun, exactExpOrder_cexp_eval]
    refine le_antisymm hQdeg ?_
    by_contra! hlt
    exact hw0 (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
  have hv_ord : exactExpOrder v = q := by
    rw [hv_fun, exactExpOrder_cexp_eval, Polynomial.natDegree_neg]
    refine le_antisymm hQdeg ?_
    by_contra! hlt
    exact hw0 (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
  rcases hw_ray with hw0' | ⟨r, hr, hw_r⟩
  · exact absurd hw0' hw0
  · refine (areDualExpPoly_def u v).mpr ⟨hu_ep.isExpPoly, hv_ep.isExpPoly, hu_ord ▸ hq,
      hu_ord.trans hv_ord.symm, θ, fun w' hw' ↦ ?_, fun lam hlam ↦ ?_⟩
    · rw [hu_ord, hu_freq, ite_eq_right hw0, Finset.mem_singleton] at hw'
      subst hw'; exact ⟨r, hr, hw_r⟩
    · rw [hv_ord, hv_freq, ite_eq_right hw0, Finset.mem_singleton] at hlam
      subst hlam; exact ⟨r, hr, by rw [hw_r, exp_real_add_pi_mul_I]; ring⟩

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Witness: `fun z ↦ Complex.exp (z ^ q)` (`1 ≤ q`) is simple and has commensurable frequencies. -/
theorem hasCommensurableExpFreqs_cexp_pow {q : ℕ} (hq : 1 ≤ q) :
    HasCommensurableExpFreqs (fun z ↦ Complex.exp (z ^ q)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (z ^ q)
  have hf_eq : f = fun z ↦ Complex.exp ((Polynomial.X ^ q : ℂ[X]).eval z) := by
    ext z; simp [f]
  have hf_ep : IsExpPoly f := hf_eq ▸ (isExpPolyOfOrderLe_cexp_eval (Q := Polynomial.X ^ q)
    (by rw [Polynomial.natDegree_X_pow])).isExpPoly
  have hord : exactExpOrder f = q := by
    rw [hf_eq, exactExpOrder_cexp_eval, Polynomial.natDegree_X_pow]
  have hfreq : expFreqSet q f = {1} := by
    rw [hf_eq, expFreqSet_cexp_eval hq]; simp
  refine (hasCommensurableExpFreqs_def f).mpr
    ⟨isSimpleExpPoly_of_common_factor hf_ep (hord ▸ hq) one_ne_zero ?_, 1, one_ne_zero, ?_⟩
  · intro w hw; rw [hord, hfreq, Finset.mem_singleton] at hw; exact ⟨1, le_rfl, by simp [hw]⟩
  · intro w hw; rw [hord, hfreq, Finset.mem_singleton] at hw; exact ⟨1, le_rfl, by simp [hw]⟩

/-- Witness: `fun z ↦ Complex.exp (z ^ q)` and `fun z ↦ Complex.exp (-z ^ q)` (`1 ≤ q`) are
strongly dual. -/
theorem areStronglyDualExpPoly_cexp_pos_neg {q : ℕ} (hq : 1 ≤ q) :
    AreStronglyDualExpPoly (fun z ↦ Complex.exp (z ^ q)) (fun z ↦ Complex.exp (-z ^ q)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (z ^ q)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ q)
  have hf_ep : IsExpPoly f := (isExpPolyOfOrderLe_cexp_pow q).isExpPoly
  have hg_ep : IsExpPoly g :=
    (isExpPolyOfOrderLe_cexp_mul_pow (n := q) (q := q) (-1) le_rfl).congr
      (fun z ↦ by simp [g]) |>.isExpPoly
  have hfq : exactExpOrder f = q := by
    have : f = fun z ↦ Complex.exp ((Polynomial.X ^ q : ℂ[X]).eval z) := by ext z; simp [f]
    rw [this, exactExpOrder_cexp_eval, Polynomial.natDegree_X_pow]
  have hgq : exactExpOrder g = q := by
    have : g = fun z ↦ Complex.exp ((-Polynomial.X ^ q : ℂ[X]).eval z) := by ext z; simp [g]
    rw [this, exactExpOrder_cexp_eval, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  refine (areStronglyDualExpPoly_iff_exists_sum_pow hq hf_ep hg_ep hfq hgq).mpr ?_
  refine ⟨1, one_ne_zero, 1, le_rfl,
    (fun j _ ↦ if j = 1 then (1 : ℂ) else 0), (fun i _ ↦ if i = 1 then (1 : ℂ) else 0),
    ?_, ?_, ?_, ?_,
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
      fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (0 : ℂ))⟩,
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
      fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (0 : ℂ))⟩,
    Or.inl fun i hi j hj _ _ ↦ by
      have hi1 : i = 1 := by have := Finset.mem_Icc.mp hi; omega
      have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
      omega⟩
  · intro j _
    dsimp only
    split_ifs
    · exact isExpPolyOfOrderLe_one_fun (q - 1)
    · exact isExpPolyOfOrderLe_zero_fun (q - 1)
  · intro i _
    dsimp only
    split_ifs
    · exact isExpPolyOfOrderLe_one_fun (q - 1)
    · exact isExpPolyOfOrderLe_zero_fun (q - 1)
  · intro z; simp [f]
  · intro z; simp [g]

/-- Negative witness: `fun z ↦ Complex.exp (z ^ q)` (`1 ≤ q`) is not dual to itself. -/
theorem not_areDualExpPoly_cexp_pow_self {q : ℕ} (hq : 1 ≤ q) :
    ¬ AreDualExpPoly (fun z ↦ Complex.exp (z ^ q)) (fun z ↦ Complex.exp (z ^ q)) := by
  intro h
  obtain ⟨-, -, -, -, θ, hθ1, hθ2⟩ := (areDualExpPoly_def _ _).mp h
  have hfun : (fun z : ℂ ↦ Complex.exp (z ^ q)) =
      fun z ↦ Complex.exp ((Polynomial.X ^ q : ℂ[X]).eval z) := by ext z; simp
  have hord : exactExpOrder (fun z ↦ Complex.exp (z ^ q)) = q := by
    rw [hfun, exactExpOrder_cexp_eval, Polynomial.natDegree_X_pow]
  have hmem : (1 : ℂ) ∈ expFreqSet (exactExpOrder (fun z ↦ Complex.exp (z ^ q)))
      (fun z ↦ Complex.exp (z ^ q)) := by
    rw [hord, hfun, expFreqSet_cexp_eval hq]; simp
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := hθ1 1 hmem
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := hθ2 1 hmem
  rw [exp_real_add_pi_mul_I] at hr₂_eq
  have h1 : (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := hr₁_eq.symm
  have h2 : (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = -1 := by linear_combination hr₂_eq
  have hmul0 : ((r₁ + r₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
    push_cast
    linear_combination h1 + h2
  have hzero := (mul_eq_zero.mp hmul0).resolve_right (Complex.exp_ne_zero _)
  have hr0 : r₁ + r₂ = 0 := Complex.ofReal_eq_zero.mp hzero
  linarith

end Complex
