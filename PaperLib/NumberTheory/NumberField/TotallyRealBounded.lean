module

public import TauCeti.NumberTheory.NumberField.TotallyPositive

import Mathlib.FieldTheory.PrimeField

/-!
# Bounded Totally Positive Integral Elements in Totally Real Number Fields

Let $K$ be a field with real embeddings $\sigma : K \hookrightarrow \mathbb{R}$, and write
`NumberField.IsTotallyPositive x` for strict positivity of $x \in K$ at every real infinite place.
This module develops additive, sum-of-squares, and real-embedding closure laws for totally positive
elements, together with Minkowski-type finiteness theorems for bounded algebraic integers and
bounded-denominator totally positive partitions of unity in totally real number fields.

1. **Additive, sum-of-squares, and real-embedding characterization of total positivity**:
   `NumberField.IsTotallyPositive` is closed under addition (`NumberField.IsTotallyPositive.add`),
   nonempty finite sums (`NumberField.isTotallyPositive_sum`), division
   (`NumberField.isTotallyPositive_div`), and finite sums of squares with at least one nonzero term
   (`NumberField.isTotallyPositive_sum_sq`, `NumberField.isTotallyPositive_sq_add_sq`). For any
   field $K$, total positivity is equivalent to strict positivity under every ring homomorphism
   $\sigma : K \to \mathbb{R}$ (`NumberField.isTotallyPositive_iff_forall_ringHom_real`). In
   particular, every summand $f(i)$ of a totally positive partition of unity
   $\sum_{j \in s} f(j) = 1$ satisfies $0 < \sigma(f(i)) \le 1$ and $|\sigma(f(i))| \le 1$ at every
   real embedding $\sigma$ (`NumberField.IsTotallyPositive.bounds_of_sum_eq_one`,
   `NumberField.IsTotallyPositive.abs_le_one_of_sum_eq_one`).
2. **Finiteness of bounded algebraic integers in totally real number fields**:
   When $K$ is a totally real number field, every complex embedding $K \hookrightarrow \mathbb{C}$
   factors through a real embedding $K \hookrightarrow \mathbb{R}$. Consequently,
   `NumberField.Embeddings.finite_of_norm_le` yields finiteness of the set of algebraic integers in
   $\mathcal{O}_K$ whose real conjugates all have absolute value at most $R$
   (`NumberField.finite_ringOfIntegers_of_forall_realEmbedding_abs_le`,
   `NumberField.finite_algebraMap_ringOfIntegers_of_forall_realEmbedding_abs_le`), and, for any
   nonzero denominator $D \in \mathbb{Z} \setminus \{0\}$, finiteness of elements $x \in K$ with
   $D x \in \mathcal{O}_K$ and uniformly bounded real conjugates
   (`NumberField.finite_of_mul_mem_ringOfIntegers_and_abs_le`). Combining this with the
   unit-interval bound shows that only finitely many elements of $K$ with fixed denominator
   $D \ne 0$ can appear as a summand in a totally positive partition of unity
   (`NumberField.finite_totallyPositive_unitSum_boundedDenom`).
3. **Lifting commensurable real families with totally positive squared scales**:
   Given a real embedding $\iota : K \hookrightarrow \mathbb{R}$ and real tuples
   $c, h : \mathrm{Fin}\,n \to \mathbb{R}$ with $\sum_j c_j h_j = 1$, positive rational
   commensurability of the ratios $h_j / c_j$, and squared scales $c_j^2 = \iota(u_j)$ for totally
   positive $u_j \in K$ (in particular, nontrivial sums of two squares $u_j = a_j^2 + b_j^2$), the
   products $c_j h_j$ lift simultaneously to a totally positive partition of unity in $K$
   (`NumberField.exists_totallyPositive_unitSum_of_commensurable`,
   `NumberField.exists_totallyPositive_unitSum_of_commensurable_sq_sum`). Consequently, when $K$ is
   totally real and $D \in \mathbb{Z} \setminus \{0\}$ is fixed, any set of real numbers arising as
   a product $c_i h_i$ from such families with $D (c_i h_i) \in \iota(\mathcal{O}_K)$ is finite
   (`NumberField.finite_set_of_commensurable_totallyPositive_unitSum`).
4. **Prime subfield $\mathbb{Q}$ and concrete witnesses on $\mathbb{Q}$**:
   We equip the prime subfield `(⊥ : Subfield F)` of any characteristic-zero field `F` with a
   `NumberField` instance (`NumberField.instNumberFieldBotSubfield`, complementing
   `Subfield.isTotallyReal_bot`), equip `(⊥ : Subfield ℝ)` with its canonical ring isomorphism to
   `ℚ` (`NumberField.botSubfieldRealEquivRat`), and record explicit positive and negative witnesses
   on $\mathbb{Q}$ separating totally positive elements from $0$ and $-1$, identifying the bounded
   integers $\{\alpha \in \mathcal{O}_{\mathbb{Q}} : |\alpha| \le 1\}$ with $\{-1, 0, 1\}$,
   exhibiting $1/2$ as a bounded-denominator totally positive partition summand, and proving that
   dropping either integrality or $D \ne 0$ yields an infinite set.

## Main declarations

- `NumberField.IsTotallyPositive.add`, `NumberField.isTotallyPositive_sum`,
  `NumberField.isTotallyPositive_div`, `NumberField.isTotallyPositive_sum_sq`,
  `NumberField.isTotallyPositive_sq_add_sq`: additive, division, and sum-of-squares closure of
  `NumberField.IsTotallyPositive`.
- `NumberField.isTotallyPositive_iff_forall_ringHom_real`,
  `NumberField.IsTotallyPositive.pos_of_ringHom_real`,
  `NumberField.IsTotallyPositive.ne_zero_of_ringHom_real`,
  `NumberField.IsTotallyReal.nonempty_ringHom_real`,
  `NumberField.not_isTotallyPositive_zero`,
  `NumberField.not_isTotallyPositive_neg_of_isTotallyPositive`: real-embedding characterization and
  nonvanishing / sign-separation properties.
- `NumberField.IsTotallyPositive.bounds_of_sum_eq_one`,
  `NumberField.IsTotallyPositive.abs_le_one_of_sum_eq_one`: unit-interval archimedean bounds on
  summands of a totally positive partition of unity.
- `NumberField.finite_algebraMap_ringOfIntegers_of_forall_realEmbedding_abs_le`,
  `NumberField.finite_ringOfIntegers_of_forall_realEmbedding_abs_le`,
  `NumberField.finite_of_mul_mem_ringOfIntegers_and_abs_le`,
  `NumberField.finite_totallyPositive_unitSum_boundedDenom`: finiteness of bounded algebraic
  integers and bounded-denominator totally positive partition summands in totally real number
  fields.
- `NumberField.exists_totallyPositive_unitSum_of_commensurable`,
  `NumberField.exists_totallyPositive_unitSum_of_commensurable_sq_sum`,
  `NumberField.finite_set_of_commensurable_totallyPositive_unitSum`: lifting commensurable real
  families with totally positive (sum-of-squares) squared scales to totally positive partitions of
  unity and deducing finiteness.
- `NumberField.instNumberFieldBotSubfield`, `NumberField.botSubfieldRealEquivRat`,
  `NumberField.botSubfieldRealEquivRat_symm_toRingHom`,
  `NumberField.botSubfieldRealEquivRat_symm_apply`,
  `NumberField.coe_botSubfieldRealEquivRat_apply`: `NumberField` instance on `(⊥ : Subfield F)` in
  characteristic zero and canonical ring isomorphism `(⊥ : Subfield ℝ) ≃+* ℚ`.
- `NumberField.isTotallyPositive_two_rat`, `NumberField.not_isTotallyPositive_zero_rat`,
  `NumberField.not_isTotallyPositive_neg_one_rat`,
  `NumberField.ringOfIntegers_rat_abs_le_one_eq`,
  `NumberField.algebraMap_ringOfIntegers_rat_abs_le_one_eq`,
  `NumberField.half_mem_totallyPositive_unitSum_boundedDenom_rat`,
  `NumberField.infinite_rat_forall_realEmbedding_abs_le_one`,
  `NumberField.infinite_rat_zero_denom_abs_le_one`: concrete positive, negative, and sharpness
  witnesses on $\mathbb{Q}$.
-/

@[expose] public section

open NumberField InfinitePlace

namespace NumberField

section AdditiveClosure

variable {K : Type*} [Field K]

/-- Totally positive elements are closed under addition: a sum of positive reals is positive at
every real infinite place. -/
theorem IsTotallyPositive.add {x y : K} (hx : IsTotallyPositive x) (hy : IsTotallyPositive y) :
    IsTotallyPositive (x + y) :=
  isTotallyPositive_iff.mpr fun w hw ↦ by
    rw [map_add]
    exact add_pos (isTotallyPositive_iff.mp hx w hw) (isTotallyPositive_iff.mp hy w hw)

/-- A nonempty finite sum of totally positive elements is totally positive. -/
theorem isTotallyPositive_sum {ι : Type*} {s : Finset ι} {f : ι → K} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, IsTotallyPositive (f i)) : IsTotallyPositive (∑ i ∈ s, f i) :=
  isTotallyPositive_iff.mpr fun w hw ↦ by
    rw [map_sum]
    exact Finset.sum_pos (fun i hi ↦ isTotallyPositive_iff.mp (hf i hi) w hw) hs

/-- Totally positive elements are closed under division. -/
theorem isTotallyPositive_div {x y : K} (hx : IsTotallyPositive x) (hy : IsTotallyPositive y) :
    IsTotallyPositive (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- A finite sum of squares with at least one nonzero term is totally positive. -/
theorem isTotallyPositive_sum_sq {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∃ i ∈ s, f i ≠ 0) : IsTotallyPositive (∑ i ∈ s, f i ^ 2) := by
  classical
  refine isTotallyPositive_iff.mpr fun w hw ↦ ?_
  obtain ⟨i, hi, hfi⟩ := h
  rw [map_sum]
  have hterm : 0 < embedding_of_isReal hw (f i ^ 2) := by
    rw [map_pow]
    exact sq_pos_iff.mpr ((map_ne_zero _).mpr hfi)
  have hnonneg : ∀ j ∈ s, 0 ≤ embedding_of_isReal hw (f j ^ 2) := fun j _ ↦ by
    rw [map_pow]
    exact sq_nonneg _
  exact Finset.sum_pos' hnonneg ⟨i, hi, hterm⟩

/-- A sum of two squares `a ^ 2 + b ^ 2` with at least one nonzero summand is totally positive. -/
theorem isTotallyPositive_sq_add_sq {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    IsTotallyPositive (a ^ 2 + b ^ 2) := by
  refine isTotallyPositive_iff.mpr fun w hw ↦ ?_
  rw [map_add, map_pow, map_pow]
  rcases h with ha | hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr ((map_ne_zero _).mpr ha)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr ((map_ne_zero _).mpr hb))

/-- An element of a field is totally positive if and only if its image under every real embedding
`σ : K →+* ℝ` is strictly positive. -/
theorem isTotallyPositive_iff_forall_ringHom_real {x : K} :
    IsTotallyPositive x ↔ ∀ σ : K →+* ℝ, 0 < σ x := by
  constructor
  · intro hx σ
    let φ : K →+* ℂ := Complex.ofRealHom.comp σ
    have hφ : ComplexEmbedding.IsReal φ := by
      rw [ComplexEmbedding.isReal_iff]
      ext y
      simp [φ]
    have hw : (InfinitePlace.mk φ).IsReal := InfinitePlace.isReal_mk_iff.mpr hφ
    have hpos : 0 < embedding_of_isReal hw x := isTotallyPositive_iff.mp hx (InfinitePlace.mk φ) hw
    have heq : embedding_of_isReal hw x = σ x := by
      apply Complex.ofReal_injective
      rw [embedding_of_isReal_apply hw, embedding_mk_eq_of_isReal hφ]
      rfl
    rwa [heq] at hpos
  · intro h
    exact isTotallyPositive_iff.mpr fun w hw ↦ h (embedding_of_isReal hw)

/-- A totally positive element is strictly positive under every real embedding `K →+* ℝ`. -/
theorem IsTotallyPositive.pos_of_ringHom_real {x : K} (hx : IsTotallyPositive x)
    (σ : K →+* ℝ) : 0 < σ x :=
  isTotallyPositive_iff_forall_ringHom_real.mp hx σ

/-- A totally positive element in a field admitting a real embedding is nonzero. -/
theorem IsTotallyPositive.ne_zero_of_ringHom_real {x : K} (hx : IsTotallyPositive x)
    (σ : K →+* ℝ) : x ≠ 0 := by
  intro h0
  have hpos := hx.pos_of_ringHom_real σ
  rw [h0, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Every summand of a totally positive partition of unity `∑ j ∈ s, f j = 1` lies in `(0, 1]`
under every real embedding `σ : K →+* ℝ`. -/
theorem IsTotallyPositive.bounds_of_sum_eq_one {ι : Type*} {s : Finset ι} {f : ι → K} {i : ι}
    (hi : i ∈ s) (hpos : ∀ j ∈ s, IsTotallyPositive (f j)) (hsum : ∑ j ∈ s, f j = 1)
    (σ : K →+* ℝ) : 0 < σ (f i) ∧ σ (f i) ≤ 1 := by
  have hfi : 0 < σ (f i) := (hpos i hi).pos_of_ringHom_real σ
  refine ⟨hfi, ?_⟩
  have hle : σ (f i) ≤ ∑ j ∈ s, σ (f j) :=
    Finset.single_le_sum (fun j hj ↦ ((hpos j hj).pos_of_ringHom_real σ).le) hi
  rwa [← map_sum, hsum, map_one] at hle

/-- Every summand of a totally positive partition of unity `∑ j ∈ s, f j = 1` has absolute value
at most `1` under every real embedding `σ : K →+* ℝ`. -/
theorem IsTotallyPositive.abs_le_one_of_sum_eq_one {ι : Type*} {s : Finset ι} {f : ι → K} {i : ι}
    (hi : i ∈ s) (hpos : ∀ j ∈ s, IsTotallyPositive (f j)) (hsum : ∑ j ∈ s, f j = 1)
    (σ : K →+* ℝ) : |σ (f i)| ≤ 1 := by
  have ⟨hlo, hhi⟩ := IsTotallyPositive.bounds_of_sum_eq_one hi hpos hsum σ
  rwa [abs_of_pos hlo]

/-- Every totally real number field admits at least one real embedding `K →+* ℝ`. -/
theorem IsTotallyReal.nonempty_ringHom_real [NumberField K] [IsTotallyReal K] :
    Nonempty (K →+* ℝ) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact ⟨embedding_of_isReal (IsTotallyReal.isReal w)⟩

/-- In a totally real number field, `0` is not totally positive. -/
theorem not_isTotallyPositive_zero [NumberField K] [IsTotallyReal K] :
    ¬ IsTotallyPositive (0 : K) := by
  obtain ⟨σ⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  intro h0
  exact h0.ne_zero_of_ringHom_real σ rfl

/-- In a totally real number field, the negation of a totally positive element is not totally
positive. -/
theorem not_isTotallyPositive_neg_of_isTotallyPositive [NumberField K] [IsTotallyReal K]
    {x : K} (hx : IsTotallyPositive x) : ¬ IsTotallyPositive (-x) := by
  obtain ⟨σ⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  intro hneg
  have h1 : 0 < σ x := hx.pos_of_ringHom_real σ
  have h2 : 0 < σ (-x) := hneg.pos_of_ringHom_real σ
  rw [map_neg] at h2
  linarith

end AdditiveClosure

section MinkowskiFiniteness

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- In a totally real number field, only finitely many elements of `K` belong to the ring of
integers `𝓞 K` and have all real conjugates bounded in absolute value by `R`. -/
theorem finite_algebraMap_ringOfIntegers_of_forall_realEmbedding_abs_le (R : ℝ) :
    {x : K | (∃ α : 𝓞 K, (α : K) = x) ∧ ∀ σ : K →+* ℝ, |σ x| ≤ R}.Finite := by
  refine (NumberField.Embeddings.finite_of_norm_le K ℂ R).subset ?_
  rintro x ⟨⟨α, rfl⟩, hbdd⟩
  refine ⟨α.property, fun φ ↦ ?_⟩
  have hφ : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
  have hnorm : ‖φ (α : K)‖ = |hφ.embedding (α : K)| := by
    rw [← hφ.coe_embedding_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact hbdd hφ.embedding

/-- In a totally real number field, only finitely many algebraic integers `α : 𝓞 K` have all real
conjugates bounded in absolute value by `R`. -/
theorem finite_ringOfIntegers_of_forall_realEmbedding_abs_le (R : ℝ) :
    {α : 𝓞 K | ∀ σ : K →+* ℝ, |σ (α : K)| ≤ R}.Finite := by
  have hfin := finite_algebraMap_ringOfIntegers_of_forall_realEmbedding_abs_le (K := K) R
  refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
  intro α hα
  exact ⟨⟨α, rfl⟩, hα⟩

/-- In a totally real number field, for any nonzero integer denominator `D : ℤ` and any real bound
`R : ℝ`, only finitely many elements `x : K` satisfy `D * x ∈ 𝓞 K` and `|σ x| ≤ R` for every real
embedding `σ : K →+* ℝ`. -/
theorem finite_of_mul_mem_ringOfIntegers_and_abs_le {D : ℤ} (hD : D ≠ 0) (R : ℝ) :
    {x : K | (∃ α : 𝓞 K, (α : K) = (D : K) * x) ∧ ∀ σ : K →+* ℝ, |σ x| ≤ R}.Finite := by
  have hDK : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hfin :=
    finite_algebraMap_ringOfIntegers_of_forall_realEmbedding_abs_le (K := K) (|(D : ℝ)| * R)
  refine (hfin.preimage ((mul_right_injective₀ hDK).injOn)).subset ?_
  rintro x ⟨hint, hbdd⟩
  refine ⟨hint, fun σ ↦ ?_⟩
  rw [map_mul, map_intCast, abs_mul]
  exact mul_le_mul_of_nonneg_left (hbdd σ) (abs_nonneg _)

/-- In a totally real number field, for any nonzero integer denominator `D : ℤ`, only finitely many
elements `x : K` with `D * x ∈ 𝓞 K` can occur as a summand in a totally positive partition of unity
`∑ j : Fin n, f j = 1`. -/
theorem finite_totallyPositive_unitSum_boundedDenom {D : ℤ} (hD : D ≠ 0) :
    {x : K | (∃ α : 𝓞 K, (α : K) = (D : K) * x) ∧
      ∃ (n : ℕ) (f : Fin n → K) (i : Fin n),
        (∀ j, IsTotallyPositive (f j)) ∧ (∑ j, f j = 1) ∧ f i = x}.Finite := by
  refine (finite_of_mul_mem_ringOfIntegers_and_abs_le (K := K) hD 1).subset ?_
  rintro x ⟨hint, n, f, i, hpos, hsum, rfl⟩
  exact ⟨hint, fun σ ↦ IsTotallyPositive.abs_le_one_of_sum_eq_one
    (Finset.mem_univ i) (fun j _ ↦ hpos j) hsum σ⟩

end MinkowskiFiniteness

section CommensurableLifting

/-- **Lifting commensurable real families with totally positive squared scales.** Given a real
embedding `ι : K →+* ℝ` and tuples `c, h : Fin n → ℝ` with `∑ j, c j * h j = 1`, positive rational
commensurability of the ratios `h j / c j`, and squared scales `c j ^ 2 = ι u` for totally positive
`u : K`, there exists a totally positive partition of unity `f : Fin n → K` satisfying
`ι (f j) = c j * h j` for every `j`. -/
theorem exists_totallyPositive_unitSum_of_commensurable {K : Type*} [Field K] (ι : K →+* ℝ)
    {n : ℕ} {c h : Fin n → ℝ} (i : Fin n)
    (hsum : ∑ j, c j * h j = 1)
    (hcomm : ∀ j, ∃ q : ℚ, 0 < q ∧ h j / c j = (q : ℝ) * (h i / c i))
    (hscale : ∀ j, ∃ u : K, IsTotallyPositive u ∧ c j ^ 2 = ι u) :
    ∃ f : Fin n → K, (∀ j, IsTotallyPositive (f j)) ∧ (∑ j, f j = 1) ∧
      ∀ j, ι (f j) = c j * h j := by
  choose q hqpos hratio using hcomm
  choose u hupos hu using hscale
  let v : Fin n → K := fun j ↦ (q j : K) * u j
  have hvpos : ∀ j, IsTotallyPositive (v j) := fun j ↦
    (isTotallyPositive_ratCast (hqpos j)).mul (hupos j)
  have hterm : ∀ j, c j * h j = ι (v j) * (h i / c i) := by
    intro j
    have hcsq_pos : 0 < c j ^ 2 := by
      rw [hu j]
      exact (hupos j).pos_of_ringHom_real ι
    have hcne : c j ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hcsq_pos
      exact lt_irrefl 0 hcsq_pos
    calc
      c j * h j = c j ^ 2 * (h j / c j) := by
        rw [sq, mul_assoc, mul_div_cancel₀ _ hcne]
      _ = ι (u j) * ((q j : ℝ) * (h i / c i)) := by
        rw [hu j, hratio j]
      _ = ((q j : ℝ) * ι (u j)) * (h i / c i) := by ring
      _ = ι (v j) * (h i / c i) := by
        simp [v, map_mul, map_ratCast]
  let S : K := ∑ j, v j
  have hSpos : IsTotallyPositive S :=
    isTotallyPositive_sum ⟨i, Finset.mem_univ i⟩ (fun j _ ↦ hvpos j)
  have hSne : S ≠ 0 := hSpos.ne_zero_of_ringHom_real ι
  have hιS_mul : ι S * (h i / c i) = 1 := by
    calc
      ι S * (h i / c i) = (∑ j, ι (v j)) * (h i / c i) := by rw [map_sum]
      _ = ∑ j, ι (v j) * (h i / c i) := Finset.sum_mul _ _ _
      _ = ∑ j, c j * h j := Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
      _ = 1 := hsum
  have hratio_i : h i / c i = (ι S)⁻¹ :=
    eq_inv_of_mul_eq_one_right hιS_mul
  refine ⟨fun j ↦ v j / S, fun j ↦ isTotallyPositive_div (hvpos j) hSpos, ?_, fun j ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hSne]
  · rw [map_div₀, div_eq_mul_inv, ← hratio_i, ← hterm j]

/-- Given a real embedding `ι : K →+* ℝ`, an integer denominator `D : ℤ`, and real tuples
`c, h : Fin n → ℝ` with `∑ j, c j * h j = 1`, positive rational commensurability of `h j / c j`,
squared scales `c j ^ 2 = ι (a ^ 2 + b ^ 2)` with `a ≠ 0 ∨ b ≠ 0`, and
`D * (c i * h i) ∈ ι (𝓞 K)`, the product `c i * h i` lifts to an element `x : K` with
`D * x ∈ 𝓞 K` and `0 < σ x ≤ 1` for every real embedding `σ : K →+* ℝ`. -/
theorem exists_totallyPositive_unitSum_of_commensurable_sq_sum {K : Type*} [Field K]
    (ι : K →+* ℝ) (D : ℤ) {n : ℕ} {c h : Fin n → ℝ} (i : Fin n)
    (hsum : ∑ j, c j * h j = 1)
    (hcomm : ∀ j, ∃ q : ℚ, 0 < q ∧ h j / c j = (q : ℝ) * (h i / c i))
    (hsq : ∀ j, ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ c j ^ 2 = ι (a ^ 2 + b ^ 2))
    (hint : ∃ α : 𝓞 K, ι (α : K) = (D : ℝ) * (c i * h i)) :
    ∃ x : K, ι x = c i * h i ∧ (∃ α : 𝓞 K, (α : K) = (D : K) * x) ∧
      (∀ σ : K →+* ℝ, 0 < σ x ∧ σ x ≤ 1) := by
  have hscale : ∀ j, ∃ u : K, IsTotallyPositive u ∧ c j ^ 2 = ι u := by
    intro j
    obtain ⟨a, b, hab, hcj⟩ := hsq j
    exact ⟨a ^ 2 + b ^ 2, isTotallyPositive_sq_add_sq hab, hcj⟩
  obtain ⟨f, hfpos, hfsum, hfi⟩ :=
    exists_totallyPositive_unitSum_of_commensurable ι i hsum hcomm hscale
  obtain ⟨α, hα⟩ := hint
  refine ⟨f i, hfi i, ⟨α, ?_⟩, fun σ ↦ IsTotallyPositive.bounds_of_sum_eq_one
    (Finset.mem_univ i) (fun j _ ↦ hfpos j) hfsum σ⟩
  apply ι.injective
  rw [hα, map_mul, map_intCast, hfi i]

/-- **Finiteness of bounded-denominator commensurable sum-of-squares unit-sum products.** Let `K`
be a totally real number field with real embedding `ι : K →+* ℝ` and let `D : ℤ` be nonzero. Any
set `S : Set ℝ` whose elements each arise as `a = c i * h i` from a commensurable family
`c, h : Fin n → ℝ` with `∑ j, c j * h j = 1`, squared scales `c j ^ 2 = ι (a₀ ^ 2 + b₀ ^ 2)`
(`a₀ ≠ 0 ∨ b₀ ≠ 0`), and `D * a ∈ ι (𝓞 K)` is finite. -/
theorem finite_set_of_commensurable_totallyPositive_unitSum
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (ι : K →+* ℝ) {D : ℤ} (hD : D ≠ 0)
    {S : Set ℝ}
    (hS : ∀ a ∈ S, ∃ (n : ℕ) (c h : Fin n → ℝ) (i : Fin n),
      c i * h i = a ∧
      (∑ j, c j * h j = 1) ∧
      (∀ j, ∃ q : ℚ, 0 < q ∧ h j / c j = (q : ℝ) * (h i / c i)) ∧
      (∀ j, ∃ a₀ b₀ : K, (a₀ ≠ 0 ∨ b₀ ≠ 0) ∧ c j ^ 2 = ι (a₀ ^ 2 + b₀ ^ 2)) ∧
      ∃ α : 𝓞 K, ι (α : K) = (D : ℝ) * a) :
    S.Finite := by
  have hfin : (ι '' {x : K | (∃ α : 𝓞 K, (α : K) = (D : K) * x) ∧
      ∀ σ : K →+* ℝ, |σ x| ≤ 1}).Finite :=
    (finite_of_mul_mem_ringOfIntegers_and_abs_le (K := K) hD 1).image ι
  refine hfin.subset ?_
  intro a ha
  obtain ⟨n, c, h, i, rfl, hsum, hcomm, hsq, hint⟩ := hS a ha
  obtain ⟨x, hxι, hxint, hxbdd⟩ :=
    exists_totallyPositive_unitSum_of_commensurable_sq_sum ι D i hsum hcomm hsq hint
  refine ⟨x, ⟨hxint, fun σ ↦ ?_⟩, hxι⟩
  have ⟨hlo, hhi⟩ := hxbdd σ
  rwa [abs_of_pos hlo]

end CommensurableLifting

section RationalWitnesses

/-- Positive witness: `2 : ℚ` is totally positive in the totally real number field `ℚ`. -/
theorem isTotallyPositive_two_rat : IsTotallyPositive (2 : ℚ) :=
  isTotallyPositive_intCast (K := ℚ) (n := 2) (by norm_num)

/-- Negative witness: `0 : ℚ` is not totally positive. -/
theorem not_isTotallyPositive_zero_rat : ¬ IsTotallyPositive (0 : ℚ) :=
  not_isTotallyPositive_zero (K := ℚ)

/-- Negative witness: `-1 : ℚ` is not totally positive. -/
theorem not_isTotallyPositive_neg_one_rat : ¬ IsTotallyPositive (-1 : ℚ) :=
  not_isTotallyPositive_neg_of_isTotallyPositive (K := ℚ) isTotallyPositive_one

/-- Explicit positive witness for bounded algebraic integers in `ℚ`: the elements of `𝓞 ℚ`
satisfying `|σ x| ≤ 1` for every real embedding `σ : ℚ →+* ℝ` are precisely `{-1, 0, 1}`. -/
theorem algebraMap_ringOfIntegers_rat_abs_le_one_eq :
    {x : ℚ | (∃ α : 𝓞 ℚ, (α : ℚ) = x) ∧ ∀ σ : ℚ →+* ℝ, |σ x| ≤ 1} = {-1, 0, 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨α, rfl⟩, hbdd⟩
    let k : ℤ := Rat.ringOfIntegersEquiv α
    have hαk : (α : ℚ) = (k : ℚ) := by
      have h := Rat.ringOfIntegersEquiv.symm_apply_apply α
      have hval : ((Rat.ringOfIntegersEquiv.symm k : 𝓞 ℚ) : ℚ) = (k : ℚ) := by
        simp [Rat.ringOfIntegersEquiv]
      rw [← hval, ← h]
    have hle : |(k : ℝ)| ≤ 1 := by
      have h1 := hbdd (Rat.castHom ℝ)
      rw [hαk] at h1
      simpa using h1
    have hki : -1 ≤ k ∧ k ≤ 1 := by
      have h1 : (-1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 := abs_le.mp hle
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    rw [hαk]
    have hkcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hkcases with hk | hk | hk <;> simp [hk]
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨-1, by simp⟩, fun σ ↦ by simp⟩
    · refine ⟨⟨0, by simp⟩, fun σ ↦ by simp⟩
    · refine ⟨⟨1, by simp⟩, fun σ ↦ by simp⟩

/-- Explicit positive witness for `finite_ringOfIntegers_of_forall_realEmbedding_abs_le` on
`𝓞 ℚ`: the integers `α : 𝓞 ℚ` bounded by `1` under every real embedding are `{-1, 0, 1}`. -/
theorem ringOfIntegers_rat_abs_le_one_eq :
    {α : 𝓞 ℚ | ∀ σ : ℚ →+* ℝ, |σ (α : ℚ)| ≤ 1} = {-1, 0, 1} := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hα
    have hmem : (α : ℚ) ∈ ({-1, 0, 1} : Set ℚ) := by
      rw [← algebraMap_ringOfIntegers_rat_abs_le_one_eq]
      exact ⟨⟨α, rfl⟩, hα⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · left; exact FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ (by simpa using h)
    · right; left; exact FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ (by simpa using h)
    · right; right; exact FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ (by simpa using h)
  · rintro (rfl | rfl | rfl) σ <;> simp

/-- Active non-vacuity witness for `finite_totallyPositive_unitSum_boundedDenom`: `1 / 2 : ℚ`
occurs as a summand of a totally positive partition of unity with integer denominator `2`. -/
theorem half_mem_totallyPositive_unitSum_boundedDenom_rat :
    (1 / 2 : ℚ) ∈ {x : ℚ | (∃ α : 𝓞 ℚ, (α : ℚ) = ((2 : ℤ) : ℚ) * x) ∧
      ∃ (n : ℕ) (f : Fin n → ℚ) (i : Fin n),
        (∀ j, IsTotallyPositive (f j)) ∧ (∑ j, f j = 1) ∧ f i = x} := by
  refine ⟨⟨1, by norm_num⟩, 2, fun _ ↦ (1 / 2 : ℚ), 0, ?_, ?_, rfl⟩
  · intro _
    exact isTotallyPositive_ratCast (K := ℚ) (q := 1 / 2) (by norm_num)
  · simp

/-- Sharpness witness for the `𝓞 K` integrality hypothesis: without integrality, the set of
rational numbers bounded by `1` under every real embedding is infinite. -/
theorem infinite_rat_forall_realEmbedding_abs_le_one :
    {x : ℚ | ∀ σ : ℚ →+* ℝ, |σ x| ≤ 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (1 : ℚ) / ((n : ℚ) + 1)) ?_ ?_
  · intro m n hmn
    have h1 : (m : ℚ) + 1 = (n : ℚ) + 1 := by
      have := congrArg (fun t : ℚ ↦ t⁻¹) hmn
      simpa using this
    exact_mod_cast add_right_cancel h1
  · intro n σ
    have hval : σ ((1 : ℚ) / ((n : ℚ) + 1)) = 1 / ((n : ℝ) + 1) := by
      rw [map_div₀, map_one, map_add, map_natCast, map_one]
    rw [hval, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

/-- Sharpness witness for the `D ≠ 0` hypothesis in `finite_of_mul_mem_ringOfIntegers_and_abs_le`:
when `D = 0`, the bounded set over `ℚ` is infinite. -/
theorem infinite_rat_zero_denom_abs_le_one :
    {x : ℚ | (∃ α : 𝓞 ℚ, (α : ℚ) = ((0 : ℤ) : ℚ) * x) ∧
      ∀ σ : ℚ →+* ℝ, |σ x| ≤ 1}.Infinite := by
  refine infinite_rat_forall_realEmbedding_abs_le_one.mono ?_
  intro x hx
  exact ⟨⟨0, by simp⟩, hx⟩

/-- Canonical ring isomorphism between the rational prime subfield `(⊥ : Subfield ℝ)` and `ℚ`. -/
noncomputable def botSubfieldRealEquivRat : (⊥ : Subfield ℝ) ≃+* ℚ :=
  (RingEquiv.ofBijective (Rat.castHom (⊥ : Subfield ℝ)) ⟨RingHom.injective _, fun ⟨x, hx⟩ ↦ by
    have hle : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange := bot_le
    obtain ⟨q, hq⟩ := hle hx
    exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩).symm

/-- Explicit characterization of `NumberField.botSubfieldRealEquivRat` via its inverse
`Rat.castHom (⊥ : Subfield ℝ)`. -/
theorem botSubfieldRealEquivRat_symm_toRingHom :
    botSubfieldRealEquivRat.symm.toRingHom = Rat.castHom (⊥ : Subfield ℝ) := rfl

@[simp, grind =]
theorem botSubfieldRealEquivRat_symm_apply (q : ℚ) :
    botSubfieldRealEquivRat.symm q = (q : (⊥ : Subfield ℝ)) := rfl

@[simp, grind =]
theorem coe_botSubfieldRealEquivRat_apply (x : (⊥ : Subfield ℝ)) :
    (botSubfieldRealEquivRat x : ℝ) = (x : ℝ) := by
  obtain ⟨q, hq⟩ := botSubfieldRealEquivRat.symm.surjective x
  rw [← hq, RingEquiv.apply_symm_apply, botSubfieldRealEquivRat_symm_apply]
  rfl

/-- The prime subfield `⊥ : Subfield F` of any characteristic-zero field `F` is a `NumberField`. -/
instance instNumberFieldBotSubfield {F : Type*} [Field F] [CharZero F] :
    NumberField (⊥ : Subfield F) := by
  rw [Subfield.bot_eq_of_charZero]
  exact NumberField.of_ringEquiv ℚ _ (algebraMap ℚ F).rangeRestrictFieldEquiv

end RationalWitnesses

end NumberField
