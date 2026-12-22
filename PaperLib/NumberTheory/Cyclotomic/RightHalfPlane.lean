module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Roots of Unity in the Open Right Half-Plane and Unit-Circle Adjacency

This module establishes under standard Lean axioms two foundational geometric and arithmetic
properties of complex roots of unity:

1. **Right half-plane root-of-unity count**: for any primitive $q$-th root of unity
   $\omega \in \mathbb{C}$ ($q > 0$), exactly $2\lfloor (q - 1)/4 \rfloor + 1$ powers $\omega^\ell$
   ($0 \le \ell < q$) — equivalently, elements of the cyclic subgroup $\langle \omega \rangle$
   in $\mathbb{C}^\times$ — have strictly positive real part.
2. **Adjacency and parity on the unit circle**: two $q$-th roots of unity $z, w \in \mathbb{C}$ are
   adjacent on the unit circle if one equals the other multiplied by $\exp(2\pi i / q)$. For any
   primitive $(2m)$-th root of unity $\omega \in \mathbb{C}$ ($m > 0$), if $\omega^j$ and
   $\omega^{j'}$ are adjacent $(2m)$-th roots of unity, then $j$ and $j'$ have opposite parity.

## References

* Jennifer Brooks, Mary Jenkins, Samuel Liechty, Kaden Parker, Katherine Perez, et al., *Using
  Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions*,
  arXiv:2506.14966 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

/-! ### Roots of unity in the open right half-plane -/

/-- For `0 < q` and `j < q`, the angle `2πj / q` has strictly positive cosine if and only if
`4 * j < q` or `3 * q < 4 * j`. -/
private lemma cos_two_pi_mul_div_pos_iff {q j : ℕ} (hq : 0 < q) (hj : j < q) :
    0 < Real.cos (2 * Real.pi * (j : ℝ) / (q : ℝ)) ↔ 4 * j < q ∨ 3 * q < 4 * j := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hcos
    by_contra hmid
    push Not at hmid
    rcases hmid with ⟨hge, hle⟩
    have hgeR : (q : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hge
    have hleR : 4 * (j : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hle
    have hx₁ : Real.pi / 2 ≤ 2 * Real.pi * (j : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ two_pos hqR]
      nlinarith
    have hx₂ : 2 * Real.pi * (j : ℝ) / (q : ℝ) ≤ Real.pi + Real.pi / 2 := by
      have h3 : Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by ring
      rw [h3, div_le_div_iff₀ hqR two_pos]
      nlinarith
    have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le hx₁ hx₂
    linarith
  · rintro (hlt | hgt)
    · have hltR : 4 * (j : ℝ) < (q : ℝ) := by exact_mod_cast hlt
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨?_, ?_⟩
      · have hnonneg : 0 ≤ 2 * Real.pi * (j : ℝ) / (q : ℝ) := by positivity
        linarith
      · rw [div_lt_div_iff₀ hqR two_pos]
        nlinarith
    · have hgtR : 3 * (q : ℝ) < 4 * (j : ℝ) := by exact_mod_cast hgt
      have hjR : (j : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hj
      rw [← Real.cos_two_pi_sub]
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨?_, ?_⟩
      · have hlt2pi : 2 * Real.pi * (j : ℝ) / (q : ℝ) < 2 * Real.pi := by
          rw [div_lt_iff₀ hqR]
          nlinarith
        linarith
      · have hgt3pi2 : 3 * Real.pi / 2 < 2 * Real.pi * (j : ℝ) / (q : ℝ) := by
          rw [div_lt_div_iff₀ two_pos hqR]
          nlinarith
        linarith

/-- Among `j ∈ {0, ..., q - 1}` for `0 < q`, exactly `2 * ((q - 1) / 4) + 1` indices satisfy
`4 * j < q ∨ 3 * q < 4 * j`. -/
private lemma card_filter_four_mul_lt_or_three_mul_lt {q : ℕ} (hq : 0 < q) :
    ((Finset.range q).filter (fun j ↦ 4 * j < q ∨ 3 * q < 4 * j)).card =
      2 * ((q - 1) / 4) + 1 := by
  rw [Finset.filter_or]
  have hdisj : Disjoint
      ((Finset.range q).filter (fun j ↦ 4 * j < q))
      ((Finset.range q).filter (fun j ↦ 3 * q < 4 * j)) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter] at hj₁ hj₂
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hleft :
      (Finset.range q).filter (fun j ↦ 4 * j < q) = Finset.range ((q - 1) / 4 + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hright :
      ((Finset.range q).filter (fun j ↦ 3 * q < 4 * j)).card = (q - 1) / 4 := by
    rw [← Finset.card_range ((q - 1) / 4)]
    refine Finset.card_bij (fun j _ ↦ q - 1 - j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨q - 1 - i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · omega
  rw [hleft, Finset.card_range, hright]
  omega

/-- For `ζ = exp(2πi / q)` with `0 < q`, the number of exponents `j ∈ {0, ..., q - 1}` with
`0 < (ζ ^ j).re` is `2 * ((q - 1) / 4) + 1`. -/
private lemma card_range_exp_pow_re_pos {q : ℕ} (hq : 0 < q) :
    ((Finset.range q).filter
      (fun j ↦ 0 < (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) ^ j).re)).card =
      2 * ((q - 1) / 4) + 1 := by
  have hcongr :
      (Finset.range q).filter
          (fun j ↦ 0 < (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) ^ j).re) =
        (Finset.range q).filter (fun j ↦ 4 * j < q ∨ 3 * q < 4 * j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hj ↦ ?_
    rw [← exp_natCast_mul]
    have hexp :
        (j : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) =
          ((2 * Real.pi * (j : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
    exact cos_two_pi_mul_div_pos_iff hq hj
  rw [hcongr]
  exact card_filter_four_mul_lt_or_three_mul_lt hq

/-- Any two primitive `q`-th roots of unity (`0 < q`) generate the exact same `Finset` of `q`
powers over `Finset.range q`. -/
private lemma image_range_pow_eq_of_isPrimitiveRoot {q : ℕ} {ω ζ : ℂ} (hq : 0 < q)
    (hω : IsPrimitiveRoot ω q) (hζ : IsPrimitiveRoot ζ q) :
    (Finset.range q).image (ω ^ ·) = (Finset.range q).image (ζ ^ ·) := by
  have : NeZero q := ⟨hq.ne'⟩
  ext z
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨ℓ, _, rfl⟩
    have hz : (ω ^ ℓ) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    exact hζ.eq_pow_of_pow_eq_one hz
  · rintro ⟨j, _, rfl⟩
    have hz : (ζ ^ j) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact hω.eq_pow_of_pow_eq_one hz

/-- Filtering exponents `ℓ ∈ Finset.range q` by `0 < (ω ^ ℓ).re` has the same cardinality as
filtering the image `(Finset.range q).image (ω ^ ·)` by `0 < z.re` for a primitive `q`-th root of
unity `ω`. -/
private lemma card_image_filter_re_pos_eq_card_filter {q : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) :
    (((Finset.range q).image (fun ℓ ↦ ω ^ ℓ)).filter (fun z : ℂ ↦ 0 < z.re)).card =
      ((Finset.range q).filter (fun ℓ ↦ 0 < (ω ^ ℓ).re)).card := by
  rw [Finset.filter_image]
  exact Finset.card_image_of_injOn
    (hω.injOn_pow.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))

/-- For any primitive `q`-th root of unity `ω ∈ ℂ` (`0 < q`), the number of exponents
`ℓ ∈ {0, ..., q - 1}` with `0 < (ω ^ ℓ).re` equals `2 * ((q - 1) / 4) + 1`. -/
theorem card_range_pow_re_pos_of_isPrimitiveRoot {q : ℕ} {ω : ℂ} (hq : 0 < q)
    (hω : IsPrimitiveRoot ω q) :
    ((Finset.range q).filter (fun ℓ ↦ 0 < (ω ^ ℓ).re)).card = 2 * ((q - 1) / 4) + 1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  rw [← card_image_filter_re_pos_eq_card_filter hω,
    image_range_pow_eq_of_isPrimitiveRoot hq hω hζ,
    card_image_filter_re_pos_eq_card_filter hζ]
  exact card_range_exp_pow_re_pos hq

/-- For any primitive `q`-th root of unity `ω ∈ ℂ` (`0 < q`), the set of powers
`{ω ^ ℓ | ℓ ∈ Finset.range q}` contains `2 * ((q - 1) / 4) + 1` elements with strictly positive
real part. -/
theorem card_image_range_pow_re_pos_of_isPrimitiveRoot {q : ℕ} {ω : ℂ} (hq : 0 < q)
    (hω : IsPrimitiveRoot ω q) :
    (((Finset.range q).image (fun ℓ ↦ ω ^ ℓ)).filter (fun z : ℂ ↦ 0 < z.re)).card =
      2 * ((q - 1) / 4) + 1 := by
  rw [card_image_filter_re_pos_eq_card_filter hω]
  exact card_range_pow_re_pos_of_isPrimitiveRoot hq hω

/-- For any primitive `q`-th root of unity `ω ∈ ℂ` (`0 < q`), the subset of the cyclic subgroup
`Subgroup.zpowers (Units.mk0 ω ...)` consisting of elements with positive real part is the image of
`((Finset.range q).filter (fun ℓ ↦ 0 < (ω ^ ℓ).re))` under `ℓ ↦ ω ^ ℓ`. -/
private lemma zpowers_re_pos_eq_image_filter {q : ℕ} {ω : ℂ} (hq : 0 < q)
    (hω : IsPrimitiveRoot ω q) :
    {u : Subgroup.zpowers (Units.mk0 ω (hω.ne_zero hq.ne')) | 0 < ((u : ℂˣ) : ℂ).re} =
      (fun ℓ : ℕ ↦
        (⟨Units.mk0 ω (hω.ne_zero hq.ne') ^ ℓ, Subgroup.npow_mem_zpowers _ ℓ⟩ :
          Subgroup.zpowers (Units.mk0 ω (hω.ne_zero hq.ne')))) ''
        (((Finset.range q).filter (fun ℓ ↦ 0 < (ω ^ ℓ).re)) : Set ℕ) := by
  have : NeZero q := ⟨hq.ne'⟩
  let u₀ : ℂˣ := Units.mk0 ω (hω.ne_zero hq.ne')
  have hu₀ : IsPrimitiveRoot u₀ q := IsPrimitiveRoot.coe_units_iff.mp hω
  ext ⟨u, hu⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hre
    have hmem : u ∈ rootsOfUnity q ℂ := by
      rwa [← hu₀.zpowers_eq]
    obtain ⟨ℓ, hℓ, rfl⟩ := hu₀.eq_pow_of_mem_rootsOfUnity hmem
    refine ⟨ℓ, ⟨hℓ, ?_⟩, rfl⟩
    simpa [u₀] using hre
  · rintro ⟨ℓ, ⟨_, hre⟩, heq⟩
    have hu_eq : u = u₀ ^ ℓ := congr_arg Subtype.val heq.symm
    subst hu_eq
    simpa [u₀] using hre

/-- The set of elements of the cyclic subgroup generated by a primitive `q`-th root of unity
`ω ∈ ℂ` (`0 < q`) with strictly positive real part is finite. -/
theorem finite_zpowers_re_pos_of_isPrimitiveRoot {q : ℕ} {ω : ℂ} (hq : 0 < q)
    (hω : IsPrimitiveRoot ω q) :
    {u : Subgroup.zpowers (Units.mk0 ω (hω.ne_zero hq.ne')) | 0 < ((u : ℂˣ) : ℂ).re}.Finite := by
  rw [zpowers_re_pos_eq_image_filter hq hω]
  exact (Finset.finite_toSet _).image _

/-- In the cyclic subgroup generated by a primitive `q`-th root of unity `ω ∈ ℂ` (`0 < q`) inside
`ℂˣ`, there are `2 * ((q - 1) / 4) + 1` elements with strictly positive real part. -/
theorem ncard_zpowers_re_pos_of_isPrimitiveRoot {q : ℕ} {ω : ℂ} (hq : 0 < q)
    (hω : IsPrimitiveRoot ω q) :
    {u : Subgroup.zpowers (Units.mk0 ω (hω.ne_zero hq.ne')) | 0 < ((u : ℂˣ) : ℂ).re}.ncard =
      2 * ((q - 1) / 4) + 1 := by
  let u₀ : ℂˣ := Units.mk0 ω (hω.ne_zero hq.ne')
  let f : ℕ → Subgroup.zpowers u₀ :=
    fun ℓ ↦ ⟨u₀ ^ ℓ, Subgroup.npow_mem_zpowers u₀ ℓ⟩
  have hinj :
      Set.InjOn f (((Finset.range q).filter (fun ℓ ↦ 0 < (ω ^ ℓ).re)) : Set ℕ) := by
    intro i hi j hj hij
    have hval : (u₀ ^ i : ℂˣ) = u₀ ^ j := congr_arg Subtype.val hij
    have hpow : ω ^ i = ω ^ j := by
      simpa [u₀] using congr_arg (Units.val : ℂˣ → ℂ) hval
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    exact hω.injOn_pow (Finset.mem_coe.mpr hi.1) (Finset.mem_coe.mpr hj.1) hpow
  rw [zpowers_re_pos_eq_image_filter hq hω, hinj.ncard_image, Set.ncard_coe_finset]
  exact card_range_pow_re_pos_of_isPrimitiveRoot hq hω

/-! ### Adjacent roots of unity and opposite-parity exponents -/

/-- Two `q`-th roots of unity `z, w ∈ ℂ` are adjacent on the unit circle if both satisfy
`z ^ q = 1` and `w ^ q = 1` and one differs from the other by multiplication by
`exp(i · 2π / q)`. -/
def AreAdjacentRootsOfUnity (q : ℕ) (z w : ℂ) : Prop :=
  z ^ q = 1 ∧ w ^ q = 1 ∧
    (z = w * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ))) ∨
     w = z * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ))))

/-- Definition equivalence for `AreAdjacentRootsOfUnity`. -/
lemma areAdjacentRootsOfUnity_def (q : ℕ) (z w : ℂ) :
    AreAdjacentRootsOfUnity q z w ↔
      z ^ q = 1 ∧ w ^ q = 1 ∧
        (z = w * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ))) ∨
         w = z * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ)))) :=
  Iff.rfl

/-- Unfolding characterization of `AreAdjacentRootsOfUnity`. -/
@[simp]
lemma areAdjacentRootsOfUnity_iff {q : ℕ} {z w : ℂ} :
    AreAdjacentRootsOfUnity q z w ↔
      z ^ q = 1 ∧ w ^ q = 1 ∧
        (z = w * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ))) ∨
         w = z * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ)))) :=
  Iff.rfl

/-- Symmetry of `AreAdjacentRootsOfUnity`. -/
lemma AreAdjacentRootsOfUnity.symm {q : ℕ} {z w : ℂ} (h : AreAdjacentRootsOfUnity q z w) :
    AreAdjacentRootsOfUnity q w z :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Commutativity equivalence for `AreAdjacentRootsOfUnity`. -/
lemma areAdjacentRootsOfUnity_comm {q : ℕ} {z w : ℂ} :
    AreAdjacentRootsOfUnity q z w ↔ AreAdjacentRootsOfUnity q w z :=
  ⟨AreAdjacentRootsOfUnity.symm, AreAdjacentRootsOfUnity.symm⟩

/-- Helper characterizing multiplication by `exp(i · 2π / q)` on unit-circle points in terms of
real angle differences modulo `2π`. -/
private lemma exp_I_mul_eq_mul_exp_two_pi_div_iff {q : ℕ} {θ₁ θ₂ : ℝ} :
    Complex.exp (Complex.I * (θ₁ : ℂ)) =
        Complex.exp (Complex.I * (θ₂ : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ))) ↔
      ∃ ℓ : ℤ, θ₁ - θ₂ = 2 * Real.pi / (q : ℝ) + 2 * (ℓ : ℝ) * Real.pi := by
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    have hI :
        Complex.I * (θ₁ : ℂ) =
          Complex.I * (((θ₂ + 2 * Real.pi / (q : ℝ) + 2 * (ℓ : ℝ) * Real.pi : ℝ)) : ℂ) := by
      rw [hℓ]
      push_cast
      ring
    have hreal :
        (θ₁ : ℂ) = ((θ₂ + 2 * Real.pi / (q : ℝ) + 2 * (ℓ : ℝ) * Real.pi : ℝ) : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero hI
    have hR : θ₁ = θ₂ + 2 * Real.pi / (q : ℝ) + 2 * (ℓ : ℝ) * Real.pi :=
      Complex.ofReal_inj.mp hreal
    linarith
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    have hR : θ₁ = θ₂ + 2 * Real.pi / (q : ℝ) + 2 * (ℓ : ℝ) * Real.pi := by linarith
    rw [hR]
    push_cast
    ring

/-- Angle-modulo-`2π` characterization of `AreAdjacentRootsOfUnity`: for unit-circle `q`-th roots
of unity `exp(i θ₁)` and `exp(i θ₂)`, adjacency holds if and only if `θ₁ - θ₂` or `θ₂ - θ₁`
equals `2π / q + 2ℓπ` for some `ℓ ∈ ℤ`. -/
theorem areAdjacentRootsOfUnity_exp_iff {q : ℕ} {θ₁ θ₂ : ℝ}
    (h₁ : Complex.exp (Complex.I * (θ₁ : ℂ)) ^ q = 1)
    (h₂ : Complex.exp (Complex.I * (θ₂ : ℂ)) ^ q = 1) :
    AreAdjacentRootsOfUnity q
        (Complex.exp (Complex.I * (θ₁ : ℂ)))
        (Complex.exp (Complex.I * (θ₂ : ℂ))) ↔
      ∃ ℓ : ℤ, θ₁ - θ₂ = 2 * Real.pi / (q : ℝ) + 2 * (ℓ : ℝ) * Real.pi ∨
        θ₂ - θ₁ = 2 * Real.pi / (q : ℝ) + 2 * (ℓ : ℝ) * Real.pi := by
  rw [areAdjacentRootsOfUnity_iff, exists_or]
  simp only [h₁, h₂, true_and, exp_I_mul_eq_mul_exp_two_pi_div_iff]

/-- Helper deriving opposite parity of `j` and `j'` from a real angle-step equation
`k * j * π / m - k * j' * π / m = 2π / (2m) + 2ℓπ` when `0 < m` and `Odd k`. -/
private lemma even_iff_odd_of_angle_diff {m : ℕ} {k : ℤ} {j j' : ℕ} {ℓ : ℤ}
    (hm : 0 < m) (hk : Odd k)
    (h : (k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) - (k : ℝ) * (j' : ℝ) * Real.pi / (m : ℝ) =
      2 * Real.pi / ((2 * m : ℕ) : ℝ) + 2 * (ℓ : ℝ) * Real.pi) :
    Even j ↔ Odd j' := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2m : 2 * Real.pi / ((2 * m : ℕ) : ℝ) = Real.pi / (m : ℝ) := by
    push_cast
    exact mul_div_mul_left Real.pi (m : ℝ) two_ne_zero
  rw [h2m] at h
  have hmul :
      ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
          (k : ℝ) * (j' : ℝ) * Real.pi / (m : ℝ)) * (m : ℝ) =
        (Real.pi / (m : ℝ) + 2 * (ℓ : ℝ) * Real.pi) * (m : ℝ) :=
    congr_arg (· * (m : ℝ)) h
  have hpi_eq :
      ((k * ((j : ℤ) - (j' : ℤ)) : ℤ) : ℝ) * Real.pi =
        ((1 + 2 * ℓ * (m : ℤ) : ℤ) : ℝ) * Real.pi := by
    push_cast
    have hL :
        ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) -
            (k : ℝ) * (j' : ℝ) * Real.pi / (m : ℝ)) * (m : ℝ) =
          (k : ℝ) * ((j : ℝ) - (j' : ℝ)) * Real.pi := by
      field_simp [hmR]
    have hR :
        (Real.pi / (m : ℝ) + 2 * (ℓ : ℝ) * Real.pi) * (m : ℝ) =
          (1 + 2 * (ℓ : ℝ) * (m : ℝ)) * Real.pi := by
      field_simp [hmR]
    linarith
  have hint : k * ((j : ℤ) - (j' : ℤ)) = 1 + 2 * ℓ * (m : ℤ) :=
    Int.cast_inj.mp (mul_right_cancel₀ Real.pi_ne_zero hpi_eq)
  obtain ⟨r, rfl⟩ := hk
  let t : ℤ := ℓ * (m : ℤ) - r * ((j : ℤ) - (j' : ℤ))
  have hlin : (j : ℤ) - (j' : ℤ) = 1 + 2 * t := by
    dsimp [t]
    linarith
  rw [Nat.even_iff, Nat.odd_iff]
  omega

/-- If `0 < m`, `ω` is a primitive `(2 * m)`-th root of unity, and `ω ^ j` and `ω ^ j'` are
adjacent `(2 * m)`-th roots of unity on the unit circle, then `j` and `j'` have opposite
parity. -/
theorem even_iff_odd_of_areAdjacentRootsOfUnity_of_isPrimitiveRoot {m : ℕ} {ω : ℂ} {j j' : ℕ}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω (2 * m))
    (hadj : AreAdjacentRootsOfUnity (2 * m) (ω ^ j) (ω ^ j')) :
    Even j ↔ Odd j' := by
  have h2m : 2 * m ≠ 0 := by omega
  obtain ⟨k, _, hkcop, hω_eq⟩ := (Complex.isPrimitiveRoot_iff ω (2 * m) h2m).mp hω
  have hk_odd_nat : Odd k := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hkcop).1
  have hk_odd : Odd (k : ℤ) := by exact_mod_cast hk_odd_nat
  have hω_exp : ω = Complex.exp (Complex.I * ((k : ℂ) * Real.pi / (m : ℂ))) := by
    rw [← hω_eq]
    congr 1
    push_cast
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    calc
      2 * Real.pi * Complex.I * ((k : ℂ) / (2 * (m : ℂ))) =
          (2 : ℂ) * (Complex.I * (k : ℂ) * Real.pi) / ((2 : ℂ) * (m : ℂ)) := by ring
      _ = Complex.I * ((k : ℂ) * Real.pi / (m : ℂ)) := by
        rw [mul_div_mul_left _ _ h2]
        ring
  let θ₁ : ℝ := (k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)
  let θ₂ : ℝ := (k : ℝ) * (j' : ℝ) * Real.pi / (m : ℝ)
  have hpow₁ : ω ^ j = Complex.exp (Complex.I * (θ₁ : ℂ)) := by
    rw [hω_exp, ← exp_natCast_mul]
    congr 1
    dsimp [θ₁]
    push_cast
    ring
  have hpow₂ : ω ^ j' = Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    rw [hω_exp, ← exp_natCast_mul]
    congr 1
    dsimp [θ₂]
    push_cast
    ring
  have h₁ : Complex.exp (Complex.I * (θ₁ : ℂ)) ^ (2 * m) = 1 := by
    rw [← hpow₁, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have h₂ : Complex.exp (Complex.I * (θ₂ : ℂ)) ^ (2 * m) = 1 := by
    rw [← hpow₂, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  rw [hpow₁, hpow₂, areAdjacentRootsOfUnity_exp_iff h₁ h₂] at hadj
  rcases hadj with ⟨ℓ, hdiff | hdiff⟩
  · exact even_iff_odd_of_angle_diff hm hk_odd hdiff
  · have hsymm : Even j' ↔ Odd j := even_iff_odd_of_angle_diff hm hk_odd hdiff
    rw [← Nat.not_even_iff_odd] at hsymm ⊢
    tauto

end Complex
