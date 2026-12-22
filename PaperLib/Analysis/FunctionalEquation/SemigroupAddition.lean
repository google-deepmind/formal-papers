module

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter

/-!
# Sine and Cosine Addition Laws on General Semigroups

Complete algebraic and topological classification of Ebanks' sine and cosine addition laws on an
arbitrary semigroup `S`, built on the multiplicative character and ideal-layer framework of
`PaperLib.Analysis.FunctionalEquation.SemigroupCharacter`.

## Main declarations

- `Semigroup.exists_idealLayerExt_of_mul_eq_add_mul`: reconstruction of every solution of the
  character-sine equation `f (x * y) = f x * χ y + f y * χ x` as a piecewise ideal-layer
  extension `χ.idealLayerExt A ρ`.
- `Semigroup.isSineAddition_iff_cases`, `Semigroup.IsSineAddition.isAbelian`,
  `Semigroup.IsSineAddition.continuous_right`, `Semigroup.continuous_char_of_eq_const_mul`,
  `Semigroup.continuous_chars_of_eq_sub`, `Semigroup.IsSineAddition.continuous_idealLayerExt`:
  five-family classification, abelianness, disjointness helpers, and automatic continuity for the
  sine addition law `Semigroup.IsSineAddition` (`f (x * y) = f x * g y + f y * g x`).
- `Semigroup.IsCosineAddition`, `Semigroup.isCosineAddition_def`, `Semigroup.isCosineAddition_iff`,
  `Semigroup.IsCosinePlusAddition`, `Semigroup.isCosinePlusAddition_def`,
  `Semigroup.isCosinePlusAddition_iff`,
  `Semigroup.isCosinePlusAddition_iff_isCosineAddition_mul_I`,
  `Semigroup.isCosineAddition_iff_cases`, `Semigroup.isCosinePlusAddition_iff_cases`,
  `Semigroup.IsCosineAddition.isAbelian`, `Semigroup.IsCosinePlusAddition.isAbelian`,
  `Semigroup.IsCosineAddition.continuous_right`, `Semigroup.IsCosinePlusAddition.continuous_right`,
  `Semigroup.continuous_chars_of_eq_div`, `Semigroup.IsCosineAddition.continuous_idealLayerExt`,
  `Semigroup.IsCosinePlusAddition.continuous_idealLayerExt`:
  definitions, `i`-substitution equivalence, five-family classifications, abelianness, disjointness
  helpers, and automatic continuity for the cosine addition laws
  `g (x * y) = g x * g y ∓ l x * l y`.

## References

* Youssef Aserrar, Elhoucien Elqorachi, *Five Trigonometric addition laws on semigroups*,
  arXiv:2210.06181 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

section Helpers

private lemma complex_exists_sq_eq (w : ℂ) : ∃ β : ℂ, β ^ 2 = w := by
  let r : ℝ := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
  have hre_abs : |w.re| ≤ r := by
    rw [← abs_of_nonneg hr_nonneg]
    exact sq_le_sq.mp (by rw [hr_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
  let x : ℝ := Real.sqrt ((r + w.re) / 2)
  let y : ℝ := Real.sqrt ((r - w.re) / 2)
  have hx_sq : x ^ 2 = (r + w.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_abs).1])
  have hy_sq : y ^ 2 = (r - w.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_abs).2])
  have hxy_sq : (2 * x * y) ^ 2 = w.im ^ 2 := by
    calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = r ^ 2 - w.re ^ 2 := by rw [hx_sq, hy_sq]; ring
      _ = w.im ^ 2 := by rw [hr_sq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy_sq with hpos | hneg
  · refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩ <;> simp only [sq, Complex.mul_re, Complex.mul_im] <;>
      linarith [hx_sq, hy_sq, hpos]
  · refine ⟨⟨x, -y⟩, Complex.ext ?_ ?_⟩ <;> simp only [sq, Complex.mul_re, Complex.mul_im] <;>
      linarith [hx_sq, hy_sq, hneg]

private lemma inv_add_self_ne_zero {δ : ℂ} (hδ₀ : δ ≠ 0) (hδ₁ : δ ≠ Complex.I)
    (hδ₂ : δ ≠ -Complex.I) : δ⁻¹ + δ ≠ 0 := by
  intro h
  have hmul := congrArg (· * δ) h
  simp only [add_mul, inv_mul_cancel₀ hδ₀, zero_mul] at hmul
  have hsq : (δ - Complex.I) * (δ + Complex.I) = 0 := by
    calc (δ - Complex.I) * (δ + Complex.I) = δ * δ - Complex.I ^ 2 := by ring
      _ = 1 + δ * δ := by rw [Complex.I_sq]; ring
      _ = 0 := hmul
  exact (mul_eq_zero.mp hsq).elim (fun h1 ↦ hδ₁ (sub_eq_zero.mp h1))
    (fun h2 ↦ hδ₂ (by linear_combination h2))

private lemma one_sub_sq_ne_zero {α : ℂ} (h₁ : α ≠ 1) (h₂ : α ≠ -1) : 1 - α ^ 2 ≠ 0 := by
  rw [show 1 - α ^ 2 = (1 - α) * (1 + α) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr h₁.symm) (fun h ↦ h₂ (by linear_combination h))

private lemma one_add_sq_ne_zero {β : ℂ} (h₁ : β ≠ Complex.I) (h₂ : β ≠ -Complex.I) :
    1 + β ^ 2 ≠ 0 := by
  have hfac : (β - Complex.I) * (β + Complex.I) = 1 + β ^ 2 := by
    calc (β - Complex.I) * (β + Complex.I) = β ^ 2 - Complex.I ^ 2 := by ring
      _ = 1 + β ^ 2 := by rw [Complex.I_sq]; ring
  rw [← hfac]
  exact mul_ne_zero (sub_ne_zero.mpr h₁) (fun h ↦ h₂ (by linear_combination h))

variable {S : Type*} [Semigroup S]

private lemma linear_comb_three_chars_eq_zero {χ₁ χ₂ χ₃ : S →ₙ* ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (h₃ : (χ₃ : S → ℂ) ≠ 0)
    (h₁₂ : χ₁ ≠ χ₂) (h₁₃ : χ₁ ≠ χ₃) (h₂₃ : χ₂ ≠ χ₃) {a b c : ℂ}
    (h : ∀ x, a * χ₁ x + b * χ₂ x + c * χ₃ x = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hred : ∀ y : S, a * (χ₁ y - χ₃ y) = 0 ∧ b * (χ₂ y - χ₃ y) = 0 := fun y ↦
    MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ h₁₂ fun x ↦ by
      have hxy := h (x * y); have hx := h x; rw [map_mul, map_mul, map_mul] at hxy
      linear_combination hxy - χ₃ y * hx
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : S, χ₁ y₁ ≠ χ₃ y₁ := by by_contra! h0; exact h₁₃ (MulHom.ext h0)
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : S, χ₂ y₂ ≠ χ₃ y₂ := by by_contra! h0; exact h₂₃ (MulHom.ext h0)
  have ha0 : a = 0 := (mul_eq_zero.mp (hred y₁).1).resolve_right (sub_ne_zero.mpr hy₁)
  have hb0 : b = 0 := (mul_eq_zero.mp (hred y₂).2).resolve_right (sub_ne_zero.mpr hy₂)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ₃ x₀ ≠ 0 := by by_contra! h0; exact h₃ (funext h0)
  exact ⟨ha0, hb0, (mul_eq_zero.mp (by
    have hx := h x₀; rw [ha0, hb0, zero_mul, zero_mul, zero_add, zero_add] at hx
    exact hx)).resolve_right hx₀⟩

private lemma linear_comb_two_chars_ne_mul_char {χ₁ χ₂ χ : S →ₙ* ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (h₃ : (χ : S → ℂ) ≠ 0)
    (hne : χ₁ ≠ χ₂) {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ (∀ x, a * χ₁ x + b * χ₂ x = c * χ x) := by
  intro heq
  by_cases h₁₃ : χ₁ = χ
  · subst h₁₃; exact hb (MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne (a := a - c) (b := b)
      fun x ↦ by linear_combination heq x).2
  · by_cases h₂₃ : χ₂ = χ
    · subst h₂₃; exact ha (MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne (a := a) (b := b - c)
        fun x ↦ by linear_combination heq x).1
    · exact hc (neg_eq_zero.mp (linear_comb_three_chars_eq_zero h₁ h₂ h₃ hne h₁₃ h₂₃
        (a := a) (b := b) (c := -c) fun x ↦ by linear_combination heq x).2.2)

private lemma smul_idealLayerExt (χ : S →ₙ* ℂ) (c : ℂ)
    (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ) (x : S) :
    c * χ.idealLayerExt A ρ x = χ.idealLayerExt (c • A) (c • ρ) x := by
  by_cases hx : x ∈ χ.nonNullSubsemigroup
  · rw [χ.idealLayerExt_of_mem_nonNull A ρ hx, χ.idealLayerExt_of_mem_nonNull (c • A) (c • ρ) hx]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have hx_null : x ∈ χ.nullIdeal := by
      rw [MulHom.mem_nullIdeal_iff]; by_contra hne
      exact hx (χ.mem_nonNullSubsemigroup_iff.mpr hne)
    by_cases hp : x ∈ χ.primeLayer
    · rw [χ.idealLayerExt_of_mem_primeLayer A ρ hp,
        χ.idealLayerExt_of_mem_primeLayer (c • A) (c • ρ) hp]; rfl
    · rw [χ.idealLayerExt_of_mem_nullIdeal_diff_primeLayer A ρ ⟨hx_null, hp⟩,
        χ.idealLayerExt_of_mem_nullIdeal_diff_primeLayer (c • A) (c • ρ) ⟨hx_null, hp⟩, mul_zero]

private lemma smul_idealLayerExt_conds {χ : S →ₙ* ℂ} {c : ℂ} (hc : c ≠ 0)
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ}
    (hA : IsAdditive A) (hρ : χ.IsPrimeLayerMultiplier ρ) (hII : χ.IsNonPrimeAnnihilated ρ)
    (hne : A ≠ 0 ∨ ρ ≠ 0) :
    IsAdditive (c • A) ∧ χ.IsPrimeLayerMultiplier (c • ρ) ∧
      χ.IsNonPrimeAnnihilated (c • ρ) ∧ (c • A ≠ 0 ∨ c • ρ ≠ 0) := by
  refine ⟨hA.smul c, ?_, ?_, ?_⟩
  · rw [χ.isPrimeLayerMultiplier_iff] at hρ ⊢
    intro p u v; obtain ⟨h1, h2, h3⟩ := hρ p u v
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · rw [h1]; ring
    · rw [h2]; ring
    · rw [h3]; ring
  · rw [χ.isNonPrimeAnnihilated_iff] at hII ⊢
    intro x hx y hy; obtain ⟨h1, h2⟩ := hII x hx y hy
    exact ⟨fun hxy ↦ by simp [h1 hxy], fun hyx ↦ by simp [h2 hyx]⟩
  · rcases hne with hA0 | hρ0
    · exact Or.inl fun h0 ↦ hA0 (funext fun u ↦ (mul_eq_zero.mp
        (by simpa using congrFun h0 u)).resolve_left hc)
    · exact Or.inr fun h0 ↦ hρ0 (funext fun p ↦ (mul_eq_zero.mp
        (by simpa using congrFun h0 p)).resolve_left hc)

private lemma isAbelian_const_mul_iff {c : ℂ} (hc : c ≠ 0) (f : S → ℂ) :
    IsAbelian (fun x ↦ c * f x) ↔ IsAbelian f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  have hfun : (c⁻¹ • fun x ↦ c * f x) = f := funext fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc]
  exact hfun ▸ h.smul c⁻¹

end Helpers

section CharacterSine

variable {S : Type*} [Semigroup S]

/-- Every solution `f : S → ℂ` of the character-sine equation
`f (x * y) = f x * χ y + f y * χ x` for a character `χ : S →ₙ* ℂ` is a piecewise
ideal-layer extension `χ.idealLayerExt A ρ` with additive `A`, Condition `(I)` for `ρ`, and
Condition `(II)` for `ρ`. -/
theorem exists_idealLayerExt_of_mul_eq_add_mul {χ : S →ₙ* ℂ}
    {f : S → ℂ} (hf : ∀ x y : S, f (x * y) = f x * χ y + f y * χ x) :
    ∃ (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
      IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        f = χ.idealLayerExt A ρ :=
  MulHom.exists_idealLayerExt_of_mul_eq_add_mul hf

end CharacterSine

section SineAddition

variable {S : Type*} [Semigroup S]

private lemma IsSineAddition.exists_mul_eq_add_mul_sq {f g : S → ℂ} (h : IsSineAddition f g)
    (hf : f ≠ 0) : ∃ α : ℂ, ∀ x y : S, g (x * y) = g x * g y + α * (f x * f y) := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, f z₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  have hassoc : ∀ x y z : S,
      f x * (g (y * z) - g y * g z) = f z * (g (x * y) - g x * g y) := fun x y z ↦ by
    have h1 := h (x * y) z; rw [h x y] at h1
    have h2 := h x (y * z); rw [h y z, ← mul_assoc] at h2
    linear_combination h2.symm.trans h1
  let hfun : S → ℂ := fun y ↦ (g (y * z₀) - g y * g z₀) / f z₀
  have hsplit : ∀ x y : S, g (x * y) - g x * g y = f x * hfun y := fun x y ↦ by
    have h1 := hassoc x y z₀; dsimp only [hfun]; field_simp [hz₀]; linear_combination -h1
  refine ⟨hfun z₀ / f z₀, fun x y ↦ ?_⟩
  have hy := hassoc z₀ y z₀; rw [hsplit y z₀, hsplit z₀ y] at hy
  have hy' : f y * hfun z₀ = f z₀ * hfun y := mul_left_cancel₀ hz₀ hy
  have hxy : hfun y = (hfun z₀ / f z₀) * f y := calc
    hfun y = (f z₀ * hfun y) / f z₀ := (mul_div_cancel_left₀ _ hz₀).symm
    _ = (f y * hfun z₀) / f z₀ := by rw [hy']
    _ = (hfun z₀ / f z₀) * f y := by ring
  have h1 := hsplit x y; rw [hxy] at h1; linear_combination h1

/-- Complete five-family classification of solutions `(f, g)` of the sine addition law
`f (x * y) = f x * g y + f y * g x` on an arbitrary semigroup `S`. -/
theorem isSineAddition_iff_cases {f g : S → ℂ} :
    IsSineAddition f g ↔
      (f = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (∃ (χ : S →ₙ* ℂ) (α : ℂ), (χ : S → ℂ) ≠ 0 ∧ α ≠ 0 ∧
        (∀ x, f x = (1 / (2 * α)) * χ x) ∧ (∀ x, g x = (1 / 2 : ℂ) * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧ c ≠ 0 ∧
        (∀ x, f x = c * (χ₁ x - χ₂ x)) ∧ (∀ x, g x = (χ₁ x + χ₂ x) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧ f = χ.idealLayerExt A ρ ∧ g = ⇑χ) := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    obtain ⟨α, hαeq⟩ := h.exists_mul_eq_add_mul_sq hf
    by_cases hα : α = 0
    · subst hα
      let χ : S →ₙ* ℂ := { toFun := g, map_mul' := fun x y ↦ by simpa using hαeq x y }
      have hχ_apply : ∀ x, χ x = g x := fun _ ↦ rfl
      by_cases hg0 : (χ : S → ℂ) = 0
      · refine Or.inr (Or.inl ⟨hf, ?_, hg0⟩)
        rintro z ⟨x, -, y, -, rfl⟩
        rw [h x y, show g x = 0 by rw [← hχ_apply x]; exact congrFun hg0 x,
          show g y = 0 by rw [← hχ_apply y]; exact congrFun hg0 y]; simp
      · obtain ⟨A, ρ, hA, hρ, hII, heq⟩ :=
          exists_idealLayerExt_of_mul_eq_add_mul (χ := χ) (fun x y ↦ h x y)
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, hg0, hA, hρ, hII,
          (χ.idealLayerExt_ne_zero_iff A ρ).mp (heq ▸ hf), heq, rfl⟩)))
    · obtain ⟨β, hβsq⟩ := complex_exists_sq_eq α
      have hβ : β ≠ 0 := fun h0 ↦ hα (by rw [← hβsq, h0]; norm_num)
      let χ₁ : S →ₙ* ℂ := {
        toFun := fun x ↦ g x + β * f x
        map_mul' := fun x y ↦ by rw [h x y, hαeq x y, ← hβsq]; ring }
      let χ₂ : S →ₙ* ℂ := {
        toFun := fun x ↦ g x - β * f x
        map_mul' := fun x y ↦ by rw [h x y, hαeq x y, ← hβsq]; ring }
      have hχ₁_apply : ∀ x, χ₁ x = g x + β * f x := fun _ ↦ rfl
      have hχ₂_apply : ∀ x, χ₂ x = g x - β * f x := fun _ ↦ rfl
      have hne12 : χ₁ ≠ χ₂ := fun heq ↦ hf (funext fun x ↦ by
        simp only [Pi.zero_apply]
        have hx := DFunLike.congr_fun heq x
        rw [hχ₁_apply x, hχ₂_apply x] at hx
        have hmul : (2 * β) * f x = 0 := by linear_combination hx
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hβ))
      have hf12 : ∀ x, f x = (1 / (2 * β)) * (χ₁ x - χ₂ x) := fun x ↦ by
        rw [hχ₁_apply x, hχ₂_apply x]; field_simp [hβ]; ring
      have hg12 : ∀ x, g x = (χ₁ x + χ₂ x) / 2 := fun x ↦ by
        rw [hχ₁_apply x, hχ₂_apply x]; ring
      by_cases h₁ : (χ₁ : S → ℂ) = 0
      · have h₂ : (χ₂ : S → ℂ) ≠ 0 := fun h2 ↦
          hne12 (MulHom.ext fun x ↦ by rw [congrFun h₁ x, congrFun h2 x])
        refine Or.inr (Or.inr (Or.inl ⟨χ₂, -β, h₂, neg_ne_zero.mpr hβ,
          fun x ↦ by have hx₁ : χ₁ x = 0 := congrFun h₁ x; rw [hf12 x, hx₁]; ring,
          fun x ↦ by have hx₁ : χ₁ x = 0 := congrFun h₁ x; rw [hg12 x, hx₁]; ring⟩))
      · by_cases h₂ : (χ₂ : S → ℂ) = 0
        · refine Or.inr (Or.inr (Or.inl ⟨χ₁, β, h₁, hβ,
            fun x ↦ by have hx₂ : χ₂ x = 0 := congrFun h₂ x; rw [hf12 x, hx₂]; ring,
            fun x ↦ by have hx₂ : χ₂ x = 0 := congrFun h₂ x; rw [hg12 x, hx₂]; ring⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨χ₁, χ₂, 1 / (2 * β), h₁, h₂, hne12,
            div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hβ), hf12, hg12⟩)))
  · rintro (rfl | ⟨-, hsq, rfl⟩ | ⟨χ, α, -, -, hf, hg⟩ |
        ⟨χ₁, χ₂, c, -, -, -, -, hf, hg⟩ | ⟨χ, A, ρ, -, hA, hρ, hII, -, rfl, rfl⟩)
    · intro x y; simp
    · intro x y; simp [hsq (x * y) (mul_mem_sqSet trivial trivial)]
    · intro x y; rw [hf (x * y), hf x, hf y, hg x, hg y, map_mul]; ring
    · intro x y; rw [hf (x * y), hf x, hf y, hg x, hg y, map_mul, map_mul]; ring
    · exact χ.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩

/-- A nonzero multiple `(1 / 2) * χ` of a nonzero character cannot equal another nonzero
character `χ'`. -/
theorem half_mul_char_ne_char {χ χ' : S →ₙ* ℂ} (hχ : (χ : S → ℂ) ≠ 0) (hχ' : (χ' : S → ℂ) ≠ 0) :
    ¬ (∀ x, (1 / 2 : ℂ) * χ x = χ' x) := by
  intro heq
  by_cases hsame : χ = χ'
  · subst hsame; apply hχ; ext x; simp only [Pi.zero_apply]
    have hx := heq x; linear_combination -2 * hx
  · exact absurd (MulHom.eq_zero_of_add_mul_eq_zero hχ hχ' hsame (a := (1 / 2 : ℂ)) (b := -1)
      fun x ↦ by linear_combination heq x).2 (by norm_num)

/-- The midpoint `(χ₁ + χ₂) / 2` of two distinct nonzero characters cannot equal `(1 / 2) * χ`
for any nonzero character `χ`. -/
theorem midpoint_char_ne_half_mul_char {χ₁ χ₂ χ : S →ₙ* ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (h₃ : (χ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂) :
    ¬ (∀ x, (χ₁ x + χ₂ x) / 2 = (1 / 2 : ℂ) * χ x) :=
  fun heq ↦ linear_comb_two_chars_ne_mul_char h₁ h₂ h₃ hne (a := 1 / 2) (b := 1 / 2) (c := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) fun x ↦ by linear_combination heq x

/-- The midpoint `(χ₁ + χ₂) / 2` of two distinct nonzero characters cannot equal a nonzero
character `χ`. -/
theorem midpoint_char_ne_char {χ₁ χ₂ χ : S →ₙ* ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (h₃ : (χ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂) :
    ¬ (∀ x, (χ₁ x + χ₂ x) / 2 = χ x) :=
  fun heq ↦ linear_comb_two_chars_ne_mul_char h₁ h₂ h₃ hne (a := 1 / 2) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) one_ne_zero fun x ↦ by linear_combination heq x

/-- Every pair `(f, g)` in the third solution family of `IsSineAddition` has `f ≠ 0` and
`g ≠ 0`. -/
theorem IsSineAddition.ne_zero_of_eq_mul_char {f g : S → ℂ} {χ : S →ₙ* ℂ} {α : ℂ}
    (hχ : (χ : S → ℂ) ≠ 0) (hα : α ≠ 0)
    (hf : ∀ x, f x = (1 / (2 * α)) * χ x) (hg : ∀ x, g x = (1 / 2 : ℂ) * χ x) :
    f ≠ 0 ∧ g ≠ 0 :=
  ⟨fun h0 ↦ hχ (funext fun x ↦ by
      have hx := congrFun h0 x; rw [hf x, Pi.zero_apply, mul_eq_zero] at hx
      exact hx.resolve_left (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hα))),
   fun h0 ↦ hχ (funext fun x ↦ by
      have hx := congrFun h0 x; rw [hg x, Pi.zero_apply, mul_eq_zero] at hx
      exact hx.resolve_left (by norm_num))⟩

/-- Every pair `(f, g)` in the fourth solution family of `IsSineAddition` has `f ≠ 0` and
`g ≠ 0`. -/
theorem IsSineAddition.ne_zero_of_eq_sub_char {f g : S → ℂ} {χ₁ χ₂ : S →ₙ* ℂ} {c : ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂) (hc : c ≠ 0)
    (hf : ∀ x, f x = c * (χ₁ x - χ₂ x)) (hg : ∀ x, g x = (χ₁ x + χ₂ x) / 2) :
    f ≠ 0 ∧ g ≠ 0 :=
  ⟨fun h0 ↦ hne (MulHom.ext fun x ↦ by
      have hx := congrFun h0 x; rw [hf x, Pi.zero_apply, mul_eq_zero] at hx
      exact sub_eq_zero.mp (hx.resolve_left hc)),
   fun h0 ↦ absurd (MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne
      (a := (1 / 2 : ℂ)) (b := (1 / 2 : ℂ))
      fun x ↦ by have hx := congrFun h0 x; rw [hg x, Pi.zero_apply] at hx
                 linear_combination hx).1 (by norm_num)⟩

/-- Every solution `(f, g)` of `IsSineAddition` with `f ≠ 0` consists of abelian functions. -/
theorem IsSineAddition.isAbelian {f g : S → ℂ} (h : IsSineAddition f g) (hf : f ≠ 0) :
    IsAbelian f ∧ IsAbelian g := by
  obtain ⟨α, hα⟩ := h.exists_mul_eq_add_mul_sq hf
  refine ⟨⟨fun x y ↦ by rw [h x y, h y x, add_comm], fun x y z ↦ ?_⟩,
      ⟨fun x y ↦ by rw [hα x y, hα y x, mul_comm (g x) (g y), mul_comm (f x) (f y)],
        fun x y z ↦ ?_⟩⟩
  · rw [h (x * y) z, h x y, hα x y, h (x * z) y, h x z, hα x z]; ring
  · rw [hα (x * y) z, hα x y, h x y, hα (x * z) y, hα x z, h x z]; ring

section ContinuityTop

variable [TopologicalSpace S]

/-- On a topological space, if `f` is continuous and equals a nonzero scalar multiple `c * χ` of a
semigroup character `χ : S →ₙ* ℂ`, then `χ` is continuous. -/
theorem continuous_char_of_eq_const_mul {f : S → ℂ} (hfc : Continuous f) {χ : S →ₙ* ℂ} {c : ℂ}
    (hc : c ≠ 0) (hf : ∀ x, f x = c * χ x) : Continuous (χ : S → ℂ) := by
  have hfun : (χ : S → ℂ) = fun x ↦ c⁻¹ * f x := funext fun x ↦ by
    rw [hf x, inv_mul_cancel_left₀ hc]
  rw [hfun]; exact continuous_const.mul hfc

end ContinuityTop

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- On a topological semigroup, if `(f, g)` satisfies `IsSineAddition` with `f ≠ 0` and
`Continuous f`, then `g` is continuous. -/
theorem IsSineAddition.continuous_right {f g : S → ℂ} (h : IsSineAddition f g) (hf : f ≠ 0)
    (hfc : Continuous f) : Continuous g := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, f y₀ ≠ 0 := by by_contra! h0; exact hf (funext h0)
  have hfun : g = fun x ↦ (f (x * y₀) - g y₀ * f x) / f y₀ := funext fun x ↦ by
    have hxy := h x y₀; field_simp [hy₀]; linear_combination -hxy
  rw [hfun]
  exact ((hfc.comp (continuous_mul_const y₀)).sub (continuous_const.mul hfc)).div_const (f y₀)

/-- On a topological semigroup, continuity of `f x = c * (χ₁ x - χ₂ x)` (`c ≠ 0`) for distinct
nonzero characters `χ₁, χ₂` forces continuity of both `χ₁` and `χ₂`. -/
theorem continuous_chars_of_eq_sub {f : S → ℂ} (hfc : Continuous f) {χ₁ χ₂ : S →ₙ* ℂ} {c : ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂) (hc : c ≠ 0)
    (hf : ∀ x, f x = c * (χ₁ x - χ₂ x)) :
    Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ) :=
  MulHom.continuous_of_continuous_pair_sum h₁ h₂ hne hc (neg_ne_zero.mpr hc) hfc
    fun x ↦ by rw [hf x]; ring

/-- On a topological semigroup, continuity of `f` in the fifth solution family of
`IsSineAddition` forces continuity of `χ`, `A` on `↥χ.nonNullSubsemigroup`, and `ρ` on
`↥χ.primeLayer`. -/
theorem IsSineAddition.continuous_idealLayerExt {f g : S → ℂ} (h : IsSineAddition f g)
    (hfc : Continuous f) {χ : S →ₙ* ℂ} {A : ↥χ.nonNullSubsemigroup → ℂ}
    {ρ : ↥χ.primeLayer → ℂ} (hne : A ≠ 0 ∨ ρ ≠ 0) (hf : f = χ.idealLayerExt A ρ)
    (hg : g = ⇑χ) :
    Continuous (χ : S → ℂ) ∧ Continuous A ∧ Continuous ρ := by
  have hχc : Continuous (χ : S → ℂ) :=
    hg ▸ h.continuous_right (hf ▸ (χ.idealLayerExt_ne_zero_iff A ρ).mpr hne) hfc
  have hAρ := MulHom.continuous_of_continuous_idealLayerExt (hf ▸ hfc) hχc
  exact ⟨hχc, hAρ.1, hAρ.2⟩

end Continuity

end SineAddition

section CosineAddition

variable {S : Type*} [Semigroup S]

/-- A pair `(g, l)` of complex-valued functions on a semigroup `S` satisfies the
**cosine addition law** (difference form) if `g (x * y) = g x * g y - l x * l y` for all
`x, y : S`. -/
@[expose] def IsCosineAddition (g l : S → ℂ) : Prop :=
  ∀ x y : S, g (x * y) = g x * g y - l x * l y

/-- Definitional equality for `Semigroup.IsCosineAddition`. -/
theorem isCosineAddition_def (g l : S → ℂ) :
    IsCosineAddition g l = ∀ x y : S, g (x * y) = g x * g y - l x * l y := rfl

@[simp, grind =]
theorem isCosineAddition_iff (g l : S → ℂ) :
    IsCosineAddition g l ↔ ∀ x y : S, g (x * y) = g x * g y - l x * l y := Iff.rfl

/-- A pair `(g, f)` of complex-valued functions on a semigroup `S` satisfies the
**cosine-plus addition law** if `g (x * y) = g x * g y + f x * f y` for all `x, y : S`. -/
@[expose] def IsCosinePlusAddition (g f : S → ℂ) : Prop :=
  ∀ x y : S, g (x * y) = g x * g y + f x * f y

/-- Definitional equality for `Semigroup.IsCosinePlusAddition`. -/
theorem isCosinePlusAddition_def (g f : S → ℂ) :
    IsCosinePlusAddition g f = ∀ x y : S, g (x * y) = g x * g y + f x * f y := rfl

@[simp, grind =]
theorem isCosinePlusAddition_iff (g f : S → ℂ) :
    IsCosinePlusAddition g f ↔ ∀ x y : S, g (x * y) = g x * g y + f x * f y := Iff.rfl

/-- Reduction of `IsCosinePlusAddition` to `IsCosineAddition` via multiplication by `Complex.I`. -/
theorem isCosinePlusAddition_iff_isCosineAddition_mul_I (g f : S → ℂ) :
    IsCosinePlusAddition g f ↔ IsCosineAddition g (fun x ↦ Complex.I * f x) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor <;> intro h x y <;> have hxy := h x y
  · rw [hxy]
    calc g x * g y + f x * f y
        = g x * g y - Complex.I ^ 2 * (f x * f y) := by rw [hI]; ring
      _ = g x * g y - Complex.I * f x * (Complex.I * f y) := by ring
  · rw [hxy]
    calc g x * g y - Complex.I * f x * (Complex.I * f y)
        = g x * g y - Complex.I ^ 2 * (f x * f y) := by ring
      _ = g x * g y + f x * f y := by rw [hI]; ring

private lemma IsCosineAddition.exists_lambda_sine {g l : S → ℂ} (h : IsCosineAddition g l)
    (hnl : ¬ ∃ α : ℂ, ∀ x, l x = α * g x) :
    ∃ lam : ℂ, IsSineAddition l (fun x ↦ g x + lam * l x) ∧
      ∀ x y : S, (fun x ↦ g x + lam * l x) (x * y) =
        (g x + lam * l x) * (g y + lam * l y) + (lam ^ 2 - 1) * l x * l y := by
  have hl_ne : l ≠ 0 := fun h0 ↦ hnl ⟨0, fun x ↦ by rw [congrFun h0 x, Pi.zero_apply, zero_mul]⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, l z₀ ≠ 0 := by by_contra! h0; exact hl_ne (funext h0)
  have hassoc : ∀ x y z : S,
      l z * l (x * y) = l x * (l (y * z) - l y * g z) + g x * l y * l z := fun x y z ↦ by
    have h1 := h (x * y) z; rw [h x y] at h1
    have h2 := h x (y * z); rw [h y z, ← mul_assoc] at h2
    linear_combination h2.symm.trans h1
  let hfun : S → ℂ := fun y ↦ (l (y * z₀) - l y * g z₀) / l z₀
  have hleft : ∀ x y : S, l (x * y) = l x * hfun y + g x * l y := fun x y ↦ by
    have h1 := hassoc x y z₀; dsimp only [hfun]; field_simp [hz₀]; linear_combination h1
  have hright : ∀ y z : S, l (y * z) = l y * g z + l z * hfun y := fun y z ↦ by
    have h1 := hassoc z₀ y z; rw [hleft z₀ y] at h1
    linear_combination -(mul_left_cancel₀ hz₀ (show l z₀ * (l z * hfun y) =
      l z₀ * (l (y * z) - l y * g z) by linear_combination h1))
  let lam : ℂ := (hfun z₀ - g z₀) / (2 * l z₀)
  have hhfun : ∀ x, hfun x = g x + 2 * lam * l x := fun x ↦ by
    have hdiff : l x * (hfun z₀ - g z₀) = l z₀ * (hfun x - g x) := by
      linear_combination -((hright x z₀).symm.trans (hleft x z₀))
    calc hfun x = g x + (l z₀ * (hfun x - g x)) / l z₀ := by rw [mul_div_cancel_left₀ _ hz₀]; ring
      _ = g x + (l x * (hfun z₀ - g z₀)) / l z₀ := by rw [← hdiff]
      _ = g x + 2 * lam * l x := by dsimp only [lam]; field_simp [hz₀]
  exact ⟨lam, fun x y ↦ by rw [hleft x y, hhfun y]; ring,
    fun x y ↦ by dsimp only; rw [h x y, hleft x y, hhfun y]; ring⟩

private lemma isCosineAddition_family_four_of_sine {g l : S → ℂ} {lam c : ℂ}
    {χ₁ χ₂ : S →ₙ* ℂ} (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne12 : χ₁ ≠ χ₂)
    (hc : c ≠ 0) {z₀ : S} (hz₀ : l z₀ ≠ 0)
    (hg'eq : ∀ x y : S, (fun x ↦ g x + lam * l x) (x * y) =
      (g x + lam * l x) * (g y + lam * l y) + (lam ^ 2 - 1) * l x * l y)
    (hl12 : ∀ x, l x = c * (χ₁ x - χ₂ x))
    (hg'12 : ∀ x, g x + lam * l x = (χ₁ x + χ₂ x) / 2) :
    ∃ (ψ₁ ψ₂ : S →ₙ* ℂ) (δ : ℂ), (ψ₁ : S → ℂ) ≠ 0 ∧ (ψ₂ : S → ℂ) ≠ 0 ∧ ψ₁ ≠ ψ₂ ∧
      δ ≠ 0 ∧ δ ≠ Complex.I ∧ δ ≠ -Complex.I ∧
      (∀ x, g x = (δ⁻¹ * ψ₁ x + δ * ψ₂ x) / (δ⁻¹ + δ)) ∧
      (∀ x, l x = (ψ₁ x - ψ₂ x) / (Complex.I * (δ⁻¹ + δ))) := by
  have hquad : (lam ^ 2 - 1) * c ^ 2 = 1 / 4 := by
    have h1 := hg'eq z₀ z₀; dsimp only at h1
    rw [hg'12 (z₀ * z₀), hg'12 z₀, hl12 z₀, map_mul, map_mul] at h1
    have hdiff_ne : χ₁ z₀ - χ₂ z₀ ≠ 0 := fun h0 ↦ hz₀ (by rw [hl12 z₀, h0, mul_zero])
    have hzero := (mul_eq_zero.mp (show (4 * (lam ^ 2 - 1) * c ^ 2 - 1) *
      ((χ₁ z₀ - χ₂ z₀) ^ 2) = 0 by linear_combination -4 * h1)).resolve_right
      (pow_ne_zero 2 hdiff_ne)
    linear_combination hzero / 4
  have hfac : (1 / 2 - lam * c) * (1 / 2 + lam * c) = -c ^ 2 := by linear_combination -hquad
  have hp_ne : 1 / 2 - lam * c ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hfac; exact pow_ne_zero 2 hc (by linear_combination hfac)
  have hq_ne : 1 / 2 + lam * c ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfac; exact pow_ne_zero 2 hc (by linear_combination hfac)
  obtain ⟨δ, hδsq⟩ := complex_exists_sq_eq ((1 / 2 + lam * c) / (1 / 2 - lam * c))
  have hδ₀ : δ ≠ 0 := fun h0 ↦
    hq_ne ((div_eq_zero_iff.mp (by rw [← hδsq, h0]; norm_num)).resolve_right hp_ne)
  have hδ₁ : δ ≠ Complex.I := fun hI ↦ by
    have h2 := (div_eq_iff hp_ne).mp (show (1 / 2 + lam * c) / (1 / 2 - lam * c) = -1 by
      rw [← hδsq, hI, Complex.I_sq])
    exact one_ne_zero (by linear_combination h2)
  have hδ₂ : δ ≠ -Complex.I := fun hI ↦ by
    have h2 := (div_eq_iff hp_ne).mp (show (1 / 2 + lam * c) / (1 / 2 - lam * c) = -1 by
      rw [← hδsq, hI, neg_sq, Complex.I_sq])
    exact one_ne_zero (by linear_combination h2)
  have h1 : (1 + δ ^ 2) * (1 / 2 - lam * c) = 1 := by
    rw [hδsq, one_add_div hp_ne, show (1 / 2 - lam * c) + (1 / 2 + lam * c) = 1 by ring,
      div_mul_cancel₀ _ hp_ne]
  have h2 : δ ^ 2 * (1 / 2 - lam * c) = 1 / 2 + lam * c := by rw [hδsq, div_mul_cancel₀ _ hp_ne]
  have h1d : 1 + δ ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hc_sq : c ^ 2 = (1 / (Complex.I * (δ⁻¹ + δ))) ^ 2 := by
    have hden_eq : δ⁻¹ + δ = (1 + δ ^ 2) / δ := by
      rw [add_div, one_div, sq, mul_div_cancel_right₀ _ hδ₀]
    have hmul : (1 + δ ^ 2) ^ 2 * ((1 / (Complex.I * (δ⁻¹ + δ))) ^ 2) = -δ ^ 2 := by
      rw [hden_eq, show 1 / (Complex.I * ((1 + δ ^ 2) / δ)) = δ / (Complex.I * (1 + δ ^ 2)) by
        field_simp [hδ₀, h1d, Complex.I_ne_zero], div_pow, mul_pow, Complex.I_sq]
      field_simp [h1d]
    have hmul2 : (1 + δ ^ 2) ^ 2 * c ^ 2 = -δ ^ 2 := calc
      (1 + δ ^ 2) ^ 2 * c ^ 2
          = -(((1 + δ ^ 2) * (1 / 2 - lam * c)) * ((1 + δ ^ 2) * (1 / 2 + lam * c))) := by
              linear_combination (1 + δ ^ 2) ^ 2 * hfac
      _ = -(1 * ((1 + δ ^ 2) * (δ ^ 2 * (1 / 2 - lam * c)))) := by rw [h1, h2]
      _ = -δ ^ 2 := by linear_combination -δ ^ 2 * h1
    exact mul_left_cancel₀ (pow_ne_zero 2 h1d) (hmul2.trans hmul.symm)
  have hg_form : ∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ) := fun x ↦ by
    have hgx : g x = (1 / 2 - lam * c) * χ₁ x + (1 / 2 + lam * c) * χ₂ x := by
      linear_combination hg'12 x - lam * hl12 x
    have hinv_eq : (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ) = (χ₁ x + δ ^ 2 * χ₂ x) / (1 + δ ^ 2) := by
      rw [← show (δ⁻¹ * χ₁ x + δ * χ₂ x) * δ = χ₁ x + δ ^ 2 * χ₂ x by
          rw [add_mul, mul_right_comm δ⁻¹ (χ₁ x) δ, inv_mul_cancel₀ hδ₀, one_mul]; ring,
        ← show (δ⁻¹ + δ) * δ = 1 + δ ^ 2 by rw [add_mul, inv_mul_cancel₀ hδ₀]; ring,
        mul_div_mul_right _ _ hδ₀]
    rw [hinv_eq, eq_div_iff h1d, hgx]
    calc ((1 / 2 - lam * c) * χ₁ x + (1 / 2 + lam * c) * χ₂ x) * (1 + δ ^ 2)
        = ((1 + δ ^ 2) * (1 / 2 - lam * c)) * χ₁ x +
            ((1 + δ ^ 2) * (1 / 2 - lam * c)) * (δ ^ 2 * χ₂ x) := by rw [← h2]; ring
      _ = χ₁ x + δ ^ 2 * χ₂ x := by rw [h1, one_mul, one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hcpos | hcneg
  · exact ⟨χ₁, χ₂, δ, h₁, h₂, hne12, hδ₀, hδ₁, hδ₂, hg_form, fun x ↦ by rw [hl12 x, hcpos]; ring⟩
  · refine ⟨χ₂, χ₁, δ⁻¹, h₂, h₁, hne12.symm, inv_ne_zero hδ₀,
      fun hI ↦ hδ₂ (by rw [← inv_inv δ, hI]; simp),
      fun hI ↦ hδ₁ (by rw [← inv_inv δ, hI]; simp),
      fun x ↦ by rw [hg_form x, inv_inv]; ring, fun x ↦ by rw [hl12 x, hcneg, inv_inv]; ring⟩

/-- Complete five-family classification of solutions `(g, l)` of the cosine addition law
`g (x * y) = g x * g y - l x * l y` on an arbitrary semigroup `S`. -/
theorem isCosineAddition_iff_cases {g l : S → ℂ} :
    IsCosineAddition g l ↔
      (g = 0 ∧ l = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧ (l = g ∨ l = -g)) ∨
      (∃ (χ : S →ₙ* ℂ) (α : ℂ), (χ : S → ℂ) ≠ 0 ∧ α ≠ 1 ∧ α ≠ -1 ∧
        (∀ x, g x = (1 / (1 - α ^ 2)) * χ x) ∧ (∀ x, l x = (α / (1 - α ^ 2)) * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (δ : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        δ ≠ 0 ∧ δ ≠ Complex.I ∧ δ ≠ -Complex.I ∧
        (∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) ∧
        (∀ x, l x = (χ₁ x - χ₂ x) / (Complex.I * (δ⁻¹ + δ)))) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        ((∀ x, g x = χ x + l x) ∨ (∀ x, g x = χ x - l x)) ∧ l = χ.idealLayerExt A ρ) := by
  constructor
  · intro h
    by_cases hg : g = 0
    · refine Or.inl ⟨hg, funext fun x ↦ ?_⟩
      have hx := h x x; rw [hg, Pi.zero_apply, Pi.zero_apply, zero_mul, zero_sub] at hx
      exact mul_self_eq_zero.mp (by linear_combination hx)
    by_cases hsq : ∀ z ∈ sqSet (Set.univ : Set S), g z = 0
    · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, g x₀ ≠ 0 := by by_contra! h0; exact hg (funext h0)
      have hlx₀ : l x₀ * l x₀ = g x₀ * g x₀ := by
        have h0 := h x₀ x₀; rw [hsq _ (mul_mem_sqSet trivial trivial)] at h0
        linear_combination h0
      rcases mul_eq_zero.mp (show (l x₀ - g x₀) * (l x₀ + g x₀) = 0 by linear_combination hlx₀)
        with hpos | hneg
      · exact Or.inr (Or.inl ⟨hg, hsq, Or.inl (funext fun x ↦ mul_right_cancel₀ hx₀ (by
          have hx := h x x₀; rw [hsq _ (mul_mem_sqSet trivial trivial)] at hx
          linear_combination hx - l x * hpos))⟩)
      · exact Or.inr (Or.inl ⟨hg, hsq, Or.inr (funext fun x ↦ by
          have hx := h x x₀; rw [hsq _ (mul_mem_sqSet trivial trivial)] at hx
          rw [Pi.neg_apply]
          exact (mul_right_cancel₀ hx₀ (by linear_combination hx - l x * hneg)).symm)⟩)
    by_cases hdep : ∃ α : ℂ, ∀ x, l x = α * g x
    · obtain ⟨α, hα⟩ := hdep
      have h1α : 1 - α ^ 2 ≠ 0 := fun h0 ↦ hsq fun z ⟨x, _, y, _, hxy⟩ ↦ by
        rw [← hxy, h x y, hα x, hα y]; linear_combination g x * g y * h0
      let χ : S →ₙ* ℂ := {
        toFun := fun x ↦ (1 - α ^ 2) * g x
        map_mul' := fun x y ↦ by rw [h x y, hα x, hα y]; ring }
      have hχ_apply : ∀ x, χ x = (1 - α ^ 2) * g x := fun _ ↦ rfl
      have hχ : (χ : S → ℂ) ≠ 0 := fun h0 ↦ hg (funext fun x ↦
        (mul_eq_zero.mp (by simpa [hχ_apply x] using congrFun h0 x)).resolve_left h1α)
      exact Or.inr (Or.inr (Or.inl ⟨χ, α, hχ, fun h1 ↦ h1α (by rw [h1]; norm_num),
        fun h1 ↦ h1α (by rw [h1]; norm_num),
        fun x ↦ by rw [hχ_apply x]; field_simp [h1α],
        fun x ↦ by rw [hχ_apply x, hα x]; field_simp [h1α]⟩))
    · obtain ⟨lam, hsine, hg'eq⟩ := h.exists_lambda_sine hdep
      have hl_ne : l ≠ 0 :=
        fun h0 ↦ hdep ⟨0, fun x ↦ by rw [congrFun h0 x, Pi.zero_apply, zero_mul]⟩
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, l z₀ ≠ 0 := by by_contra! h0; exact hl_ne (funext h0)
      rcases isSineAddition_iff_cases.mp hsine with
          hl0 | ⟨-, -, hg'0⟩ | ⟨χ, α, -, -, hlχ, hg'χ⟩ |
          ⟨χ₁, χ₂, c, h₁, h₂, hne12, hc, hl12, hg'12⟩ |
          ⟨χ, A, ρ, hχ, hA, hρ, hII, hneAρ, hl_ext, hg'χ⟩
      · exact absurd hl0 hl_ne
      · exfalso
        by_cases hlam : lam = 0
        · apply hg; ext x
          have hx := congrFun hg'0 x; rw [Pi.zero_apply, hlam, zero_mul, add_zero] at hx; exact hx
        · apply hdep; refine ⟨-lam⁻¹, fun x ↦ ?_⟩
          have hx := congrFun hg'0 x; rw [Pi.zero_apply] at hx
          field_simp [hlam]; linear_combination hx
      · exfalso
        have hdiff : ∀ x, g x = (α - lam) * l x := fun x ↦ by
          have ha0 : α ≠ 0 := fun h0 ↦ hl_ne (funext fun y ↦ by rw [hlχ y, h0]; norm_num)
          have h2' : g x + lam * l x = α * l x := calc
            g x + lam * l x = (1 / 2 : ℂ) * χ x := hg'χ x
            _ = α * ((1 / (2 * α)) * χ x) := by field_simp [ha0]
            _ = α * l x := by rw [hlχ x]
          linear_combination h2'
        by_cases hcoef : α - lam = 0
        · apply hg; ext x; rw [Pi.zero_apply, hdiff x, hcoef, zero_mul]
        · apply hdep; exact ⟨(α - lam)⁻¹, fun x ↦ by rw [hdiff x]; field_simp [hcoef]⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (isCosineAddition_family_four_of_sine h₁ h₂ hne12 hc
          hz₀ hg'eq hl12 hg'12))))
      · have hlamsq : (lam ^ 2 - 1) * (l z₀) ^ 2 = 0 := by
          have h1 := hg'eq z₀ z₀; dsimp only at h1
          rw [congrFun hg'χ (z₀ * z₀), congrFun hg'χ z₀, map_mul] at h1
          linear_combination -h1
        have h0 := (mul_eq_zero.mp hlamsq).resolve_right (pow_ne_zero 2 hz₀)
        rcases mul_eq_zero.mp (show (lam - 1) * (lam + 1) = 0 by linear_combination h0)
          with h1 | h2
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, hχ, hA, hρ, hII, hneAρ,
            Or.inr fun x ↦ by linear_combination congrFun hg'χ x - l x * h1, hl_ext⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, A, ρ, hχ, hA, hρ, hII, hneAρ,
            Or.inl fun x ↦ by linear_combination congrFun hg'χ x - l x * h2, hl_ext⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨-, hsq, rfl | rfl⟩ | ⟨χ, α, -, hα₁, hα₂, hg, hl⟩ |
        ⟨χ₁, χ₂, δ, -, -, -, hδ₀, hδ₁, hδ₂, hg, hl⟩ |
        ⟨χ, A, ρ, -, hA, hρ, hII, -, hg, rfl⟩)
    · intro x y; simp
    · intro x y; simp [hsq (x * y) (mul_mem_sqSet trivial trivial)]
    · intro x y; simp [hsq (x * y) (mul_mem_sqSet trivial trivial)]
    · intro x y; rw [hg (x * y), hg x, hg y, hl x, hl y, map_mul]
      field_simp [one_sub_sq_ne_zero hα₁ hα₂]
    · intro x y
      have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
      have h1d : 1 + δ ^ 2 ≠ 0 := fun h0 ↦ hδ_sum (by
        rw [show δ⁻¹ + δ = (1 + δ ^ 2) / δ by
          rw [add_div, one_div, sq, mul_div_cancel_right₀ _ hδ₀], h0, zero_div])
      rw [hg (x * y), hg x, hg y, hl x, hl y, map_mul, map_mul]
      field_simp [hδ₀, hδ_sum, h1d, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    · have hcs := χ.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩
      rcases hg with hg | hg <;> intro x y
      · rw [hg (x * y), hg x, hg y, hcs x y, map_mul]; ring
      · rw [hg (x * y), hg x, hg y, hcs x y, map_mul]; ring

/-- Complete five-family classification of solutions `(g, f)` of the cosine-plus addition law
`g (x * y) = g x * g y + f x * f y` on an arbitrary semigroup `S`. -/
theorem isCosinePlusAddition_iff_cases {g f : S → ℂ} :
    IsCosinePlusAddition g f ↔
      (g = 0 ∧ f = 0) ∨
      (g ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), g z = 0) ∧
        ((∀ x, f x = Complex.I * g x) ∨ (∀ x, f x = -Complex.I * g x))) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ β ≠ Complex.I ∧ β ≠ -Complex.I ∧
        (∀ x, g x = (1 / (1 + β ^ 2)) * χ x) ∧ (∀ x, f x = (β / (1 + β ^ 2)) * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (δ : ℂ), (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧
        δ ≠ 0 ∧ δ ≠ Complex.I ∧ δ ≠ -Complex.I ∧
        (∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) ∧
        (∀ x, f x = (χ₂ x - χ₁ x) / (δ⁻¹ + δ))) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        ((∀ x, g x = χ x + Complex.I * f x) ∨ (∀ x, g x = χ x - Complex.I * f x)) ∧
        f = χ.idealLayerExt A ρ) := by
  rw [isCosinePlusAddition_iff_isCosineAddition_mul_I, isCosineAddition_iff_cases]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hII : -Complex.I * Complex.I = 1 := by rw [neg_mul, ← sq, hI, neg_neg]
  constructor
  · rintro (⟨rfl, hl0⟩ | ⟨hg, hsq, hl⟩ | ⟨χ, α, hχ, hα₁, hα₂, hg, hl⟩ |
        ⟨χ₁, χ₂, δ, h₁, h₂, hne, hδ₀, hδ₁, hδ₂, hg, hl⟩ |
        ⟨χ, A, ρ, hχ, hA, hρ, hII', hne, hg, hl⟩)
    · exact Or.inl ⟨rfl, funext fun x ↦
        (mul_eq_zero.mp (by simpa using congrFun hl0 x)).resolve_left Complex.I_ne_zero⟩
    · refine Or.inr (Or.inl ⟨hg, hsq, ?_⟩)
      rcases hl with hl | hl
      · exact Or.inr fun x ↦ by rw [← congrFun hl x, ← mul_assoc, hII, one_mul]
      · exact Or.inl fun x ↦ by
          have hx := congrFun hl x; rw [Pi.neg_apply] at hx
          calc f x = (-Complex.I * Complex.I) * f x := by rw [hII, one_mul]
            _ = -Complex.I * (-g x) := by rw [mul_assoc, hx]
            _ = Complex.I * g x := by ring
    · have hsqI : (-Complex.I * α) ^ 2 = -α ^ 2 := by rw [mul_pow, neg_sq, hI]; ring
      refine Or.inr (Or.inr (Or.inl ⟨χ, -Complex.I * α, hχ, ?_, ?_, fun x ↦ ?_, fun x ↦ ?_⟩))
      · intro h; apply hα₂
        calc α = Complex.I * (-Complex.I * α) := by rw [← mul_assoc, mul_neg, ← sq, hI]; ring
          _ = -1 := by rw [h, ← sq, hI]
      · intro h; apply hα₁
        calc α = Complex.I * (-Complex.I * α) := by rw [← mul_assoc, mul_neg, ← sq, hI]; ring
          _ = 1 := by rw [h, mul_neg, ← sq, hI, neg_neg]
      · rw [hg x, hsqI]; ring_nf
      · calc f x = (-Complex.I * Complex.I) * f x := by rw [hII, one_mul]
          _ = -Complex.I * (α / (1 - α ^ 2) * χ x) := by rw [mul_assoc, hl x]
          _ = (-Complex.I * α) / (1 + (-Complex.I * α) ^ 2) * χ x := by rw [hsqI]; ring
    · refine Or.inr (Or.inr (Or.inr (Or.inl
        ⟨χ₁, χ₂, δ, h₁, h₂, hne, hδ₀, hδ₁, hδ₂, hg, fun x ↦ ?_⟩)))
      have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
      rw [← one_mul (f x), ← hII, mul_assoc, hl x]
      field_simp [hδ_sum, Complex.I_ne_zero]; ring
    · obtain ⟨hA', hρ', hII'', hne'⟩ :=
        smul_idealLayerExt_conds (neg_ne_zero.mpr Complex.I_ne_zero) hA hρ hII' hne
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, (-Complex.I) • A, (-Complex.I) • ρ, hχ, hA', hρ',
        hII'', hne', hg, funext fun x ↦ by
          rw [← smul_idealLayerExt, ← congrFun hl x, ← mul_assoc, hII, one_mul]⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨hg, hsq, hf⟩ | ⟨χ, β, hχ, hβ₁, hβ₂, hg, hf⟩ |
        ⟨χ₁, χ₂, δ, h₁, h₂, hne, hδ₀, hδ₁, hδ₂, hg, hf⟩ |
        ⟨χ, A, ρ, hχ, hA, hρ, hII', hne, hg, rfl⟩)
    · exact Or.inl ⟨rfl, funext fun x ↦ by simp⟩
    · refine Or.inr (Or.inl ⟨hg, hsq, ?_⟩)
      rcases hf with hf | hf
      · exact Or.inr (funext fun x ↦ by rw [Pi.neg_apply, hf x, ← mul_assoc, ← sq, hI]; ring)
      · exact Or.inl (funext fun x ↦ by rw [hf x, neg_mul, mul_neg, ← mul_assoc, ← sq, hI]; ring)
    · have hsqI : (Complex.I * β) ^ 2 = -β ^ 2 := by rw [mul_pow, hI]; ring
      refine Or.inr (Or.inr (Or.inl ⟨χ, Complex.I * β, hχ,
        fun h ↦ hβ₂ (by rw [← one_mul β, ← hII, mul_assoc, h, mul_one]),
        fun h ↦ hβ₁ (by rw [← one_mul β, ← hII, mul_assoc, h]; ring),
        fun x ↦ by rw [hg x, hsqI]; ring_nf, fun x ↦ by rw [hf x, hsqI]; ring_nf⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl
        ⟨χ₁, χ₂, δ, h₁, h₂, hne, hδ₀, hδ₁, hδ₂, hg, fun x ↦ ?_⟩)))
      have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
      rw [hf x]; field_simp [hδ_sum, Complex.I_ne_zero]; rw [hI]; ring
    · obtain ⟨hA', hρ', hII'', hne'⟩ := smul_idealLayerExt_conds Complex.I_ne_zero hA hρ hII' hne
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨χ, Complex.I • A, Complex.I • ρ, hχ, hA', hρ', hII'',
        hne', hg, funext fun x ↦ smul_idealLayerExt χ Complex.I A ρ x⟩)))

/-- Every pair `(g, l)` in the third solution family of `IsCosineAddition` has `g ≠ 0` and
does not vanish identically on `sqSet Set.univ`. -/
theorem IsCosineAddition.ne_zero_and_exists_sqSet_ne_zero_of_eq_mul {g : S → ℂ} {χ : S →ₙ* ℂ}
    {α : ℂ} (hχ : (χ : S → ℂ) ≠ 0) (hα₁ : α ≠ 1) (hα₂ : α ≠ -1)
    (hg : ∀ x, g x = (1 / (1 - α ^ 2)) * χ x) :
    g ≠ 0 ∧ ∃ z ∈ sqSet (Set.univ : Set S), g z ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by by_contra! h0; exact hχ (funext h0)
  have hsq : g (x₀ * x₀) ≠ 0 := by
    rw [hg (x₀ * x₀), map_mul]
    exact mul_ne_zero (div_ne_zero one_ne_zero (one_sub_sq_ne_zero hα₁ hα₂)) (mul_ne_zero hx₀ hx₀)
  exact ⟨fun h0 ↦ hsq (congrFun h0 (x₀ * x₀)), x₀ * x₀, mul_mem_sqSet trivial trivial, hsq⟩

/-- Every pair `(g, l)` in the fourth solution family of `IsCosineAddition` has `g ≠ 0` and
does not vanish identically on `sqSet Set.univ`. -/
theorem IsCosineAddition.exists_sqSet_ne_zero_of_eq_div {g : S → ℂ} {χ₁ χ₂ : S →ₙ* ℂ} {δ : ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂)
    (hδ₀ : δ ≠ 0) (hδ₁ : δ ≠ Complex.I) (hδ₂ : δ ≠ -Complex.I)
    (hg : ∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) :
    g ≠ 0 ∧ ∃ z ∈ sqSet (Set.univ : Set S), g z ≠ 0 := by
  have hnot : ¬ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0 := by
    intro hsq
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, χ₁ y₀ ≠ 0 := by by_contra! h0; exact h₁ (funext h0)
    have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
    have h0 := (MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne
      (a := (δ⁻¹ / (δ⁻¹ + δ)) * χ₁ y₀) (b := (δ / (δ⁻¹ + δ)) * χ₂ y₀) fun x ↦ by
      have hx := hsq (x * y₀) (mul_mem_sqSet trivial trivial)
      rw [hg (x * y₀), map_mul, map_mul] at hx; linear_combination hx).1
    exact mul_ne_zero (div_ne_zero (inv_ne_zero hδ₀) hδ_sum) hy₀ h0
  push Not at hnot; obtain ⟨z, hz, hgz⟩ := hnot
  exact ⟨fun h0 ↦ hgz (congrFun h0 z), z, hz, hgz⟩

/-- In the fourth solution family of `IsCosineAddition`, `l` is never a scalar multiple of `g`. -/
theorem IsCosineAddition.not_eq_mul_of_eq_div {g l : S → ℂ} {χ₁ χ₂ : S →ₙ* ℂ} {δ : ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂)
    (hδ₀ : δ ≠ 0) (hδ₁ : δ ≠ Complex.I) (hδ₂ : δ ≠ -Complex.I)
    (hg : ∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ))
    (hl : ∀ x, l x = (χ₁ x - χ₂ x) / (Complex.I * (δ⁻¹ + δ))) :
    ¬ ∃ α : ℂ, ∀ x, l x = α * g x := by
  rintro ⟨α, hα⟩
  have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
  have hIinv : Complex.I⁻¹ = -Complex.I :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, Complex.I_sq, neg_neg])
  have hcoeff := MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne
    (a := (-Complex.I - α * δ⁻¹) / (δ⁻¹ + δ)) (b := (Complex.I - α * δ) / (δ⁻¹ + δ)) fun x ↦ by
    have hmul' : -Complex.I * (χ₁ x - χ₂ x) = α * (δ⁻¹ * χ₁ x + δ * χ₂ x) := by
      have h1 : l x * (δ⁻¹ + δ) = -Complex.I * (χ₁ x - χ₂ x) := by
        rw [hl x, show (χ₁ x - χ₂ x) / (Complex.I * (δ⁻¹ + δ)) =
          (-Complex.I * (χ₁ x - χ₂ x)) / (δ⁻¹ + δ) by
          rw [div_eq_mul_inv, mul_inv, hIinv]; ring, div_mul_cancel₀ _ hδ_sum]
      rw [← h1, ← show g x * (δ⁻¹ + δ) = δ⁻¹ * χ₁ x + δ * χ₂ x from
        by rw [hg x, div_mul_cancel₀ _ hδ_sum], hα x]; ring
    calc (-Complex.I - α * δ⁻¹) / (δ⁻¹ + δ) * χ₁ x + (Complex.I - α * δ) / (δ⁻¹ + δ) * χ₂ x
        = (-Complex.I * (χ₁ x - χ₂ x) - α * (δ⁻¹ * χ₁ x + δ * χ₂ x)) / (δ⁻¹ + δ) := by ring
      _ = 0 := by rw [hmul', sub_self, zero_div]
  have hsum : -α * (δ⁻¹ + δ) / (δ⁻¹ + δ) = 0 := by linear_combination hcoeff.1 + hcoeff.2
  rw [mul_div_cancel_right₀ _ hδ_sum, neg_eq_zero] at hsum
  have hc1 := hcoeff.1; rw [hsum, zero_mul, sub_zero, div_eq_zero_iff] at hc1
  exact hc1.elim (neg_ne_zero.mpr Complex.I_ne_zero) hδ_sum

/-- In the fourth solution family of `IsCosineAddition`, neither `g + l` nor `g - l` can equal
a nonzero character `χ`. -/
theorem IsCosineAddition.not_add_or_sub_eq_char_of_eq_div {g l : S → ℂ} {χ₁ χ₂ : S →ₙ* ℂ} {δ : ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂)
    (hδ₀ : δ ≠ 0) (hδ₁ : δ ≠ Complex.I) (hδ₂ : δ ≠ -Complex.I)
    (hg : ∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ))
    (hl : ∀ x, l x = (χ₁ x - χ₂ x) / (Complex.I * (δ⁻¹ + δ))) :
    ¬ ∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧
      ((∀ x, g x = χ x + l x) ∨ (∀ x, g x = χ x - l x)) := by
  have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
  have hinv_ne_I : δ⁻¹ ≠ Complex.I := fun hI ↦ hδ₂ (by rw [← inv_inv δ, hI]; simp)
  have hinv_ne_neg_I : δ⁻¹ ≠ -Complex.I := fun hI ↦ hδ₁ (by rw [← inv_inv δ, hI]; simp)
  have hIinv : Complex.I⁻¹ = -Complex.I :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, Complex.I_sq, neg_neg])
  have hl_eq : ∀ x, l x = (-Complex.I * (χ₁ x - χ₂ x)) / (δ⁻¹ + δ) := fun x ↦ by
    rw [hl x, div_eq_mul_inv, mul_inv, hIinv]; ring
  rintro ⟨χ, hχ, hgl | hgl⟩
  · refine linear_comb_two_chars_ne_mul_char h₁ h₂ hχ hne
      (a := (δ⁻¹ + Complex.I) / (δ⁻¹ + δ)) (b := (δ - Complex.I) / (δ⁻¹ + δ)) (c := 1)
      (div_ne_zero (fun h ↦ hinv_ne_neg_I (by linear_combination h)) hδ_sum)
      (div_ne_zero (sub_ne_zero.mpr hδ₁) hδ_sum) one_ne_zero fun x ↦ ?_
    calc (δ⁻¹ + Complex.I) / (δ⁻¹ + δ) * χ₁ x + (δ - Complex.I) / (δ⁻¹ + δ) * χ₂ x
        = g x - l x := by rw [hg x, hl_eq x]; ring
      _ = 1 * χ x := by linear_combination hgl x
  · refine linear_comb_two_chars_ne_mul_char h₁ h₂ hχ hne
      (a := (δ⁻¹ - Complex.I) / (δ⁻¹ + δ)) (b := (δ + Complex.I) / (δ⁻¹ + δ)) (c := 1)
      (div_ne_zero (sub_ne_zero.mpr hinv_ne_I) hδ_sum)
      (div_ne_zero (fun h ↦ hδ₂ (by linear_combination h)) hδ_sum) one_ne_zero fun x ↦ ?_
    calc (δ⁻¹ - Complex.I) / (δ⁻¹ + δ) * χ₁ x + (δ + Complex.I) / (δ⁻¹ + δ) * χ₂ x
        = g x + l x := by rw [hg x, hl_eq x]; ring
      _ = 1 * χ x := by linear_combination hgl x

/-- Every pair `(g, l)` in the fifth solution family of `IsCosineAddition` has `l ≠ 0`, `g ≠ 0`,
and `g` not vanishing identically on `sqSet Set.univ`. -/
theorem IsCosineAddition.exists_sqSet_ne_zero_of_idealLayerExt {g l : S → ℂ} {χ : S →ₙ* ℂ}
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ}
    (hχ : (χ : S → ℂ) ≠ 0) (hA : IsAdditive A) (hρ : χ.IsPrimeLayerMultiplier ρ)
    (hII : χ.IsNonPrimeAnnihilated ρ) (hne : A ≠ 0 ∨ ρ ≠ 0)
    (hg : (∀ x, g x = χ x + l x) ∨ (∀ x, g x = χ x - l x)) (hl : l = χ.idealLayerExt A ρ) :
    l ≠ 0 ∧ g ≠ 0 ∧ ∃ z ∈ sqSet (Set.univ : Set S), g z ≠ 0 := by
  have hl_ne : l ≠ 0 := by rw [hl, χ.idealLayerExt_ne_zero_iff]; exact hne
  have hcs : ∀ x y : S, l (x * y) = l x * χ y + l y * χ x :=
    hl ▸ χ.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by by_contra! h0; exact hχ (funext h0)
  have hnot : ¬ ∀ z ∈ sqSet (Set.univ : Set S), g z = 0 := fun hsq ↦ by
    have h2l : l (x₀ * x₀) = 2 * χ x₀ * l x₀ := by rw [hcs x₀ x₀]; ring
    have h3l : l (x₀ * x₀ * x₀) = 3 * χ x₀ ^ 2 * l x₀ := by
      rw [hcs (x₀ * x₀) x₀, h2l, map_mul]; ring
    have hg2 : g (x₀ * x₀) = 0 := hsq (x₀ * x₀) (mul_mem_sqSet trivial trivial)
    have hg3 : g (x₀ * x₀ * x₀) = 0 := hsq (x₀ * x₀ * x₀) (mul_mem_sqSet trivial trivial)
    rcases hg with hg | hg <;>
      · have eq2 := hg (x₀ * x₀); have eq3 := hg (x₀ * x₀ * x₀)
        rw [hg2, map_mul, h2l] at eq2; rw [hg3, map_mul, map_mul, h3l] at eq3
        exact pow_ne_zero 3 hx₀ (by linear_combination 3 * χ x₀ * eq2.symm - 2 * eq3.symm)
  push Not at hnot; obtain ⟨z, hz, hgz⟩ := hnot
  exact ⟨hl_ne, fun h0 ↦ hgz (congrFun h0 z), z, hz, hgz⟩

/-- In the fifth solution family of `IsCosineAddition`, `l` is never a scalar multiple of `g`. -/
theorem IsCosineAddition.not_eq_mul_of_idealLayerExt {g l : S → ℂ} {χ : S →ₙ* ℂ}
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ}
    (hχ : (χ : S → ℂ) ≠ 0) (hA : IsAdditive A) (hρ : χ.IsPrimeLayerMultiplier ρ)
    (hII : χ.IsNonPrimeAnnihilated ρ) (hne : A ≠ 0 ∨ ρ ≠ 0)
    (hg : (∀ x, g x = χ x + l x) ∨ (∀ x, g x = χ x - l x)) (hl : l = χ.idealLayerExt A ρ) :
    ¬ ∃ α : ℂ, ∀ x, l x = α * g x := by
  have hl_ne : l ≠ 0 := by rw [hl, χ.idealLayerExt_ne_zero_iff]; exact hne
  have hcs : ∀ x y : S, l (x * y) = l x * χ y + l y * χ x :=
    hl ▸ χ.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by by_contra! h0; exact hχ (funext h0)
  have hnot_mul : ∀ c : ℂ, ¬ (∀ x, l x = c * χ x) := fun c hc ↦ by
    by_cases hc0 : c = 0
    · exact hl_ne (funext fun x ↦ by rw [Pi.zero_apply, hc x, hc0, zero_mul])
    · have h2 := hc (x₀ * x₀); rw [hcs x₀ x₀, hc x₀, map_mul] at h2
      exact (mul_eq_zero.mp (by linear_combination h2)).elim hc0 (pow_ne_zero 2 hx₀)
  rintro ⟨α, hα⟩
  rcases hg with hg | hg
  · by_cases hα1 : α = 1
    · exact hχ (funext fun x ↦ by
        rw [Pi.zero_apply]; have h1 := hα x; have h2 := hg x; rw [hα1] at h1
        linear_combination -(h1 + h2))
    · exact hnot_mul (α / (1 - α)) fun x ↦ by
        have h1 := hα x; have h2 := hg x
        field_simp [sub_ne_zero.mpr (Ne.symm hα1)]; linear_combination h1 + α * h2
  · by_cases hα1 : α = -1
    · exact hχ (funext fun x ↦ by
        rw [Pi.zero_apply]; have h1 := hα x; have h2 := hg x; rw [hα1] at h1
        linear_combination h1 - h2)
    · exact hnot_mul (α / (1 + α)) fun x ↦ by
        have h1 := hα x; have h2 := hg x
        field_simp [show 1 + α ≠ 0 from fun h ↦ hα1 (by linear_combination h)]
        linear_combination h1 + α * h2

/-- Every solution `(g, l)` of `IsCosineAddition` consists of abelian functions. -/
theorem IsCosineAddition.isAbelian {g l : S → ℂ} (h : IsCosineAddition g l) :
    IsAbelian g ∧ IsAbelian l := by
  rcases isCosineAddition_iff_cases.mp h with
      ⟨rfl, rfl⟩ | ⟨-, hsq, rfl | rfl⟩ | ⟨χ, α, -, -, -, hg, hl⟩ |
      ⟨χ₁, χ₂, δ, -, -, -, _, _, _, hg, hl⟩ | ⟨χ, A, ρ, -, hA, hρ, hII, -, hg, rfl⟩
  · exact ⟨isAbelian_zero, isAbelian_zero⟩
  · have hg_ab := IsAbelian.of_eq_zero_on_sqSet fun z hz ↦ hsq z hz; exact ⟨hg_ab, hg_ab⟩
  · have hg_ab := IsAbelian.of_eq_zero_on_sqSet fun z hz ↦ hsq z hz; exact ⟨hg_ab, hg_ab.neg⟩
  · rw [show g = (1 / (1 - α ^ 2)) • (χ : S → ℂ) from funext hg,
      show l = (α / (1 - α ^ 2)) • (χ : S → ℂ) from funext hl]
    exact ⟨χ.isAbelian.smul _, χ.isAbelian.smul _⟩
  · rw [show g = (δ⁻¹ / (δ⁻¹ + δ)) • (χ₁ : S → ℂ) + (δ / (δ⁻¹ + δ)) • (χ₂ : S → ℂ) from
        funext fun x ↦ by rw [hg x]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      show l = (1 / (Complex.I * (δ⁻¹ + δ))) • (χ₁ : S → ℂ) -
        (1 / (Complex.I * (δ⁻¹ + δ))) • (χ₂ : S → ℂ) from
        funext fun x ↦ by rw [hl x]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact ⟨(χ₁.isAbelian.smul _).add (χ₂.isAbelian.smul _),
      (χ₁.isAbelian.smul _).sub (χ₂.isAbelian.smul _)⟩
  · have hl_ab := χ.isAbelian_idealLayerExt hA hρ hII
    rcases hg with hg | hg
    · rw [show g = (χ : S → ℂ) + χ.idealLayerExt A ρ from funext hg]
      exact ⟨χ.isAbelian.add hl_ab, hl_ab⟩
    · rw [show g = (χ : S → ℂ) - χ.idealLayerExt A ρ from funext hg]
      exact ⟨χ.isAbelian.sub hl_ab, hl_ab⟩

/-- Every solution `(g, f)` of `IsCosinePlusAddition` consists of abelian functions. -/
theorem IsCosinePlusAddition.isAbelian {g f : S → ℂ} (h : IsCosinePlusAddition g f) :
    IsAbelian g ∧ IsAbelian f :=
  have hab := ((isCosinePlusAddition_iff_isCosineAddition_mul_I g f).mp h).isAbelian
  ⟨hab.1, (isAbelian_const_mul_iff Complex.I_ne_zero f).mp hab.2⟩

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- On a topological semigroup, if `(g, l)` satisfies `IsCosineAddition` and `Continuous g`,
then `l` is continuous. -/
theorem IsCosineAddition.continuous_right {g l : S → ℂ} (h : IsCosineAddition g l)
    (hgc : Continuous g) : Continuous l := by
  by_cases hl : l = 0
  · rw [hl]; exact continuous_zero
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, l y₀ ≠ 0 := by by_contra! h0; exact hl (funext h0)
  rw [show l = fun x ↦ (g x * g y₀ - g (x * y₀)) / l y₀ from funext fun x ↦ by
    have hxy := h x y₀; field_simp [hy₀]; linear_combination hxy]
  exact ((hgc.mul continuous_const).sub (hgc.comp (continuous_mul_const y₀))).div_const (l y₀)

/-- On a topological semigroup, continuity of `g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)`
(`δ ∉ {0, i, -i}`) for distinct nonzero characters `χ₁, χ₂` forces continuity of both `χ₁` and
`χ₂`. -/
theorem continuous_chars_of_eq_div {g : S → ℂ} (hgc : Continuous g) {χ₁ χ₂ : S →ₙ* ℂ} {δ : ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂) (hδ₀ : δ ≠ 0)
    (hδ₁ : δ ≠ Complex.I) (hδ₂ : δ ≠ -Complex.I)
    (hg : ∀ x, g x = (δ⁻¹ * χ₁ x + δ * χ₂ x) / (δ⁻¹ + δ)) :
    Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ) :=
  have hδ_sum : δ⁻¹ + δ ≠ 0 := inv_add_self_ne_zero hδ₀ hδ₁ hδ₂
  MulHom.continuous_of_continuous_pair_sum h₁ h₂ hne (div_ne_zero (inv_ne_zero hδ₀) hδ_sum)
    (div_ne_zero hδ₀ hδ_sum) hgc fun x ↦ by rw [hg x]; ring

/-- On a topological semigroup, continuity of `g` in the fifth solution family of
`IsCosineAddition` forces continuity of `χ`, `A` on `↥χ.nonNullSubsemigroup`, and `ρ` on
`↥χ.primeLayer`. -/
theorem IsCosineAddition.continuous_idealLayerExt {g l : S → ℂ} (h : IsCosineAddition g l)
    (hgc : Continuous g) {χ : S →ₙ* ℂ} {A : ↥χ.nonNullSubsemigroup → ℂ}
    {ρ : ↥χ.primeLayer → ℂ} (hg : (∀ x, g x = χ x + l x) ∨ (∀ x, g x = χ x - l x))
    (hl : l = χ.idealLayerExt A ρ) :
    Continuous (χ : S → ℂ) ∧ Continuous A ∧ Continuous ρ := by
  have hlc : Continuous l := h.continuous_right hgc
  have hχc : Continuous (χ : S → ℂ) := by
    rcases hg with hg | hg
    · rw [show (χ : S → ℂ) = fun x ↦ g x - l x from funext fun x ↦ by rw [hg x]; ring]
      exact hgc.sub hlc
    · rw [show (χ : S → ℂ) = fun x ↦ g x + l x from funext fun x ↦ by rw [hg x]; ring]
      exact hgc.add hlc
  have hAρ := MulHom.continuous_of_continuous_idealLayerExt (hl ▸ hlc) hχc
  exact ⟨hχc, hAρ.1, hAρ.2⟩

/-- On a topological semigroup, if `(g, f)` satisfies `IsCosinePlusAddition` and `Continuous g`,
then `f` is continuous. -/
theorem IsCosinePlusAddition.continuous_right {g f : S → ℂ} (h : IsCosinePlusAddition g f)
    (hgc : Continuous g) : Continuous f := by
  have hlc := ((isCosinePlusAddition_iff_isCosineAddition_mul_I g f).mp h).continuous_right hgc
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, ← sq, Complex.I_sq, neg_neg]
  rw [show f = fun x ↦ -Complex.I * (Complex.I * f x) from
    funext fun x ↦ by rw [← mul_assoc, hI, one_mul]]
  exact continuous_const.mul hlc

/-- On a topological semigroup, continuity of `g` in the fifth solution family of
`IsCosinePlusAddition` forces continuity of `χ`, `A` on `↥χ.nonNullSubsemigroup`, and `ρ` on
`↥χ.primeLayer`. -/
theorem IsCosinePlusAddition.continuous_idealLayerExt {g f : S → ℂ}
    (h : IsCosinePlusAddition g f) (hgc : Continuous g) {χ : S →ₙ* ℂ}
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ}
    (hg : (∀ x, g x = χ x + Complex.I * f x) ∨ (∀ x, g x = χ x - Complex.I * f x))
    (hf : f = χ.idealLayerExt A ρ) :
    Continuous (χ : S → ℂ) ∧ Continuous A ∧ Continuous ρ := by
  have hfc : Continuous f := h.continuous_right hgc
  have hχc : Continuous (χ : S → ℂ) := by
    rcases hg with hg | hg
    · rw [show (χ : S → ℂ) = fun x ↦ g x - Complex.I * f x from
        funext fun x ↦ by rw [hg x]; ring]
      exact hgc.sub (continuous_const.mul hfc)
    · rw [show (χ : S → ℂ) = fun x ↦ g x + Complex.I * f x from
        funext fun x ↦ by rw [hg x]; ring]
      exact hgc.add (continuous_const.mul hfc)
  have hAρ := MulHom.continuous_of_continuous_idealLayerExt (hf ▸ hfc) hχc
  exact ⟨hχc, hAρ.1, hAρ.2⟩

end Continuity

end CosineAddition

end Semigroup
