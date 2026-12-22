module

public import Mathlib.RingTheory.PowerSeries.Expand

import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Frobenius Endomorphism, Base Change, and Torsion-Freeness over Power Series Rings

Over a commutative ring `k` of exponential characteristic `p` (in particular, a field of prime
characteristic `p`), this module develops the Frobenius endomorphism `PowerSeries.frobeniusHom k p`
on `k⟦X⟧`, the `p`-component Frobenius coordinate decomposition when `k` is perfect, the
Frobenius base-change functor `PowerSeries.FrobeniusBaseChange k p M` (`φ^* M`), and the
Farb–Kisin–Wolfson Frobenius–Verschiebung torsion-freeness theorem.

## Main declarations

* `PowerSeries.frobeniusHom`, `PowerSeries.frobeniusHom_def`, `PowerSeries.frobeniusHom_eq_pow`,
  `PowerSeries.frobeniusHom_C`, `PowerSeries.frobeniusHom_X`,
  `PowerSeries.coeff_frobeniusHom_mul`, `PowerSeries.coeff_frobeniusHom_of_not_dvd`,
  `PowerSeries.coeff_frobeniusHom`, `PowerSeries.frobeniusHom_injective`: the Frobenius ring
  endomorphism `∑ aₙ Xⁿ ↦ ∑ aₙ^p X^(p*n)` on `k⟦X⟧` and its coefficient and injectivity API.
* `PowerSeries.frobeniusCoord`, `PowerSeries.sum_frobeniusHom_frobeniusCoord_mul_X_pow`,
  `PowerSeries.frobeniusCoord_sum_frobeniusHom_mul_X_pow`,
  `PowerSeries.existsUnique_sum_frobeniusHom_mul_X_pow`: unique `p`-component Frobenius
  decomposition `f = ∑ r : Fin p, frobeniusHom k p (g r) * X ^ (r : ℕ)` over a perfect ring `k`.
* `PowerSeries.FrobeniusBaseChange`, `PowerSeries.FrobeniusBaseChange.tmul`,
  `PowerSeries.FrobeniusBaseChange.linearize`, `PowerSeries.FrobeniusBaseChange.coordProj`,
  `PowerSeries.FrobeniusBaseChange.equivPi`,
  `PowerSeries.FrobeniusBaseChange.X_pow_mul_sub_one_smul_one_tmul_ne_zero`: Frobenius base change
  `φ^* M = k⟦X⟧ ⊗_{φ, k⟦X⟧} M` and the exact torsion-order multiplication law
  `X ^ (m - 1) • x ≠ 0 → X ^ (p * m - 1) • (1 ⊗ₜ x) ≠ 0`.
* `PowerSeries.eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung`,
  `PowerSeries.isTorsionFree_of_frob_verschiebung`,
  `PowerSeries.eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung_linear`,
  `PowerSeries.isTorsionFree_of_frob_verschiebung_linear`: if a finitely generated
  `k⟦X⟧`-module `M` over a perfect field `k` of characteristic `p` admits `φ` and `V` with
  `V (φ x) = X ^ d • (1 ⊗ₜ x)` (or `V ∘ₗ φ_lin = X ^ d • id`) and `d + 1 < p`, then `M` has no
  nontrivial `X`-torsion and is torsion-free over `k⟦X⟧`.
* `PowerSeries.frobVerschiebung_self_witness` and
  `PowerSeries.frobVerschiebung_sharp_counterexample`: nontrivial positive witness (`M = k⟦X⟧`,
  `d = 0`) and sharp `d + 1 = p` counterexample (`M = (ZMod p)⟦X⟧ ⧸ Ideal.span {X}`,
  `d = p - 1`).

## References

* Benson Farb, Mark Kisin, Jesse Wolfson, *Essential dimension via prismatic cohomology*,
  arXiv:2110.05534 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

/-! ### 1. The Frobenius Endomorphism on Formal Power Series -/

section FrobeniusHom

variable (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p]

/-- The Frobenius ring endomorphism on `k⟦X⟧` over a commutative ring `k` of exponential
characteristic `p`, sending `∑ aₙ Xⁿ` to `∑ aₙ^p X^(p*n)`. -/
noncomputable def frobeniusHom : k⟦X⟧ →+* k⟦X⟧ :=
  (PowerSeries.map (frobenius k p)).comp (PowerSeries.expand p (expChar_ne_zero k p)).toRingHom

/-- Unfolding formula for `PowerSeries.frobeniusHom` in terms of `PowerSeries.map` and
`PowerSeries.expand`. -/
theorem frobeniusHom_def (f : k⟦X⟧) :
    frobeniusHom k p f =
      (f.expand p (expChar_ne_zero k p)).map (frobenius k p) := rfl

variable {k p}

/-- `PowerSeries.frobeniusHom k p` agrees with the `p`-th power map `f ↦ f ^ p` on `k⟦X⟧`. -/
theorem frobeniusHom_eq_pow (f : k⟦X⟧) : frobeniusHom k p f = f ^ p := by
  rw [frobeniusHom_def, map_frobenius_expand]

/-- `PowerSeries.frobeniusHom k p` sends a constant series `C a` to `C (a ^ p)`. -/
@[simp, grind =]
theorem frobeniusHom_C (a : k) : frobeniusHom k p (C a) = C (a ^ p) := by
  rw [frobeniusHom_def, expand_C, map_C, frobenius_def]

/-- `PowerSeries.frobeniusHom k p` sends the indeterminate `X` to `X ^ p`. -/
@[simp, grind =]
theorem frobeniusHom_X : frobeniusHom k p (X : k⟦X⟧) = X ^ p := by
  rw [frobeniusHom_def, expand_X, map_pow, map_X]

/-- `PowerSeries.frobeniusHom k p` sends `X ^ n` to `X ^ (p * n)`. -/
@[simp, grind =]
theorem frobeniusHom_X_pow (n : ℕ) :
    frobeniusHom k p ((X : k⟦X⟧) ^ n) = X ^ (p * n) := by
  rw [map_pow, frobeniusHom_X, ← pow_mul]

/-- The `(p * n)`-th coefficient of `PowerSeries.frobeniusHom k p f` is `(f.coeff n) ^ p`. -/
@[simp, grind =]
theorem coeff_frobeniusHom_mul (n : ℕ) (f : k⟦X⟧) :
    (frobeniusHom k p f).coeff (p * n) = f.coeff n ^ p := by
  rw [frobeniusHom_def, coeff_map, coeff_expand_mul, frobenius_def]

/-- Coefficients of `PowerSeries.frobeniusHom k p f` in degrees not divisible by `p` vanish. -/
theorem coeff_frobeniusHom_of_not_dvd {m : ℕ} (hm : ¬ p ∣ m) (f : k⟦X⟧) :
    (frobeniusHom k p f).coeff m = 0 := by
  rw [frobeniusHom_def, coeff_map, coeff_expand_of_not_dvd p (expChar_ne_zero k p) f hm, map_zero]

/-- General coefficient formula for `PowerSeries.frobeniusHom`. -/
theorem coeff_frobeniusHom (n : ℕ) (f : k⟦X⟧) :
    (frobeniusHom k p f).coeff n = if p ∣ n then f.coeff (n / p) ^ p else 0 := by
  by_cases hn : p ∣ n
  · obtain ⟨q, rfl⟩ := hn
    simp [dvd_mul_right, Nat.mul_div_cancel_left q (expChar_pos k p)]
  · simp [hn, coeff_frobeniusHom_of_not_dvd hn]

/-- Coefficient of `PowerSeries.frobeniusHom k p f` in degree `p * n + r` for `r < p`. -/
theorem coeff_frobeniusHom_mul_add {n r : ℕ} (hr : r < p) (f : k⟦X⟧) :
    (frobeniusHom k p f).coeff (p * n + r) = if r = 0 then f.coeff n ^ p else 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · simp only [hr0, ↓reduceIte]
    refine coeff_frobeniusHom_of_not_dvd ?_ f
    rw [Nat.dvd_add_right (dvd_mul_right p n)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr

/-- Over any reduced commutative ring `k` of exponential characteristic `p`,
`PowerSeries.frobeniusHom k p` is injective. -/
theorem frobeniusHom_injective [IsReduced k] :
    Function.Injective (frobeniusHom k p : k⟦X⟧ → k⟦X⟧) := by
  intro f g hfg
  ext n
  have hn := congr_arg (coeff (p * n)) hfg
  rw [coeff_frobeniusHom_mul, coeff_frobeniusHom_mul] at hn
  exact frobenius_inj k p hn

end FrobeniusHom

/-! ### 2. Frobenius Decomposition over Perfect Rings -/

section PerfectDecomp

variable (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

/-- The `r`-th Frobenius component (`0 ≤ r < p`) of a formal power series `f : k⟦X⟧` over a
perfect ring `k` of exponential characteristic `p`, defined coefficientwise by
`(frobeniusEquiv k p).symm (f.coeff (p * n + r))`. -/
noncomputable def frobeniusCoord (r : Fin p) : k⟦X⟧ →+ k⟦X⟧ where
  toFun f := mk fun n ↦ (frobeniusEquiv k p).symm (f.coeff (p * n + r))
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

variable {k p}

@[simp, grind =]
theorem coeff_frobeniusCoord (r : Fin p) (f : k⟦X⟧) (n : ℕ) :
    (frobeniusCoord k p r f).coeff n = (frobeniusEquiv k p).symm (f.coeff (p * n + r)) := by
  simp [frobeniusCoord]

/-- `PowerSeries.frobeniusCoord` is `(PowerSeries.frobeniusHom k p)`-semilinear. -/
theorem frobeniusCoord_frobeniusHom_mul (r : Fin p) (g f : k⟦X⟧) :
    frobeniusCoord k p r (frobeniusHom k p g * f) = g * frobeniusCoord k p r f := by
  ext n
  rw [coeff_frobeniusCoord, coeff_mul, coeff_mul]
  have hsum : ∑ uv ∈ Finset.antidiagonal (p * n + r),
      (frobeniusHom k p g).coeff uv.1 * f.coeff uv.2 =
      ∑ a ∈ Finset.range (n + 1), g.coeff a ^ p * f.coeff (p * (n - a) + r) := by
    have hp : 0 < p := expChar_pos k p
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (frobeniusHom k p g).coeff i * f.coeff j)]
    have hsplit : ∀ i ∈ Finset.range (p * n + r + 1),
        (frobeniusHom k p g).coeff i * f.coeff (p * n + r - i) =
          if p ∣ i then g.coeff (i / p) ^ p * f.coeff (p * n + r - i) else 0 := by
      intro i _
      rw [coeff_frobeniusHom]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun i _ ↦ i / p) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      obtain ⟨q, rfl⟩ := hi.2
      rw [Nat.mul_div_cancel_left q hp]
      have hq : p * q < p * (n + 1) := by
        have := hi.1
        have hrp : (r : ℕ) + 1 ≤ p := r.isLt
        lia
      exact Nat.lt_of_mul_lt_mul_left hq
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      obtain ⟨qa, rfl⟩ := ha.2
      obtain ⟨qb, rfl⟩ := hb.2
      rw [Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp] at hab
      subst hab
      rfl
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨p * a, ?_, Nat.mul_div_cancel_left a hp⟩
      simp only [Finset.mem_filter, Finset.mem_range, dvd_mul_right, and_true]
      have : p * a ≤ p * n := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp ha)
      lia
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨q, rfl⟩ := hi.2
      rw [Nat.mul_div_cancel_left q hp]
      have hqn : q ≤ n := by
        have := hi.1
        have hrp : (r : ℕ) + 1 ≤ p := r.isLt
        have hlt : p * q < p * (n + 1) := by lia
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
      have hsub : p * n + r - p * q = p * (n - q) + r := by
        rw [Nat.mul_sub_left_distrib]
        have := Nat.mul_le_mul_left p hqn
        lia
      rw [hsub]
  rw [hsum, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ g.coeff i * (frobeniusCoord k p r f).coeff j)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, ← frobeniusEquiv_def k p, (frobeniusEquiv k p).symm_apply_apply,
    coeff_frobeniusCoord]

@[simp]
theorem frobeniusCoord_frobeniusHom (r : Fin p) (g : k⟦X⟧) :
    frobeniusCoord k p r (frobeniusHom k p g) = if (r : ℕ) = 0 then g else 0 := by
  ext n
  rw [coeff_frobeniusCoord, coeff_frobeniusHom_mul_add r.isLt]
  split_ifs with hr0
  · simp [← frobeniusEquiv_def]
  · simp

@[simp]
theorem frobeniusCoord_X_pow (r s : Fin p) :
    frobeniusCoord k p r ((X : k⟦X⟧) ^ (s : ℕ)) = if r = s then 1 else 0 := by
  ext n
  rw [coeff_frobeniusCoord, coeff_X_pow]
  by_cases hrs : r = s
  · subst hrs
    cases n with
    | zero => simp
    | succ m =>
      have hp := (expChar_pos k p).ne'
      have hne : p * (m + 1) + r ≠ r := by
        have := expChar_pos k p
        lia
      simp [hp]
  · have hne : p * n + r ≠ s := by
      intro heq
      have hmod := congr_arg (· % p) heq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at hmod
      exact hrs (Fin.ext hmod)
    simp [hrs, hne]

@[simp]
theorem frobeniusCoord_frobeniusHom_mul_X_pow (r s : Fin p) (g : k⟦X⟧) :
    frobeniusCoord k p r (frobeniusHom k p g * (X : k⟦X⟧) ^ (s : ℕ)) =
      if r = s then g else 0 := by
  rw [frobeniusCoord_frobeniusHom_mul, frobeniusCoord_X_pow]
  split_ifs <;> simp

/-- Every formal power series over a perfect ring `k` of exponential characteristic `p` decomposes
as `∑ r : Fin p, frobeniusHom k p (frobeniusCoord k p r f) * X ^ (r : ℕ)`. -/
theorem sum_frobeniusHom_frobeniusCoord_mul_X_pow (f : k⟦X⟧) :
    ∑ r : Fin p, frobeniusHom k p (frobeniusCoord k p r f) * (X : k⟦X⟧) ^ (r : ℕ) = f := by
  ext m
  have hp : 0 < p := expChar_pos k p
  rw [map_sum]
  let r₀ : Fin p := ⟨m % p, Nat.mod_lt m hp⟩
  rw [Finset.sum_eq_single r₀]
  · rw [coeff_mul_X_pow']
    have hm : (r₀ : ℕ) ≤ m := Nat.mod_le m p
    have hsub : m - r₀ = p * (m / p) := by
      have hdiv := Nat.div_add_mod m p
      lia
    have hadd : p * (m / p) + r₀ = m := Nat.div_add_mod m p
    simp [hm, hsub, hadd, ← frobeniusEquiv_def]
  · intro r _ hr
    rw [coeff_mul_X_pow']
    split_ifs with hrm
    · refine coeff_frobeniusHom_of_not_dvd ?_ _
      intro hdvd
      have hmod : (m - r) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      apply hr
      apply Fin.ext
      have hsub : m = (m - r) + r := (Nat.sub_add_cancel hrm).symm
      have h1 : m % p = r % p := by
        conv_lhs => rw [hsub]
        rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]
      simpa [r₀, Nat.mod_eq_of_lt r.isLt] using h1.symm
    · rfl
  · intro h
    exact absurd (Finset.mem_univ r₀) h

/-- Coefficient projection recovers `g r` from
`∑ s : Fin p, frobeniusHom k p (g s) * X ^ (s : ℕ)`. -/
theorem frobeniusCoord_sum_frobeniusHom_mul_X_pow (g : Fin p → k⟦X⟧) (r : Fin p) :
    frobeniusCoord k p r
      (∑ s : Fin p, frobeniusHom k p (g s) * (X : k⟦X⟧) ^ (s : ℕ)) = g r := by
  rw [map_sum]
  simp

/-- Unique `p`-component Frobenius decomposition of every formal power series over a perfect ring
`k` of exponential characteristic `p`. -/
theorem existsUnique_sum_frobeniusHom_mul_X_pow (f : k⟦X⟧) :
    ∃! g : Fin p → k⟦X⟧,
      f = ∑ r : Fin p, frobeniusHom k p (g r) * (X : k⟦X⟧) ^ (r : ℕ) := by
  refine ⟨fun r ↦ frobeniusCoord k p r f,
    (sum_frobeniusHom_frobeniusCoord_mul_X_pow f).symm, ?_⟩
  intro g hg
  ext1 r
  rw [hg, frobeniusCoord_sum_frobeniusHom_mul_X_pow]

end PerfectDecomp

/-! ### 3. Frobenius Base Change and Torsion-Order Multiplication -/

section BaseChange

/-- Frobenius base change `φ^* M = k⟦X⟧ ⊗_{φ, k⟦X⟧} M` of a `k⟦X⟧`-module `M`, where `k⟦X⟧`
acts on the left tensor factor through `PowerSeries.frobeniusHom k p` and externally on
`FrobeniusBaseChange k p M` by ordinary multiplication `s • (f ⊗ₜ x) = (s * f) ⊗ₜ x`. -/
noncomputable def FrobeniusBaseChange (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p]
    (M : Type*) [AddCommGroup M] [Module k⟦X⟧ M] : Type _ :=
  @TensorProduct k⟦X⟧ _ k⟦X⟧ M _ _ (Module.compHom k⟦X⟧ (frobeniusHom k p)) _

namespace FrobeniusBaseChange

section Instances

variable (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p]
  (M : Type*) [AddCommGroup M] [Module k⟦X⟧ M]

/-- Additive commutative group structure on `PowerSeries.FrobeniusBaseChange k p M`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FrobeniusBaseChange k p M) :=
  @TensorProduct.addCommGroup k⟦X⟧ _ k⟦X⟧ M _ _
    (Module.compHom k⟦X⟧ (frobeniusHom k p)) _

/-- `k⟦X⟧`-module structure on `PowerSeries.FrobeniusBaseChange k p M` acting by left
multiplication `s • (f ⊗ₜ x) = (s * f) ⊗ₜ x`. -/
noncomputable instance instModule : Module k⟦X⟧ (FrobeniusBaseChange k p M) :=
  let hcomm : @SMulCommClass k⟦X⟧ k⟦X⟧ k⟦X⟧
      (Module.compHom k⟦X⟧ (frobeniusHom k p)).toSMul Semiring.toModule.toSMul :=
    @SMulCommClass.mk k⟦X⟧ k⟦X⟧ k⟦X⟧
      (Module.compHom k⟦X⟧ (frobeniusHom k p)).toSMul Semiring.toModule.toSMul
      (fun r s f ↦ mul_left_comm (frobeniusHom k p r) s f)
  @TensorProduct.leftModule k⟦X⟧ k⟦X⟧ _ _ k⟦X⟧ M _ _
    Semiring.toModule (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ hcomm

end Instances

section BasicAPI

variable {k : Type*} [CommRing k] {p : ℕ} [ExpChar k p]
  {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]

/-- Pure tensor `f ⊗ₜ x` inside `PowerSeries.FrobeniusBaseChange k p M`. -/
noncomputable def tmul (f : k⟦X⟧) (x : M) : FrobeniusBaseChange k p M :=
  @TensorProduct.tmul k⟦X⟧ _ k⟦X⟧ M _ _ (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ f x

@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {motive : FrobeniusBaseChange k p M → Prop}
    (z : FrobeniusBaseChange k p M) (ht : ∀ f x, motive (tmul (p := p) f x))
    (ha : ∀ z₁ z₂, motive z₁ → motive z₂ → motive (z₁ + z₂)) : motive z :=
  @TensorProduct.inductionOn k⟦X⟧ _ k⟦X⟧ M _ _
    (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ motive z ht ha

@[simp]
theorem zero_tmul (x : M) : tmul (p := p) (0 : k⟦X⟧) x = 0 :=
  @TensorProduct.zero_tmul k⟦X⟧ _ k⟦X⟧ M _ _
    (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ x

@[simp]
theorem tmul_zero (f : k⟦X⟧) : tmul (p := p) f (0 : M) = 0 :=
  @TensorProduct.tmul_zero k⟦X⟧ _ k⟦X⟧ M _ _
    (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ f

theorem add_tmul (f₁ f₂ : k⟦X⟧) (x : M) :
    tmul (p := p) (f₁ + f₂) x = tmul f₁ x + tmul f₂ x :=
  @TensorProduct.add_tmul k⟦X⟧ _ k⟦X⟧ M _ _
    (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ f₁ f₂ x

theorem tmul_add (f : k⟦X⟧) (x₁ x₂ : M) :
    tmul (p := p) f (x₁ + x₂) = tmul f x₁ + tmul f x₂ :=
  @TensorProduct.tmul_add k⟦X⟧ _ k⟦X⟧ M _ _
    (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ f x₁ x₂

@[simp]
theorem smul_tmul' (r f : k⟦X⟧) (x : M) : r • tmul (p := p) f x = tmul (r * f) x :=
  rfl

/-- Balancing identity in `FrobeniusBaseChange k p M`:
`f ⊗ₜ (r • x) = (frobeniusHom k p r * f) ⊗ₜ x`. -/
theorem tmul_smul (f r : k⟦X⟧) (x : M) :
    tmul (p := p) f (r • x) = tmul (frobeniusHom k p r * f) x :=
  (Quotient.sound' <| AddConGen.Rel.of _ _ <|
    @TensorProduct.Eqv.of_smul k⟦X⟧ _ k⟦X⟧ M _ _
      (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ r f x).symm

/-- Scalar multiplication by `frobeniusHom k p r` on `1 ⊗ₜ x` moves across the tensor product as
`r • x`. -/
theorem frobeniusHom_smul_tmul (r : k⟦X⟧) (x : M) :
    frobeniusHom k p r • tmul (p := p) (1 : k⟦X⟧) x = tmul 1 (r • x) := by
  rw [smul_tmul', mul_one, tmul_smul, mul_one]

/-- Lift a `PowerSeries.frobeniusHom k p`-balanced bilinear additive map out of
`PowerSeries.FrobeniusBaseChange k p M`. -/
noncomputable def liftAddHom {N : Type*} [AddCommMonoid N] (b : k⟦X⟧ →+ M →+ N)
    (hb : ∀ (r f : k⟦X⟧) (x : M), b (frobeniusHom k p r * f) x = b f (r • x)) :
    FrobeniusBaseChange k p M →+ N :=
  @TensorProduct.liftAddHom k⟦X⟧ _ k⟦X⟧ M N _ _ _
    (Module.compHom k⟦X⟧ (frobeniusHom k p)) _ b hb

@[simp]
theorem liftAddHom_tmul {N : Type*} [AddCommMonoid N] (b : k⟦X⟧ →+ M →+ N)
    (hb : ∀ (r f : k⟦X⟧) (x : M), b (frobeniusHom k p r * f) x = b f (r • x))
    (f : k⟦X⟧) (x : M) :
    liftAddHom (p := p) b hb (tmul f x) = b f x :=
  rfl

/-- `k⟦X⟧`-linearization `φ^* M →ₗ[k⟦X⟧] M` of a `(PowerSeries.frobeniusHom k p)`-semilinear
endomorphism `φ : M →ₛₗ[frobeniusHom k p] M`, sending `f ⊗ₜ x ↦ f • φ x`. -/
noncomputable def linearize (φ : M →ₛₗ[frobeniusHom k p] M) :
    FrobeniusBaseChange k p M →ₗ[k⟦X⟧] M :=
  let h : FrobeniusBaseChange k p M →+ M :=
    liftAddHom (p := p)
      { toFun := fun f ↦
          { toFun := fun x ↦ f • φ x
            map_zero' := by rw [map_zero, smul_zero]
            map_add' := fun x₁ x₂ ↦ by rw [map_add, smul_add] }
        map_zero' := by ext x; simp
        map_add' := fun f₁ f₂ ↦ by ext x; simp [add_smul] }
      fun r f x ↦ by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [φ.map_smulₛₗ, mul_comm, mul_smul]
  { toFun := h
    map_add' := h.map_add
    map_smul' := fun r z ↦ by
      induction z using FrobeniusBaseChange.inductionOn with
      | ht f x =>
        change h (tmul (r * f) x) = r • h (tmul f x)
        simp only [h, liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul]
      | ha z₁ z₂ hz₁ hz₂ =>
        simp only [RingHom.id_apply] at hz₁ hz₂ ⊢
        rw [smul_add, h.map_add, h.map_add, smul_add, hz₁, hz₂] }

@[simp]
theorem linearize_tmul (φ : M →ₛₗ[frobeniusHom k p] M) (f : k⟦X⟧) (x : M) :
    linearize φ (tmul f x) = f • φ x :=
  rfl

end BasicAPI

section PerfectCoords

variable (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p] [PerfectRing k p]
  {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]

/-- The `r`-th coordinate projection `φ^* M →+ M` (`0 ≤ r < p`) over a perfect ring `k`, sending
`f ⊗ₜ x` to `frobeniusCoord k p r f • x`. -/
noncomputable def coordProj (r : Fin p) : FrobeniusBaseChange k p M →+ M :=
  liftAddHom (p := p)
    { toFun := fun f ↦
        { toFun := fun x ↦ frobeniusCoord k p r f • x
          map_zero' := smul_zero _
          map_add' := fun x₁ x₂ ↦ smul_add _ x₁ x₂ }
      map_zero' := by ext x; simp
      map_add' := fun f₁ f₂ ↦ by ext x; simp [add_smul] }
    fun s f x ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [frobeniusCoord_frobeniusHom_mul, mul_comm, mul_smul]

@[simp]
theorem coordProj_tmul (r : Fin p) (f : k⟦X⟧) (x : M) :
    coordProj k p r (tmul f x) = frobeniusCoord k p r f • x :=
  rfl

/-- Explicit additive isomorphism `φ^* M ≃+ (Fin p → M)` over a perfect ring `k` of exponential
characteristic `p`, showing `PowerSeries k` is free of rank `p` over `frobeniusHom k p` with
basis `1, X, ..., X ^ (p - 1)`. -/
noncomputable def equivPi : FrobeniusBaseChange k p M ≃+ (Fin p → M) where
  toFun z r := coordProj k p r z
  invFun v := ∑ r : Fin p, (X : k⟦X⟧) ^ (r : ℕ) • tmul 1 (v r)
  left_inv z := by
    induction z using FrobeniusBaseChange.inductionOn with
    | ht f x =>
      have hdecomp : tmul (p := p) f x =
          ∑ r : Fin p, tmul (p := p)
            (frobeniusHom k p (frobeniusCoord k p r f) * (X : k⟦X⟧) ^ (r : ℕ)) x := by
        conv_lhs => rw [← sum_frobeniusHom_frobeniusCoord_mul_X_pow (k := k) (p := p) f]
        induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
          rw [Finset.sum_cons, Finset.sum_cons, add_tmul, ih]
      change ∑ r : Fin p, (X : k⟦X⟧) ^ (r : ℕ) • tmul 1 (coordProj k p r (tmul f x)) = tmul f x
      conv_rhs => rw [hdecomp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [coordProj_tmul, smul_tmul', one_mul, tmul_smul, mul_comm]
    | ha z₁ z₂ hz₁ hz₂ =>
      dsimp only at hz₁ hz₂ ⊢
      simp only [map_add, tmul_add, smul_add, Finset.sum_add_distrib]
      rw [hz₁, hz₂]
  right_inv v := by
    ext1 r
    change coordProj k p r (∑ s : Fin p, (X : k⟦X⟧) ^ (s : ℕ) • tmul 1 (v s)) = v r
    simp only [map_sum, smul_tmul', mul_one, coordProj_tmul]
    rw [Finset.sum_eq_single r]
    · have h1 : frobeniusCoord k p r ((X : k⟦X⟧) ^ (r : ℕ)) = 1 := by simp
      rw [h1, one_smul]
    · intro s _ hsr
      have hs : frobeniusCoord k p r ((X : k⟦X⟧) ^ (s : ℕ)) = 0 := by
        simp [hsr.symm]
      rw [hs, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ r) h
  map_add' z₁ z₂ := by ext r; simp

@[simp]
theorem equivPi_apply (z : FrobeniusBaseChange k p M) (r : Fin p) :
    equivPi k p z r = coordProj k p r z :=
  rfl

@[simp]
theorem equivPi_symm_apply (v : Fin p → M) :
    (equivPi k p (M := M)).symm v =
      ∑ r : Fin p, (X : k⟦X⟧) ^ (r : ℕ) • tmul 1 (v r) :=
  rfl

variable {k p}

omit [PerfectRing k p] in
/-- Exact torsion-order shift identity in `FrobeniusBaseChange`: for `m ≥ 1`,
`X ^ (p * m - 1) • (1 ⊗ₜ x) = X ^ (p - 1) • (1 ⊗ₜ (X ^ (m - 1) • x))`. -/
theorem X_pow_mul_sub_one_smul_one_tmul_eq {m : ℕ} (hm : 1 ≤ m) (x : M) :
    (X : k⟦X⟧) ^ (p * m - 1) • tmul (p := p) (1 : k⟦X⟧) x =
      (X : k⟦X⟧) ^ (p - 1) • tmul (p := p) (1 : k⟦X⟧) ((X : k⟦X⟧) ^ (m - 1) • x) := by
  have hp : 0 < p := expChar_pos k p
  have hpm : p * m - 1 = (p - 1) + p * (m - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : p ≤ p * m := Nat.le_mul_of_pos_right p hm
    lia
  rw [hpm, pow_add, mul_smul, ← frobeniusHom_X_pow (k := k) (p := p) (m - 1),
    frobeniusHom_smul_tmul]

/-- The `(p - 1)`-th Frobenius coordinate of `X ^ (p * m - 1) • (1 ⊗ₜ x)` equals
`X ^ (m - 1) • x`. -/
theorem coordProj_last_X_pow_mul_sub_one_smul_one_tmul {m : ℕ} (hm : 1 ≤ m) (x : M) :
    coordProj k p ⟨p - 1, Nat.sub_lt (expChar_pos k p) one_pos⟩
      ((X : k⟦X⟧) ^ (p * m - 1) • tmul (p := p) (1 : k⟦X⟧) x) =
      (X : k⟦X⟧) ^ (m - 1) • x := by
  rw [X_pow_mul_sub_one_smul_one_tmul_eq hm, smul_tmul', mul_one, coordProj_tmul]
  have h1 : frobeniusCoord k p ⟨p - 1, Nat.sub_lt (expChar_pos k p) one_pos⟩
      ((X : k⟦X⟧) ^ (p - 1)) = 1 := by
    simpa using frobeniusCoord_X_pow (k := k) (p := p)
      ⟨p - 1, Nat.sub_lt (expChar_pos k p) one_pos⟩
      ⟨p - 1, Nat.sub_lt (expChar_pos k p) one_pos⟩
  rw [h1, one_smul]

/-- Exact torsion-order multiplication law for Frobenius base change: if `m ≥ 1` and
`X ^ (m - 1) • x ≠ 0` in `M`, then `X ^ (p * m - 1) • (1 ⊗ₜ x) ≠ 0` in
`FrobeniusBaseChange k p M`. -/
theorem X_pow_mul_sub_one_smul_one_tmul_ne_zero {m : ℕ} (hm : 1 ≤ m) {x : M}
    (hx : (X : k⟦X⟧) ^ (m - 1) • x ≠ 0) :
    (X : k⟦X⟧) ^ (p * m - 1) • tmul (p := p) (1 : k⟦X⟧) x ≠ 0 := by
  intro h0
  apply hx
  have hproj := congr_arg (coordProj k p ⟨p - 1, Nat.sub_lt (expChar_pos k p) one_pos⟩) h0
  rw [coordProj_last_X_pow_mul_sub_one_smul_one_tmul hm, map_zero] at hproj
  exact hproj

end PerfectCoords

end FrobeniusBaseChange

end BaseChange

/-! ### 4. Torsion-Freeness for Frobenius–Verschiebung Modules -/

section TorsionFree

/-- Over a field `k`, a `k⟦X⟧`-module `M` is torsion-free if and only if it has no nontrivial
`X`-power torsion. -/
theorem isTorsionFree_iff_forall_X_pow_smul {k : Type*} [Field k]
    (M : Type*) [AddCommGroup M] [Module k⟦X⟧ M] :
    Module.IsTorsionFree k⟦X⟧ M ↔
      ∀ x : M, (∃ n : ℕ, (X : k⟦X⟧) ^ n • x = 0) → x = 0 := by
  constructor
  · intro hM x ⟨n, hn⟩
    exact (smul_eq_zero_iff_right (pow_ne_zero n (X_ne_zero (R := k)))).mp hn
  · intro hX
    refine ⟨fun r hr x y hxy ↦ ?_⟩
    have hr0 : r ≠ 0 := hr.ne_zero
    have hsub : r • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
    set z := x - y
    have hfac := X_pow_order_mul_divXPowOrder (f := r)
    obtain ⟨u, hu⟩ := isUnit_divided_by_X_pow_order hr0
    have hpow : (X : k⟦X⟧) ^ r.order.toNat • ((u : k⟦X⟧) • z) = 0 := by
      rw [← mul_smul, hu, hfac, hsub]
    have huz : (u : k⟦X⟧) • z = 0 := hX _ ⟨r.order.toNat, hpow⟩
    have hz : z = 0 := by
      calc z = ((u⁻¹ * u : k⟦X⟧ˣ) : k⟦X⟧) • z := by simp
        _ = ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • ((u : k⟦X⟧) • z) := by rw [Units.val_mul, mul_smul]
        _ = 0 := by rw [huz, smul_zero]
    exact sub_eq_zero.mp hz

private theorem exists_minimal_X_torsion_exponent {k : Type*} [Field k]
    (M : Type*) [AddCommGroup M] [Module k⟦X⟧ M] [Module.Finite k⟦X⟧ M]
    (hM : ∃ x : M, x ≠ 0 ∧ ∃ n : ℕ, (X : k⟦X⟧) ^ n • x = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ (∀ y : M, (∃ n : ℕ, (X : k⟦X⟧) ^ n • y = 0) → (X : k⟦X⟧) ^ m • y = 0) ∧
      ∃ x : M, (X : k⟦X⟧) ^ m • x = 0 ∧ (X : k⟦X⟧) ^ (m - 1) • x ≠ 0 := by
  classical
  let T : Submodule k⟦X⟧ M :=
    { carrier := { y : M | ∃ n : ℕ, (X : k⟦X⟧) ^ n • y = 0 }
      add_mem' := fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by
        calc (X : k⟦X⟧) ^ (m + n) • (a + b)
            = (X : k⟦X⟧) ^ n • ((X : k⟦X⟧) ^ m • a) +
                (X : k⟦X⟧) ^ m • ((X : k⟦X⟧) ^ n • b) := by
              rw [smul_add]
              congr 1
              · rw [add_comm m n, pow_add, mul_smul]
              · rw [pow_add, mul_smul]
          _ = 0 := by rw [hm, hn, smul_zero, smul_zero, add_zero]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun r {y} ⟨n, hn⟩ ↦ ⟨n, by
        rw [← mul_smul, mul_comm, mul_smul, hn, smul_zero]⟩ }
  have hTfg : T.FG := IsNoetherian.noetherian T
  obtain ⟨s, hs⟩ := hTfg
  choose n hn using fun y : s ↦ (show y.val ∈ T from hs ▸ Submodule.subset_span y.property)
  let N : ℕ := (∑ y ∈ s.attach, n y) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN : ∀ y ∈ T, (X : k⟦X⟧) ^ N • y = 0 := by
    intro y hy
    rw [← hs] at hy
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [← mul_smul, mul_comm, mul_smul, ha, smul_zero]) hy
    have hle : n ⟨z, hz⟩ ≤ N := by
      have hmem : (⟨z, hz⟩ : s) ∈ s.attach := Finset.mem_attach s ⟨z, hz⟩
      exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem) (Nat.le_succ _)
    have hsub : N = (N - n ⟨z, hz⟩) + n ⟨z, hz⟩ := (Nat.sub_add_cancel hle).symm
    rw [hsub, pow_add, mul_smul, hn ⟨z, hz⟩, smul_zero]
  let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ ∀ y ∈ T, (X : k⟦X⟧) ^ m • y = 0
  have hex : ∃ m, P m := ⟨N, hN1, hN⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  set m := Nat.find hex
  have hm1 : 1 ≤ m := (Nat.find_spec hex).1
  have hm2 : ∀ y ∈ T, (X : k⟦X⟧) ^ m • y = 0 := (Nat.find_spec hex).2
  by_cases hm_eq : m = 1
  · obtain ⟨x₀, hx₀0, nx₀, hnx₀⟩ := hM
    exact ⟨x₀, hm2 x₀ ⟨nx₀, hnx₀⟩, by simpa [hm_eq] using hx₀0⟩
  · have hm_gt : 1 < m := lt_of_le_of_ne hm1 (Ne.symm hm_eq)
    have hnot : ¬ P (m - 1) := Nat.find_min hex (Nat.sub_lt hm1 one_pos)
    have hnot2 : ¬ ∀ y ∈ T, (X : k⟦X⟧) ^ (m - 1) • y = 0 := fun h ↦
      hnot ⟨Nat.le_sub_one_of_lt hm_gt, h⟩
    push Not at hnot2
    obtain ⟨x, hxT, hxne⟩ := hnot2
    exact ⟨x, hm2 x hxT, hxne⟩

/-- **Farb–Kisin–Wolfson Frobenius–Verschiebung torsion-freeness theorem (`X`-torsion form)**:
Let `k` be a perfect field of exponential characteristic `p`, and let `M` be a finitely generated
`k⟦X⟧`-module equipped with a `(PowerSeries.frobeniusHom k p)`-semilinear map
`φ : M →ₛₗ[frobeniusHom k p] M` and a `k⟦X⟧`-linear map `V : M →ₗ[k⟦X⟧] FrobeniusBaseChange k p M`
satisfying `∀ x, V (φ x) = X ^ d • tmul 1 x`. If `d + 1 < p`, then `M` has no nontrivial
`X`-power torsion. -/
theorem eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung
    {k : Type*} [Field k] [PerfectField k] {p : ℕ} [ExpChar k p]
    {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [Module.Finite k⟦X⟧ M]
    (φ : M →ₛₗ[frobeniusHom k p] M)
    (V : M →ₗ[k⟦X⟧] FrobeniusBaseChange k p M)
    {d : ℕ} (hVφ : ∀ x : M, V (φ x) = (X : k⟦X⟧) ^ d • FrobeniusBaseChange.tmul 1 x)
    (hd : d + 1 < p) :
    ∀ x : M, (∃ n : ℕ, (X : k⟦X⟧) ^ n • x = 0) → x = 0 := by
  by_contra hnot
  push Not at hnot
  have hnot' : ∃ x : M, x ≠ 0 ∧ ∃ n : ℕ, (X : k⟦X⟧) ^ n • x = 0 := by
    obtain ⟨x, hx1, hx2⟩ := hnot
    exact ⟨x, hx2, hx1⟩
  obtain ⟨m, hm1, hm_kill, x, hmx, hm1x⟩ := exists_minimal_X_torsion_exponent M hnot'
  have hφx_tors : (X : k⟦X⟧) ^ (p * m) • φ x = 0 := by
    rw [← frobeniusHom_X_pow (k := k) (p := p) m, ← φ.map_smulₛₗ, hmx, map_zero]
  have hφx_m : (X : k⟦X⟧) ^ m • φ x = 0 := hm_kill (φ x) ⟨p * m, hφx_tors⟩
  have hdm : (X : k⟦X⟧) ^ (d + m) • FrobeniusBaseChange.tmul (p := p) (1 : k⟦X⟧) x = 0 := by
    calc (X : k⟦X⟧) ^ (d + m) • FrobeniusBaseChange.tmul (p := p) (1 : k⟦X⟧) x
        = (X : k⟦X⟧) ^ m • ((X : k⟦X⟧) ^ d • FrobeniusBaseChange.tmul (p := p) (1 : k⟦X⟧) x) := by
          rw [add_comm, pow_add, mul_smul]
      _ = (X : k⟦X⟧) ^ m • V (φ x) := by rw [hVφ x]
      _ = V ((X : k⟦X⟧) ^ m • φ x) := (V.map_smul _ _).symm
      _ = 0 := by rw [hφx_m, map_zero]
  have hpm_ne :
      (X : k⟦X⟧) ^ (p * m - 1) • FrobeniusBaseChange.tmul (p := p) (1 : k⟦X⟧) x ≠ 0 :=
    FrobeniusBaseChange.X_pow_mul_sub_one_smul_one_tmul_ne_zero hm1 hm1x
  have hle : p * m ≤ d + m := by
    by_contra hlt
    push Not at hlt
    have hle' : d + m ≤ p * m - 1 := Nat.le_sub_one_of_lt hlt
    apply hpm_ne
    have hsub : p * m - 1 = (p * m - 1 - (d + m)) + (d + m) := (Nat.sub_add_cancel hle').symm
    rw [hsub, pow_add, mul_smul, hdm, smul_zero]
  have hp_le : p ≤ d + 1 := by
    have h1 : (p - 1) * 1 ≤ (p - 1) * m := Nat.mul_le_mul_left (p - 1) hm1
    have h2 : (p - 1) * m ≤ d := by
      rw [Nat.sub_mul, one_mul]
      have : m ≤ p * m := Nat.le_mul_of_pos_left m (expChar_pos k p)
      lia
    lia
  lia

/-- **Farb–Kisin–Wolfson Frobenius–Verschiebung torsion-freeness theorem**:
Let `k` be a perfect field of exponential characteristic `p`, and let `M` be a finitely generated
`k⟦X⟧`-module equipped with a `(PowerSeries.frobeniusHom k p)`-semilinear map
`φ : M →ₛₗ[frobeniusHom k p] M` and a `k⟦X⟧`-linear map `V : M →ₗ[k⟦X⟧] FrobeniusBaseChange k p M`
satisfying `∀ x, V (φ x) = X ^ d • tmul 1 x`. If `d + 1 < p`, then `M` is torsion-free over
`k⟦X⟧`. -/
theorem isTorsionFree_of_frob_verschiebung
    {k : Type*} [Field k] [PerfectField k] {p : ℕ} [ExpChar k p]
    {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [Module.Finite k⟦X⟧ M]
    (φ : M →ₛₗ[frobeniusHom k p] M)
    (V : M →ₗ[k⟦X⟧] FrobeniusBaseChange k p M)
    {d : ℕ} (hVφ : ∀ x : M, V (φ x) = (X : k⟦X⟧) ^ d • FrobeniusBaseChange.tmul 1 x)
    (hd : d + 1 < p) :
    Module.IsTorsionFree k⟦X⟧ M :=
  (isTorsionFree_iff_forall_X_pow_smul M).mpr
    (eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung φ V hVφ hd)

/-- Corollary of `PowerSeries.eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung` when the
Frobenius map is given in linearized form `φ_lin : FrobeniusBaseChange k p M →ₗ[k⟦X⟧] M` with
`V.comp φ_lin = X ^ d • LinearMap.id`. -/
theorem eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung_linear
    {k : Type*} [Field k] [PerfectField k] {p : ℕ} [ExpChar k p]
    {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [Module.Finite k⟦X⟧ M]
    (φ_lin : FrobeniusBaseChange k p M →ₗ[k⟦X⟧] M)
    (V : M →ₗ[k⟦X⟧] FrobeniusBaseChange k p M)
    {d : ℕ} (hVφ : V.comp φ_lin = (X : k⟦X⟧) ^ d • LinearMap.id)
    (hd : d + 1 < p) :
    ∀ x : M, (∃ n : ℕ, (X : k⟦X⟧) ^ n • x = 0) → x = 0 := by
  let φ : M →ₛₗ[frobeniusHom k p] M :=
    { toFun := fun x ↦ φ_lin (FrobeniusBaseChange.tmul 1 x)
      map_add' := fun x₁ x₂ ↦ by
        rw [FrobeniusBaseChange.tmul_add, map_add]
      map_smul' := fun r x ↦ by
        rw [← FrobeniusBaseChange.frobeniusHom_smul_tmul, map_smul] }
  refine eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung φ V (fun x ↦ ?_) hd
  have h := LinearMap.congr_fun hVφ (FrobeniusBaseChange.tmul (p := p) (1 : k⟦X⟧) x)
  simpa [φ] using h

/-- Corollary of `PowerSeries.isTorsionFree_of_frob_verschiebung` when the Frobenius map is given
in linearized form `φ_lin : FrobeniusBaseChange k p M →ₗ[k⟦X⟧] M` with
`V.comp φ_lin = X ^ d • LinearMap.id`. -/
theorem isTorsionFree_of_frob_verschiebung_linear
    {k : Type*} [Field k] [PerfectField k] {p : ℕ} [ExpChar k p]
    {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [Module.Finite k⟦X⟧ M]
    (φ_lin : FrobeniusBaseChange k p M →ₗ[k⟦X⟧] M)
    (V : M →ₗ[k⟦X⟧] FrobeniusBaseChange k p M)
    {d : ℕ} (hVφ : V.comp φ_lin = (X : k⟦X⟧) ^ d • LinearMap.id)
    (hd : d + 1 < p) :
    Module.IsTorsionFree k⟦X⟧ M :=
  (isTorsionFree_iff_forall_X_pow_smul M).mpr
    (eq_zero_of_X_pow_smul_eq_zero_of_frob_verschiebung_linear φ_lin V hVφ hd)

end TorsionFree

/-! ### 5. Positive Witness and Sharp `d + 1 = p` Counterexample -/

section Witnesses

/-- Nontrivial positive witness for `PowerSeries.isTorsionFree_of_frob_verschiebung` with
`M = k⟦X⟧` and `d = 0` over any perfect field `k` of prime characteristic `p` (`1 < p`). -/
theorem frobVerschiebung_self_witness (k : Type*) [Field k] [PerfectField k]
    (p : ℕ) [CharP k p] [Fact p.Prime] :
    Nontrivial k⟦X⟧ ∧ Module.Finite k⟦X⟧ k⟦X⟧ ∧
      ∃ (φ_lin : FrobeniusBaseChange k p k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧)
        (V : k⟦X⟧ →ₗ[k⟦X⟧] FrobeniusBaseChange k p k⟦X⟧),
        V.comp φ_lin = (X : k⟦X⟧) ^ 0 • LinearMap.id ∧
        φ_lin.comp V = (X : k⟦X⟧) ^ 0 • LinearMap.id ∧
        0 + 1 < p ∧ Module.IsTorsionFree k⟦X⟧ k⟦X⟧ := by
  let φ : k⟦X⟧ →ₛₗ[frobeniusHom k p] k⟦X⟧ :=
    { toFun := frobeniusHom k p
      map_add' := map_add _
      map_smul' := fun r x ↦ map_mul (frobeniusHom k p) r x }
  let φ_lin := FrobeniusBaseChange.linearize φ
  let V : k⟦X⟧ →ₗ[k⟦X⟧] FrobeniusBaseChange k p k⟦X⟧ :=
    { toFun := fun g ↦ FrobeniusBaseChange.tmul g 1
      map_add' := fun g₁ g₂ ↦ FrobeniusBaseChange.add_tmul g₁ g₂ 1
      map_smul' := fun r g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [FrobeniusBaseChange.smul_tmul'] }
  have hVφ : V.comp φ_lin = (X : k⟦X⟧) ^ 0 • LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using FrobeniusBaseChange.inductionOn with
    | ht f x =>
      simp only [LinearMap.comp_apply, φ_lin, FrobeniusBaseChange.linearize_tmul, φ,
        LinearMap.coe_mk, AddHom.coe_mk, V, smul_eq_mul, LinearMap.id_apply, pow_zero, one_smul]
      rw [mul_comm, ← FrobeniusBaseChange.tmul_smul, smul_eq_mul, mul_one]
    | ha z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, LinearMap.smul_apply, LinearMap.id_apply] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂]
  refine ⟨inferInstance, inferInstance, φ_lin, V, hVφ, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    simp [φ_lin, V, φ]
  · exact (Fact.out : p.Prime).one_lt
  · exact isTorsionFree_of_frob_verschiebung_linear φ_lin V hVφ (Fact.out : p.Prime).one_lt

/-- Sharp `d + 1 = p` counterexample for `PowerSeries.isTorsionFree_of_frob_verschiebung`:
for any prime `p`, the cyclic quotient `M := (ZMod p)⟦X⟧ ⧸ Ideal.span {X}` satisfies
`Module.Finite (ZMod p)⟦X⟧ M`, `(1 : M) ≠ 0`, `X • (1 : M) = 0` (so `M` is not torsion-free),
and admits `φ_lin` and `V` with `V.comp φ_lin = X ^ (p - 1) • id` and
`φ_lin.comp V = X ^ (p - 1) • id`. -/
theorem frobVerschiebung_sharp_counterexample (p : ℕ) [hp : Fact p.Prime] :
    let M := (ZMod p)⟦X⟧ ⧸ Ideal.span {(X : (ZMod p)⟦X⟧)}
    Module.Finite (ZMod p)⟦X⟧ M ∧ (1 : M) ≠ 0 ∧ (X : (ZMod p)⟦X⟧) • (1 : M) = 0 ∧
      ¬ Module.IsTorsionFree (ZMod p)⟦X⟧ M ∧
      ∃ (φ_lin : FrobeniusBaseChange (ZMod p) p M →ₗ[(ZMod p)⟦X⟧] M)
        (V : M →ₗ[(ZMod p)⟦X⟧] FrobeniusBaseChange (ZMod p) p M),
        V.comp φ_lin = (X : (ZMod p)⟦X⟧) ^ (p - 1) • LinearMap.id ∧
        φ_lin.comp V = (X : (ZMod p)⟦X⟧) ^ (p - 1) • LinearMap.id := by
  intro M
  set I : Ideal (ZMod p)⟦X⟧ := Ideal.span {(X : (ZMod p)⟦X⟧)}
  have hX_mem : (X : (ZMod p)⟦X⟧) ∈ I := Ideal.subset_span rfl
  have hX_smul : ∀ m : M, (X : (ZMod p)⟦X⟧) • m = 0 := by
    intro m
    refine Quotient.inductionOn m fun f ↦ ?_
    change Ideal.Quotient.mk I (X * f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right f hX_mem
  have h1_ne : (1 : M) ≠ 0 := by
    intro h1
    change Ideal.Quotient.mk I 1 = 0 at h1
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff] at h1
    simp at h1
  have hnot_tf : ¬ Module.IsTorsionFree (ZMod p)⟦X⟧ M := by
    intro htf
    exact h1_ne ((smul_eq_zero_iff_right (X_ne_zero (R := ZMod p))).mp (hX_smul 1))
  have hC_smul : ∀ (r : (ZMod p)⟦X⟧) (m : M), r • m = C (constantCoeff r) • m := by
    intro r m
    have hr := r.eq_X_mul_shift_add_const
    conv_lhs => rw [hr, add_smul, mul_smul, hX_smul, zero_add]
  have hC_frob : ∀ a : ZMod p, frobeniusHom (ZMod p) p (C a) = C a := by
    intro a
    rw [frobeniusHom_C, ZMod.pow_card]
  have htmul_X_pow : ∀ (g : (ZMod p)⟦X⟧) (m : M),
      (X : (ZMod p)⟦X⟧) ^ (p - 1) • FrobeniusBaseChange.tmul (p := p) (X * g) m = 0 := by
    intro g m
    rw [FrobeniusBaseChange.smul_tmul', ← mul_assoc, ← pow_succ]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
    rw [hp1, ← frobeniusHom_X (k := ZMod p) (p := p), ← FrobeniusBaseChange.tmul_smul,
      hX_smul, FrobeniusBaseChange.tmul_zero]
  have htmul_const : ∀ (r : (ZMod p)⟦X⟧) (m : M),
      FrobeniusBaseChange.tmul (p := p) ((X : (ZMod p)⟦X⟧) ^ (p - 1)) (r • m) =
        r • FrobeniusBaseChange.tmul (p := p) ((X : (ZMod p)⟦X⟧) ^ (p - 1)) m := by
    intro r m
    conv_lhs => rw [hC_smul r m]
    conv_rhs =>
      rw [r.eq_X_mul_shift_add_const, add_smul, FrobeniusBaseChange.smul_tmul',
        mul_comm (X * _), ← FrobeniusBaseChange.smul_tmul', htmul_X_pow, zero_add]
    conv_lhs => rw [FrobeniusBaseChange.tmul_smul, hC_frob]
    rw [FrobeniusBaseChange.smul_tmul', mul_comm]
  let φ : M →ₛₗ[frobeniusHom (ZMod p) p] M :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        simp only [id_eq]
        rw [hC_smul r m, hC_smul (frobeniusHom (ZMod p) p r) m]
        have hc : constantCoeff (frobeniusHom (ZMod p) p r) = constantCoeff r := by
          rw [← coeff_zero_eq_constantCoeff (R := ZMod p)]
          conv_lhs => rw [← mul_zero p, coeff_frobeniusHom_mul, ZMod.pow_card]
        rw [hc] }
  let φ_lin := FrobeniusBaseChange.linearize φ
  let V : M →ₗ[(ZMod p)⟦X⟧] FrobeniusBaseChange (ZMod p) p M :=
    { toFun := fun m ↦ FrobeniusBaseChange.tmul ((X : (ZMod p)⟦X⟧) ^ (p - 1)) m
      map_add' := fun m₁ m₂ ↦ FrobeniusBaseChange.tmul_add _ m₁ m₂
      map_smul' := fun r m ↦ htmul_const r m }
  have hVφ : V.comp φ_lin = (X : (ZMod p)⟦X⟧) ^ (p - 1) • LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using FrobeniusBaseChange.inductionOn with
    | ht f m =>
      simp only [LinearMap.comp_apply, φ_lin, FrobeniusBaseChange.linearize_tmul, φ,
        LinearMap.coe_mk, AddHom.coe_mk, id_eq, V, LinearMap.smul_apply, LinearMap.id_apply]
      rw [htmul_const f m]
      conv_lhs =>
        rw [f.eq_X_mul_shift_add_const, add_smul, FrobeniusBaseChange.smul_tmul',
          mul_comm (X * _), ← FrobeniusBaseChange.smul_tmul', htmul_X_pow, zero_add]
      conv_rhs =>
        rw [f.eq_X_mul_shift_add_const, FrobeniusBaseChange.add_tmul, smul_add,
          htmul_X_pow, zero_add]
      rw [FrobeniusBaseChange.smul_tmul', FrobeniusBaseChange.smul_tmul', mul_comm]
    | ha z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, LinearMap.smul_apply, LinearMap.id_apply] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂]
  have hφV : φ_lin.comp V = (X : (ZMod p)⟦X⟧) ^ (p - 1) • LinearMap.id := by
    apply LinearMap.ext
    intro m
    simp [φ_lin, V, φ]
  refine ⟨inferInstance, h1_ne, hX_smul 1, hnot_tf, φ_lin, V, hVφ, hφV⟩

end Witnesses

end PowerSeries
