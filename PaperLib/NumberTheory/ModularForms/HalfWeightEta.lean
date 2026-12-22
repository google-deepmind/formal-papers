module

public import PaperLib.Combinatorics.Enumerative.Narayana
public import PaperLib.NumberTheory.ModularForms.BolIdentity
public import PaperLib.NumberTheory.ModularForms.QuasiModular

/-!
# Complex-Weight Derivatives, Narayana Identities, and Half-Weight Eta

This module develops three interrelated pieces of modular differential calculus on the Poincaré
upper half-plane $\mathbb{H}$:

1. **Complex-weight iterated normalized derivative transformation**: for any complex weight
   $w \in \mathbb{C}$ and holomorphic multiplier $s : \mathbb{H} \to \mathbb{C}$ satisfying
   $D s = w\,\Lambda_\gamma s$ along $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, if
   $f(\gamma \cdot \tau) = s(\tau)\,g(\tau)$ on $\mathbb{H}$, then $D^m f(\gamma \cdot \tau)$
   expands in rising Pochhammer polynomials $(w + r)_{m - r}$ and $(D^r g)(\tau)$ (both in
   $(c\tau + d)^{m + r}$ form and in $\Lambda_\gamma(\tau)^{m - r}$ slash-defect form).
2. **Weight-$0$ Narayana derivative transformation**: specializing to weight $w = 0$ for an
   $\mathrm{SL}_2(\mathbb{Z})$-invariant holomorphic function $F \mid_0 \gamma = F$ yields both the
   Pochhammer expansion and the Narayana-number expansion in
   `PaperLib.Nat.narayanaNumber n (j + 1)`.
3. **Zagier's iterated derivative formula for $\eta(\tau)^{-1}$**: extracting a $24$-th root of
   unity $\nu$ and an explicit holomorphic half-weight factor $s$ with
   $s(\tau)^2 = (c\tau + d)^{-1}$ and $D s = -\frac{1}{2}\Lambda_\gamma s$ from
   `CuspForm.discriminant` invariance, we get
   $\eta(\gamma \cdot \tau)^{-1} = \nu\,s(\tau)\,\eta(\tau)^{-1}$, Zagier's formula for
   $D^m(\eta^{-1})(\gamma \cdot \tau)$, and the $24 \mid l$ cancellation law.

## Main declarations

- `Derivative.iterate_normalizedDerivOfComplex_SL_comp`,
  `Derivative.iterate_normalizedDerivOfComplex_SL_comp_defect`: complex-weight iterated
  normalized derivative transformation under $\mathrm{SL}_2(\mathbb{Z})$.
- `Derivative.iterate_normalizedDerivOfComplex_SL_invariant_pochhammer`,
  `Derivative.iterate_normalizedDerivOfComplex_SL_invariant_narayana`: Pochhammer and Narayana
  forms of the weight-$0$ iterated derivative transformation.
- `Derivative.etaHalfWeightFactor`, `Derivative.etaInvMultiplier`,
  `Derivative.exists_eta_inv_halfWeight_factor`,
  `Derivative.iterate_normalizedDerivOfComplex_inv_eta_SL`,
  `Derivative.iterate_normalizedDerivOfComplex_inv_eta_SL_defect`,
  `Derivative.inv_eta_pow_sub_one_mul_halfWeight_eq`: half-weight multiplier for $\eta^{-1}$,
  Zagier's iterated derivative formulas, and the $24 \mid l$ cancellation identity.

## References

* Jayanta Barman, Kamalakshya Mahatab, *Asymptotic Formula for Multipartitions*,
  arXiv:2607.09159 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Polynomial ModularForm
open scoped Manifold MatrixGroups ModularForm Topology Derivative

namespace Derivative

/-! ### 1. Complex-Weight Iterated Normalized Derivative Transformation -/

private lemma SL_val_det_pos (γ : SL(2, ℤ)) : 0 < (γ : GL (Fin 2) ℝ).val.det := by
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  linarith

private lemma mdifferentiable_SL_smul (γ : SL(2, ℤ)) : MDiff (fun τ : ℍ ↦ γ • τ) := by
  have hg : 0 < (γ : GL (Fin 2) ℝ).det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact SL_val_det_pos γ
  exact UpperHalfPlane.mdifferentiable_smul hg

private lemma normalizedDerivOfComplex_denom_zpow (γ : SL(2, ℤ)) (n : ℤ) :
    D (fun τ : ℍ ↦ denom γ τ ^ n) =
      (n : ℂ) • (slAutomorphicDefect γ * fun τ : ℍ ↦ denom γ τ ^ n) := by
  ext τ
  have hcomp : (fun w : ℍ ↦ denom γ w ^ n) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
      fun z : ℂ ↦ denom γ z ^ n := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [ofComplex_apply_of_im_pos hz]
  have hd := hasDerivAt_denom_zpow (γ : GL (Fin 2) ℝ) n τ
  have h10 : (((γ : GL (Fin 2) ℝ) 1 0 : ℝ) : ℂ) = (γ 1 0 : ℂ) := by simp
  have hden : denom (γ : GL (Fin 2) ℝ) τ = denom γ τ := rfl
  simp only [normalizedDerivOfComplex, hcomp.deriv_eq]
  rw [hd.deriv, h10, hden, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, slAutomorphicDefect_apply,
    zpow_sub_one₀ (denom_ne_zero γ τ)]
  ring

private lemma normalizedDerivOfComplex_comp_SL_smul {f : ℍ → ℂ} (hf : MDiff f)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    D (fun u : ℍ ↦ f (γ • u)) τ = denom γ τ ^ (-2 : ℤ) * (D f) (γ • τ) := by
  have hg : 0 < (γ : GL (Fin 2) ℝ).val.det := SL_val_det_pos γ
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  have h_smul : HasDerivAt (fun w ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex w) : ℂ → ℂ)
      (1 / denom γ τ ^ 2) ↑τ := by
    have h := (hasStrictDerivAt_smul hg τ).hasDerivAt
    rwa [hdet, Complex.ofReal_one] at h
  have h_f : HasDerivAt (f ∘ ofComplex) (deriv (f ∘ ofComplex) ↑(γ • τ)) ↑(γ • τ) :=
    (ofComplex_apply (γ • τ)).symm ▸ (mdifferentiableAt_iff.mp (hf (γ • τ))).hasDerivAt
  have h_comp : ((fun u : ℍ ↦ f (γ • u)) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ (f ∘ ofComplex) ↑((γ : GL (Fin 2) ℝ) • ofComplex w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply]; rfl
  have h_deriv : HasDerivAt ((fun u : ℍ ↦ f (γ • u)) ∘ ofComplex)
      (deriv (f ∘ ofComplex) ↑(γ • τ) * (1 / denom γ τ ^ 2)) ↑τ :=
    (h_f.comp_of_eq (τ : ℂ) h_smul (by simp [ofComplex_apply])).congr_of_eventuallyEq h_comp
  simp only [normalizedDerivOfComplex, h_deriv.deriv]
  rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]; ring

private lemma mdiff_of_SL_comp_eq {f g s : ℍ → ℂ} (hg : MDiff g) (hs : MDiff s)
    (γ : SL(2, ℤ)) (hfg : ∀ τ : ℍ, f (γ • τ) = s τ * g τ) : MDiff f := by
  have heq : f = fun z : ℍ ↦ s (γ⁻¹ • z) * g (γ⁻¹ • z) := by
    ext z; simpa only [smul_inv_smul] using hfg (γ⁻¹ • z)
  rw [heq]
  exact (hs.comp (mdifferentiable_SL_smul γ⁻¹)).mul (hg.comp (mdifferentiable_SL_smul γ⁻¹))

/-- **Complex-weight iterated normalized derivative transformation** (in `(cτ + d)^(m + r)` form):
for holomorphic `g s : ℍ → ℂ`, `γ : SL(2, ℤ)`, and complex weight `w : ℂ` with
`D s = w • (slAutomorphicDefect γ * s)` and `∀ τ : ℍ, f (γ • τ) = s τ * g τ`,
`(D^[m] f) (γ • τ)` equals
`s τ * ∑ r ∈ range (m + 1), C(m, r) * (w + r)_{m - r} * (2πi)^{-(m - r)} * c^{m - r} *
(cτ + d)^{m + r} * (D^[r] g) τ`. -/
theorem iterate_normalizedDerivOfComplex_SL_comp {f g s : ℍ → ℂ} (hg : MDiff g) (hs : MDiff s)
    (γ : SL(2, ℤ)) (w : ℂ) (hDs : D s = w • (slAutomorphicDefect γ * s))
    (hfg : ∀ τ : ℍ, f (γ • τ) = s τ * g τ) (m : ℕ) (τ : ℍ) :
    (D^[m] f) (γ • τ) = s τ * ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (w + r) *
        (2 * π * I) ^ (-(m - r : ℤ)) * (γ 1 0 : ℂ) ^ (m - r) *
        denom γ τ ^ (m + r) * (D^[r] g) τ := by
  induction m generalizing f g s w with
  | zero => simpa using hfg τ
  | succ m ih =>
    have hf : MDiff f := mdiff_of_SL_comp_eq hg hs γ hfg
    let s₁ : ℍ → ℂ := fun u ↦ s u * denom γ u ^ (2 : ℤ)
    let g₁ : ℍ → ℂ := D g
    let c₀ : ℂ := w * (2 * π * I)⁻¹ * (γ 1 0 : ℂ)
    let s₂ : ℍ → ℂ := fun u ↦ c₀ * (s u * denom γ u ^ (1 : ℤ))
    let f₁ : ℍ → ℂ := fun z ↦ s₁ (γ⁻¹ • z) * g₁ (γ⁻¹ • z)
    let f₂ : ℍ → ℂ := fun z ↦ s₂ (γ⁻¹ • z) * g (γ⁻¹ • z)
    have hdm2 := UpperHalfPlane.mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) 2
    have hdm1 := UpperHalfPlane.mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) 1
    have hs₁ : MDiff s₁ := hs.mul hdm2
    have hg₁ : MDiff g₁ := normalizedDerivOfComplex_mdifferentiable hg
    have hs₂ : MDiff s₂ := mdifferentiable_const.mul (hs.mul hdm1)
    have hgm := mdifferentiable_SL_smul γ⁻¹
    have hf₁ : MDiff f₁ := (hs₁.comp hgm).mul (hg₁.comp hgm)
    have hf₂ : MDiff f₂ := (hs₂.comp hgm).mul (hg.comp hgm)
    have hDs₁ : D s₁ = (w + 2) • (slAutomorphicDefect γ * s₁) := by
      rw [show s₁ = s * fun u : ℍ ↦ denom γ u ^ (2 : ℤ) from rfl,
        normalizedDerivOfComplex_mul _ _ hs hdm2, hDs, normalizedDerivOfComplex_denom_zpow γ 2]
      ext u; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Int.cast_ofNat]
      ring
    have hDs₂ : D s₂ = (w + 1) • (slAutomorphicDefect γ * s₂) := by
      rw [show s₂ = c₀ • (s * fun u : ℍ ↦ denom γ u ^ (1 : ℤ)) from rfl,
        normalizedDerivOfComplex_smul c₀ _ (hs.mul hdm1),
        normalizedDerivOfComplex_mul _ _ hs hdm1, hDs, normalizedDerivOfComplex_denom_zpow γ 1]
      ext u; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Int.cast_one]; ring
    have hDf : D f = f₁ + f₂ := by
      ext z
      have hfg' : (fun u : ℍ ↦ f (γ • u)) = s * g := funext hfg
      have hz := normalizedDerivOfComplex_comp_SL_smul hf γ (γ⁻¹ • z)
      rw [smul_inv_smul, hfg', normalizedDerivOfComplex_mul _ _ hs hg, hDs] at hz
      have hden0 : denom γ ((γ⁻¹ • z : ℍ) : ℂ) ≠ 0 := denom_ne_zero γ (γ⁻¹ • z)
      have hinv : denom γ ((γ⁻¹ • z : ℍ) : ℂ) ^ (2 : ℤ) *
          denom γ ((γ⁻¹ • z : ℍ) : ℂ) ^ (-2 : ℤ) = 1 := by
        rw [← zpow_add₀ hden0, show (2 : ℤ) + -2 = 0 by norm_num, zpow_zero]
      have hz' := congrArg (denom γ ((γ⁻¹ • z : ℍ) : ℂ) ^ (2 : ℤ) * ·) hz.symm
      rw [← mul_assoc, hinv, one_mul] at hz'
      rw [hz', Pi.add_apply]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, slAutomorphicDefect_apply,
        zpow_two, zpow_one, f₁, f₂, s₁, s₂, g₁, c₀]
      field_simp [hden0]; ring
    rw [Function.iterate_succ_apply, hDf, iterate_normalizedDerivOfComplex_add hf₁ hf₂ m,
      Pi.add_apply,
      ih (f := f₁) hg₁ hs₁ (w + 2) hDs₁ (fun u ↦ by
        change s₁ (γ⁻¹ • (γ • u)) * g₁ (γ⁻¹ • (γ • u)) = s₁ u * g₁ u
        rw [inv_smul_smul]),
      ih (f := f₂) hg hs₂ (w + 1) hDs₂ (fun u ↦ by
        change s₂ (γ⁻¹ • (γ • u)) * g (γ⁻¹ • (γ • u)) = s₂ u * g u
        rw [inv_smul_smul])]
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsum1 :
        s₁ τ * ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (w + 2 + r) *
              (2 * π * I) ^ (-(m - r : ℤ)) * (γ 1 0 : ℂ) ^ (m - r) *
              denom γ τ ^ (m + r) * (D^[r] g₁) τ =
          s τ * ∑ r ∈ Finset.range (m + 2),
            (if r = 0 then 0 else
              (m.choose (r - 1) : ℂ) * (ascPochhammer ℂ (m + 1 - r)).eval (w + 1 + r) *
                (2 * π * I) ^ (-(m + 1 - r : ℤ)) * (γ 1 0 : ℂ) ^ (m + 1 - r) *
                denom γ τ ^ (m + 1 + r) * (D^[r] g) τ) := by
      rw [Finset.sum_range_succ' (n := m + 1)]
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, Finset.mul_sum, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Finset.mem_range_succ_iff.mp hr
      rw [show m + 1 - (r + 1) = m - r by omega, show m + 1 + (r + 1) = m + r + 2 by omega,
        ← Function.iterate_succ_apply D r g, show r.succ = r + 1 by omega]
      dsimp only [s₁, g₁]
      rw [pow_add, zpow_two, show (-(m - r : ℤ)) = -(↑m + 1 - ↑(r + 1) : ℤ) by omega,
        show w + 2 + (r : ℂ) = w + 1 + ((r + 1 : ℕ) : ℂ) by push_cast; ring]
      ring
    have hsum2 :
        s₂ τ * ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (w + 1 + r) *
              (2 * π * I) ^ (-(m - r : ℤ)) * (γ 1 0 : ℂ) ^ (m - r) *
              denom γ τ ^ (m + r) * (D^[r] g) τ =
          s τ * ∑ r ∈ Finset.range (m + 2),
            (if r = m + 1 then 0 else
              (m.choose r : ℂ) * w * (ascPochhammer ℂ (m - r)).eval (w + 1 + r) *
                (2 * π * I) ^ (-(m + 1 - r : ℤ)) * (γ 1 0 : ℂ) ^ (m + 1 - r) *
                denom γ τ ^ (m + 1 + r) * (D^[r] g) τ) := by
      rw [Finset.sum_range_succ (n := m + 1)]
      simp only [↓reduceIte, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Finset.mem_range_succ_iff.mp hr
      simp only [show r ≠ m + 1 by omega, ↓reduceIte]
      dsimp only [s₂, c₀]
      rw [show (-(m + 1 - r : ℤ)) = -1 + -(m - r : ℤ) by omega, zpow_add₀ h2piI, zpow_neg_one,
        show m + 1 - r = (m - r) + 1 by omega, pow_succ',
        show m + 1 + r = (m + r) + 1 by omega, pow_succ', zpow_one]
      ring
    rw [hsum1, hsum2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m + 1 := Finset.mem_range_succ_iff.mp hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [↓reduceIte, Nat.ne_of_lt (Nat.succ_pos m), zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, Nat.cast_zero, add_zero]
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        show (-(↑m + 1 - 0 : ℤ)) = -(↑(m + 1) - 0 : ℤ) by omega]
    · rcases eq_or_lt_of_le hr_le with rfl | hr_lt
      · simp only [Nat.ne_of_gt hr0, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
          ascPochhammer_zero, Polynomial.eval_one, mul_one, Nat.choose_self, Nat.cast_one, add_zero]
        rw [show (-(↑m + 1 - ↑(m + 1) : ℤ)) = 0 by omega,
          show (-(↑(m + 1) - ↑(m + 1) : ℤ)) = 0 by omega, zpow_zero]
      · simp only [hr0.ne', hr_lt.ne, ↓reduceIte]
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr0).symm⟩
        have hkm : k ≤ m := by omega
        have hsub : m + 1 - (k + 1) = m - k := by omega
        have hsub' : m - k = (m - (k + 1)) + 1 := by omega
        have hid_nat_c : ((m + 1 : ℕ) : ℂ) * (m.choose k : ℂ) =
            ((k + 1 : ℕ) : ℂ) * ((m + 1).choose (k + 1) : ℂ) := by
          exact_mod_cast (by simpa [mul_comm] using Nat.add_one_mul_choose_eq m k)
        have hid_choose : ((m + 1).choose (k + 1) : ℂ) =
            (m.choose k : ℂ) + (m.choose (k + 1) : ℂ) := by
          exact_mod_cast Nat.choose_succ_succ m k
        have hid_poch1 : (ascPochhammer ℂ (m - k)).eval (w + 1 + ((k + 1 : ℕ) : ℂ)) =
            (ascPochhammer ℂ (m - (k + 1))).eval (w + 1 + ((k + 1 : ℕ) : ℂ)) *
              (w + m + 1) := by
          rw [hsub', ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_natCast]
          congr 1; push_cast [show k + 1 ≤ m by omega]; ring
        have hid_poch2 : (ascPochhammer ℂ (m - k)).eval (w + ((k + 1 : ℕ) : ℂ)) =
            (w + (k + 1 : ℕ)) *
              (ascPochhammer ℂ (m - (k + 1))).eval (w + 1 + ((k + 1 : ℕ) : ℂ)) := by
          rw [hsub', ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
            show w + ((k + 1 : ℕ) : ℂ) + 1 = w + 1 + ((k + 1 : ℕ) : ℂ) by ring]
        simp only [Nat.add_sub_cancel]
        rw [hsub, hid_poch1, hid_poch2,
          show (-(↑m + 1 - ↑(k + 1) : ℤ)) = -(↑(m + 1) - ↑(k + 1) : ℤ) by omega]
        set P := (ascPochhammer ℂ (m - (k + 1))).eval (w + 1 + ((k + 1 : ℕ) : ℂ))
        have hcomb : (m.choose k : ℂ) * (P * (w + m + 1)) +
            (m.choose (k + 1) : ℂ) * w * P =
            ((m + 1).choose (k + 1) : ℂ) * ((w + (k + 1 : ℕ)) * P) := by
          have h1 : (m.choose k : ℂ) * (w + m + 1) + (m.choose (k + 1) : ℂ) * w =
              ((m + 1).choose (k + 1) : ℂ) * (w + (k + 1 : ℕ)) := by
            push_cast at hid_nat_c ⊢; linear_combination hid_nat_c - w * hid_choose
          linear_combination P * h1
        linear_combination
          ((2 * π * I) ^ (-(↑(m + 1) - ↑(k + 1) : ℤ)) * (γ 1 0 : ℂ) ^ (m - k) *
            denom γ τ ^ (m + 1 + (k + 1)) * (D^[k + 1] g) τ) * hcomb

/-- **Complex-weight iterated normalized derivative transformation** (slash-defect variant):
under the hypotheses of `iterate_normalizedDerivOfComplex_SL_comp`,
`denom γ τ ^ (-(2 * m : ℤ)) * (D^[m] f) (γ • τ) =
s τ * ∑ r ∈ range (m + 1), C(m, r) * (w + r)_{m - r} * Λ_γ(τ)^{m - r} * (D^[r] g) τ`. -/
theorem iterate_normalizedDerivOfComplex_SL_comp_defect {f g s : ℍ → ℂ} (hg : MDiff g)
    (hs : MDiff s) (γ : SL(2, ℤ)) (w : ℂ) (hDs : D s = w • (slAutomorphicDefect γ * s))
    (hfg : ∀ τ : ℍ, f (γ • τ) = s τ * g τ) (m : ℕ) (τ : ℍ) :
    denom γ τ ^ (-(2 * m : ℤ)) * (D^[m] f) (γ • τ) = s τ * ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (w + r) *
        slAutomorphicDefect γ τ ^ (m - r) * (D^[r] g) τ := by
  rw [iterate_normalizedDerivOfComplex_SL_comp hg hs γ w hDs hfg m τ,
    mul_left_comm (denom γ τ ^ (-(2 * m : ℤ))) (s τ), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Finset.mem_range_succ_iff.mp hr
  have hpow : denom γ τ ^ (-(2 * m : ℤ)) * denom γ τ ^ (m + r) =
      denom γ τ ^ (-(m - r : ℤ)) := by
    rw [← zpow_natCast (denom γ τ) (m + r), ← zpow_add₀ (denom_ne_zero γ τ)]
    congr 1; omega
  rw [slAutomorphicDefect_apply, div_eq_mul_inv, mul_pow, mul_pow,
    ← zpow_natCast (2 * π * I)⁻¹, inv_zpow', ← zpow_natCast (denom γ τ)⁻¹, inv_zpow']
  rw [show denom γ τ ^ (-(2 * m : ℤ)) *
        ((m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (w + r) *
          (2 * π * I) ^ (-(m - r : ℤ)) * (γ 1 0 : ℂ) ^ (m - r) *
          denom γ τ ^ (m + r) * (D^[r] g) τ) =
      (m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (w + r) *
        (2 * π * I) ^ (-(m - r : ℤ)) * (γ 1 0 : ℂ) ^ (m - r) *
        (denom γ τ ^ (-(2 * m : ℤ)) * denom γ τ ^ (m + r)) * (D^[r] g) τ by ring]
  rw [hpow, show -(m - r : ℤ) = -((m - r : ℕ) : ℤ) by omega]; ring

/-! ### 2. Weight-0 Narayana Derivative Transformation -/

/-- **Weight-$0$ iterated derivative transformation** (Pochhammer form): for `1 ≤ n` and a
holomorphic `F : ℍ → ℂ` with `F ∣[(0 : ℤ)] γ = F`,
`(D^[n] F) (γ • τ) = ∑ j ∈ Icc 1 n, C(n, j) * (j)_{n - j} * (2πi)^{-(n - j)} * c^{n - j} *
(cτ + d)^{n + j} * (D^[j] F) τ`. -/
theorem iterate_normalizedDerivOfComplex_SL_invariant_pochhammer {F : ℍ → ℂ} (hF : MDiff F)
    (γ : SL(2, ℤ)) {n : ℕ} (hn : 1 ≤ n) (hinv : F ∣[(0 : ℤ)] γ = F) (τ : ℍ) :
    (D^[n] F) (γ • τ) = ∑ j ∈ Finset.Icc 1 n,
      (n.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval (j : ℂ) *
        (2 * π * I) ^ (-(n - j : ℤ)) * (γ 1 0 : ℂ) ^ (n - j) *
        denom γ τ ^ (n + j) * (D^[j] F) τ := by
  have hfg : ∀ u : ℍ, F (γ • u) = (1 : ℂ) * F u := fun u ↦ by
    simpa [ModularForm.SL_slash_apply] using congrFun hinv u
  have h := iterate_normalizedDerivOfComplex_SL_comp (f := F) (g := F) (s := fun _ ↦ 1)
    hF mdifferentiable_const γ 0 (by simp [normalizedDerivOfComplex_const]) hfg n τ
  rw [one_mul, Finset.sum_range_succ'] at h
  simp only [Nat.cast_zero, sub_zero, add_zero] at h
  have h0 : (n.choose 0 : ℂ) * (ascPochhammer ℂ (n - 0)).eval 0 *
      (2 * π * I) ^ (-(n : ℤ)) * (γ 1 0 : ℂ) ^ (n - 0) * denom γ τ ^ n *
      (D^[0] F) τ = 0 := by
    rw [Nat.sub_zero, ascPochhammer_ne_zero_eval_zero ℂ (by omega)]; ring
  rw [h0, add_zero] at h
  rw [h, show Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ by
    ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hj1, hjn⟩ ↦ ⟨j - 1, by omega, by omega⟩,
      fun ⟨k, hk, hkj⟩ ↦ ⟨by omega, by omega⟩⟩,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma choose_mul_ascPochhammer_eq_narayana_mul_factorial {n j : ℕ} (hn : 1 ≤ n)
    (hj : j < n) :
    n.choose (n - j) * (ascPochhammer ℕ j).eval (n - j) =
      PaperLib.Nat.narayanaNumber n (j + 1) * (j + 1).factorial := by
  have hpoch : (ascPochhammer ℕ j).eval (n - j) * (n - j - 1).factorial = (n - 1).factorial := by
    rw [ascPochhammer_nat_eq_ascFactorial, mul_comm]
    have hfac := Nat.factorial_mul_ascFactorial (n - j - 1) j
    rwa [show n - j - 1 + 1 = n - j by omega, show n - j - 1 + j = n - 1 by omega] at hfac
  have hmul : n * (n.choose (n - j) * (ascPochhammer ℕ j).eval (n - j)) =
      n * (PaperLib.Nat.narayanaNumber n (j + 1) * (j + 1).factorial) := by
    rw [← mul_assoc n (PaperLib.Nat.narayanaNumber n (j + 1)),
      PaperLib.Nat.mul_narayanaNumber (by omega : 1 ≤ j + 1), Nat.add_sub_cancel]
    have hch1 : n.choose (j + 1) * (j + 1) = n * (n - 1).choose j := by
      simpa [Nat.sub_add_cancel hn] using (Nat.add_one_mul_choose_eq (n - 1) j).symm
    have hch2 : n.choose (n - j) = n.choose j := Nat.choose_symm (by omega)
    have hch3 : (n - 1).choose j * j.factorial * (n - j - 1).factorial = (n - 1).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ n - 1 by omega)
      rwa [show n - 1 - j = n - j - 1 by omega] at hc
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - j - 1))
    calc n * (n.choose (n - j) * (ascPochhammer ℕ j).eval (n - j)) * (n - j - 1).factorial
        = n * n.choose j * ((ascPochhammer ℕ j).eval (n - j) * (n - j - 1).factorial) := by
          rw [hch2]; ring
      _ = n * n.choose j * (n - 1).factorial := by rw [hpoch]
      _ = (n * (n - 1).choose j) * (n.choose j * j.factorial) * (n - j - 1).factorial := by
          linear_combination (n * n.choose j) * hch3.symm
      _ = (n.choose (j + 1) * (j + 1)) * (n.choose j * j.factorial) *
            (n - j - 1).factorial := by rw [← hch1]
      _ = n.choose (j + 1) * n.choose j * (j + 1).factorial * (n - j - 1).factorial := by
          rw [Nat.factorial_succ]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hmul

/-- **Weight-$0$ Narayana derivative transformation**: for `1 ≤ n` and a holomorphic
`F : ℍ → ℂ` with `F ∣[(0 : ℤ)] γ = F`,
`denom γ τ ^ (-(2 * n : ℤ)) * (D^[n] F) (γ • τ) =
∑ j ∈ Finset.range n, N(n, j + 1) * (j + 1)! * Λ_γ(τ)^j * (D^[n - j] F) τ`. -/
theorem iterate_normalizedDerivOfComplex_SL_invariant_narayana {F : ℍ → ℂ} (hF : MDiff F)
    (γ : SL(2, ℤ)) {n : ℕ} (hn : 1 ≤ n) (hinv : F ∣[(0 : ℤ)] γ = F) (τ : ℍ) :
    denom γ τ ^ (-(2 * n : ℤ)) * (D^[n] F) (γ • τ) = ∑ j ∈ Finset.range n,
      (PaperLib.Nat.narayanaNumber n (j + 1) : ℂ) * ((j + 1).factorial : ℂ) *
        slAutomorphicDefect γ τ ^ j * (D^[n - j] F) τ := by
  have hfg : ∀ u : ℍ, F (γ • u) = (1 : ℂ) * F u := fun u ↦ by
    simpa [ModularForm.SL_slash_apply] using congrFun hinv u
  have h := iterate_normalizedDerivOfComplex_SL_comp_defect (f := F) (g := F) (s := fun _ ↦ 1)
    hF mdifferentiable_const γ 0 (by simp [normalizedDerivOfComplex_const]) hfg n τ
  rw [one_mul, Finset.sum_range_succ'] at h
  have h0 : (n.choose 0 : ℂ) * (ascPochhammer ℂ (n - 0)).eval (0 + ((0 : ℕ) : ℂ)) *
      slAutomorphicDefect γ τ ^ (n - 0) * (D^[0] F) τ = 0 := by
    rw [Nat.sub_zero, Nat.cast_zero, add_zero, ascPochhammer_ne_zero_eval_zero ℂ (by omega)]; ring
  rw [h0, add_zero] at h
  rw [h]
  refine Finset.sum_bij (fun k _ ↦ n - (k + 1))
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun a ha b hb hab ↦ by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    (fun j hj ↦ ⟨n - j - 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk ↦ ?_)
  have := Finset.mem_range.mp hk
  have hsub : n - (n - (k + 1)) = k + 1 := by omega
  have hid : ((n.choose (k + 1) * (ascPochhammer ℕ (n - (k + 1))).eval (k + 1) : ℕ) : ℂ) =
      ((PaperLib.Nat.narayanaNumber n (n - (k + 1) + 1) *
        (n - (k + 1) + 1).factorial : ℕ) : ℂ) := by
    have hcm := choose_mul_ascPochhammer_eq_narayana_mul_factorial hn (by omega : n - (k + 1) < n)
    rw [hsub] at hcm; exact_mod_cast hcm
  have hpoch_cast : (ascPochhammer ℂ (n - (k + 1))).eval (0 + ((k + 1 : ℕ) : ℂ)) =
      (((ascPochhammer ℕ (n - (k + 1))).eval (k + 1) : ℕ) : ℂ) := by
    rw [zero_add, ascPochhammer_eval₂ (Nat.castRingHom ℂ), eval₂_at_natCast]; simp
  rw [hsub, hpoch_cast]; congr 2; rw [← Nat.cast_mul, hid, Nat.cast_mul]

/-! ### 3. Zagier's Iterated Derivative Formula for $\eta(\tau)^{-1}$ -/

/-- Holomorphy of the Dedekind eta function `η` on `ℍ`. -/
theorem eta_mdifferentiable : MDiff (fun τ : ℍ ↦ η τ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (fun z hz ↦ (differentiableAt_eta_of_mem_upperHalfPlaneSet hz)
    |>.differentiableWithinAt) fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]

/-- Holomorphy of the reciprocal Dedekind eta function `τ ↦ (η τ)⁻¹` on `ℍ`. -/
theorem inv_eta_mdifferentiable : MDiff (fun τ : ℍ ↦ (η τ)⁻¹) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (fun z hz ↦
    ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).inv
      (eta_ne_zero hz)).differentiableWithinAt) fun z hz ↦ by
    simp [ofComplex_apply_of_im_pos hz]

/-- Level-one weight-$12$ invariance of `η ^ 24`: for every `γ : SL(2, ℤ)` and `τ : ℍ`,
`(η ((γ • τ : ℍ) : ℂ)) ^ 24 = denom γ τ ^ 12 * (η τ) ^ 24`. -/
theorem eta_pow_24_SL (γ : SL(2, ℤ)) (τ : ℍ) :
    (η ((γ • τ : ℍ) : ℂ)) ^ 24 = denom γ τ ^ 12 * (η τ) ^ 24 := by
  have hsl : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] γ) τ =
      CuspForm.discriminant τ :=
    congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) τ
  have h2 : (η ((γ • τ : ℍ) : ℂ)) ^ 24 * denom γ τ ^ (-12 : ℤ) = (η τ) ^ 24 := by
    simpa only [ModularForm.SL_slash_apply, CuspForm.coe_discriminant,
      ModularForm.discriminant] using hsl
  have hden0 : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hz := congrArg (denom γ τ ^ (12 : ℤ) * ·) h2
  rw [← mul_assoc, mul_comm (denom γ τ ^ (12 : ℤ)), mul_assoc, ← zpow_add₀ hden0,
    show (12 : ℤ) + -12 = 0 by norm_num, zpow_zero, mul_one,
    show denom γ τ ^ (12 : ℤ) = denom γ τ ^ 12 from zpow_ofNat _ 12] at hz
  exact hz

/-- Explicit holomorphic half-weight multiplier `s : ℍ → ℂ` for `γ : SL(2, ℤ)` satisfying
`s τ ^ 2 = (denom γ τ)⁻¹` and `D s = (-(1 / 2 : ℂ)) • (slAutomorphicDefect γ * s)`.
When `γ 1 0 ≠ 0`, `s τ = (denom γ τ) ^ (-(1 / 2 : ℂ))`; when `γ 1 0 = 0`, `s` is constant
(`1` if `γ 1 1 = 1` and `I` if `γ 1 1 = -1`). -/
def etaHalfWeightFactor (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  if γ 1 0 = 0 then (if γ 1 1 = 1 then 1 else I) else denom γ τ ^ (-(1 / 2 : ℂ))

/-- Function-level defining formula for `Derivative.etaHalfWeightFactor`. -/
theorem etaHalfWeightFactor_def (γ : SL(2, ℤ)) :
    etaHalfWeightFactor γ = fun τ : ℍ ↦
      if γ 1 0 = 0 then (if γ 1 1 = 1 then 1 else I) else denom γ τ ^ (-(1 / 2 : ℂ)) := by
  ext τ; rw [etaHalfWeightFactor]

/-- Pointwise evaluation of `Derivative.etaHalfWeightFactor`. -/
@[simp, grind =]
theorem etaHalfWeightFactor_apply (γ : SL(2, ℤ)) (τ : ℍ) :
    etaHalfWeightFactor γ τ =
      if γ 1 0 = 0 then (if γ 1 1 = 1 then 1 else I) else denom γ τ ^ (-(1 / 2 : ℂ)) := by
  rw [etaHalfWeightFactor]

private lemma denom_eq_linear (γ : SL(2, ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]

private lemma denom_mem_slitPlane_of_ne_zero {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) {z : ℂ}
    (hz : 0 < z.im) : denom γ z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  rw [denom_eq_linear, Complex.add_im, Complex.mul_im]; simp [hc, hz.ne']

private lemma hasDerivAt_etaHalfWeightFactor (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (etaHalfWeightFactor γ ∘ ofComplex)
      ((-(1 / 2 : ℂ)) * (γ 1 0 : ℂ) / denom γ τ * etaHalfWeightFactor γ τ) (τ : ℂ) := by
  by_cases hc : γ 1 0 = 0
  · have heq : (etaHalfWeightFactor γ ∘ ofComplex) =
        fun _ : ℂ ↦ (if γ 1 1 = 1 then 1 else I) := by
      ext z; simp [etaHalfWeightFactor, hc]
    rw [heq]; simpa [hc] using hasDerivAt_const (τ : ℂ) (if γ 1 1 = 1 then (1 : ℂ) else I)
  · have hcomp : (etaHalfWeightFactor γ ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun z : ℂ ↦ denom γ z ^ (-(1 / 2 : ℂ)) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simp [etaHalfWeightFactor, hc, ofComplex_apply_of_im_pos hz]
    have hd_den : HasDerivAt (fun z : ℂ ↦ denom γ z) (γ 1 0 : ℂ) (τ : ℂ) := by
      have hd := (((hasDerivAt_id (τ : ℂ)).const_mul (γ 1 0 : ℂ)).add_const
        (γ 1 1 : ℂ)).congr_deriv (mul_one _)
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (denom_eq_linear γ z).symm)
    have hpow := (Complex.hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ))
      (denom_mem_slitPlane_of_ne_zero hc τ.im_pos)).hasDerivAt.comp (τ : ℂ) hd_den
    refine (hpow.congr_of_eventuallyEq hcomp).congr_deriv ?_
    have hsub : denom γ τ ^ (-(1 / 2 : ℂ) - 1) =
        (denom γ τ)⁻¹ * denom γ τ ^ (-(1 / 2 : ℂ)) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (denom_ne_zero γ τ), Complex.cpow_neg_one]; ring
    simp only [etaHalfWeightFactor, hc, ↓reduceIte]; rw [hsub]; ring

/-- Holomorphy of `Derivative.etaHalfWeightFactor γ` on `ℍ`. -/
theorem etaHalfWeightFactor_mdifferentiable (γ : SL(2, ℤ)) : MDiff (etaHalfWeightFactor γ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  exact ((hasDerivAt_etaHalfWeightFactor γ ⟨z, hz⟩).differentiableAt).differentiableWithinAt

/-- Squaring identity `etaHalfWeightFactor γ τ ^ 2 = (denom γ τ)⁻¹` for all `γ : SL(2, ℤ)`
and `τ : ℍ`. -/
theorem etaHalfWeightFactor_sq (γ : SL(2, ℤ)) (τ : ℍ) :
    etaHalfWeightFactor γ τ ^ 2 = (denom γ τ)⁻¹ := by
  by_cases hc : γ 1 0 = 0
  · have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.property
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hden : denom γ τ = (γ 1 1 : ℂ) := by simp [ModularGroup.denom_apply, hc]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      simp [etaHalfWeightFactor, hc, h1, hden, Complex.I_sq]
  · simp only [etaHalfWeightFactor, hc, ↓reduceIte, pow_two,
      ← Complex.cpow_add _ _ (denom_ne_zero γ τ)]
    rw [show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by norm_num, Complex.cpow_neg_one]

/-- Nonvanishing of `Derivative.etaHalfWeightFactor γ τ` on `ℍ`. -/
theorem etaHalfWeightFactor_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    etaHalfWeightFactor γ τ ≠ 0 := by
  intro h0
  have hsq := etaHalfWeightFactor_sq γ τ
  rw [h0, zero_pow two_ne_zero] at hsq
  exact inv_ne_zero (denom_ne_zero γ τ) hsq.symm

/-- Weight-`-1/2` differential equation:
`D (etaHalfWeightFactor γ)` equals
`(-(1 / 2 : ℂ)) • (slAutomorphicDefect γ * etaHalfWeightFactor γ)`. -/
theorem normalizedDerivOfComplex_etaHalfWeightFactor (γ : SL(2, ℤ)) :
    D (etaHalfWeightFactor γ) =
      (-(1 / 2 : ℂ)) • (slAutomorphicDefect γ * etaHalfWeightFactor γ) := by
  ext τ
  simp only [normalizedDerivOfComplex, (hasDerivAt_etaHalfWeightFactor γ τ).deriv,
    Pi.smul_apply, Pi.mul_apply, smul_eq_mul, slAutomorphicDefect_apply]
  ring

/-- The canonical $24$-th root of unity multiplier `ν(γ)` satisfying
`η(γ • τ)⁻¹ = ν(γ) * etaHalfWeightFactor γ τ * η(τ)⁻¹`. -/
def etaInvMultiplier (γ : SL(2, ℤ)) : ℂ :=
  (η ((γ • UpperHalfPlane.I : ℍ) : ℂ))⁻¹ /
    (etaHalfWeightFactor γ UpperHalfPlane.I * (η UpperHalfPlane.I)⁻¹)

/-- Function-level defining formula for `Derivative.etaInvMultiplier`. -/
theorem etaInvMultiplier_def (γ : SL(2, ℤ)) :
    etaInvMultiplier γ =
      (η ((γ • UpperHalfPlane.I : ℍ) : ℂ))⁻¹ /
        (etaHalfWeightFactor γ UpperHalfPlane.I * (η UpperHalfPlane.I)⁻¹) := by
  rw [etaInvMultiplier]

private lemma etaInvQuot_pow_24 (γ : SL(2, ℤ)) (τ : ℍ) :
    ((η ((γ • τ : ℍ) : ℂ))⁻¹ /
      (etaHalfWeightFactor γ τ * (η τ)⁻¹)) ^ 24 = 1 := by
  have hs24 : etaHalfWeightFactor γ τ ^ 24 = (denom γ τ ^ 12)⁻¹ := by
    rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, etaHalfWeightFactor_sq, inv_pow]
  rw [div_pow, mul_pow, hs24, inv_pow, inv_pow, eta_pow_24_SL γ τ, mul_inv]
  field_simp [denom_ne_zero γ τ, eta_ne_zero τ.coe_im_pos]

/-- `etaInvMultiplier γ` is a $24$-th root of unity: `etaInvMultiplier γ ^ 24 = 1`. -/
theorem etaInvMultiplier_pow_24 (γ : SL(2, ℤ)) : etaInvMultiplier γ ^ 24 = 1 :=
  etaInvQuot_pow_24 γ UpperHalfPlane.I

/-- Pointwise half-weight transformation law for `η(τ)⁻¹`:
`η(γ • τ)⁻¹ = etaInvMultiplier γ * etaHalfWeightFactor γ τ * η(τ)⁻¹`. -/
theorem inv_eta_SL_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (η ((γ • τ : ℍ) : ℂ))⁻¹ =
      etaInvMultiplier γ * etaHalfWeightFactor γ τ * (η τ)⁻¹ := by
  let Q : ℍ → ℂ := fun u ↦
    (η ((γ • u : ℍ) : ℂ))⁻¹ / (etaHalfWeightFactor γ u * (η u)⁻¹)
  have hQ_mdiff : MDiff Q :=
    (inv_eta_mdifferentiable.comp (mdifferentiable_SL_smul γ)).div
      ((etaHalfWeightFactor_mdifferentiable γ).mul inv_eta_mdifferentiable)
      fun u ↦ mul_ne_zero (etaHalfWeightFactor_ne_zero γ u) (inv_ne_zero (eta_ne_zero u.coe_im_pos))
  have hQ_diff : DifferentiableOn ℂ (Q ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hQ_mdiff
  have hderiv0 : ∀ z ∈ upperHalfPlaneSet, deriv (Q ∘ ofComplex) z = 0 := by
    intro z hz
    let u : ℍ := ⟨z, hz⟩
    have hQu : HasDerivAt (Q ∘ ofComplex) (deriv (Q ∘ ofComplex) z) z :=
      ((hQ_diff z hz).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    have hpow_const :
        (fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[𝓝 z] fun w : ℂ ↦ (Q ∘ ofComplex) w ^ 24 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hw, Q] using
        (etaInvQuot_pow_24 γ ⟨w, hw⟩).symm
    have h0 := ((hQu.pow 24).congr_of_eventuallyEq hpow_const).deriv
    rw [deriv_const] at h0
    have hQne : Q u ≠ 0 := fun hq0 ↦ by
      have h1 := etaInvQuot_pow_24 γ u; change Q u ^ 24 = 1 at h1
      rw [hq0, zero_pow (by norm_num)] at h1; exact zero_ne_one h1
    have h24ne : (24 : ℂ) * ((Q ∘ ofComplex) z) ^ 23 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 23 (by
        simpa only [u, Function.comp_apply, ofComplex_apply_of_im_pos hz] using hQne))
    exact (mul_eq_zero.mp h0.symm).resolve_left h24ne
  have hconst := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (Convex.isPreconnected
        (convex_halfSpace_im_gt 0)) hQ_diff hderiv0 τ.coe_im_pos UpperHalfPlane.I.coe_im_pos
  have hQeq : Q τ = etaInvMultiplier γ := by
    simpa only [Q, etaInvMultiplier, Function.comp_apply, ofComplex_apply_of_im_pos τ.coe_im_pos,
      ofComplex_apply_of_im_pos UpperHalfPlane.I.coe_im_pos] using hconst
  have hden0 : etaHalfWeightFactor γ τ * (η τ)⁻¹ ≠ 0 :=
    mul_ne_zero (etaHalfWeightFactor_ne_zero γ τ) (inv_ne_zero (eta_ne_zero τ.coe_im_pos))
  dsimp only [Q] at hQeq
  rw [← hQeq, mul_assoc, div_mul_cancel₀ _ hden0]

/-- Existence of a $24$-th root of unity `ν` and a holomorphic half-weight factor `s : ℍ → ℂ`
satisfying `s τ ^ 2 = (denom γ τ)⁻¹`,
`D s = (-(1 / 2 : ℂ)) • (slAutomorphicDefect γ * s)`, and
`(η ((γ • τ : ℍ) : ℂ))⁻¹ = ν * s τ * (η τ)⁻¹` for every `γ : SL(2, ℤ)`. -/
theorem exists_eta_inv_halfWeight_factor (γ : SL(2, ℤ)) :
    ∃ (ν : ℂ) (s : ℍ → ℂ),
      ν ^ 24 = 1 ∧ MDiff s ∧ (∀ τ : ℍ, s τ ^ 2 = (denom γ τ)⁻¹) ∧
      D s = (-(1 / 2 : ℂ)) • (slAutomorphicDefect γ * s) ∧
      (∀ τ : ℍ, (η ((γ • τ : ℍ) : ℂ))⁻¹ = ν * s τ * (η τ)⁻¹) :=
  ⟨etaInvMultiplier γ, etaHalfWeightFactor γ, etaInvMultiplier_pow_24 γ,
    etaHalfWeightFactor_mdifferentiable γ, etaHalfWeightFactor_sq γ,
    normalizedDerivOfComplex_etaHalfWeightFactor γ, inv_eta_SL_smul γ⟩

private lemma normalizedDerivOfComplex_eta_s (γ : SL(2, ℤ)) :
    D (fun u : ℍ ↦ etaInvMultiplier γ * etaHalfWeightFactor γ u) =
      (-(1 / 2 : ℂ)) • (slAutomorphicDefect γ *
        fun u : ℍ ↦ etaInvMultiplier γ * etaHalfWeightFactor γ u) := by
  rw [show (fun u : ℍ ↦ etaInvMultiplier γ * etaHalfWeightFactor γ u) =
    etaInvMultiplier γ • etaHalfWeightFactor γ from rfl,
    normalizedDerivOfComplex_smul _ _ (etaHalfWeightFactor_mdifferentiable γ),
    normalizedDerivOfComplex_etaHalfWeightFactor]
  ext u; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

/-- **Zagier's iterated derivative formula for `η(τ)⁻¹`** (in `(cτ + d)^(m + r)` form):
for every `γ : SL(2, ℤ)`, `m : ℕ`, and `τ : ℍ`,
`D^[m] (fun u ↦ (η u)⁻¹) (γ • τ)` equals
`etaInvMultiplier γ * etaHalfWeightFactor γ τ * ∑ r ∈ range (m + 1), C(m, r) *
(-1/2 + r)_{m - r} * (2πi)^{-(m - r)} * c^{m - r} * (cτ + d)^{m + r} *
D^[r] (fun u ↦ (η u)⁻¹) τ`. -/
theorem iterate_normalizedDerivOfComplex_inv_eta_SL (γ : SL(2, ℤ)) (m : ℕ) (τ : ℍ) :
    (D^[m] (fun u : ℍ ↦ (η u)⁻¹)) (γ • τ) =
      etaInvMultiplier γ * etaHalfWeightFactor γ τ * ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (-(1 / 2 : ℂ) + r) *
          (2 * π * I) ^ (-(m - r : ℤ)) * (γ 1 0 : ℂ) ^ (m - r) *
          denom γ τ ^ (m + r) * (D^[r] (fun u : ℍ ↦ (η u)⁻¹)) τ :=
  iterate_normalizedDerivOfComplex_SL_comp inv_eta_mdifferentiable
    (mdifferentiable_const.mul (etaHalfWeightFactor_mdifferentiable γ)) γ (-(1 / 2 : ℂ))
    (normalizedDerivOfComplex_eta_s γ) (inv_eta_SL_smul γ) m τ

/-- **Zagier's iterated derivative formula for `η(τ)⁻¹`** (slash-defect variant):
for every `γ : SL(2, ℤ)`, `m : ℕ`, and `τ : ℍ`,
`denom γ τ ^ (-(2 * m : ℤ)) * D^[m] (fun u ↦ (η u)⁻¹) (γ • τ)` equals
`etaInvMultiplier γ * etaHalfWeightFactor γ τ * ∑ r ∈ range (m + 1), C(m, r) *
(-1/2 + r)_{m - r} * Λ_γ(τ)^{m - r} * D^[r] (fun u ↦ (η u)⁻¹) τ`. -/
theorem iterate_normalizedDerivOfComplex_inv_eta_SL_defect (γ : SL(2, ℤ)) (m : ℕ) (τ : ℍ) :
    denom γ τ ^ (-(2 * m : ℤ)) * (D^[m] (fun u : ℍ ↦ (η u)⁻¹)) (γ • τ) =
      etaInvMultiplier γ * etaHalfWeightFactor γ τ * ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * (ascPochhammer ℂ (m - r)).eval (-(1 / 2 : ℂ) + r) *
          slAutomorphicDefect γ τ ^ (m - r) * (D^[r] (fun u : ℍ ↦ (η u)⁻¹)) τ :=
  iterate_normalizedDerivOfComplex_SL_comp_defect inv_eta_mdifferentiable
    (mdifferentiable_const.mul (etaHalfWeightFactor_mdifferentiable γ)) γ (-(1 / 2 : ℂ))
    (normalizedDerivOfComplex_eta_s γ) (inv_eta_SL_smul γ) m τ

/-- Combined `24 ∣ l` cancellation lemma: if `1 ≤ l`, `24 ∣ l`, `ν ^ 24 = 1`,
`s τ ^ 2 = (denom γ τ)⁻¹`, and
`(η ((γ • τ : ℍ) : ℂ))⁻¹ = ν * s τ * (η τ)⁻¹`, then
`((η ((γ • τ : ℍ) : ℂ))⁻¹) ^ (l - 1) * (ν * s τ) =
denom γ τ ^ (-(l / 2 : ℤ)) * (η τ)⁻¹ ^ (l - 1)`. -/
theorem inv_eta_pow_sub_one_mul_halfWeight_eq {γ : SL(2, ℤ)} {ν : ℂ} {s : ℍ → ℂ}
    (hν : ν ^ 24 = 1) (hs : ∀ τ : ℍ, s τ ^ 2 = (denom γ τ)⁻¹)
    (hη : ∀ τ : ℍ, (η ((γ • τ : ℍ) : ℂ))⁻¹ = ν * s τ * (η τ)⁻¹)
    {l : ℕ} (hl1 : 1 ≤ l) (hl24 : 24 ∣ l) (τ : ℍ) :
    ((η ((γ • τ : ℍ) : ℂ))⁻¹) ^ (l - 1) * (ν * s τ) =
      denom γ τ ^ (-(l / 2 : ℤ)) * (η τ)⁻¹ ^ (l - 1) := by
  obtain ⟨q, rfl⟩ := hl24
  have hl_eq : 24 * q - 1 + 1 = 24 * q := Nat.sub_add_cancel hl1
  have hν_pow : ν ^ (24 * q) = 1 := by rw [pow_mul, hν, one_pow]
  have hs_pow : s τ ^ (24 * q) = denom γ τ ^ (-(((24 * q : ℕ) : ℤ) / 2)) := by
    rw [show 24 * q = 2 * (12 * q) by ring, pow_mul, hs τ, inv_pow,
      ← zpow_natCast (denom γ τ) (12 * q), ← zpow_neg]
    congr 1; push_cast; omega
  rw [hη τ, mul_pow, mul_right_comm _ _ (ν * s τ), ← pow_succ (ν * s τ), hl_eq, mul_pow,
    hν_pow, one_mul, hs_pow]

/-- Non-vacuity witness on `ℍ`: at `γ = ModularGroup.S` and `τ = UpperHalfPlane.I`,
`etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I ^ 2 = -I` (in particular nonzero), and
`inv_eta_SL_smul ModularGroup.S UpperHalfPlane.I` holds with `(η UpperHalfPlane.I)⁻¹ ≠ 0`. -/
theorem etaHalfWeightFactor_sq_S_I_nonvacuous :
    etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I ^ 2 = -I ∧
      etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I ≠ 0 ∧
      (η ((ModularGroup.S • UpperHalfPlane.I : ℍ) : ℂ))⁻¹ =
        etaInvMultiplier ModularGroup.S * etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I *
          (η UpperHalfPlane.I)⁻¹ ∧
      (η UpperHalfPlane.I)⁻¹ ≠ 0 := by
  refine ⟨?_, etaHalfWeightFactor_ne_zero ModularGroup.S UpperHalfPlane.I,
    inv_eta_SL_smul ModularGroup.S UpperHalfPlane.I,
    inv_ne_zero (eta_ne_zero UpperHalfPlane.I.coe_im_pos)⟩
  rw [etaHalfWeightFactor_sq, denom_eq_linear]
  simp [ModularGroup.S]

end Derivative

end
