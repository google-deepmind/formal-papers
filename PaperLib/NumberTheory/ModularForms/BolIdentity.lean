module

public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Basic

import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Iterated Normalized Derivatives and Bol's Identity

This module develops the differential and automorphic calculus of the normalized holomorphic
derivative $D f(\tau) = (2\pi i)^{-1} f'(\tau)$ on the Poincaré upper half-plane $\mathbb{H}$,
establishing the general rising-Pochhammer slash transformation of $D^n$ for arbitrary integer
weight $w \in \mathbb{Z}$, Bol's intertwining identity from weight $-k$ to weight $k + 2$
($k \in \mathbb{N}$), cusp-form lifting for subgroups of $\mathrm{SL}_2(\mathbb{Z})$, and the
annihilation of Eichler period defects, following.

## Main declarations

- `Derivative.slashConnection`: the normalized automorphic connection factor
  $\Lambda_g(\tau) = (2\pi i)^{-1} c / (c\tau + d)$ attached to $g \in \mathrm{GL}_2(\mathbb{R})$,
  together with `Derivative.normalizedDerivOfComplex_slashConnection`,
  `Derivative.normalizedDerivOfComplex_slashConnection_pow`, and
  `Derivative.isZeroAtImInfty_slashConnection`
- `Derivative.iterate_normalizedDerivOfComplex_mdifferentiable`,
  `Derivative.iterate_normalizedDerivOfComplex_mul`,
  `Derivative.isBoundedAtImInfty_iterate_normalizedDerivOfComplex`,
  `Derivative.isZeroAtImInfty_iterate_normalizedDerivOfComplex`: holomorphy, Leibniz expansion,
  and cusp-at-infinity decay of the iterated normalized derivative $D^n$
- `Derivative.slashDerivCoeff`, `Derivative.slashDerivCoeff_succ_zero`,
  `Derivative.slashDerivCoeff_succ_succ`, `Derivative.slashDerivCoeff_neg_nat_succ_eq_zero`:
  the rising-Pochhammer slash-derivative coefficients $B_{w, n, r} \in \mathbb{Z}$, their
  Pascal–Pochhammer recurrence, and their simultaneous vanishing at $w = -k$, $n = k + 1$,
  $0 \le r \le k$
- `Derivative.iterate_normalizedDerivOfComplex_slash`,
  `Derivative.iterate_normalizedDerivOfComplex_slash_apply`,
  `Derivative.iterate_normalizedDerivOfComplex_SL_slash`,
  `Derivative.iterate_normalizedDerivOfComplex_SL_slash_apply`: exact slash transformation of
  $D^n (F \mid_w g)$ on $\mathrm{GL}_2^+(\mathbb{R})$ and $\mathrm{SL}_2(\mathbb{Z})$
- `Derivative.bol_identity_slash`, `Derivative.bol_identity_moebius`,
  `Derivative.bol_identity_moebius_of_det_eq_one`, `Derivative.bol_identity_SL_slash`,
  `Derivative.bol_identity_slash_invariant`: Bol's identity on $\mathrm{GL}_2^+(\mathbb{R})$
  (slash and Möbius coordinate forms) and $\mathrm{SL}_2(\mathbb{Z})$
- `ModularForm.bolCuspForm`, `ModularForm.bolLinearMap`: the canonical cusp-form lift and
  $\mathbb{C}$-linear Bol operator $M_{-k}(\Gamma) \to S_{k + 2}(\Gamma)$ for
  $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$
- `Derivative.iterate_normalizedDerivOfComplex_eichlerIntegral_periodDefect`: annihilation of
  Eichler period defects $D^{k + 1}((\mathcal{E}_{h, k + 1}(f) \mid_{-k} \sigma) -
  \mathcal{E}_{h', k + 1}(f')) = 0$

## References

* Alex Shvets, *The Domb Apéry-limit and a proof of the Ramanujan Machine conjecture Z2*,
  arXiv:2604.06239 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Polynomial
open scoped Manifold MatrixGroups ModularForm Topology Derivative

namespace Derivative

/-! ### Automorphic Connection Factor -/

/-- The normalized automorphic connection factor
$\Lambda_g(z) = (2\pi i)^{-1} \frac{g_{1, 0}}{g_{1, 0} z + g_{1, 1}}$ attached to the lower row of
$g \in \mathrm{GL}_2(\mathbb{R})$ on the upper half-plane $\mathbb{H}$. -/
def slashConnection (g : GL (Fin 2) ℝ) (z : ℍ) : ℂ :=
  (2 * π * I)⁻¹ * ((g 1 0 : ℂ) / denom g z)

/-- Function-level defining formula for `Derivative.slashConnection`. -/
theorem slashConnection_def (g : GL (Fin 2) ℝ) :
    slashConnection g = fun z : ℍ ↦ (2 * π * I)⁻¹ * ((g 1 0 : ℂ) / denom g z) := by
  rfl

/-- Pointwise evaluation of `Derivative.slashConnection`. -/
@[simp, grind =]
theorem slashConnection_apply (g : GL (Fin 2) ℝ) (z : ℍ) :
    slashConnection g z = (2 * π * I)⁻¹ * ((g 1 0 : ℂ) / denom g z) := by
  rfl

/-- The automorphic connection factor `slashConnection g` is holomorphic on `ℍ` for every
`g : GL (Fin 2) ℝ`. -/
theorem slashConnection_mdifferentiable (g : GL (Fin 2) ℝ) : MDiff (slashConnection g) := by
  have h : slashConnection g = fun z : ℍ ↦ ((2 * π * I)⁻¹ * (g 1 0 : ℂ)) * (denom g z)⁻¹ := by
    ext z; simp [slashConnection, div_eq_mul_inv, mul_assoc]
  exact h ▸ mdifferentiable_const.mul (mdifferentiable_inv_denom g)

/-- The normalized derivative of `slashConnection g` satisfies the Riccati relation
`D (slashConnection g) = -slashConnection g ^ 2`. -/
theorem normalizedDerivOfComplex_slashConnection (g : GL (Fin 2) ℝ) :
    D (slashConnection g) = -slashConnection g ^ 2 := by
  ext z
  have hz : denom g z ≠ 0 := denom_ne_zero g z
  have hcomp : slashConnection g ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ ((2 * π * I)⁻¹ * (g 1 0 : ℂ)) * denom g w ^ (-1 : ℤ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [slashConnection, ofComplex_apply_of_im_pos hw, div_eq_mul_inv, mul_assoc]
  have hd := (hasDerivAt_denom_zpow g (-1) z).const_mul ((2 * π * I)⁻¹ * (g 1 0 : ℂ))
  simp only [normalizedDerivOfComplex, Pi.neg_apply, Pi.pow_apply, hcomp.deriv_eq, hd.deriv]
  rw [show (-1 - 1 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  simp only [slashConnection, Int.cast_neg, Int.cast_one]
  field

/-- For every `g : GL (Fin 2) ℝ` and `m : ℕ`, the normalized derivative of the `m`-th power of
`slashConnection g` is `-(m : ℂ) • slashConnection g ^ (m + 1)`. -/
theorem normalizedDerivOfComplex_slashConnection_pow (g : GL (Fin 2) ℝ) (m : ℕ) :
    D (slashConnection g ^ m) = -(m : ℂ) • slashConnection g ^ (m + 1) := by
  rcases m with _ | m
  · change D (fun _ : ℍ ↦ (1 : ℂ)) = _
    simp
  · rw [normalizedDerivOfComplex_pow _ (m + 1) (slashConnection_mdifferentiable g),
      normalizedDerivOfComplex_slashConnection, Nat.add_sub_cancel]
    ext z
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.natCast_apply]
    push_cast
    ring

/-- For every `g : GL (Fin 2) ℝ`, `slashConnection g` tends to `0` as
$\mathrm{Im}\,z \to \infty$. -/
theorem isZeroAtImInfty_slashConnection (g : GL (Fin 2) ℝ) :
    IsZeroAtImInfty (slashConnection g) := by
  rw [isZeroAtImInfty_iff]
  intro ε hε
  by_cases hc : g 1 0 = 0
  · exact ⟨1, fun z _ ↦ by simp [slashConnection, hc, hε.le]⟩
  · have hc_pos : 0 < |g 1 0| := abs_pos.mpr hc
    refine ⟨(2 * π * ε)⁻¹, fun z hz ↦ ?_⟩
    have him : 0 < z.im := z.im_pos
    have hden_im : |g 1 0| * z.im ≤ ‖denom g z‖ := by
      have h1 := Complex.abs_im_le_norm (denom g z)
      have h2 : (denom g z).im = g 1 0 * z.im := by simp [denom]
      rwa [h2, abs_mul, abs_of_pos him] at h1
    rw [show ‖slashConnection g z‖ = (2 * π)⁻¹ * (|g 1 0| / ‖denom g z‖) by simp [slashConnection]]
    calc (2 * π)⁻¹ * (|g 1 0| / ‖denom g z‖)
        ≤ (2 * π)⁻¹ * (|g 1 0| / (|g 1 0| * z.im)) := by gcongr
      _ = (2 * π * z.im)⁻¹ := by field_simp [hc_pos.ne', Real.pi_pos.ne', him.ne']
      _ ≤ ε := by
          rw [inv_le_iff_one_le_mul₀' (by positivity)]
          linarith [(inv_le_iff_one_le_mul₀' (by positivity)).mp hz]

/-- For every `g : GL (Fin 2) ℝ`, `slashConnection g` is bounded at $i\infty$. -/
theorem isBoundedAtImInfty_slashConnection (g : GL (Fin 2) ℝ) :
    IsBoundedAtImInfty (slashConnection g) :=
  (isZeroAtImInfty_slashConnection g).isBoundedAtImInfty

/-- First-order slash transformation of `D` on `GL (Fin 2) ℝ` (`0 < det g`) expressed via
`slashConnection g`. -/
theorem normalizedDerivOfComplex_slash_eq_slashConnection {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) :
    D (F ∣[k] g) = (g.val.det : ℂ)⁻¹ • (D F ∣[k + 2] g) -
      (k : ℂ) • (slashConnection g * (F ∣[k] g)) := by
  rw [normalizedDerivOfComplex_slash hF hg]
  ext z
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, slashConnection_apply]
  ring

/-- First-order slash transformation of `D` on `SL(2, ℤ)` expressed via `slashConnection γ`. -/
theorem normalizedDerivOfComplex_SL_slash_eq_slashConnection {k : ℤ} {F : ℍ → ℂ} (hF : MDiff F)
    (γ : SL(2, ℤ)) :
    D (F ∣[k] γ) = (D F ∣[k + 2] γ) -
      (k : ℂ) • (slashConnection (γ : GL (Fin 2) ℝ) * (F ∣[k] γ)) := by
  rw [normalizedDerivOfComplex_SL_slash hF]
  ext z
  have h10 : (((γ : GL (Fin 2) ℝ) 1 0 : ℝ) : ℂ) = (γ 1 0 : ℂ) := by simp
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, slashConnection_apply, h10]
  ring

/-! ### Iterated Normalized Derivative -/

private lemma mdifferentiable_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDiff (F i)) : MDiff (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact mdifferentiable_const
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma normalizedDerivOfComplex_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDiff (F i)) : D (∑ i ∈ s, F i) = ∑ i ∈ s, D (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact normalizedDerivOfComplex_const 0
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, MDiff (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      normalizedDerivOfComplex_add _ _ (hF a (Finset.mem_insert_self a t))
        (mdifferentiable_finset_sum t F ht), ih ht]

/-- Base step $D^0 F = F$ for the iterated normalized derivative. -/
theorem iterate_normalizedDerivOfComplex_zero_left (F : ℍ → ℂ) : D^[0] F = F := rfl

/-- Recursive step $D^{n + 1} F = D (D^n F)$ for the iterated normalized derivative. -/
theorem iterate_normalizedDerivOfComplex_succ (n : ℕ) (F : ℍ → ℂ) : D^[n + 1] F = D (D^[n] F) :=
  Function.iterate_succ_apply' D n F

/-- If `F : ℍ → ℂ` is holomorphic on `ℍ`, then `D^[n] F` is holomorphic on `ℍ` for every
`n : ℕ`. -/
theorem iterate_normalizedDerivOfComplex_mdifferentiable {F : ℍ → ℂ} (hF : MDiff F) (n : ℕ) :
    MDiff (D^[n] F) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact normalizedDerivOfComplex_mdifferentiable ih

/-- Additivity of the iterated normalized derivative `D^[n]` on holomorphic functions. -/
theorem iterate_normalizedDerivOfComplex_add {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (n : ℕ) :
    D^[n] (F + G) = D^[n] F + D^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, normalizedDerivOfComplex_add _ _
        (iterate_normalizedDerivOfComplex_mdifferentiable hF n)
        (iterate_normalizedDerivOfComplex_mdifferentiable hG n)]

/-- Subtraction compatibility of the iterated normalized derivative `D^[n]` on holomorphic
functions. -/
theorem iterate_normalizedDerivOfComplex_sub {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (n : ℕ) :
    D^[n] (F - G) = D^[n] F - D^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, normalizedDerivOfComplex_sub _ _
        (iterate_normalizedDerivOfComplex_mdifferentiable hF n)
        (iterate_normalizedDerivOfComplex_mdifferentiable hG n)]

/-- Complex scalar homogeneity of the iterated normalized derivative `D^[n]` on holomorphic
functions. -/
theorem iterate_normalizedDerivOfComplex_smul (c : ℂ) {F : ℍ → ℂ} (hF : MDiff F) (n : ℕ) :
    D^[n] (c • F) = c • D^[n] F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      normalizedDerivOfComplex_smul c _ (iterate_normalizedDerivOfComplex_mdifferentiable hF n)]

/-- Negation compatibility of the iterated normalized derivative `D^[n]` on holomorphic
functions. -/
theorem iterate_normalizedDerivOfComplex_neg {F : ℍ → ℂ} (hF : MDiff F) (n : ℕ) :
    D^[n] (-F) = -D^[n] F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      normalizedDerivOfComplex_neg _ (iterate_normalizedDerivOfComplex_mdifferentiable hF n)]

/-- Any constant function on `ℍ` is annihilated by `D^[n]` for `1 ≤ n`. -/
theorem iterate_normalizedDerivOfComplex_const (c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    D^[n] (fun _ : ℍ ↦ c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact normalizedDerivOfComplex_const c
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (Nat.succ_pos m)]
    exact normalizedDerivOfComplex_const 0

/-- The zero function on `ℍ` is fixed at `0` by `D^[n]` for all `n : ℕ`. -/
@[simp, grind =]
theorem iterate_normalizedDerivOfComplex_zero (n : ℕ) : D^[n] (0 : ℍ → ℂ) = 0 := by
  rcases n with _ | n
  · rfl
  · exact iterate_normalizedDerivOfComplex_const 0 (Nat.succ_pos n)

/-- Finite-sum linearity of the iterated normalized derivative `D^[n]` on holomorphic summands. -/
theorem iterate_normalizedDerivOfComplex_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, MDiff (F i)) (n : ℕ) :
    D^[n] (∑ i ∈ s, F i) = ∑ i ∈ s, D^[n] (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, MDiff (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      iterate_normalizedDerivOfComplex_add (hF a (Finset.mem_insert_self a t))
        (mdifferentiable_finset_sum t F ht) n, ih ht]

/-- If `F` is holomorphic on `ℍ` and bounded at $i\infty$, then `D^[n] F` is bounded at $i\infty$
for every `n : ℕ`. -/
theorem isBoundedAtImInfty_iterate_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) (n : ℕ) : IsBoundedAtImInfty (D^[n] F) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isBoundedAtImInfty_normalizedDerivOfComplex
      (iterate_normalizedDerivOfComplex_mdifferentiable hF n) ih

/-- If `F` is holomorphic on `ℍ` and bounded at $i\infty$, then `D^[n] F` tends to `0` at $i\infty$
whenever `1 ≤ n`. -/
theorem isZeroAtImInfty_iterate_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) {n : ℕ} (hn : 1 ≤ n) : IsZeroAtImInfty (D^[n] F) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']
  exact isZeroAtImInfty_normalizedDerivOfComplex
    (iterate_normalizedDerivOfComplex_mdifferentiable hF m)
    (isBoundedAtImInfty_iterate_normalizedDerivOfComplex hF hb m)

private lemma sum_range_succ_add_sum_range_succ {α : Type*} [AddCommGroup α] (n : ℕ)
    (u v w : ℕ → α) (h0 : w 0 = v 0) (hn : w (n + 1) = u n)
    (hmid : ∀ x ∈ Finset.range n, u x + v (x + 1) = w (x + 1)) :
    (∑ r ∈ Finset.range (n + 1), (u r + v r)) = ∑ r ∈ Finset.range (n + 2), w r := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ u n, Finset.sum_range_succ' v n]
  conv_rhs => rw [Finset.sum_range_succ' w (n + 1), Finset.sum_range_succ (fun k ↦ w (k + 1)) n]
  have hsum : ∑ x ∈ Finset.range n, u x + ∑ x ∈ Finset.range n, v (x + 1) =
      ∑ x ∈ Finset.range n, w (x + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hmid
  rw [h0, hn, ← hsum]
  abel

/-- Leibniz rule for the iterated normalized derivative `D^[n]` on products of holomorphic
functions on `ℍ`. -/
theorem iterate_normalizedDerivOfComplex_mul {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G) (n : ℕ) :
    D^[n] (F * G) =
      ∑ r ∈ Finset.range (n + 1), (n.choose r : ℂ) • (D^[r] F * D^[n - r] G) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, normalizedDerivOfComplex_finset_sum]
    · have hstep : ∀ r ∈ Finset.range (n + 1),
          D ((n.choose r : ℂ) • (D^[r] F * D^[n - r] G)) =
            (n.choose r : ℂ) • (D^[r + 1] F * D^[n - r] G) +
              (n.choose r : ℂ) • (D^[r] F * D^[n + 1 - r] G) := by
        intro r hr
        have hsub : n - r + 1 = n + 1 - r := by
          have := Finset.mem_range_succ_iff.mp hr; omega
        rw [normalizedDerivOfComplex_smul _ _
            ((iterate_normalizedDerivOfComplex_mdifferentiable hF r).mul
              (iterate_normalizedDerivOfComplex_mdifferentiable hG (n - r))),
          normalizedDerivOfComplex_mul _ _
            (iterate_normalizedDerivOfComplex_mdifferentiable hF r)
            (iterate_normalizedDerivOfComplex_mdifferentiable hG (n - r)),
          ← Function.iterate_succ_apply' D r F, ← Function.iterate_succ_apply' D (n - r) G,
          Nat.succ_eq_add_one, Nat.succ_eq_add_one, hsub, smul_add]
      rw [Finset.sum_congr rfl hstep]
      exact sum_range_succ_add_sum_range_succ n
        (fun r ↦ (n.choose r : ℂ) • (D^[r + 1] F * D^[n - r] G))
        (fun r ↦ (n.choose r : ℂ) • (D^[r] F * D^[n + 1 - r] G))
        (fun r ↦ ((n + 1).choose r : ℂ) • (D^[r] F * D^[n + 1 - r] G))
        (by simp) (by simp) fun x _ ↦ by
          rw [Nat.add_sub_add_right, ← add_smul, ← Nat.cast_add, ← Nat.choose_succ_succ]
    · intro r _
      exact ((iterate_normalizedDerivOfComplex_mdifferentiable hF r).mul
        (iterate_normalizedDerivOfComplex_mdifferentiable hG (n - r))).const_smul _

/-! ### Rising-Pochhammer Slash-Derivative Coefficients -/

/-- The integral slash-derivative coefficient
$B_{w, n, r} = (-1)^{n - r} \binom{n}{r} (w + r)_{n - r}$ for $0 \le r \le n$, extended by $0$
for $r > n$. -/
def slashDerivCoeff (w : ℤ) (n r : ℕ) : ℤ :=
  if r ≤ n then (-1) ^ (n - r) * (n.choose r : ℤ) * (ascPochhammer ℤ (n - r)).eval (w + r) else 0

/-- Defining formula for `Derivative.slashDerivCoeff`. -/
theorem slashDerivCoeff_def (w : ℤ) (n r : ℕ) :
    slashDerivCoeff w n r =
      if r ≤ n then (-1) ^ (n - r) * (n.choose r : ℤ) * (ascPochhammer ℤ (n - r)).eval (w + r)
      else 0 := by
  rfl

/-- Vanishing of `slashDerivCoeff w n r` above the diagonal (`n < r`). -/
@[simp, grind =]
theorem slashDerivCoeff_of_gt {w : ℤ} {n r : ℕ} (h : n < r) :
    slashDerivCoeff w n r = 0 := by
  simp [slashDerivCoeff, Nat.not_le.mpr h]

/-- Rising-Pochhammer formula for `slashDerivCoeff w n r` when `r ≤ n`. -/
theorem slashDerivCoeff_of_le {w : ℤ} {n r : ℕ} (h : r ≤ n) :
    slashDerivCoeff w n r =
      (-1) ^ (n - r) * (n.choose r : ℤ) * (ascPochhammer ℤ (n - r)).eval (w + r) := by
  simp [slashDerivCoeff, h]

/-- Diagonal normalization $B_{w, n, n} = 1$ for all $w \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem slashDerivCoeff_self (w : ℤ) (n : ℕ) : slashDerivCoeff w n n = 1 := by
  simp [slashDerivCoeff]

/-- At weight $w = 0$, the bottom coefficient $B_{0, n, 0}$ vanishes for every $n \ge 1$. -/
theorem slashDerivCoeff_zero_weight_zero {n : ℕ} (hn : 1 ≤ n) :
    slashDerivCoeff 0 n 0 = 0 := by
  rw [slashDerivCoeff_of_le (Nat.zero_le n)]
  simp [ascPochhammer_ne_zero_eval_zero ℤ (by omega : n ≠ 0)]

/-- Boundary recurrence $B_{w, n + 1, 0} = -(w + n) B_{w, n, 0}$. -/
theorem slashDerivCoeff_succ_zero (w : ℤ) (n : ℕ) :
    slashDerivCoeff w (n + 1) 0 = -(w + n) * slashDerivCoeff w n 0 := by
  simp only [slashDerivCoeff_of_le (Nat.zero_le _), Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_zero, add_zero, ascPochhammer_succ_eval, pow_succ]
  ring

private lemma ascPochhammer_eval_succ_left (m : ℕ) (x : ℤ) :
    (ascPochhammer ℤ (m + 1)).eval x = x * (ascPochhammer ℤ m).eval (x + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

/-- Two-term Pascal–Pochhammer recurrence
$B_{w, n + 1, r + 1} = B_{w, n, r} - (w + n + r + 1) B_{w, n, r + 1}$. -/
theorem slashDerivCoeff_succ_succ (w : ℤ) (n r : ℕ) :
    slashDerivCoeff w (n + 1) (r + 1) =
      slashDerivCoeff w n r - (w + n + r + 1) * slashDerivCoeff w n (r + 1) := by
  rcases lt_trichotomy r n with hrn | rfl | hrn
  · have hle1 : r ≤ n := hrn.le
    rw [slashDerivCoeff_of_le (Nat.succ_le_succ hle1), slashDerivCoeff_of_le hle1,
      slashDerivCoeff_of_le hrn]
    set m := n - (r + 1)
    rw [show n + 1 - (r + 1) = m + 1 by omega, show n - r = m + 1 by omega,
      ascPochhammer_succ_eval, ascPochhammer_eval_succ_left]
    have hchoose : ((n + 1).choose (r + 1) : ℤ) = (n.choose r : ℤ) + (n.choose (r + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ n r
    have hid : ((n : ℤ) - r) * (n.choose r : ℤ) = ((r : ℤ) + 1) * (n.choose (r + 1) : ℤ) := by
      have hcast := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq n r).symm
      push_cast [hle1] at hcast; linarith
    rw [hchoose, show (w + ↑(r + 1) : ℤ) = w + ↑r + 1 by push_cast; ring,
      show (w + ↑r + 1 + ↑m : ℤ) = w + ↑n by omega, pow_succ (-1) m]
    linear_combination -((-1) ^ m * (ascPochhammer ℤ m).eval (w + ↑r + 1)) * hid
  · simp
  · rw [slashDerivCoeff_of_gt (by omega), slashDerivCoeff_of_gt hrn,
      slashDerivCoeff_of_gt (by omega)]; ring

/-- Negative-weight vanishing behind Bol's identity: for every $k \in \mathbb{N}$ and
$0 \le r \le k$, the slash-derivative coefficient $B_{-k, k + 1, r}$ is zero. -/
theorem slashDerivCoeff_neg_nat_succ_eq_zero {k r : ℕ} (hr : r ≤ k) :
    slashDerivCoeff (-(k : ℤ)) (k + 1) r = 0 := by
  rw [slashDerivCoeff_of_le (by omega), show (-(k : ℤ) + r : ℤ) = -((k - r : ℕ) : ℤ) by omega,
    ascPochhammer_eval_neg_natCast_of_lt (by omega : k - r < k + 1 - r), mul_zero]

/-- Diagonal value $B_{-k, k + 1, k + 1} = 1$ complementing
`slashDerivCoeff_neg_nat_succ_eq_zero`. -/
theorem slashDerivCoeff_neg_nat_succ_self (k : ℕ) :
    slashDerivCoeff (-(k : ℤ)) (k + 1) (k + 1) = 1 :=
  slashDerivCoeff_self (-(k : ℤ)) (k + 1)

/-- Sharpness witness for `slashDerivCoeff_neg_nat_succ_eq_zero`: at weight $w = -1$ and derivative
order $n = 1 < k + 1 = 2$, the defect coefficient $B_{-1, 1, 0} = 1$ does not vanish. -/
theorem slashDerivCoeff_neg_one_one_zero : slashDerivCoeff (-1) 1 0 = 1 := by
  simp [slashDerivCoeff]

/-! ### General Slash Transformation of $D^n$ -/

/-- Function-level slash transformation of the `n`-th iterated normalized derivative `D^[n]` on
$\mathrm{GL}_2^+(\mathbb{R})$ for any holomorphic function `F : ℍ → ℂ` and integer weight
`w : ℤ`. -/
theorem iterate_normalizedDerivOfComplex_slash {F : ℍ → ℂ} (hF : MDiff F) (w : ℤ)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (n : ℕ) :
    D^[n] (F ∣[w] g) =
      ∑ r ∈ Finset.range (n + 1),
        ((slashDerivCoeff w n r : ℂ) * (g.val.det : ℂ) ^ (-(r : ℤ))) •
          (slashConnection g ^ (n - r) * ((D^[r] F) ∣[w + 2 * (r : ℤ)] g)) := by
  have hdet0 : (g.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, normalizedDerivOfComplex_finset_sum]
    · have hstep : ∀ r ∈ Finset.range (n + 1),
          D (((slashDerivCoeff w n r : ℂ) * (g.val.det : ℂ) ^ (-(r : ℤ))) •
              (slashConnection g ^ (n - r) * ((D^[r] F) ∣[w + 2 * (r : ℤ)] g))) =
            ((slashDerivCoeff w n r : ℂ) * (g.val.det : ℂ) ^ (-((r + 1 : ℕ) : ℤ))) •
              (slashConnection g ^ (n - r) * ((D^[r + 1] F) ∣[w + 2 * ((r + 1 : ℕ) : ℤ)] g)) +
            (((-(w + (n : ℤ) + (r : ℤ)) * slashDerivCoeff w n r : ℤ) : ℂ) *
                (g.val.det : ℂ) ^ (-(r : ℤ))) •
              (slashConnection g ^ (n + 1 - r) * ((D^[r] F) ∣[w + 2 * (r : ℤ)] g)) := by
        intro r hr
        have hr_le : r ≤ n := Finset.mem_range_succ_iff.mp hr
        have hsub : n - r + 1 = n + 1 - r := by omega
        have hDr := iterate_normalizedDerivOfComplex_mdifferentiable hF r
        have hslash : MDiff ((D^[r] F) ∣[w + 2 * (r : ℤ)] g) := hDr.slash _ g
        have hconn : MDiff (slashConnection g ^ (n - r)) :=
          (slashConnection_mdifferentiable g).pow (n - r)
        rw [normalizedDerivOfComplex_smul _ _ (hconn.mul hslash),
          normalizedDerivOfComplex_mul _ _ hconn hslash,
          normalizedDerivOfComplex_slashConnection_pow g (n - r),
          normalizedDerivOfComplex_slash_eq_slashConnection hDr hg,
          hsub, ← Function.iterate_succ_apply' D r F,
          show w + 2 * (r : ℤ) + 2 = w + 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
          show (-((r + 1 : ℕ) : ℤ)) = -(r : ℤ) + (-1 : ℤ) by push_cast; ring,
          zpow_add₀ hdet0, zpow_neg_one]
        ext z
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
          smul_eq_mul]
        rw [show slashConnection g z ^ (n + 1 - r) =
          slashConnection g z ^ (n - r) * slashConnection g z by rw [← pow_succ, hsub]]
        push_cast [hr_le]
        ring
      rw [Finset.sum_congr rfl hstep]
      exact sum_range_succ_add_sum_range_succ n
        (fun r ↦ ((slashDerivCoeff w n r : ℂ) * (g.val.det : ℂ) ^ (-((r + 1 : ℕ) : ℤ))) •
          (slashConnection g ^ (n - r) * ((D^[r + 1] F) ∣[w + 2 * ((r + 1 : ℕ) : ℤ)] g)))
        (fun r ↦ (((-(w + (n : ℤ) + (r : ℤ)) * slashDerivCoeff w n r : ℤ) : ℂ) *
            (g.val.det : ℂ) ^ (-(r : ℤ))) •
          (slashConnection g ^ (n + 1 - r) * ((D^[r] F) ∣[w + 2 * (r : ℤ)] g)))
        (fun r ↦ ((slashDerivCoeff w (n + 1) r : ℂ) * (g.val.det : ℂ) ^ (-(r : ℤ))) •
          (slashConnection g ^ (n + 1 - r) * ((D^[r] F) ∣[w + 2 * (r : ℤ)] g)))
        (by simp [slashDerivCoeff_succ_zero])
        (by simp)
        fun x _ ↦ by
          rw [Nat.add_sub_add_right, slashDerivCoeff_succ_succ]
          ext z
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
    · intro r _
      exact (((slashConnection_mdifferentiable g).pow (n - r)).mul
        ((iterate_normalizedDerivOfComplex_mdifferentiable hF r).slash _ g)).const_smul _

/-- Pointwise slash transformation of the `n`-th iterated normalized derivative `D^[n]` on
$\mathrm{GL}_2^+(\mathbb{R})$. -/
theorem iterate_normalizedDerivOfComplex_slash_apply {F : ℍ → ℂ} (hF : MDiff F) (w : ℤ)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (n : ℕ) (z : ℍ) :
    D^[n] (F ∣[w] g) z =
      ∑ r ∈ Finset.range (n + 1),
        (slashDerivCoeff w n r : ℂ) * (g.val.det : ℂ) ^ (-(r : ℤ)) *
          slashConnection g z ^ (n - r) * ((D^[r] F) ∣[w + 2 * (r : ℤ)] g) z := by
  rw [iterate_normalizedDerivOfComplex_slash hF w hg n, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- Function-level slash transformation of `D^[n]` under `γ : SL(2, ℤ)`. -/
theorem iterate_normalizedDerivOfComplex_SL_slash {F : ℍ → ℂ} (hF : MDiff F) (w : ℤ)
    (γ : SL(2, ℤ)) (n : ℕ) :
    D^[n] (F ∣[w] γ) =
      ∑ r ∈ Finset.range (n + 1),
        (slashDerivCoeff w n r : ℂ) •
          (slashConnection (γ : GL (Fin 2) ℝ) ^ (n - r) * ((D^[r] F) ∣[w + 2 * (r : ℤ)] γ)) := by
  have hdet : ((γ : GL (Fin 2) ℝ).val.det : ℝ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  rw [ModularForm.SL_slash, iterate_normalizedDerivOfComplex_slash hF w (by linarith) n, hdet]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [ModularForm.SL_slash]

/-- Pointwise slash transformation of `D^[n]` under `γ : SL(2, ℤ)`. -/
theorem iterate_normalizedDerivOfComplex_SL_slash_apply {F : ℍ → ℂ} (hF : MDiff F) (w : ℤ)
    (γ : SL(2, ℤ)) (n : ℕ) (z : ℍ) :
    D^[n] (F ∣[w] γ) z =
      ∑ r ∈ Finset.range (n + 1),
        (slashDerivCoeff w n r : ℂ) * slashConnection (γ : GL (Fin 2) ℝ) z ^ (n - r) *
          ((D^[r] F) ∣[w + 2 * (r : ℤ)] γ) z := by
  rw [iterate_normalizedDerivOfComplex_SL_slash hF w γ n, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-! ### Bol's Identity, Non-Vacuity Witnesses, Cusp-Form Lifting, and Eichler Defects -/

/-- **Bol's identity** on $\mathrm{GL}_2^+(\mathbb{R})$ (slash form): for any holomorphic
`F : ℍ → ℂ`, `k : ℕ`, and `g : GL (Fin 2) ℝ` with `0 < g.val.det`,
`D^[k + 1] (F ∣[-(k : ℤ)] g) =
  (g.val.det : ℂ) ^ (-((k : ℤ) + 1)) • ((D^[k + 1] F) ∣[(k : ℤ) + 2] g)`. -/
theorem bol_identity_slash {F : ℍ → ℂ} (hF : MDiff F) (k : ℕ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.val.det) :
    D^[k + 1] (F ∣[-(k : ℤ)] g) =
      (g.val.det : ℂ) ^ (-((k : ℤ) + 1)) • ((D^[k + 1] F) ∣[(k : ℤ) + 2] g) := by
  rw [iterate_normalizedDerivOfComplex_slash hF (-(k : ℤ)) hg (k + 1), Finset.sum_range_succ]
  have hzero : ∑ r ∈ Finset.range (k + 1),
      ((slashDerivCoeff (-(k : ℤ)) (k + 1) r : ℂ) * (g.val.det : ℂ) ^ (-(r : ℤ))) •
        (slashConnection g ^ (k + 1 - r) * ((D^[r] F) ∣[-(k : ℤ) + 2 * (r : ℤ)] g)) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [slashDerivCoeff_neg_nat_succ_eq_zero (Finset.mem_range_succ_iff.mp hr)]; simp
  rw [hzero, zero_add, slashDerivCoeff_self, Int.cast_one, one_mul, Nat.sub_self, pow_zero,
    one_mul, show (-(k : ℤ) + 2 * ((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 2 by push_cast; ring,
    show (-((k + 1 : ℕ) : ℤ)) = -((k : ℤ) + 1) by push_cast; ring]

/-- Pointwise slash form of Bol's identity on $\mathrm{GL}_2^+(\mathbb{R})$. -/
theorem bol_identity_slash_apply {F : ℍ → ℂ} (hF : MDiff F) (k : ℕ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.val.det) (z : ℍ) :
    D^[k + 1] (F ∣[-(k : ℤ)] g) z =
      (g.val.det : ℂ) ^ (-((k : ℤ) + 1)) * ((D^[k + 1] F) ∣[(k : ℤ) + 2] g) z := by
  rw [bol_identity_slash hF k hg, Pi.smul_apply, smul_eq_mul]

/-- **Bol's identity** in explicit Möbius coordinates on $\mathrm{GL}_2^+(\mathbb{R})$: for any
holomorphic `F : ℍ → ℂ`, `k : ℕ`, `g : GL (Fin 2) ℝ` with `0 < g.val.det`, and `z : ℍ`,
`D^[k + 1] (fun w ↦ denom g w ^ k * F (g • w)) z =
  (g.val.det : ℂ) ^ (k + 1) * denom g z ^ (-((k : ℤ) + 2)) * (D^[k + 1] F) (g • z)`. -/
theorem bol_identity_moebius {F : ℍ → ℂ} (hF : MDiff F) (k : ℕ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.val.det) (z : ℍ) :
    D^[k + 1] (fun w : ℍ ↦ denom g w ^ k * F (g • w)) z =
      (g.val.det : ℂ) ^ (k + 1) * denom g z ^ (-((k : ℤ) + 2)) * (D^[k + 1] F) (g • z) := by
  have hdet_val : g.det.val = g.val.det := Matrix.GeneralLinearGroup.val_det_apply g
  have hdet_pos : 0 < g.det.val := hdet_val ▸ hg
  have hdet0 : (g.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hrel : (fun w : ℍ ↦ denom g w ^ k * F (g • w)) =
      (g.val.det : ℂ) ^ ((k : ℤ) + 1) • (F ∣[-(k : ℤ)] g) := by
    ext w
    rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply, UpperHalfPlane.σ,
      ite_eq_left hdet_pos, ContinuousAlgEquiv.refl_apply, hdet_val, abs_of_pos hg, neg_neg,
      zpow_natCast]
    have hpow : (g.val.det : ℂ) ^ ((k : ℤ) + 1) * (g.val.det : ℂ) ^ (-(k : ℤ) - 1) = 1 := by
      rw [← zpow_add₀ hdet0]; simp [sub_eq_add_neg, add_assoc]
    linear_combination (denom g w ^ k * F (g • w)) * hpow.symm
  rw [hrel, iterate_normalizedDerivOfComplex_smul _ (hF.slash (-(k : ℤ)) g) (k + 1),
    Pi.smul_apply, smul_eq_mul, bol_identity_slash_apply hF k hg z,
    ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet_pos, ContinuousAlgEquiv.refl_apply,
    hdet_val, abs_of_pos hg]
  have hcancel : (g.val.det : ℂ) ^ ((k : ℤ) + 1) * (g.val.det : ℂ) ^ (-((k : ℤ) + 1)) = 1 := by
    rw [← zpow_add₀ hdet0, add_neg_cancel, zpow_zero]
  rw [show (k : ℤ) + 2 - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  linear_combination ((g.val.det : ℂ) ^ (k + 1) * denom g z ^ (-((k : ℤ) + 2)) *
    (D^[k + 1] F) (g • z)) * hcancel

/-- When `g.val.det = 1` (i.e., $g \in \mathrm{SL}_2(\mathbb{R})$), the Möbius-coordinate Bol
identity holds with unit determinant factor. -/
theorem bol_identity_moebius_of_det_eq_one {F : ℍ → ℂ} (hF : MDiff F) (k : ℕ)
    {g : GL (Fin 2) ℝ} (hg : g.val.det = 1) (z : ℍ) :
    D^[k + 1] (fun w : ℍ ↦ denom g w ^ k * F (g • w)) z =
      denom g z ^ (-((k : ℤ) + 2)) * (D^[k + 1] F) (g • z) := by
  simpa [hg] using bol_identity_moebius hF k (by linarith : 0 < g.val.det) z

/-- Exact $\mathrm{SL}_2(\mathbb{Z})$-equivariance of $D^{k + 1}$ from weight $-k$ to weight
$k + 2$. -/
theorem bol_identity_SL_slash {F : ℍ → ℂ} (hF : MDiff F) (k : ℕ) (γ : SL(2, ℤ)) :
    D^[k + 1] (F ∣[-(k : ℤ)] γ) = (D^[k + 1] F) ∣[(k : ℤ) + 2] γ := by
  have hdet : ((γ : GL (Fin 2) ℝ).val.det : ℝ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  rw [ModularForm.SL_slash, bol_identity_slash hF k (by linarith), hdet]
  simp [ModularForm.SL_slash]

/-- Pointwise $\mathrm{SL}_2(\mathbb{Z})$-equivariance of $D^{k + 1}$ from weight $-k$ to weight
$k + 2$. -/
theorem bol_identity_SL_slash_apply {F : ℍ → ℂ} (hF : MDiff F) (k : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    D^[k + 1] (F ∣[-(k : ℤ)] γ) z = ((D^[k + 1] F) ∣[(k : ℤ) + 2] γ) z :=
  congrFun (bol_identity_SL_slash hF k γ) z

/-- Slash-invariance transfer: if a holomorphic function `F` is slash-invariant of weight `-k`
under a subgroup `Γ ≤ 𝒮ℒ`, then `D^[k + 1] F` is slash-invariant of weight `k + 2` under `Γ`. -/
theorem bol_identity_slash_invariant {F : ℍ → ℂ} (hF : MDiff F) {k : ℕ}
    {Γ : Subgroup (GL (Fin 2) ℝ)} (hΓ : Γ ≤ 𝒮ℒ)
    (hinv : ∀ g ∈ Γ, F ∣[-(k : ℤ)] g = F) {g : GL (Fin 2) ℝ} (hg : g ∈ Γ) :
    (D^[k + 1] F) ∣[(k : ℤ) + 2] g = D^[k + 1] F := by
  obtain ⟨γ, rfl⟩ := hΓ hg
  have h1 : (D^[k + 1] F) ∣[(k : ℤ) + 2] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      (D^[k + 1] F) ∣[(k : ℤ) + 2] γ := rfl
  have h2 : F ∣[-(k : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = F ∣[-(k : ℤ)] γ := rfl
  rw [h1, ← bol_identity_SL_slash hF k γ, ← h2, hinv _ hg]

private lemma normalizedDerivOfComplex_coe :
    D (fun z : ℍ ↦ (z : ℂ)) = fun _ ↦ (2 * π * I)⁻¹ := by
  ext z
  have hcomp : (fun w : ℍ ↦ (w : ℂ)) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  simp [normalizedDerivOfComplex, hcomp.deriv_eq]

/-- Non-unit determinant sharpness witness on $\mathrm{GL}_2^+(\mathbb{R})$: at `g = 2 • 1`,
`k = 0`, `F z = z`, and `z = I`, the determinant prefactor `(g.val.det : ℂ) ^ (k + 1)` in
`bol_identity_moebius` cannot be lowered to `(g.val.det : ℂ) ^ k`. -/
theorem bol_identity_moebius_det_pow_k_false :
    ∃ (F : ℍ → ℂ) (k : ℕ) (g : GL (Fin 2) ℝ) (z : ℍ),
      MDiff F ∧ 0 < g.val.det ∧
        D^[k + 1] (fun w : ℍ ↦ denom g w ^ k * F (g • w)) z ≠
          (g.val.det : ℂ) ^ k * denom g z ^ (-((k : ℤ) + 2)) * (D^[k + 1] F) (g • z) := by
  let u : ℝˣ := Units.mk0 2 two_ne_zero
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 2) u
  have hdet : g.val.det = 4 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.det_scalar]
    norm_num [u]
  refine ⟨fun w : ℍ ↦ (w : ℂ), 0, g, UpperHalfPlane.I, mdifferentiable_coe, by linarith, ?_⟩
  have hlhs : (fun w : ℍ ↦ denom g w ^ 0 * ((g • w : ℍ) : ℂ)) = fun w : ℍ ↦ (w : ℂ) := by
    ext w; simp [g]
  have hden : denom g (UpperHalfPlane.I : ℂ) = 2 := by
    simpa [g, u] using UpperHalfPlane.denom_scalar u UpperHalfPlane.I
  rw [Nat.zero_add, Function.iterate_one, hlhs, normalizedDerivOfComplex_coe, pow_zero, one_mul,
    hden, Nat.cast_zero, zero_add]
  intro heq
  have h2piI : (2 * (π : ℂ) * I)⁻¹ ≠ 0 :=
    inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hquarter : (1 : ℂ) = (2 : ℂ) ^ (-2 : ℤ) :=
    mul_right_cancel₀ h2piI (by simpa [mul_comm] using heq)
  norm_num at hquarter

private lemma normalizedDerivOfComplex_coe_pow (m : ℕ) :
    D (fun z : ℍ ↦ (z : ℂ) ^ m) =
      ((m : ℂ) * (2 * π * I)⁻¹) • fun z : ℍ ↦ (z : ℂ) ^ (m - 1) := by
  rcases m with _ | m
  · simp [normalizedDerivOfComplex_const]
  · change D ((fun z : ℍ ↦ (z : ℂ)) ^ (m + 1)) = _
    rw [normalizedDerivOfComplex_pow _ (m + 1) mdifferentiable_coe, normalizedDerivOfComplex_coe,
      Nat.add_sub_cancel]
    ext z
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.natCast_apply]
    push_cast
    ring

/-- Polynomial kernel witness on `ℍ`: for every `m ≤ k`, the monomial `z ↦ (z : ℂ) ^ m` is
annihilated by `D^[k + 1]`. -/
theorem iterate_normalizedDerivOfComplex_coe_pow_eq_zero {k m : ℕ} (hmk : m ≤ k) :
    D^[k + 1] (fun z : ℍ ↦ (z : ℂ) ^ m) = 0 := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmk
    simp
  | succ k ih =>
    rcases m with _ | m
    · exact iterate_normalizedDerivOfComplex_const 1 (Nat.succ_pos (k + 1))
    · have hpow : MDiff (fun z : ℍ ↦ (z : ℂ) ^ m) := mdifferentiable_coe.pow m
      rw [Function.iterate_succ_apply, normalizedDerivOfComplex_coe_pow (m + 1),
        Nat.add_sub_cancel, iterate_normalizedDerivOfComplex_smul _ hpow (k + 1),
        ih (Nat.le_of_succ_le_succ hmk), smul_zero]

private lemma normalizedDerivOfComplex_qParam_one :
    D (fun z : ℍ ↦ Function.Periodic.qParam 1 z) =
      fun z : ℍ ↦ Function.Periodic.qParam 1 z := by
  ext z
  have hcomp : (fun w : ℍ ↦ Function.Periodic.qParam 1 (w : ℂ)) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      Function.Periodic.qParam 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw]
  simp only [normalizedDerivOfComplex, hcomp.deriv_eq, TauCeti.Periodic.deriv_qParam]
  have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  push_cast
  field_simp [h2piI]

/-- Eigenfunction witness on `ℍ`: the `1`-periodic local parameter `z ↦ qParam 1 z = exp(2πiz)` is
fixed by `D^[n]` for every `n : ℕ`. -/
theorem iterate_normalizedDerivOfComplex_qParam_one (n : ℕ) :
    D^[n] (fun z : ℍ ↦ Function.Periodic.qParam 1 z) =
      fun z : ℍ ↦ Function.Periodic.qParam 1 z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, normalizedDerivOfComplex_qParam_one]

/-- Non-tautology witness on `ℍ`: `D^[k + 1]` does not annihilate `z ↦ Function.Periodic.qParam 1 z`
at `UpperHalfPlane.I`. -/
theorem iterate_normalizedDerivOfComplex_qParam_one_apply_I_ne_zero (k : ℕ) :
    D^[k + 1] (fun z : ℍ ↦ Function.Periodic.qParam 1 z) UpperHalfPlane.I ≠ 0 := by
  rw [iterate_normalizedDerivOfComplex_qParam_one]
  exact Function.Periodic.qParam_ne_zero _

/-- **Annihilation of Eichler period defects**: for a cusp form `f` of weight `k + 2` with positive
strict period `h > 0`, any `σ : SL(2, ℤ)`, and any cusp form `f'` of weight `k + 2` with positive
strict period `h' > 0` satisfying `⇑f' = ⇑f ∣[(k : ℤ) + 2] σ`, the `(k + 1)`-fold normalized
derivative `D^[k + 1]` annihilates the Eichler period defect
`(eichlerIntegral h (k + 1) f ∣[-(k : ℤ)] σ) - eichlerIntegral h' (k + 1) f'`. -/
theorem iterate_normalizedDerivOfComplex_eichlerIntegral_periodDefect
    {F F' : Type*} [FunLike F ℍ ℂ] [FunLike F' ℍ ℂ]
    {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℕ}
    [CuspFormClass F Γ ((k : ℤ) + 2)] [CuspFormClass F' Γ' ((k : ℤ) + 2)]
    (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (f' : F') {h' : ℝ} (hh' : 0 < h') (hΓ' : h' ∈ Γ'.strictPeriods)
    (σ : SL(2, ℤ)) (hf' : ⇑f' = ⇑f ∣[(k : ℤ) + 2] σ) :
    D^[k + 1] ((TauCeti.eichlerIntegral h (k + 1) f ∣[-(k : ℤ)] σ) -
      TauCeti.eichlerIntegral h' (k + 1) f') = 0 := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  have : Fact (IsCusp OnePoint.infty Γ') := ⟨Γ'.isCusp_of_mem_strictPeriods hh' hΓ'⟩
  have hEf : MDiff (TauCeti.eichlerIntegral h (k + 1) f) :=
    TauCeti.mdifferentiable_eichlerIntegral hh
      (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) (k + 1)
  have hEf' : MDiff (TauCeti.eichlerIntegral h' (k + 1) f') :=
    TauCeti.mdifferentiable_eichlerIntegral hh'
      (SlashInvariantFormClass.periodic_comp_ofComplex f' hΓ')
      (ModularFormClass.holo f') (ModularFormClass.bdd_at_infty f') (k + 1)
  have hEf_slash : MDiff (TauCeti.eichlerIntegral h (k + 1) f ∣[-(k : ℤ)] σ) := by
    rw [ModularForm.SL_slash]
    exact hEf.slash (-(k : ℤ)) (σ : GL (Fin 2) ℝ)
  rw [iterate_normalizedDerivOfComplex_sub hEf_slash hEf' (k + 1),
    bol_identity_SL_slash hEf k σ,
    TauCeti.CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral f hh hΓ k,
    TauCeti.CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral f' hh' hΓ' k,
    hf', sub_self]

end Derivative

namespace ModularForm

/-- **Bol cusp-form lift**: for any subgroup `Γ ≤ 𝒮ℒ` and modular form `f : ModularForm Γ (-k)`,
`D^[k + 1] f` vanishes at every cusp of `Γ` in weight `k + 2` and defines a bundled cusp form in
`CuspForm Γ (k + 2)`. -/
def bolCuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℕ}
    (hΓ : Γ ≤ 𝒮ℒ) (f : ModularForm Γ (-(k : ℤ))) : CuspForm Γ ((k : ℤ) + 2) where
  toFun := D^[k + 1] f
  slash_action_eq' _ hg :=
    Derivative.bol_identity_slash_invariant (ModularFormClass.holo f) hΓ f.slash_action_eq' hg
  holo' := Derivative.iterate_normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo f)
    (k + 1)
  zero_at_cusps' {c} hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono hΓ)]
    intro γ hγ
    rw [← Derivative.bol_identity_SL_slash (ModularFormClass.holo f) k γ]
    have hhol_slash : MDiff ((f : ℍ → ℂ) ∣[-(k : ℤ)] γ) := by
      rw [ModularForm.SL_slash]
      exact (ModularFormClass.holo f).slash (-(k : ℤ)) (γ : GL (Fin 2) ℝ)
    exact Derivative.isZeroAtImInfty_iterate_normalizedDerivOfComplex hhol_slash
      ((OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)).mp (f.bdd_at_cusps' hc) γ hγ)
      (Nat.succ_pos k)

/-- Underlying function of `ModularForm.bolCuspForm hΓ f` on `ℍ`. -/
@[simp, grind =]
theorem coe_bolCuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℕ}
    (hΓ : Γ ≤ 𝒮ℒ) (f : ModularForm Γ (-(k : ℤ))) :
    ⇑(bolCuspForm hΓ f) = D^[k + 1] f := by
  rfl

/-- Pointwise evaluation of `ModularForm.bolCuspForm hΓ f` on `ℍ`. -/
@[simp, grind =]
theorem bolCuspForm_apply {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℕ}
    (hΓ : Γ ≤ 𝒮ℒ) (f : ModularForm Γ (-(k : ℤ))) (z : ℍ) :
    bolCuspForm hΓ f z = D^[k + 1] f z := by
  rfl

/-- The `ℂ`-linear **Bol operator** `ModularForm Γ (-k) →ₗ[ℂ] CuspForm Γ (k + 2)` sending
`f` to `D^[k + 1] f` for any subgroup `Γ ≤ 𝒮ℒ`. -/
def bolLinearMap {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k : ℕ) (hΓ : Γ ≤ 𝒮ℒ) :
    ModularForm Γ (-(k : ℤ)) →ₗ[ℂ] CuspForm Γ ((k : ℤ) + 2) where
  toFun := bolCuspForm hΓ
  map_add' f g := by
    ext z
    rw [add_apply, bolCuspForm_apply, bolCuspForm_apply, bolCuspForm_apply, FunLike.coe_add,
      Derivative.iterate_normalizedDerivOfComplex_add (ModularFormClass.holo f)
        (ModularFormClass.holo g) (k + 1), Pi.add_apply]
  map_smul' c f := by
    ext z
    rw [smul_apply, bolCuspForm_apply, bolCuspForm_apply, FunLike.coe_smul,
      Derivative.iterate_normalizedDerivOfComplex_smul c (ModularFormClass.holo f) (k + 1),
      RingHom.id_apply, Pi.smul_apply]

/-- Evaluation of `ModularForm.bolLinearMap` as `ModularForm.bolCuspForm`. -/
@[simp, grind =]
theorem bolLinearMap_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k : ℕ) (hΓ : Γ ≤ 𝒮ℒ)
    (f : ModularForm Γ (-(k : ℤ))) :
    bolLinearMap k hΓ f = bolCuspForm hΓ f := by
  rfl

/-- Underlying function of `ModularForm.bolLinearMap k hΓ f` on `ℍ`. -/
theorem coe_bolLinearMap_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (k : ℕ)
    (hΓ : Γ ≤ 𝒮ℒ) (f : ModularForm Γ (-(k : ℤ))) :
    ⇑(bolLinearMap k hΓ f) = D^[k + 1] f := by
  rfl

end ModularForm

end
