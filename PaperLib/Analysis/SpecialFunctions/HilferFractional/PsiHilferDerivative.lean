module

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiRiemannLiouville

import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Higher-Order $\psi$-Hilfer Fractional Derivatives and Kernel Annihilation

Develops higher-order $\psi$-Hilfer fractional derivatives $\mathcal{D}_{a^+}^{\mu, \nu; \psi, n}$
of arbitrary integer ceiling $n \ge 1$, fractional order $\mu \in (n - 1, n)$, and interpolation
type $\nu \in [0, 1]$ with respect to an admissible $C^1$ scale function $\psi : \mathbb{R} \to
\mathbb{R}$ on general real normed spaces $E$ under standard Lean axioms.

A key structural result of this module is that conjugating the $n$-fold iterated scale derivative
$\delta_\psi^n = (\psi'(t)^{-1} \frac{\mathrm{d}}{\mathrm{d}t})^n$ and the order-$n$ $\psi$-Hilfer
derivative to classical derivatives on $(\psi(a), \psi(b))$ requires only $\psi \in C^1([a, b])$
with $\psi' > 0$ (`PsiHilfer.IsPsiScaleOn`), without assuming $\psi \in C^n([a, b])$. Using
two-way $C^1$-diffeomorphism conjugation, we establish exact annihilation of all singular boundary
modes $(\psi(t) - \psi(a))^{\xi_n(\mu, \nu) - k}$ for $1 \le k \le n$.

## Main declarations

- `PsiHilfer.hilferParamOrder`, `PsiHilfer.hilferParamOrder_one`,
  `PsiHilfer.sub_hilferParamOrder`, `PsiHilfer.hilferParamOrder_gt`,
  `PsiHilfer.hilferParamOrder_le`, `PsiHilfer.sub_hilferParamOrder_nonneg`,
  `PsiHilfer.sub_hilferParamOrder_lt_one`: order-$n$ Hilfer composite parameter
  $\xi_n(\mu, \nu) = \mu + \nu(n - \mu)$ and parameter bounds.
- `PsiHilfer.psiDeriv`, `PsiHilfer.iteratedPsiDeriv`,
  `PsiHilfer.psiDeriv_comp_eq_on_Ioo`, `PsiHilfer.iteratedPsiDeriv_comp_eq_on_Ioo`,
  `PsiHilfer.hasDerivAt_psiInvOn_on_Ioo`, `PsiHilfer.tendsto_psiInvOn_nhdsGT`,
  `PsiHilfer.iteratedDeriv_comp_psiInvOn_eq_on_Ioo`: first-order and iterated
  $\psi$-differential operators and two-way $C^1$ chain-rule conjugation.
- `PsiHilfer.psiHilferDerivOrder`, `PsiHilfer.psiHilferDeriv`,
  `PsiHilfer.psiHilferDerivOrder_eq_hilferDerivOrder_on_Ioo`,
  `PsiHilfer.psiHilferDerivOrder_sub_rpow_sub_nat_eq_zero`,
  `PsiHilfer.psiHilferDerivOrder_sub_rpow_eq_zero`,
  `PsiHilfer.psiHilferDerivOrder_sub_rpow_div_gamma_eq_zero`,
  `PsiHilfer.exists_psiHilferDerivOrder_eq_zero_of_ne_zero`: order-$n$ and first-order
  $\psi$-Hilfer fractional derivatives, classical conjugation, and singular kernel annihilation.

## References

* Ashwini D. Mali, Kishor D. Kucche, *Nonlocal Boundary Value Problem for Generalized Hilfer
  Implicit Fractional Differential Equations*, arXiv:2001.08479 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace PsiHilfer

/-! ### 1. Order-$n$ Hilfer Composite Parameter -/

section HilferParamOrder

/-- Order-$n$ Hilfer composite parameter $\xi_n(\mu, \nu) = \mu + \nu(n - \mu)$ interpolating
between $\mu$ (at $\nu = 0$, Riemann–Liouville type) and $n$ (at $\nu = 1$, Caputo type). -/
def hilferParamOrder (n : ℕ) (μ ν : ℝ) : ℝ := μ + ν * ((n : ℝ) - μ)

lemma hilferParamOrder_def (n : ℕ) (μ ν : ℝ) :
    hilferParamOrder n μ ν = μ + ν * ((n : ℝ) - μ) := by rfl

@[simp, grind =] theorem hilferParamOrder_one (μ ν : ℝ) :
    hilferParamOrder 1 μ ν = hilferParam μ ν := by
  rw [hilferParamOrder_def, hilferParam_def, Nat.cast_one]

@[simp, grind =] theorem hilferParamOrder_zero_right (n : ℕ) (μ : ℝ) :
    hilferParamOrder n μ 0 = μ := by simp [hilferParamOrder_def]

@[simp, grind =] theorem hilferParamOrder_one_right (n : ℕ) (μ : ℝ) :
    hilferParamOrder n μ 1 = (n : ℝ) := by rw [hilferParamOrder_def]; ring

/-- Complementary exponent identity $n - \xi_n(\mu, \nu) = (1 - \nu)(n - \mu)$. -/
theorem sub_hilferParamOrder (n : ℕ) (μ ν : ℝ) :
    (n : ℝ) - hilferParamOrder n μ ν = (1 - ν) * ((n : ℝ) - μ) := by
  rw [hilferParamOrder_def]; ring

/-- Lower bound $n - 1 < \xi_n(\mu, \nu)$ when $n - 1 < \mu \le n$ and $\nu \ge 0$. -/
theorem hilferParamOrder_gt {n : ℕ} {μ ν : ℝ}
    (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ ≤ (n : ℝ)) (hν₀ : 0 ≤ ν) :
    (n : ℝ) - 1 < hilferParamOrder n μ ν := by
  rw [hilferParamOrder_def]
  linarith [mul_nonneg hν₀ (sub_nonneg.mpr hμ_hi)]

/-- Positivity $\xi_n(\mu, \nu) > 0$ when $n \ge 1$, $n - 1 < \mu \le n$, and $\nu \ge 0$. -/
theorem hilferParamOrder_pos {n : ℕ} {μ ν : ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ ≤ (n : ℝ)) (hν₀ : 0 ≤ ν) :
    0 < hilferParamOrder n μ ν := by
  linarith [hilferParamOrder_gt hμ_lo hμ_hi hν₀, (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ (n : ℝ))]

/-- Upper bound $\xi_n(\mu, \nu) \le n$ when $\mu \le n$ and $\nu \le 1$. -/
theorem hilferParamOrder_le {n : ℕ} {μ ν : ℝ} (hμ_hi : μ ≤ (n : ℝ)) (hν₁ : ν ≤ 1) :
    hilferParamOrder n μ ν ≤ (n : ℝ) := by
  linarith [sub_hilferParamOrder n μ ν, mul_nonneg (sub_nonneg.mpr hν₁) (sub_nonneg.mpr hμ_hi)]

/-- Strict upper bound $\xi_n(\mu, \nu) < n$ when $\mu < n$ and $\nu < 1$. -/
theorem hilferParamOrder_lt {n : ℕ} {μ ν : ℝ} (hμ_hi : μ < (n : ℝ)) (hν₁ : ν < 1) :
    hilferParamOrder n μ ν < (n : ℝ) := by
  linarith [sub_hilferParamOrder n μ ν, mul_pos (sub_pos.mpr hν₁) (sub_pos.mpr hμ_hi)]

/-- Nonnegativity $0 \le n - \xi_n(\mu, \nu)$ when $\mu \le n$ and $\nu \le 1$. -/
theorem sub_hilferParamOrder_nonneg {n : ℕ} {μ ν : ℝ} (hμ_hi : μ ≤ (n : ℝ)) (hν₁ : ν ≤ 1) :
    0 ≤ (n : ℝ) - hilferParamOrder n μ ν :=
  sub_nonneg.mpr (hilferParamOrder_le hμ_hi hν₁)

/-- Strict positivity $0 < n - \xi_n(\mu, \nu)$ when $\mu < n$ and $\nu < 1$. -/
theorem sub_hilferParamOrder_pos {n : ℕ} {μ ν : ℝ} (hμ_hi : μ < (n : ℝ)) (hν₁ : ν < 1) :
    0 < (n : ℝ) - hilferParamOrder n μ ν :=
  sub_pos.mpr (hilferParamOrder_lt hμ_hi hν₁)

/-- Upper bound $n - \xi_n(\mu, \nu) < 1$ when $n - 1 < \mu \le n$ and $\nu \ge 0$. -/
theorem sub_hilferParamOrder_lt_one {n : ℕ} {μ ν : ℝ}
    (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ ≤ (n : ℝ)) (hν₀ : 0 ≤ ν) :
    (n : ℝ) - hilferParamOrder n μ ν < 1 := by
  linarith [hilferParamOrder_gt hμ_lo hμ_hi hν₀]

end HilferParamOrder

/-! ### 2. Iterated $\psi$-Differential Operators and $C^1$ Conjugation -/

section PsiDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order $\psi$-scale derivative $(\delta_\psi f)(t) = \psi'(t)^{-1} \cdot f'(t)$. -/
noncomputable def psiDeriv (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  (deriv ψ t)⁻¹ • deriv f t

lemma psiDeriv_def (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDeriv ψ f t = (deriv ψ t)⁻¹ • deriv f t := by rfl

/-- Iterated $n$-th order $\psi$-scale derivative $\delta_\psi^n f = (\delta_\psi)^{[n]} f$. -/
noncomputable def iteratedPsiDeriv (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) : ℝ → E :=
  (psiDeriv ψ)^[n] f

lemma iteratedPsiDeriv_def (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv n ψ f = (psiDeriv ψ)^[n] f := by rfl

@[simp] theorem iteratedPsiDeriv_zero (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv 0 ψ f = f := by rfl

theorem iteratedPsiDeriv_succ (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv (n + 1) ψ f = psiDeriv ψ (iteratedPsiDeriv n ψ f) := by
  rw [iteratedPsiDeriv_def, iteratedPsiDeriv_def, Function.iterate_succ_apply']

theorem iteratedPsiDeriv_succ_apply (n : ℕ) (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    iteratedPsiDeriv (n + 1) ψ f t = psiDeriv ψ (iteratedPsiDeriv n ψ f) t :=
  congrFun (iteratedPsiDeriv_succ n ψ f) t

@[simp] theorem iteratedPsiDeriv_one (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv 1 ψ f = psiDeriv ψ f := by
  rw [iteratedPsiDeriv_def, Function.iterate_one]

theorem iteratedPsiDeriv_two (ψ : ℝ → ℝ) (f : ℝ → E) :
    iteratedPsiDeriv 2 ψ f = psiDeriv ψ (psiDeriv ψ f) := by
  rw [iteratedPsiDeriv_succ, iteratedPsiDeriv_one]

@[simp] theorem psiDeriv_zero (ψ : ℝ → ℝ) (t : ℝ) : psiDeriv ψ (0 : ℝ → E) t = 0 := by
  simp [psiDeriv_def]

theorem psiDeriv_const (ψ : ℝ → ℝ) (c : E) (t : ℝ) : psiDeriv ψ (fun _ ↦ c) t = 0 := by
  simp [psiDeriv_def]

theorem psiDeriv_const_smul (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    psiDeriv ψ (c • f) t = c • psiDeriv ψ f t := by
  rw [psiDeriv_def, deriv_const_smul_field, smul_comm, ← psiDeriv_def]

theorem psiDeriv_neg (ψ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    psiDeriv ψ (-f) t = -psiDeriv ψ f t := by
  simpa using psiDeriv_const_smul ψ (-1) f t

theorem psiDeriv_add {ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    psiDeriv ψ (f + g) t = psiDeriv ψ f t + psiDeriv ψ g t := by
  rw [psiDeriv_def, (hf.hasDerivAt.add hg.hasDerivAt).deriv, smul_add, ← psiDeriv_def,
    ← psiDeriv_def]

theorem psiDeriv_congr_of_eventuallyEq {ψ : ℝ → ℝ} {f g : ℝ → E} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    psiDeriv ψ f t = psiDeriv ψ g t := by
  rw [psiDeriv_def, h.deriv_eq, ← psiDeriv_def]

theorem psiDeriv_congr_on_Ioo {a b t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (ht : t ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    psiDeriv ψ f t = psiDeriv ψ g t :=
  psiDeriv_congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) h)

@[simp] theorem psiDeriv_id (f : ℝ → E) : psiDeriv id f = deriv f := by
  ext t; simp [psiDeriv_def]

/-- At the identity scale $\psi = \mathrm{id}$, $\delta_{\mathrm{id}}^n f = f^{(n)}$. -/
@[simp] theorem iteratedPsiDeriv_id (n : ℕ) (f : ℝ → E) :
    iteratedPsiDeriv n id f = iteratedDeriv n f := by
  rw [iteratedPsiDeriv_def, iteratedDeriv_eq_iterate, show psiDeriv (E := E) id = deriv from
    funext psiDeriv_id]

@[simp] theorem iteratedPsiDeriv_zero_fun (n : ℕ) (ψ : ℝ → ℝ) :
    iteratedPsiDeriv n ψ (0 : ℝ → E) = 0 := by
  induction n with
  | zero => rw [iteratedPsiDeriv_zero]
  | succ m ih => rw [iteratedPsiDeriv_succ, ih]; ext t; exact psiDeriv_zero ψ t

/-- Real scalar multiplication commutes with `iteratedPsiDeriv` for every $n \in \mathbb{N}$. -/
theorem iteratedPsiDeriv_const_smul (n : ℕ) (ψ : ℝ → ℝ) (c : ℝ) (f : ℝ → E) :
    iteratedPsiDeriv n ψ (c • f) = c • iteratedPsiDeriv n ψ f := by
  induction n with
  | zero => rw [iteratedPsiDeriv_zero, iteratedPsiDeriv_zero]
  | succ m ih =>
    ext t
    rw [iteratedPsiDeriv_succ_apply, ih, psiDeriv_const_smul, Pi.smul_apply,
      iteratedPsiDeriv_succ_apply]

/-- `iteratedPsiDeriv` at $t \in (a, b)$ depends only on the restriction of $f$ to $(a, b)$. -/
theorem iteratedPsiDeriv_congr_on_Ioo {n : ℕ} {a b t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (ht : t ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    iteratedPsiDeriv n ψ f t = iteratedPsiDeriv n ψ g t := by
  induction n generalizing t with
  | zero => exact h ht
  | succ m ih =>
    rw [iteratedPsiDeriv_succ_apply, iteratedPsiDeriv_succ_apply]
    exact psiDeriv_congr_on_Ioo ht fun s hs ↦ ih hs

/-- Additivity of `iteratedPsiDeriv` on $(a, b)$ when iterates of order $j < n$ are
differentiable on $(a, b)$. -/
theorem iteratedPsiDeriv_add_on_Ioo {n : ℕ} {a b t : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : ∀ j < n, ∀ s ∈ Ioo a b, DifferentiableAt ℝ (iteratedPsiDeriv j ψ f) s)
    (hg : ∀ j < n, ∀ s ∈ Ioo a b, DifferentiableAt ℝ (iteratedPsiDeriv j ψ g) s)
    (ht : t ∈ Ioo a b) :
    iteratedPsiDeriv n ψ (f + g) t = iteratedPsiDeriv n ψ f t + iteratedPsiDeriv n ψ g t := by
  induction n generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [iteratedPsiDeriv_succ_apply, iteratedPsiDeriv_succ_apply, iteratedPsiDeriv_succ_apply,
      psiDeriv_congr_on_Ioo (g := iteratedPsiDeriv m ψ f + iteratedPsiDeriv m ψ g) ht
        (fun s hs ↦ ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)) hs),
      psiDeriv_add (hf m (Nat.lt_succ_self m) t ht) (hg m (Nat.lt_succ_self m) t ht)]

private lemma mem_Ioo_psi_of_mem_Ioo {a b t : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOn a b ψ) (ht : t ∈ Ioo a b) : ψ t ∈ Ioo (ψ a) (ψ b) := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hmono := hψ.strictMonoOn hab
  exact ⟨hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht) ht.1,
    hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab) ht.2⟩

/-- First-order $C^1$ chain-rule conjugation: if $\psi$ is an admissible $C^1$ scale function on
$[a, b]$, $t \in (a, b)$, and $G$ is differentiable at $\psi(t)$, then
$\delta_\psi(G \circ \psi)(t) = G'(\psi(t))$. -/
theorem psiDeriv_comp_eq_on_Ioo {a b t : ℝ} {ψ : ℝ → ℝ} {G : ℝ → E}
    (hψ : IsPsiScaleOn a b ψ) (ht : t ∈ Ioo a b) (hG : DifferentiableAt ℝ G (ψ t)) :
    psiDeriv ψ (G ∘ ψ) t = deriv G (ψ t) := by
  have hcomp : HasDerivAt (G ∘ ψ) (deriv ψ t • deriv G (ψ t)) t :=
    hG.hasDerivAt.scomp t (hψ.hasDerivAt_on_Ioo ht)
  rw [psiDeriv_def, hcomp.deriv, smul_smul, inv_mul_cancel₀ (hψ.deriv_pos_on_Ioo ht).ne',
    one_smul]

private lemma differentiableAt_and_iteratedPsiDeriv_comp_on_Ioo {n : ℕ} {a b : ℝ}
    {ψ : ℝ → ℝ} {G : ℝ → E} (hψ : IsPsiScaleOn a b ψ)
    (hG : ∀ j < n, ∀ u ∈ Ioo (ψ a) (ψ b), DifferentiableAt ℝ (iteratedDeriv j G) u) :
    (∀ j < n, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (iteratedPsiDeriv j ψ (G ∘ ψ)) t) ∧
      ∀ t ∈ Ioo a b, iteratedPsiDeriv n ψ (G ∘ ψ) t = iteratedDeriv n G (ψ t) := by
  induction n with
  | zero => exact ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨hdiff_prev, heq_prev⟩ := ih (fun j hj ↦ hG j (Nat.lt_succ_of_lt hj))
    refine ⟨fun j hj t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
      · exact hdiff_prev j hlt t ht
      · subst hj_eq
        exact ((hG j (Nat.lt_succ_self j) (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)).comp t
          (hψ.hasDerivAt_on_Ioo ht).differentiableAt).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) heq_prev)
    · rw [iteratedPsiDeriv_succ_apply,
        psiDeriv_congr_on_Ioo (g := iteratedDeriv m G ∘ ψ) ht heq_prev,
        psiDeriv_comp_eq_on_Ioo hψ ht
          (hG m (Nat.lt_succ_self m) (ψ t) (mem_Ioo_psi_of_mem_Ioo hψ ht)),
        ← iteratedDeriv_succ]

/-- Differentiability of intermediate $\psi$-iterates $\delta_\psi^j(G \circ \psi)$ on $(a, b)$
for $j < n$ when $G^{(j)}$ is differentiable on $(\psi(a), \psi(b))$ for $j < n$. -/
theorem differentiableAt_iteratedPsiDeriv_comp_on_Ioo {n : ℕ} {a b : ℝ}
    {ψ : ℝ → ℝ} {G : ℝ → E} (hψ : IsPsiScaleOn a b ψ)
    (hG : ∀ j < n, ∀ u ∈ Ioo (ψ a) (ψ b), DifferentiableAt ℝ (iteratedDeriv j G) u)
    {j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ (iteratedPsiDeriv j ψ (G ∘ ψ)) t :=
  (differentiableAt_and_iteratedPsiDeriv_comp_on_Ioo hψ hG).1 j hj t ht

/-- Iterated $C^1$ chain-rule conjugation: if $\psi$ is an admissible $C^1$ scale function on
$[a, b]$ and $G^{(j)}$ is differentiable on $(\psi(a), \psi(b))$ for every $j < n$, then
$\delta_\psi^n(G \circ \psi)(t) = G^{(n)}(\psi(t))$ for all $t \in (a, b)$ without requiring
higher derivatives of $\psi$. -/
theorem iteratedPsiDeriv_comp_eq_on_Ioo {n : ℕ} {a b t : ℝ} {ψ : ℝ → ℝ} {G : ℝ → E}
    (hψ : IsPsiScaleOn a b ψ)
    (hG : ∀ j < n, ∀ u ∈ Ioo (ψ a) (ψ b), DifferentiableAt ℝ (iteratedDeriv j G) u)
    (ht : t ∈ Ioo a b) :
    iteratedPsiDeriv n ψ (G ∘ ψ) t = iteratedDeriv n G (ψ t) :=
  (differentiableAt_and_iteratedPsiDeriv_comp_on_Ioo hψ hG).2 t ht

/-- On $(\psi(a), \psi(b))$, the scale inverse `psiInvOn a b ψ` has derivative
$(\psi'(\psi_{[a, b]}^{-1}(u)))^{-1}$. -/
theorem hasDerivAt_psiInvOn_on_Ioo {a b u : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hu : u ∈ Ioo (ψ a) (ψ b)) :
    HasDerivAt (psiInvOn a b ψ) (deriv ψ (psiInvOn a b ψ u))⁻¹ u := by
  have ht : psiInvOn a b ψ u ∈ Ioo a b := psiInvOn_mem_Ioo hab hψ hu
  exact HasDerivAt.of_local_left_inverse
    ((continuousOn_psiInvOn hab.le hψ).continuousAt (Icc_mem_nhds hu.1 hu.2))
    (hψ.hasDerivAt_on_Ioo ht)
    (hψ.deriv_pos_on_Ioo ht).ne'
    (eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun v hv ↦ apply_psiInvOn hab.le hψ hv)

/-- Right-hand limit preservation for `psiInvOn`: as $u \to \psi(a)^+$,
$\psi_{[a, b]}^{-1}(u) \to a^+$. -/
theorem tendsto_psiInvOn_nhdsGT {a b : ℝ} {ψ : ℝ → ℝ}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) :
    Tendsto (psiInvOn a b ψ) (𝓝[>] (ψ a)) (𝓝[>] a) := by
  have hAB : ψ a < ψ b :=
    hψ.strictMonoOn hab.le (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_of_mem (Ioc_mem_nhdsGT hAB) fun w hw ↦ (psiInvOn_mem_Ioc hab hψ hw).1⟩
  have hcont : Tendsto (psiInvOn a b ψ) (𝓝[Icc (ψ a) (ψ b)] (ψ a))
      (𝓝 (psiInvOn a b ψ (ψ a))) :=
    (continuousOn_psiInvOn hab.le hψ).continuousWithinAt (left_mem_Icc.mpr hAB.le)
  rw [psiInvOn_apply_self hab.le hψ (left_mem_Icc.mpr hab.le)] at hcont
  exact hcont.mono_left (nhdsWithin_le_iff.mpr
    (mem_of_superset (Ioc_mem_nhdsGT hAB) Ioc_subset_Icc_self))

/-- First-order inverse chain-rule conjugation on $(\psi(a), \psi(b))$. -/
theorem deriv_comp_psiInvOn_eq_on_Ioo {a b u : ℝ} {ψ : ℝ → ℝ} {g : ℝ → E}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ) (hu : u ∈ Ioo (ψ a) (ψ b))
    (hg : DifferentiableAt ℝ g (psiInvOn a b ψ u)) :
    deriv (g ∘ psiInvOn a b ψ) u = psiDeriv ψ g (psiInvOn a b ψ u) := by
  rw [(hg.hasDerivAt.scomp u (hasDerivAt_psiInvOn_on_Ioo hab hψ hu)).deriv, psiDeriv_def]

/-- Iterated inverse chain-rule conjugation on $(\psi(a), \psi(b))$: if $\delta_\psi^j g$ is
differentiable on $(a, b)$ for all $j < n$, then $(g \circ \psi_{[a, b]}^{-1})^{(j)}$ is
differentiable on $(\psi(a), \psi(b))$ for all $j < n$ and
$(g \circ \psi_{[a, b]}^{-1})^{(n)}(u) = (\delta_\psi^n g)(\psi_{[a, b]}^{-1}(u))$. -/
theorem iteratedDeriv_comp_psiInvOn_eq_on_Ioo {n : ℕ} {a b : ℝ} {ψ : ℝ → ℝ} {g : ℝ → E}
    (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hg : ∀ j < n, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (iteratedPsiDeriv j ψ g) t) :
    (∀ j < n, ∀ u ∈ Ioo (ψ a) (ψ b), DifferentiableAt ℝ (iteratedDeriv j (g ∘ psiInvOn a b ψ)) u) ∧
      ∀ u ∈ Ioo (ψ a) (ψ b),
        iteratedDeriv n (g ∘ psiInvOn a b ψ) u = iteratedPsiDeriv n ψ g (psiInvOn a b ψ u) := by
  induction n with
  | zero => exact ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨hdiff_prev, heq_prev⟩ := ih (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj))
    refine ⟨fun j hj u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
      · exact hdiff_prev j hlt u hu
      · subst hj_eq
        exact ((hg j (Nat.lt_succ_self j) (psiInvOn a b ψ u)
          (psiInvOn_mem_Ioo hab hψ hu)).comp u
          (hasDerivAt_psiInvOn_on_Ioo hab hψ hu).differentiableAt).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2) heq_prev)
    · have hev : iteratedDeriv m (g ∘ psiInvOn a b ψ) =ᶠ[𝓝 u]
          iteratedPsiDeriv m ψ g ∘ psiInvOn a b ψ :=
        eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2) heq_prev
      rw [iteratedDeriv_succ, hev.deriv_eq,
        deriv_comp_psiInvOn_eq_on_Ioo hab hψ hu
          (hg m (Nat.lt_succ_self m) (psiInvOn a b ψ u) (psiInvOn_mem_Ioo hab hψ hu)),
        ← iteratedPsiDeriv_succ_apply]

end PsiDeriv

/-! ### 3. Order-$n$ $\psi$-Hilfer Fractional Derivative and Kernel Annihilation -/

section PsiHilferDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided order-$n$ $\psi$-Hilfer fractional derivative of order $\mu$ and type $\nu$
anchored at $a$:
$\mathcal{D}_{a^+}^{\mu, \nu; \psi, n} f =
\widetilde{I}_{a^+}^{\nu(n - \mu); \psi}(\delta_\psi^n(\widetilde{I}_{a^+}^{(1 - \nu)(n - \mu);
\psi} f))$. -/
noncomputable def psiHilferDerivOrder (n : ℕ) (μ ν a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  unitalPsiRiemannLiouvilleIntegral (ν * ((n : ℝ) - μ)) a ψ
    (iteratedPsiDeriv n ψ (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f)) x

lemma psiHilferDerivOrder_def (n : ℕ) (μ ν a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiHilferDerivOrder n μ ν a ψ f x =
      unitalPsiRiemannLiouvilleIntegral (ν * ((n : ℝ) - μ)) a ψ
        (iteratedPsiDeriv n ψ
          (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f)) x := by rfl

/-- First-order ($n = 1$) $\psi$-Hilfer fractional derivative of order $\mu \in (0, 1)$ and type
$\nu \in [0, 1]$ anchored at $a$. -/
noncomputable def psiHilferDeriv (μ ν a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) : E :=
  psiHilferDerivOrder 1 μ ν a ψ f x

lemma psiHilferDeriv_def (μ ν a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiHilferDeriv μ ν a ψ f x = psiHilferDerivOrder 1 μ ν a ψ f x := by rfl

theorem psiHilferDeriv_apply (μ ν a : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiHilferDeriv μ ν a ψ f x =
      unitalPsiRiemannLiouvilleIntegral (ν * (1 - μ)) a ψ
        (psiDeriv ψ (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * (1 - μ)) a ψ f)) x := by
  simp [psiHilferDeriv_def, psiHilferDerivOrder_def]

private lemma unitalPsiRiemannLiouvilleIntegral_zero_fun (α a : ℝ) (ψ : ℝ → ℝ) :
    unitalPsiRiemannLiouvilleIntegral α a ψ (0 : ℝ → E) = 0 := by
  ext x; rw [unitalPsiRiemannLiouvilleIntegral_def]
  split_ifs
  · rfl
  · exact psiRiemannLiouvilleIntegral_zero α a ψ x

private lemma unitalPsiRiemannLiouvilleIntegral_const_smul_fun (α a c : ℝ) (ψ : ℝ → ℝ)
    (f : ℝ → E) :
    unitalPsiRiemannLiouvilleIntegral α a ψ (c • f) =
      c • unitalPsiRiemannLiouvilleIntegral α a ψ f := by
  ext x
  rw [Pi.smul_apply, unitalPsiRiemannLiouvilleIntegral_def, unitalPsiRiemannLiouvilleIntegral_def]
  split_ifs
  · rfl
  · exact psiRiemannLiouvilleIntegral_const_smul α a c ψ f x

private lemma unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo {α a b x : ℝ} {ψ : ℝ → ℝ}
    {f g : ℝ → E} (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    unitalPsiRiemannLiouvilleIntegral α a ψ f x =
      unitalPsiRiemannLiouvilleIntegral α a ψ g x := by
  rw [unitalPsiRiemannLiouvilleIntegral_def, unitalPsiRiemannLiouvilleIntegral_def]
  split_ifs
  · exact h hx
  · exact psiRiemannLiouvilleIntegral_congr fun t ht ↦ h ⟨ht.1, ht.2.trans hx.2⟩

private lemma unitalPsiRiemannLiouvilleIntegral_add_apply {α a x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf : PsiRiemannLiouvilleIntegrable α a ψ f x)
    (hg : PsiRiemannLiouvilleIntegrable α a ψ g x) :
    unitalPsiRiemannLiouvilleIntegral α a ψ (f + g) x =
      unitalPsiRiemannLiouvilleIntegral α a ψ f x +
        unitalPsiRiemannLiouvilleIntegral α a ψ g x := by
  rw [unitalPsiRiemannLiouvilleIntegral_def, unitalPsiRiemannLiouvilleIntegral_def,
    unitalPsiRiemannLiouvilleIntegral_def]
  split_ifs
  · rfl
  · exact psiRiemannLiouvilleIntegral_add hf hg

/-- At $\psi = \mathrm{id}$, `psiHilferDerivOrder` coincides with `hilferDerivOrder`. -/
@[simp] theorem psiHilferDerivOrder_id (n : ℕ) (μ ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    psiHilferDerivOrder n μ ν a id f x = hilferDerivOrder n μ ν a f x := by
  have hinner : unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a id f =
      unitalRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a f :=
    funext (unitalPsiRiemannLiouvilleIntegral_id ((1 - ν) * ((n : ℝ) - μ)) a f)
  rw [psiHilferDerivOrder_def, hilferDerivOrder_def, hinner, iteratedPsiDeriv_id,
    unitalPsiRiemannLiouvilleIntegral_id]

/-- At $\psi = \mathrm{id}$, `psiHilferDeriv` coincides with `hilferDeriv`. -/
@[simp] theorem psiHilferDeriv_id (μ ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    psiHilferDeriv μ ν a id f x = hilferDeriv μ ν a f x := by
  rw [psiHilferDeriv_def, hilferDeriv_def, psiHilferDerivOrder_id]

@[simp] theorem psiHilferDerivOrder_zero (n : ℕ) (μ ν a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    psiHilferDerivOrder n μ ν a ψ (0 : ℝ → E) x = 0 := by
  rw [psiHilferDerivOrder_def, unitalPsiRiemannLiouvilleIntegral_zero_fun,
    iteratedPsiDeriv_zero_fun, unitalPsiRiemannLiouvilleIntegral_zero_fun, Pi.zero_apply]

/-- `psiHilferDerivOrder` commutes with real scalar multiplication unconditionally. -/
theorem psiHilferDerivOrder_const_smul (n : ℕ) (μ ν a c : ℝ) (ψ : ℝ → ℝ) (f : ℝ → E) (x : ℝ) :
    psiHilferDerivOrder n μ ν a ψ (c • f) x = c • psiHilferDerivOrder n μ ν a ψ f x := by
  rw [psiHilferDerivOrder_def, unitalPsiRiemannLiouvilleIntegral_const_smul_fun,
    iteratedPsiDeriv_const_smul, unitalPsiRiemannLiouvilleIntegral_const_smul_fun,
    Pi.smul_apply, ← psiHilferDerivOrder_def]

/-- `psiHilferDerivOrder` at $x \in (a, b)$ depends only on the values of $f$ on $(a, b)$. -/
theorem psiHilferDerivOrder_congr_on_Ioo {n : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hx : x ∈ Ioo a b) (h : EqOn f g (Ioo a b)) :
    psiHilferDerivOrder n μ ν a ψ f x = psiHilferDerivOrder n μ ν a ψ g x := by
  rw [psiHilferDerivOrder_def, psiHilferDerivOrder_def]
  exact unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo hx fun t ht ↦
    iteratedPsiDeriv_congr_on_Ioo ht fun s hs ↦
      unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo hs h

/-- Additivity of `psiHilferDerivOrder` at $x \in (a, b)$ under integrability and intermediate
$\psi$-differentiability on $(a, b)$. -/
theorem psiHilferDerivOrder_add {n : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ} {f g : ℝ → E}
    (hf_in : ∀ t ∈ Ioo a b, PsiRiemannLiouvilleIntegrable ((1 - ν) * ((n : ℝ) - μ)) a ψ f t)
    (hg_in : ∀ t ∈ Ioo a b, PsiRiemannLiouvilleIntegrable ((1 - ν) * ((n : ℝ) - μ)) a ψ g t)
    (hf_diff : ∀ j < n, ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (iteratedPsiDeriv j ψ
        (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f)) t)
    (hg_diff : ∀ j < n, ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (iteratedPsiDeriv j ψ
        (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ g)) t)
    (hf_out : PsiRiemannLiouvilleIntegrable (ν * ((n : ℝ) - μ)) a ψ
      (iteratedPsiDeriv n ψ
        (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f)) x)
    (hg_out : PsiRiemannLiouvilleIntegrable (ν * ((n : ℝ) - μ)) a ψ
      (iteratedPsiDeriv n ψ
        (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ g)) x)
    (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ (f + g) x =
      psiHilferDerivOrder n μ ν a ψ f x + psiHilferDerivOrder n μ ν a ψ g x := by
  rw [psiHilferDerivOrder_def, psiHilferDerivOrder_def, psiHilferDerivOrder_def,
    ← unitalPsiRiemannLiouvilleIntegral_add_apply hf_out hg_out]
  refine unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo hx fun t ht ↦ ?_
  rw [iteratedPsiDeriv_congr_on_Ioo ht (fun s hs ↦
    unitalPsiRiemannLiouvilleIntegral_add_apply (hf_in s hs) (hg_in s hs))]
  exact iteratedPsiDeriv_add_on_Ioo hf_diff hg_diff ht

private lemma unitalRiemannLiouvilleIntegral_congr_on_Ioo {α A B w : ℝ} {F G : ℝ → E}
    (hw : w ∈ Ioo A B) (h : EqOn F G (Ioo A B)) :
    unitalRiemannLiouvilleIntegral α A F w = unitalRiemannLiouvilleIntegral α A G w := by
  rw [unitalRiemannLiouvilleIntegral_def, unitalRiemannLiouvilleIntegral_def]
  split_ifs
  · exact h hw
  · exact riemannLiouvilleIntegral_congr fun s hs ↦ h ⟨hs.1, hs.2.trans hw.2⟩

/-- Conjugation of `psiHilferDerivOrder` to `hilferDerivOrder` on $(a, b)$ under classical
differentiability of the conjugated inner function on $(\psi(a), \psi(b))$. -/
theorem psiHilferDerivOrder_eq_hilferDerivOrder_on_Ioo {n : ℕ} {μ ν a b x : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hdiff : ∀ j < n, ∀ u ∈ Ioo (ψ a) (ψ b), DifferentiableAt ℝ
      (iteratedDeriv j (unitalRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) (ψ a)
        (f ∘ psiInvOn a b ψ))) u)
    (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ f x =
      hilferDerivOrder n μ ν (ψ a) (f ∘ psiInvOn a b ψ) (ψ x) := by
  set U := unitalRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) (ψ a) (f ∘ psiInvOn a b ψ)
  set u := unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f
  have hu_eq : EqOn u (U ∘ ψ) (Ioo a b) := fun t ht ↦
    unitalPsiRiemannLiouvilleIntegral_eq_unitalRiemannLiouvilleIntegral hab hψ
      (Ioo_subset_Icc_self ht)
  rw [psiHilferDerivOrder_def, hilferDerivOrder_def,
    unitalPsiRiemannLiouvilleIntegral_eq_unitalRiemannLiouvilleIntegral hab hψ
      (Ioo_subset_Icc_self hx)]
  refine unitalRiemannLiouvilleIntegral_congr_on_Ioo (mem_Ioo_psi_of_mem_Ioo hψ hx) fun w hw ↦ ?_
  dsimp only [Function.comp_apply]
  rw [iteratedPsiDeriv_congr_on_Ioo (psiInvOn_mem_Ioo hab hψ hw) hu_eq,
    iteratedPsiDeriv_comp_eq_on_Ioo hψ hdiff (psiInvOn_mem_Ioo hab hψ hw),
    apply_psiInvOn hab.le hψ (Ioo_subset_Icc_self hw)]

/-- Conjugation of `psiHilferDerivOrder` to `hilferDerivOrder` on $(a, b)$ under
$\psi$-differentiability of the inner function on $(a, b)$. -/
theorem psiHilferDerivOrder_eq_hilferDerivOrder_on_Ioo_of_psiDeriv {n : ℕ} {μ ν a b x : ℝ}
    {ψ : ℝ → ℝ} {f : ℝ → E} (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (hdiff : ∀ j < n, ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (iteratedPsiDeriv j ψ
        (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f)) t)
    (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ f x =
      hilferDerivOrder n μ ν (ψ a) (f ∘ psiInvOn a b ψ) (ψ x) := by
  set U := unitalRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) (ψ a) (f ∘ psiInvOn a b ψ)
  set u := unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ f
  have hU_eq : EqOn (u ∘ psiInvOn a b ψ) U (Ioo (ψ a) (ψ b)) := fun w hw ↦ by
    dsimp only [Function.comp_apply, u, U]
    rw [unitalPsiRiemannLiouvilleIntegral_eq_unitalRiemannLiouvilleIntegral hab hψ
        (Ioo_subset_Icc_self (psiInvOn_mem_Ioo hab hψ hw)),
      apply_psiInvOn hab.le hψ (Ioo_subset_Icc_self hw)]
  obtain ⟨hdiff_inv, -⟩ := iteratedDeriv_comp_psiInvOn_eq_on_Ioo hab hψ hdiff
  refine psiHilferDerivOrder_eq_hilferDerivOrder_on_Ioo hab hψ (fun j hj w hw ↦ ?_) hx
  have hev : iteratedDeriv j U =ᶠ[𝓝 w] iteratedDeriv j (u ∘ psiInvOn a b ψ) := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
    exact (Filter.EventuallyEq.iteratedDeriv_eq j
      (eventuallyEq_of_mem (Ioo_mem_nhds hz.1 hz.2) hU_eq)).symm
  exact (hdiff_inv j hj w hw).congr_of_eventuallyEq hev

private lemma iteratedDeriv_sub_rpow_smul_on_Ioo (n : ℕ) {A B w : ℝ} (γ : ℝ) (v : E)
    (hw : w ∈ Ioo A B) :
    (∀ j < n, DifferentiableAt ℝ (iteratedDeriv j (fun s : ℝ ↦ (s - A) ^ γ • v)) w) ∧
      iteratedDeriv n (fun s : ℝ ↦ (s - A) ^ γ • v) w =
        ((∏ k ∈ Finset.range n, (γ - (k : ℝ))) * (w - A) ^ (γ - (n : ℝ))) • v := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hcd : ContDiffOn ℝ n (fun s : ℝ ↦ (s - A) ^ γ • v) (Ioo A B) := fun z hz ↦
      ((contDiffAt_sub_rpow hz.1).smul contDiffAt_const).contDiffWithinAt
    exact ((hcd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj)
      isOpen_Ioo.uniqueDiffOn).differentiableAt (Ioo_mem_nhds hw.1 hw.2)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) fun z hz ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioo hz).symm)
  · rw [iteratedDeriv_smul_const (contDiffAt_sub_rpow hw.1) v, iteratedDeriv_sub_rpow n γ hw.1]

/-- **General singular boundary-mode annihilation**: for $n \ge 1$, $1 \le k \le n$,
$n - 1 < \mu < n$, $0 \le \nu \le 1$, $a < b$, and an admissible $C^1$ scale function $\psi$ on
$[a, b]$, every singular mode $t \mapsto (\psi(t) - \psi(a))^{\xi_n(\mu, \nu) - k} \cdot c$ lies
in the kernel of `psiHilferDerivOrder n μ ν a ψ` on $(a, b)$. -/
theorem psiHilferDerivOrder_sub_rpow_sub_nat_eq_zero {n k : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ}
    (hk₁ : 1 ≤ k) (hkn : k ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (c : E) (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ
      (fun t ↦ (ψ t - ψ a) ^ (hilferParamOrder n μ ν - (k : ℝ)) • c) x = 0 := by
  classical
  set ξ := hilferParamOrder n μ ν
  have hξ_gt : (n : ℝ) - 1 < ξ := hilferParamOrder_gt hμ_lo hμ_hi.le hν₀
  have hkn_cast : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have hδ_pos : 0 < ξ - (k : ℝ) + 1 := by linarith
  have hprod0 : ∏ j ∈ Finset.range n, (((n - k : ℕ) : ℝ) - (j : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)
  have hkill : ∀ v : E, EqOn
      (iteratedPsiDeriv n ψ ((fun w ↦ (w - ψ a) ^ ((n - k : ℕ) : ℝ) • v) ∘ ψ)) (0 : ℝ → E)
      (Ioo a b) := fun v t ht ↦ by
    rw [iteratedPsiDeriv_comp_eq_on_Ioo hψ
        (fun j hj u hu ↦ (iteratedDeriv_sub_rpow_smul_on_Ioo n ((n - k : ℕ) : ℝ) v hu).1 j hj)
        ht,
      (iteratedDeriv_sub_rpow_smul_on_Ioo n ((n - k : ℕ) : ℝ) v
        (mem_Ioo_psi_of_mem_Ioo hψ ht)).2,
      hprod0, zero_mul, zero_smul, Pi.zero_apply]
  by_cases hE : CompleteSpace E
  · set v : E := (Real.Gamma (ξ - (k : ℝ) + 1) / Real.Gamma (((n - k : ℕ) : ℝ) + 1)) • c
    have hu_eq : EqOn
        (unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ
          (fun t ↦ (ψ t - ψ a) ^ (ξ - (k : ℝ)) • c))
        ((fun w ↦ (w - ψ a) ^ ((n - k : ℕ) : ℝ) • v) ∘ ψ) (Ioo a b) := fun t ht ↦ by
      have hexp : (fun t ↦ (ψ t - ψ a) ^ (ξ - (k : ℝ)) • c) =
          fun t ↦ (ψ t - ψ a) ^ ((ξ - (k : ℝ) + 1) - 1) • c := by
        ext s; rw [add_sub_cancel_right]
      rw [hexp, ← sub_hilferParamOrder, unitalPsiRiemannLiouvilleIntegral_sub_rpow_smul
          (sub_hilferParamOrder_nonneg hμ_hi.le hν₁) hδ_pos hab hψ ⟨ht.1, ht.2.le⟩ c]
      have hsum1 : (n : ℝ) - ξ + (ξ - (k : ℝ) + 1) = (n : ℝ) - (k : ℝ) + 1 := by ring
      rw [hsum1, add_sub_cancel_right, ← Nat.cast_sub hkn]
      dsimp only [Function.comp_apply, v]; rw [smul_smul, mul_comm]
    rw [psiHilferDerivOrder_def, unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo hx
        (fun t ht ↦ (iteratedPsiDeriv_congr_on_Ioo ht hu_eq).trans (hkill v ht)),
      unitalPsiRiemannLiouvilleIntegral_zero_fun, Pi.zero_apply]
  · rcases hν₁.eq_or_lt with rfl | hν_lt
    · have hξ_eq : ξ = (n : ℝ) := hilferParamOrder_one_right n μ
      have hu_eq : EqOn
          (unitalPsiRiemannLiouvilleIntegral ((1 - 1) * ((n : ℝ) - μ)) a ψ
            (fun t ↦ (ψ t - ψ a) ^ (ξ - (k : ℝ)) • c))
          ((fun w ↦ (w - ψ a) ^ ((n - k : ℕ) : ℝ) • c) ∘ ψ) (Ioo a b) := fun t _ ↦ by
        rw [sub_self, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order, hξ_eq,
          ← Nat.cast_sub hkn]
        rfl
      rw [psiHilferDerivOrder_def, unitalPsiRiemannLiouvilleIntegral_congr_on_Ioo hx
          (fun t ht ↦ (iteratedPsiDeriv_congr_on_Ioo ht hu_eq).trans (hkill c ht)),
        unitalPsiRiemannLiouvilleIntegral_zero_fun, Pi.zero_apply]
    · have hne : (1 - ν) * ((n : ℝ) - μ) ≠ 0 :=
        (mul_pos (sub_pos.mpr hν_lt) (sub_pos.mpr hμ_hi)).ne'
      have hu0 : unitalPsiRiemannLiouvilleIntegral ((1 - ν) * ((n : ℝ) - μ)) a ψ
          (fun t ↦ (ψ t - ψ a) ^ (ξ - (k : ℝ)) • c) = 0 := by
        ext t
        rw [unitalPsiRiemannLiouvilleIntegral_of_ne_zero hne, psiRiemannLiouvilleIntegral_def,
          integral_of_not_completeSpace hE, Pi.zero_apply]
      rw [psiHilferDerivOrder_def, hu0, iteratedPsiDeriv_zero_fun,
        unitalPsiRiemannLiouvilleIntegral_zero_fun, Pi.zero_apply]

/-- Normalized Gamma-divided singular boundary-mode annihilation for every $1 \le k \le n$. -/
theorem psiHilferDerivOrder_sub_rpow_sub_nat_div_gamma_eq_zero
    {n k : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ}
    (hk₁ : 1 ≤ k) (hkn : k ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (c : E) (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ
      (fun t ↦ ((ψ t - ψ a) ^ (hilferParamOrder n μ ν - (k : ℝ)) /
        Real.Gamma (hilferParamOrder n μ ν - (k : ℝ) + 1)) • c) x = 0 := by
  have heq : (fun t ↦ ((ψ t - ψ a) ^ (hilferParamOrder n μ ν - (k : ℝ)) /
      Real.Gamma (hilferParamOrder n μ ν - (k : ℝ) + 1)) • c) =
      fun t ↦ (ψ t - ψ a) ^ (hilferParamOrder n μ ν - (k : ℝ)) •
        ((Real.Gamma (hilferParamOrder n μ ν - (k : ℝ) + 1))⁻¹ • c) := by
    ext t; rw [div_eq_mul_inv, mul_smul]
  rw [heq]
  exact psiHilferDerivOrder_sub_rpow_sub_nat_eq_zero hk₁ hkn hμ_lo hμ_hi hν₀ hν₁ hab hψ _ hx

/-- **Leading singular kernel annihilation ($k = 1$)**: for $n \ge 1$, $n - 1 < \mu < n$,
$0 \le \nu \le 1$, $a < b$, and an admissible $C^1$ scale function $\psi$ on $[a, b]$, the
singular kernel $t \mapsto (\psi(t) - \psi(a))^{\xi_n(\mu, \nu) - 1} \cdot c$ is annihilated on
$(a, b)$ by `psiHilferDerivOrder n μ ν a ψ`. -/
theorem psiHilferDerivOrder_sub_rpow_eq_zero {n : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (c : E) (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ
      (fun t ↦ (ψ t - ψ a) ^ (hilferParamOrder n μ ν - 1) • c) x = 0 := by
  simpa using psiHilferDerivOrder_sub_rpow_sub_nat_eq_zero (k := 1) le_rfl hn hμ_lo hμ_hi hν₀
    hν₁ hab hψ c hx

/-- Normalized Gamma-divided leading singular kernel annihilation on $(a, b)$. -/
theorem psiHilferDerivOrder_sub_rpow_div_gamma_eq_zero {n : ℕ} {μ ν a b x : ℝ} {ψ : ℝ → ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ)
    (c : E) (hx : x ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a ψ
      (fun t ↦ ((ψ t - ψ a) ^ (hilferParamOrder n μ ν - 1) /
        Real.Gamma (hilferParamOrder n μ ν)) • c) x = 0 := by
  have heq : (fun t ↦ ((ψ t - ψ a) ^ (hilferParamOrder n μ ν - 1) /
      Real.Gamma (hilferParamOrder n μ ν)) • c) =
      fun t ↦ (ψ t - ψ a) ^ (hilferParamOrder n μ ν - 1) •
        ((Real.Gamma (hilferParamOrder n μ ν))⁻¹ • c) := by
    ext t; rw [div_eq_mul_inv, mul_smul]
  rw [heq]
  exact psiHilferDerivOrder_sub_rpow_eq_zero hn hμ_lo hμ_hi hν₀ hν₁ hab hψ _ hx

end PsiHilferDeriv

section KernelWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Non-vacuity witness for the kernel of `psiHilferDerivOrder`: on any nontrivial normed space
$E$, there exists a function nonvanishing on $(a, b]$ whose order-$n$ $\psi$-Hilfer derivative
vanishes identically on $(a, b)$. -/
theorem exists_psiHilferDerivOrder_eq_zero_of_ne_zero
    {n : ℕ} {μ ν a b : ℝ} {ψ : ℝ → ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hψ : IsPsiScaleOn a b ψ) :
    ∃ h : ℝ → E, (∀ t ∈ Ioc a b, h t ≠ 0) ∧
      ∀ x ∈ Ioo a b, psiHilferDerivOrder n μ ν a ψ h x = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t ↦ (ψ t - ψ a) ^ (hilferParamOrder n μ ν - 1) • v, fun t ht ↦ ?_,
    fun x hx ↦ psiHilferDerivOrder_sub_rpow_eq_zero hn hμ_lo hμ_hi hν₀ hν₁ hab hψ v hx⟩
  exact smul_ne_zero (Real.rpow_pos_of_pos (hψ.sub_pos ht) _).ne' hv

end KernelWitness

end PsiHilfer
