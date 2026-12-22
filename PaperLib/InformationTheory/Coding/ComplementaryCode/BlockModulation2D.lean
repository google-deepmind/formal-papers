module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.ArrayCorrelation2D
import Mathlib.Tactic.Linarith

/-!
# Two-Dimensional Block-Modulated Arrays and 2D-ZCACS Lifting

Two-dimensional block modulation lifts a base $m \times n$ matrix $A$ by an $m' \times n'$
block-weight matrix $W$ to an $(m' m) \times (n' n)$ block-modulated matrix
$(A \boxdot W)_{\sigma m + g,\, \rho n + i} = A_{g, i}\,W_{\sigma, \rho}$
(`PaperLib.Matrix.blockModArray2D`).

For sub-block shifts $(\tau_1, \tau_2)$ with $0 \le \tau_1 < m$ and $\lvert \tau_2 \rvert < n$,
the 2D aperiodic cross-correlation of two block-modulated matrices decomposes cleanly into a
bilinear combination of the base 2D aperiodic correlations at shifts $(\tau_1, \tau_2)$,
$(\tau_1 - m, \tau_2)$, $(\tau_1, \tau_2 \mp n)$, and $(\tau_1 - m, \tau_2 \mp n)$ weighted by
adjacent-block weight sums. In particular, modulating any $(K, K, m, n)$-2D-CCC by $P$
Frobenius-orthogonal $m' \times n'$ weight matrices produces a
$2\text{D}\text{-}(K P, m \times n)\text{-}\mathrm{ZCACS}_K^{(m' m) \times (n' n)}$, which is
optimal whenever $P = m' n'$.

## Main declarations

* `PaperLib.Matrix.blockModArray2D`, `PaperLib.Matrix.blockModArray2D_def`,
  `PaperLib.Matrix.blockModArray2D_apply`, `PaperLib.Matrix.blockModArray2D_mul_add`:
  block-modulated $(m' m) \times (n' n)$ complex array and block-offset evaluation.
* `PaperLib.Matrix.aperiodicCrossCorr2D_blockModArray2D_of_nonneg_lt`: four-term 2D correlation
  expansion for $0 \le \tau_1 < m$ and $0 \le \tau_2 < n$.
* `PaperLib.Matrix.aperiodicCrossCorr2D_blockModArray2D_of_nonneg_neg_lt`: four-term 2D
  correlation expansion for $0 \le \tau_1 < m$ and $-n < \tau_2 < 0$.
* `PaperLib.InformationTheory.isZCACS2D_blockModArray2D_of_isCCC2D`,
  `PaperLib.InformationTheory.isOptimalZCACS2D_blockModArray2D_of_isCCC2D`: general 2D-ZCACS
  lifting and optimality theorems from any 2D-CCC and Frobenius-orthogonal weight matrices.

## References

* Gobinda Ghosh, Sudhan Majhi, Shubhabrata Paul, *A Direct Construction of Optimal 2D-ZCACS with
  Flexible Array Size and Large Set Size*, arXiv:2301.02400 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Matrix

section BlockMod2D

/-- Block-modulated $2$D array $(X)_{\sigma m + g,\, \rho n + i} := A_{g, i}\,W_{\sigma, \rho}$ of
size $(m' m) \times (n' n)$ built from a base $m \times n$ matrix $A$ ($m, n \ge 1$) and an
$m' \times n'$ block-weight matrix $W$. -/
def blockModArray2D {m n m' n' : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m') (Fin n') ℂ) :
    Matrix (Fin (m' * m)) (Fin (n' * n)) ℂ :=
  _root_.Matrix.of fun g' i' ↦
    A ⟨g'.val % m, Nat.mod_lt _ hm⟩ ⟨i'.val % n, Nat.mod_lt _ hn⟩ *
      W ⟨g'.val / m, (Nat.div_lt_iff_lt_mul hm).mpr g'.isLt⟩
        ⟨i'.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i'.isLt⟩

/-- Definitional formula for `PaperLib.Matrix.blockModArray2D`. -/
theorem blockModArray2D_def {m n m' n' : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m') (Fin n') ℂ) :
    blockModArray2D hm hn A W = _root_.Matrix.of fun g' i' ↦
      A ⟨g'.val % m, Nat.mod_lt _ hm⟩ ⟨i'.val % n, Nat.mod_lt _ hn⟩ *
        W ⟨g'.val / m, (Nat.div_lt_iff_lt_mul hm).mpr g'.isLt⟩
          ⟨i'.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i'.isLt⟩ := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.blockModArray2D`. -/
@[simp]
theorem blockModArray2D_apply {m n m' n' : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m') (Fin n') ℂ)
    (g' : Fin (m' * m)) (i' : Fin (n' * n)) :
    blockModArray2D hm hn A W g' i' =
      A ⟨g'.val % m, Nat.mod_lt _ hm⟩ ⟨i'.val % n, Nat.mod_lt _ hn⟩ *
        W ⟨g'.val / m, (Nat.div_lt_iff_lt_mul hm).mpr g'.isLt⟩
          ⟨i'.val / n, (Nat.div_lt_iff_lt_mul hn).mpr i'.isLt⟩ := by rfl

/-- Evaluation of `PaperLib.Matrix.blockModArray2D` at block-offset index
$(\sigma m + g, \rho n + i)$. -/
theorem blockModArray2D_mul_add {m n m' n' : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m') (Fin n') ℂ)
    (σ : Fin m') (g : Fin m) (ρ : Fin n') (i : Fin n)
    (hg : σ.val * m + g.val < m' * m) (hi : ρ.val * n + i.val < n' * n) :
    blockModArray2D hm hn A W ⟨σ.val * m + g.val, hg⟩ ⟨ρ.val * n + i.val, hi⟩ =
      A g i * W σ ρ := by
  rw [blockModArray2D_apply]
  have hgm : (⟨(σ.val * m + g.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = g :=
    Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt g.isLt])
  have hgd : (⟨(σ.val * m + g.val) / m,
      (Nat.div_lt_iff_lt_mul hm).mpr hg⟩ : Fin m') = σ :=
    Fin.ext (by dsimp only; rw [mul_comm σ.val m, Nat.mul_add_div hm,
      Nat.div_eq_of_lt g.isLt, add_zero])
  have him : (⟨(ρ.val * n + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
    Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt])
  have hid : (⟨(ρ.val * n + i.val) / n,
      (Nat.div_lt_iff_lt_mul hn).mpr hi⟩ : Fin n') = ρ :=
    Fin.ext (by dsimp only; rw [mul_comm ρ.val n, Nat.mul_add_div hn,
      Nat.div_eq_of_lt i.isLt, add_zero])
  rw [hgm, hgd, him, hid]

private lemma sum_fin_mul_eq_sum_prod {m m' : ℕ} (hm : 0 < m) {α : Type*} [AddCommMonoid α]
    (f : Fin (m' * m) → α) :
    (∑ g' : Fin (m' * m), f g') =
      ∑ σ : Fin m', ∑ g : Fin m,
        f ⟨σ.val * m + g.val, by nlinarith [σ.isLt, g.isLt]⟩ := by
  rw [← Fintype.sum_prod_type
    (fun p : Fin m' × Fin m ↦ f ⟨p.1.val * m + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)]
  refine Finset.sum_bij'
    (fun (g' : Fin (m' * m)) _ ↦
      (⟨g'.val / m, (Nat.div_lt_iff_lt_mul hm).mpr g'.isLt⟩, ⟨g'.val % m, Nat.mod_lt _ hm⟩))
    (fun (p : Fin m' × Fin m) _ ↦ ⟨p.1.val * m + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun g' _ ↦ Fin.ext (Nat.div_add_mod' g'.val m))
    (fun p _ ↦ Prod.ext
      (Fin.ext (by dsimp only; rw [mul_comm p.1.val m, Nat.mul_add_div hm,
        Nat.div_eq_of_lt p.2.isLt, add_zero]))
      (Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt])))
    (fun g' _ ↦ congrArg f (Fin.ext (Nat.div_add_mod' g'.val m).symm))

private lemma sum_block_pair_nonneg_lt {m m' : ℕ} {τ : ℤ}
    (hτ_nn : 0 ≤ τ) (hτ_lt : τ < m) (f : Fin m → Fin m → ℂ) (w : Fin m' → Fin m' → ℂ) :
    (∑ σ₁ : Fin m', ∑ σ₂ : Fin m', ∑ g₁ : Fin m, ∑ g₂ : Fin m,
      if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ then
        f g₁ g₂ * w σ₁ σ₂ else 0) =
      (∑ g₁ : Fin m, ∑ g₂ : Fin m,
        if (g₂ : ℤ) = (g₁ : ℤ) + τ then f g₁ g₂ else 0) *
          (∑ σ : Fin m', w σ σ) +
      (∑ g₁ : Fin m, ∑ g₂ : Fin m,
        if (g₂ : ℤ) = (g₁ : ℤ) + (τ - m) then f g₁ g₂ else 0) *
          (∑ σ : Fin (m' - 1),
            w ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩
              ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩) := by
  have hsplit_inner : ∀ (σ₁ σ₂ : Fin m'),
      (∑ g₁ : Fin m, ∑ g₂ : Fin m,
        if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ then
          f g₁ g₂ * w σ₁ σ₂ else 0) =
      (if σ₂ = σ₁ then
        (∑ g₁ : Fin m, ∑ g₂ : Fin m,
          if (g₂ : ℤ) = (g₁ : ℤ) + τ then f g₁ g₂ else 0) * w σ₁ σ₂
      else if σ₂.val = σ₁.val + 1 then
        (∑ g₁ : Fin m, ∑ g₂ : Fin m,
          if (g₂ : ℤ) = (g₁ : ℤ) + (τ - m) then f g₁ g₂ else 0) * w σ₁ σ₂
      else 0) := by
    intro σ₁ σ₂
    by_cases h0 : σ₂ = σ₁
    · subst h0
      rw [ite_eq_left rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      have heq : (((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₂.val * m + g₁.val : ℕ) : ℤ) + τ) ↔
          ((g₂ : ℤ) = (g₁ : ℤ) + τ) := by
        push_cast; omega
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (heq.mp h₁) h₂
      · exact absurd (heq.mpr h₂) h₁
      · exact (zero_mul _).symm
    · rw [ite_eq_right h0]
      by_cases h1 : σ₂.val = σ₁.val + 1
      · rw [ite_eq_left h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
        have heq : (((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ) ↔
            ((g₂ : ℤ) = (g₁ : ℤ) + (τ - m)) := by
          push_cast
          rw [h1]
          push_cast
          ring_nf
          omega
        split_ifs with h₁' h₂' h₂'
        · rfl
        · exact absurd (heq.mp h₁') h₂'
        · exact absurd (heq.mpr h₂') h₁'
        · exact (zero_mul _).symm
      · rw [ite_eq_right h1]
        refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun g₂ _ ↦ ?_
        have hne : ((σ₂.val * m + g₂.val : ℕ) : ℤ) ≠ ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ := by
          intro heq
          have hg1 := g₁.isLt; have hg2 := g₂.isLt
          have hσ : σ₁.val ≠ σ₂.val := fun h ↦ h0 (Fin.ext h.symm)
          have hmul : ((σ₂.val : ℤ) - (σ₁.val : ℤ)) * (m : ℤ) =
              (g₁.val : ℤ) - (g₂.val : ℤ) + τ := by
            push_cast at heq; linarith
          have hlo : -(m : ℤ) < ((σ₂.val : ℤ) - (σ₁.val : ℤ)) * (m : ℤ) := by nlinarith
          have hhi : ((σ₂.val : ℤ) - (σ₁.val : ℤ)) * (m : ℤ) < 2 * (m : ℤ) := by nlinarith
          have hdiff_lo : -1 < (σ₂.val : ℤ) - (σ₁.val : ℤ) := by nlinarith
          have hdiff_hi : (σ₂.val : ℤ) - (σ₁.val : ℤ) < 2 := by nlinarith
          omega
        exact ite_eq_right hne
  simp_rw [hsplit_inner]
  have hsum_add : ∀ A B : ℂ,
      (∑ σ₁ : Fin m', ∑ σ₂ : Fin m',
        if σ₂ = σ₁ then A * w σ₁ σ₂
        else if σ₂.val = σ₁.val + 1 then B * w σ₁ σ₂ else 0) =
      A * (∑ σ : Fin m', w σ σ) +
        B * (∑ σ : Fin (m' - 1),
          w ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩
            ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩) := by
    intro A B
    have hsep : ∀ σ₁ σ₂ : Fin m',
        (if σ₂ = σ₁ then A * w σ₁ σ₂
          else if σ₂.val = σ₁.val + 1 then B * w σ₁ σ₂ else 0) =
        (if σ₂ = σ₁ then A * w σ₁ σ₂ else 0) +
          (if σ₂.val = σ₁.val + 1 then B * w σ₁ σ₂ else 0) := by
      intro σ₁ σ₂
      split_ifs with h1 h2
      · subst h1; exfalso; omega
      · rw [add_zero]
      · rw [zero_add]
      · rw [add_zero]
    simp_rw [hsep, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ σ₁ (fun σ₂ ↦ A * w σ₁ σ₂),
        ite_eq_left (Finset.mem_univ _), mul_comm]
    · cases m' with
      | zero => simp
      | succ k =>
        have hsucc : ∀ σ₁ : Fin (k + 1),
            (∑ σ₂ : Fin (k + 1), if σ₂.val = σ₁.val + 1 then B * w σ₁ σ₂ else 0) =
              if h : σ₁.val + 1 < k + 1 then B * w σ₁ ⟨σ₁.val + 1, h⟩ else 0 := by
          intro σ₁
          by_cases h : σ₁.val + 1 < k + 1
          · rw [dite_eq_left h]
            refine (Finset.sum_eq_single (⟨σ₁.val + 1, h⟩ : Fin (k + 1)) ?_ ?_).trans
              (ite_eq_left rfl)
            · intro σ₂ _ hne
              exact ite_eq_right (fun heq ↦ hne (Fin.ext heq))
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [dite_eq_right h]
            exact Finset.sum_eq_zero fun σ₂ _ ↦ ite_eq_right (fun heq ↦ h (by omega))
        simp_rw [hsucc]
        rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hlt : σ.castSucc.val + 1 < k + 1 := by simp [σ.isLt]
        rw [dite_eq_left hlt]
        rfl
  exact hsum_add _ _

private lemma sum_block_pair_neg_gt {n n' : ℕ} {τ : ℤ}
    (hτ_neg : τ < 0) (hτ_gt : -(n : ℤ) < τ) (f : Fin n → Fin n → ℂ) (w : Fin n' → Fin n' → ℂ) :
    (∑ ρ₁ : Fin n', ∑ ρ₂ : Fin n', ∑ i₁ : Fin n, ∑ i₂ : Fin n,
      if ((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ then
        f i₁ i₂ * w ρ₁ ρ₂ else 0) =
      (∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if (i₂ : ℤ) = (i₁ : ℤ) + τ then f i₁ i₂ else 0) *
          (∑ ρ : Fin n', w ρ ρ) +
      (∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if (i₂ : ℤ) = (i₁ : ℤ) + (τ + n) then f i₁ i₂ else 0) *
          (∑ ρ : Fin (n' - 1),
            w ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩
              ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩) := by
  have hsplit_inner : ∀ (ρ₁ ρ₂ : Fin n'),
      (∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if ((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ then
          f i₁ i₂ * w ρ₁ ρ₂ else 0) =
      (if ρ₂ = ρ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if (i₂ : ℤ) = (i₁ : ℤ) + τ then f i₁ i₂ else 0) * w ρ₁ ρ₂
      else if ρ₁.val = ρ₂.val + 1 then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if (i₂ : ℤ) = (i₁ : ℤ) + (τ + n) then f i₁ i₂ else 0) * w ρ₁ ρ₂
      else 0) := by
    intro ρ₁ ρ₂
    by_cases h0 : ρ₂ = ρ₁
    · subst h0
      rw [ite_eq_left rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      have heq : (((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₂.val * n + i₁.val : ℕ) : ℤ) + τ) ↔
          ((i₂ : ℤ) = (i₁ : ℤ) + τ) := by
        push_cast; omega
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (heq.mp h₁) h₂
      · exact absurd (heq.mpr h₂) h₁
      · exact (zero_mul _).symm
    · rw [ite_eq_right h0]
      by_cases h1 : ρ₁.val = ρ₂.val + 1
      · rw [ite_eq_left h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        have heq : (((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ) ↔
            ((i₂ : ℤ) = (i₁ : ℤ) + (τ + n)) := by
          push_cast
          rw [h1]
          push_cast
          ring_nf
          omega
        split_ifs with h₁' h₂' h₂'
        · rfl
        · exact absurd (heq.mp h₁') h₂'
        · exact absurd (heq.mpr h₂') h₁'
        · exact (zero_mul _).symm
      · rw [ite_eq_right h1]
        refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
        have hne : ((ρ₂.val * n + i₂.val : ℕ) : ℤ) ≠ ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ := by
          intro heq
          have hi1 := i₁.isLt; have hi2 := i₂.isLt
          have hρ : ρ₁.val ≠ ρ₂.val := fun h ↦ h0 (Fin.ext h.symm)
          have hmul : ((ρ₂.val : ℤ) - (ρ₁.val : ℤ)) * (n : ℤ) =
              (i₁.val : ℤ) - (i₂.val : ℤ) + τ := by
            push_cast at heq; linarith
          have hlo : -2 * (n : ℤ) < ((ρ₂.val : ℤ) - (ρ₁.val : ℤ)) * (n : ℤ) := by nlinarith
          have hhi : ((ρ₂.val : ℤ) - (ρ₁.val : ℤ)) * (n : ℤ) < (n : ℤ) := by nlinarith
          have hdiff_lo : -2 < (ρ₂.val : ℤ) - (ρ₁.val : ℤ) := by nlinarith
          have hdiff_hi : (ρ₂.val : ℤ) - (ρ₁.val : ℤ) < 1 := by nlinarith
          omega
        exact ite_eq_right hne
  simp_rw [hsplit_inner]
  have hsum_add : ∀ A B : ℂ,
      (∑ ρ₁ : Fin n', ∑ ρ₂ : Fin n',
        if ρ₂ = ρ₁ then A * w ρ₁ ρ₂
        else if ρ₁.val = ρ₂.val + 1 then B * w ρ₁ ρ₂ else 0) =
      A * (∑ ρ : Fin n', w ρ ρ) +
        B * (∑ ρ : Fin (n' - 1),
          w ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩
            ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩) := by
    intro A B
    have hsep : ∀ ρ₁ ρ₂ : Fin n',
        (if ρ₂ = ρ₁ then A * w ρ₁ ρ₂
          else if ρ₁.val = ρ₂.val + 1 then B * w ρ₁ ρ₂ else 0) =
        (if ρ₂ = ρ₁ then A * w ρ₁ ρ₂ else 0) +
          (if ρ₁.val = ρ₂.val + 1 then B * w ρ₁ ρ₂ else 0) := by
      intro ρ₁ ρ₂
      split_ifs with h1 h2
      · subst h1; exfalso; omega
      · rw [add_zero]
      · rw [zero_add]
      · rw [add_zero]
    simp_rw [hsep, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ ρ₁ (fun ρ₂ ↦ A * w ρ₁ ρ₂),
        ite_eq_left (Finset.mem_univ _), mul_comm]
    · cases n' with
      | zero => simp
      | succ k =>
        rw [Finset.sum_comm]
        have hpred : ∀ ρ₂ : Fin (k + 1),
            (∑ ρ₁ : Fin (k + 1), if ρ₁.val = ρ₂.val + 1 then B * w ρ₁ ρ₂ else 0) =
              if h : ρ₂.val + 1 < k + 1 then B * w ⟨ρ₂.val + 1, h⟩ ρ₂ else 0 := by
          intro ρ₂
          by_cases h : ρ₂.val + 1 < k + 1
          · rw [dite_eq_left h]
            refine (Finset.sum_eq_single (⟨ρ₂.val + 1, h⟩ : Fin (k + 1)) ?_ ?_).trans
              (ite_eq_left rfl)
            · intro ρ₁ _ hne
              exact ite_eq_right (fun heq ↦ hne (Fin.ext heq))
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [dite_eq_right h]
            exact Finset.sum_eq_zero fun ρ₁ _ ↦ ite_eq_right (fun heq ↦ h (by omega))
        simp_rw [hpred]
        rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        have hlt : ρ.castSucc.val + 1 < k + 1 := by simp [ρ.isLt]
        rw [dite_eq_left hlt]
        rfl
  exact hsum_add _ _

private lemma aperiodicCrossCorr2D_blockModArray2D_expand {m n m' n' : ℕ}
    (hm : 0 < m) (hn : 0 < n) (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ)
    (W₁ W₂ : Matrix (Fin m') (Fin n') ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D' (blockModArray2D hm hn A₁ W₁) (blockModArray2D hm hn A₂ W₂) τ₁ τ₂ =
      ∑ σ₁ : Fin m', ∑ σ₂ : Fin m', ∑ g₁ : Fin m, ∑ g₂ : Fin m,
        if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ then
          (∑ ρ₁ : Fin n', ∑ ρ₂ : Fin n', ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if ((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ₂ then
              (A₁ g₁ i₁ * star (A₂ g₂ i₂)) * (W₁ σ₁ ρ₁ * star (W₂ σ₂ ρ₂)) else 0) else 0 := by
  rw [aperiodicCrossCorr2D_apply', sum_fin_mul_eq_sum_prod hm]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  simp_rw [sum_fin_mul_eq_sum_prod hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun g₁ _ ↦
    Finset.sum_congr rfl fun g₂ _ ↦ ?_
  rw [sum_fin_mul_eq_sum_prod hn]
  have h1 : ∀ ρ₁ : Fin n',
      (∑ i₁ : Fin n, ∑ i₂' : Fin (n' * n),
        if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ ∧
            (i₂' : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ₂ then
          blockModArray2D hm hn A₁ W₁ ⟨σ₁.val * m + g₁.val, by nlinarith [σ₁.isLt, g₁.isLt]⟩
              ⟨ρ₁.val * n + i₁.val, by nlinarith [ρ₁.isLt, i₁.isLt]⟩ *
            star (blockModArray2D hm hn A₂ W₂
              ⟨σ₂.val * m + g₂.val, by nlinarith [σ₂.isLt, g₂.isLt]⟩ i₂') else 0) =
      ∑ ρ₂ : Fin n', ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ ∧
            ((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ₂ then
          (A₁ g₁ i₁ * star (A₂ g₂ i₂)) * (W₁ σ₁ ρ₁ * star (W₂ σ₂ ρ₂)) else 0 := by
    intro ρ₁
    simp_rw [sum_fin_mul_eq_sum_prod hn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
      Finset.sum_congr rfl fun i₂ _ ↦ ?_
    split_ifs with h
    · rw [blockModArray2D_mul_add, blockModArray2D_mul_add, star_mul']
      ring
    · rfl
  simp_rw [h1]
  by_cases hg : ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁
  · rw [ite_eq_left hg]
    refine Finset.sum_congr rfl fun ρ₁ _ ↦ Finset.sum_congr rfl fun ρ₂ _ ↦
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases hi : ((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ₂
    · rw [ite_eq_left ⟨hg, hi⟩, ite_eq_left hi]
    · rw [ite_eq_right (fun h ↦ hi h.2), ite_eq_right hi]
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun ρ₁ _ ↦ Finset.sum_eq_zero fun ρ₂ _ ↦
      Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
    exact ite_eq_right (fun h ↦ hg h.1)

private lemma sum_block_double_apply {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) (τ₁ τ₂ : ℤ) :
    (∑ g₁ : Fin m, ∑ g₂ : Fin m,
      if (g₂ : ℤ) = (g₁ : ℤ) + τ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) else 0) =
      aperiodicCrossCorr2D' A₁ A₂ τ₁ τ₂ := by
  rw [aperiodicCrossCorr2D_apply']
  refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
  by_cases hg : (g₂ : ℤ) = (g₁ : ℤ) + τ₁
  · rw [ite_eq_left hg]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases hi : (i₂ : ℤ) = (i₁ : ℤ) + τ₂
    · rw [ite_eq_left hi, ite_eq_left ⟨hg, hi⟩]
    · rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi h.2)]
  · rw [ite_eq_right hg]
    exact (Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦
      ite_eq_right (fun h ↦ hg h.1)).symm

/-- Sub-block 2D aperiodic cross-correlation expansion for `PaperLib.Matrix.blockModArray2D` when
$0 \le \tau_1 < m$ and $0 \le \tau_2 < n$ (covering zero, axial, and diagonal shifts). -/
theorem aperiodicCrossCorr2D_blockModArray2D_of_nonneg_lt {m n m' n' : ℕ}
    (hm : 0 < m) (hn : 0 < n) (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ)
    (W₁ W₂ : Matrix (Fin m') (Fin n') ℂ) {τ₁ τ₂ : ℤ}
    (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < m) (hτ₂_nn : 0 ≤ τ₂) (hτ₂_lt : τ₂ < n) :
    aperiodicCrossCorr2D' (blockModArray2D hm hn A₁ W₁) (blockModArray2D hm hn A₂ W₂) τ₁ τ₂ =
      aperiodicCrossCorr2D' A₁ A₂ τ₁ τ₂ *
          (∑ σ : Fin m', ∑ ρ : Fin n', W₁ σ ρ * star (W₂ σ ρ)) +
        aperiodicCrossCorr2D' A₁ A₂ (τ₁ - m) τ₂ *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin n',
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ρ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩ ρ)) +
        aperiodicCrossCorr2D' A₁ A₂ τ₁ (τ₂ - n) *
          (∑ σ : Fin m', ∑ ρ : Fin (n' - 1),
            W₁ σ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩ *
              star (W₂ σ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩)) +
        aperiodicCrossCorr2D' A₁ A₂ (τ₁ - m) (τ₂ - n) *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin (n' - 1),
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩
                ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩)) := by
  rw [aperiodicCrossCorr2D_blockModArray2D_expand]
  have hinner : ∀ (σ₁ σ₂ : Fin m') (g₁ g₂ : Fin m),
      (∑ ρ₁ : Fin n', ∑ ρ₂ : Fin n', ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if ((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ₂ then
          (A₁ g₁ i₁ * star (A₂ g₂ i₂)) * (W₁ σ₁ ρ₁ * star (W₂ σ₂ ρ₂)) else 0) =
      (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
            (∑ ρ : Fin n', W₁ σ₁ ρ * star (W₂ σ₂ ρ)) +
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if (i₂ : ℤ) = (i₁ : ℤ) + (τ₂ - n) then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
            (∑ ρ : Fin (n' - 1),
              W₁ σ₁ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩ *
                star (W₂ σ₂ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩)) :=
    fun σ₁ σ₂ g₁ g₂ ↦ sum_block_pair_nonneg_lt hτ₂_nn hτ₂_lt
      (fun i₁ i₂ ↦ A₁ g₁ i₁ * star (A₂ g₂ i₂))
      (fun ρ₁ ρ₂ ↦ W₁ σ₁ ρ₁ * star (W₂ σ₂ ρ₂))
  simp_rw [hinner]
  have hsplit_top : ∀ σ₁ σ₂ : Fin m', ∀ g₁ g₂ : Fin m,
      (if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin n', W₁ σ₁ ρ * star (W₂ σ₂ ρ)) +
          (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + (τ₂ - n) then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin (n' - 1),
                W₁ σ₁ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩ *
                  star (W₂ σ₂ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩)) else 0) =
      (if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin n', W₁ σ₁ ρ * star (W₂ σ₂ ρ)) else 0) +
      (if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + (τ₂ - n) then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin (n' - 1),
                W₁ σ₁ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩ *
                  star (W₂ σ₂ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩)) else 0) := by
    intro σ₁ σ₂ g₁ g₂
    split_ifs <;> simp
  simp_rw [hsplit_top, Finset.sum_add_distrib]
  rw [sum_block_pair_nonneg_lt hτ₁_nn hτ₁_lt, sum_block_pair_nonneg_lt hτ₁_nn hτ₁_lt]
  simp_rw [sum_block_double_apply]
  ring

/-- Sub-block 2D aperiodic cross-correlation expansion for `PaperLib.Matrix.blockModArray2D` when
$0 \le \tau_1 < m$ and $-n < \tau_2 < 0$. -/
theorem aperiodicCrossCorr2D_blockModArray2D_of_nonneg_neg_lt {m n m' n' : ℕ}
    (hm : 0 < m) (hn : 0 < n) (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ)
    (W₁ W₂ : Matrix (Fin m') (Fin n') ℂ) {τ₁ τ₂ : ℤ}
    (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < m) (hτ₂_neg : τ₂ < 0) (hτ₂_gt : -(n : ℤ) < τ₂) :
    aperiodicCrossCorr2D' (blockModArray2D hm hn A₁ W₁) (blockModArray2D hm hn A₂ W₂) τ₁ τ₂ =
      aperiodicCrossCorr2D' A₁ A₂ τ₁ τ₂ *
          (∑ σ : Fin m', ∑ ρ : Fin n', W₁ σ ρ * star (W₂ σ ρ)) +
        aperiodicCrossCorr2D' A₁ A₂ (τ₁ - m) τ₂ *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin n',
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ρ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩ ρ)) +
        aperiodicCrossCorr2D' A₁ A₂ τ₁ (τ₂ + n) *
          (∑ σ : Fin m', ∑ ρ : Fin (n' - 1),
            W₁ σ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩ *
              star (W₂ σ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩)) +
        aperiodicCrossCorr2D' A₁ A₂ (τ₁ - m) (τ₂ + n) *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin (n' - 1),
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩
                ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩)) := by
  rw [aperiodicCrossCorr2D_blockModArray2D_expand]
  have hinner : ∀ (σ₁ σ₂ : Fin m') (g₁ g₂ : Fin m),
      (∑ ρ₁ : Fin n', ∑ ρ₂ : Fin n', ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if ((ρ₂.val * n + i₂.val : ℕ) : ℤ) = ((ρ₁.val * n + i₁.val : ℕ) : ℤ) + τ₂ then
          (A₁ g₁ i₁ * star (A₂ g₂ i₂)) * (W₁ σ₁ ρ₁ * star (W₂ σ₂ ρ₂)) else 0) =
      (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
            (∑ ρ : Fin n', W₁ σ₁ ρ * star (W₂ σ₂ ρ)) +
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
          if (i₂ : ℤ) = (i₁ : ℤ) + (τ₂ + n) then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
            (∑ ρ : Fin (n' - 1),
              W₁ σ₁ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩ *
                star (W₂ σ₂ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩)) :=
    fun σ₁ σ₂ g₁ g₂ ↦ sum_block_pair_neg_gt hτ₂_neg hτ₂_gt
      (fun i₁ i₂ ↦ A₁ g₁ i₁ * star (A₂ g₂ i₂))
      (fun ρ₁ ρ₂ ↦ W₁ σ₁ ρ₁ * star (W₂ σ₂ ρ₂))
  simp_rw [hinner]
  have hsplit_top : ∀ σ₁ σ₂ : Fin m', ∀ g₁ g₂ : Fin m,
      (if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin n', W₁ σ₁ ρ * star (W₂ σ₂ ρ)) +
          (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + (τ₂ + n) then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin (n' - 1),
                W₁ σ₁ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩ *
                  star (W₂ σ₂ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩)) else 0) =
      (if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + τ₂ then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin n', W₁ σ₁ ρ * star (W₂ σ₂ ρ)) else 0) +
      (if ((σ₂.val * m + g₂.val : ℕ) : ℤ) = ((σ₁.val * m + g₁.val : ℕ) : ℤ) + τ₁ then
        (∑ i₁ : Fin n, ∑ i₂ : Fin n,
            if (i₂ : ℤ) = (i₁ : ℤ) + (τ₂ + n) then A₁ g₁ i₁ * star (A₂ g₂ i₂) else 0) *
              (∑ ρ : Fin (n' - 1),
                W₁ σ₁ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩ *
                  star (W₂ σ₂ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩)) else 0) := by
    intro σ₁ σ₂ g₁ g₂
    split_ifs <;> simp
  simp_rw [hsplit_top, Finset.sum_add_distrib]
  rw [sum_block_pair_nonneg_lt hτ₁_nn hτ₁_lt, sum_block_pair_nonneg_lt hτ₁_nn hτ₁_lt]
  simp_rw [sum_block_double_apply]
  ring

end BlockMod2D

end PaperLib.Matrix

namespace PaperLib.InformationTheory

section BlockZCACS2D

private lemma codeCrossCorr2D_blockModArray2D_of_nonneg_lt {K m n m' n' : ℕ}
    (hm : 0 < m) (hn : 0 < n) (A₁ A₂ : Fin K → Matrix (Fin m) (Fin n) ℂ)
    (W₁ W₂ : Matrix (Fin m') (Fin n') ℂ) {τ₁ τ₂ : ℤ}
    (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < m) (hτ₂_nn : 0 ≤ τ₂) (hτ₂_lt : τ₂ < n) :
    codeCrossCorr2D (fun θ ↦ Matrix.blockModArray2D hm hn (A₁ θ) W₁)
        (fun θ ↦ Matrix.blockModArray2D hm hn (A₂ θ) W₂) τ₁ τ₂ =
      codeCrossCorr2D A₁ A₂ τ₁ τ₂ *
          (∑ σ : Fin m', ∑ ρ : Fin n', W₁ σ ρ * star (W₂ σ ρ)) +
        codeCrossCorr2D A₁ A₂ (τ₁ - m) τ₂ *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin n',
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ρ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩ ρ)) +
        codeCrossCorr2D A₁ A₂ τ₁ (τ₂ - n) *
          (∑ σ : Fin m', ∑ ρ : Fin (n' - 1),
            W₁ σ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩ *
              star (W₂ σ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩)) +
        codeCrossCorr2D A₁ A₂ (τ₁ - m) (τ₂ - n) *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin (n' - 1),
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩
                ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩)) := by
  simp only [codeCrossCorr2D_apply,
    Matrix.aperiodicCrossCorr2D_blockModArray2D_of_nonneg_lt hm hn _ _ W₁ W₂ hτ₁_nn hτ₁_lt
      hτ₂_nn hτ₂_lt, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma codeCrossCorr2D_blockModArray2D_of_nonneg_neg_lt {K m n m' n' : ℕ}
    (hm : 0 < m) (hn : 0 < n) (A₁ A₂ : Fin K → Matrix (Fin m) (Fin n) ℂ)
    (W₁ W₂ : Matrix (Fin m') (Fin n') ℂ) {τ₁ τ₂ : ℤ}
    (hτ₁_nn : 0 ≤ τ₁) (hτ₁_lt : τ₁ < m) (hτ₂_neg : τ₂ < 0) (hτ₂_gt : -(n : ℤ) < τ₂) :
    codeCrossCorr2D (fun θ ↦ Matrix.blockModArray2D hm hn (A₁ θ) W₁)
        (fun θ ↦ Matrix.blockModArray2D hm hn (A₂ θ) W₂) τ₁ τ₂ =
      codeCrossCorr2D A₁ A₂ τ₁ τ₂ *
          (∑ σ : Fin m', ∑ ρ : Fin n', W₁ σ ρ * star (W₂ σ ρ)) +
        codeCrossCorr2D A₁ A₂ (τ₁ - m) τ₂ *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin n',
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ρ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩ ρ)) +
        codeCrossCorr2D A₁ A₂ τ₁ (τ₂ + n) *
          (∑ σ : Fin m', ∑ ρ : Fin (n' - 1),
            W₁ σ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩ *
              star (W₂ σ ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩)) +
        codeCrossCorr2D A₁ A₂ (τ₁ - m) (τ₂ + n) *
          (∑ σ : Fin (m' - 1), ∑ ρ : Fin (n' - 1),
            W₁ ⟨σ.val, Nat.lt_of_lt_pred σ.isLt⟩ ⟨ρ.val + 1, Nat.add_lt_of_lt_sub ρ.isLt⟩ *
              star (W₂ ⟨σ.val + 1, Nat.add_lt_of_lt_sub σ.isLt⟩
                ⟨ρ.val, Nat.lt_of_lt_pred ρ.isLt⟩)) := by
  simp only [codeCrossCorr2D_apply,
    Matrix.aperiodicCrossCorr2D_blockModArray2D_of_nonneg_neg_lt hm hn _ _ W₁ W₂ hτ₁_nn hτ₁_lt
      hτ₂_neg hτ₂_gt, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Lifting a $(K, K, m, n)$ 2D-CCC by $P$ Frobenius-orthogonal $m' \times n'$ weight matrices
yields a $2\text{D}\text{-}(K P, m \times n)\text{-}\mathrm{ZCACS}_K^{(m' m) \times (n' n)}$. -/
theorem isZCACS2D_blockModArray2D_of_isCCC2D {K P m n m' n' : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    {A : Fin K → Fin K → Matrix (Fin m) (Fin n) ℂ}
    (hA : IsCompleteComplementaryCode2D K K m n A)
    {W : Fin P → Matrix (Fin m') (Fin n') ℂ}
    (hW : ∀ p₁ p₂ : Fin P,
      (∑ σ : Fin m', ∑ ρ : Fin n', W p₁ σ ρ * star (W p₂ σ ρ)) =
        if p₁ = p₂ then ((m' * n' : ℕ) : ℂ) else 0) :
    IsZCACS2D (K * P) K m n (m' * m) (n' * n)
      (fun kp θ ↦
        Matrix.blockModArray2D hm hn (A (finProdFinEquiv.symm kp).1 θ)
          (W (finProdFinEquiv.symm kp).2)) := by
  rw [isCompleteComplementaryCode2D_iff] at hA
  refine isZCACS2D_of_nonneg_row (fun kp₁ kp₂ ↦ ?_)
    (fun kp₁ kp₂ τ₁ τ₂ hτ₁_nn hτ₁_lt hτ₂_abs hne ↦ ?_)
  · rw [codeCrossCorr2D_blockModArray2D_of_nonneg_lt hm hn _ _ _ _ le_rfl (by exact_mod_cast hm)
      le_rfl (by exact_mod_cast hn)]
    have h01 : codeCrossCorr2D (A (finProdFinEquiv.symm kp₁).1) (A (finProdFinEquiv.symm kp₂).1)
        (0 - (m : ℤ)) 0 = 0 :=
      codeCrossCorr2D_eq_zero_of_le_left _ _ (by rw [zero_sub, abs_neg, abs_of_nonneg]; omega)
    have h02 : codeCrossCorr2D (A (finProdFinEquiv.symm kp₁).1) (A (finProdFinEquiv.symm kp₂).1)
        0 (0 - (n : ℤ)) = 0 :=
      codeCrossCorr2D_eq_zero_of_le_right _ _ (by rw [zero_sub, abs_neg, abs_of_nonneg]; omega)
    have h03 : codeCrossCorr2D (A (finProdFinEquiv.symm kp₁).1) (A (finProdFinEquiv.symm kp₂).1)
        (0 - (m : ℤ)) (0 - (n : ℤ)) = 0 :=
      codeCrossCorr2D_eq_zero_of_le_left _ _ (by rw [zero_sub, abs_neg, abs_of_nonneg]; omega)
    rw [h01, h02, h03, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
    rw [hA.2 _ _ 0 0, hW _ _]
    by_cases heq : kp₁ = kp₂
    · subst heq
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left rfl, ite_eq_left rfl]
      push_cast
      ring
    · rw [ite_eq_right heq]
      have hpair : (finProdFinEquiv.symm kp₁).1 ≠ (finProdFinEquiv.symm kp₂).1 ∨
          (finProdFinEquiv.symm kp₁).2 ≠ (finProdFinEquiv.symm kp₂).2 := by
        by_contra hboth
        push Not at hboth
        exact heq (finProdFinEquiv.symm.injective (Prod.ext hboth.1 hboth.2))
      rcases hpair with h1 | h2
      · rw [ite_eq_right (fun h ↦ h1 h.1), zero_mul]
      · rw [ite_eq_right h2, mul_zero]
  · by_cases hτ₂_nn : 0 ≤ τ₂
    · have hτ₂_lt : τ₂ < (n : ℤ) := by rwa [abs_of_nonneg hτ₂_nn] at hτ₂_abs
      rw [codeCrossCorr2D_blockModArray2D_of_nonneg_lt hm hn _ _ _ _ hτ₁_nn hτ₁_lt hτ₂_nn hτ₂_lt]
      have hne1 : ¬ (τ₁ = 0 ∧ τ₂ = 0) := hne
      have hne2 : ¬ (τ₁ - (m : ℤ) = 0 ∧ τ₂ = 0) := by rintro ⟨h1, _⟩; omega
      have hne3 : ¬ (τ₁ = 0 ∧ τ₂ - (n : ℤ) = 0) := by rintro ⟨_, h2⟩; omega
      have hne4 : ¬ (τ₁ - (m : ℤ) = 0 ∧ τ₂ - (n : ℤ) = 0) := by rintro ⟨h1, _⟩; omega
      rw [hA.2 _ _ τ₁ τ₂, hA.2 _ _ (τ₁ - m) τ₂, hA.2 _ _ τ₁ (τ₂ - n),
        hA.2 _ _ (τ₁ - m) (τ₂ - n)]
      simp only [hne1, hne2, hne3, hne4, and_false, ↓reduceIte, zero_mul, add_zero]
    · have hτ₂_neg : τ₂ < 0 := lt_of_not_ge hτ₂_nn
      have hτ₂_gt : -(n : ℤ) < τ₂ := by
        rw [abs_of_neg hτ₂_neg] at hτ₂_abs
        omega
      rw [codeCrossCorr2D_blockModArray2D_of_nonneg_neg_lt hm hn _ _ _ _ hτ₁_nn hτ₁_lt
        hτ₂_neg hτ₂_gt]
      have hne1 : ¬ (τ₁ = 0 ∧ τ₂ = 0) := hne
      have hne2 : ¬ (τ₁ - (m : ℤ) = 0 ∧ τ₂ = 0) := by rintro ⟨h1, _⟩; omega
      have hne3 : ¬ (τ₁ = 0 ∧ τ₂ + (n : ℤ) = 0) := by rintro ⟨_, h2⟩; omega
      have hne4 : ¬ (τ₁ - (m : ℤ) = 0 ∧ τ₂ + (n : ℤ) = 0) := by rintro ⟨_, h2⟩; omega
      rw [hA.2 _ _ τ₁ τ₂, hA.2 _ _ (τ₁ - m) τ₂, hA.2 _ _ τ₁ (τ₂ + n),
        hA.2 _ _ (τ₁ - m) (τ₂ + n)]
      simp only [hne1, hne2, hne3, hne4, and_false, ↓reduceIte, zero_mul, add_zero]

/-- When $P = m' n'$ ($m', n' \ge 1$), modulating a $(K, K, m, n)$ 2D-CCC by $P$
Frobenius-orthogonal $m' \times n'$ weight matrices produces an optimal
$2\text{D}\text{-}(K m' n', m \times n)\text{-}\mathrm{ZCACS}_K^{(m' m) \times (n' n)}$. -/
theorem isOptimalZCACS2D_blockModArray2D_of_isCCC2D {K m n m' n' : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hm' : 0 < m') (hn' : 0 < n')
    {A : Fin K → Fin K → Matrix (Fin m) (Fin n) ℂ}
    (hA : IsCompleteComplementaryCode2D K K m n A)
    {W : Fin (m' * n') → Matrix (Fin m') (Fin n') ℂ}
    (hW : ∀ p₁ p₂ : Fin (m' * n'),
      (∑ σ : Fin m', ∑ ρ : Fin n', W p₁ σ ρ * star (W p₂ σ ρ)) =
        if p₁ = p₂ then ((m' * n' : ℕ) : ℂ) else 0) :
    IsOptimalZCACS2D (K * (m' * n')) K m n (m' * m) (n' * n)
      (fun kp θ ↦
        Matrix.blockModArray2D hm hn (A (finProdFinEquiv.symm kp).1 θ)
          (W (finProdFinEquiv.symm kp).2)) := by
  refine isOptimalZCACS2D_of_dvd hm hn (Nat.mul_pos hm' hm) (Nat.mul_pos hn' hn)
    ⟨m', mul_comm m' m⟩ ⟨n', mul_comm n' n⟩
    (isZCACS2D_blockModArray2D_of_isCCC2D hm hn hA hW) ?_
  rw [Nat.mul_div_cancel _ hm, Nat.mul_div_cancel _ hn]
  ring

end BlockZCACS2D

end PaperLib.InformationTheory
