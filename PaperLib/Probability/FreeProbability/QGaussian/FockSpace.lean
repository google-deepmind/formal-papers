module

public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The $q$-Deformed Fock Space

Complete theory of the $q$-deformed Fock space $\Gamma_q(\mathcal{H})$ and its creation,
annihilation, and $q$-Gaussian field operators over an arbitrary real inner product space
$\mathcal{H}$ for $-1 \le q < 1$, following Bożejko–Speicher (1991) and
Bożejko–Kümmerer–Speicher (1997). The Hilbert complexification $\mathcal{H}_{\mathbb{C}}$ is
realized by the canonical `WithLp 2 (TauCeti.Complexification H)` carrier, and permutation
inversion counts are given by `PaperLib.Equiv.Perm.invCount`.

## Main declarations

* `PaperLib.ProbabilityTheory.finStrictPairs`, `PaperLib.ProbabilityTheory.permInvCode`,
  `PaperLib.ProbabilityTheory.invCount_mul_left_inv_eq_hamming`,
  `PaperLib.ProbabilityTheory.walsh_fourier_perm_nonneg`,
  `PaperLib.ProbabilityTheory.walsh_fourier_perm_pos`:
  the strict pair hypercube, pair-comparison inversion code, Hamming-distance characterization of
  `PaperLib.Equiv.Perm.invCount`, and the Walsh–Fourier positive-definiteness and strict
  positivity inequalities for the kernel $(\sigma, \tau) \mapsto q^{|\sigma^{-1}\tau|}$.
* `PaperLib.ProbabilityTheory.QTensorPower`, `PaperLib.ProbabilityTheory.permTensorAction`,
  `PaperLib.ProbabilityTheory.qSymmOp`: left-associated complex tensor powers, unitary permutation
  representations, and the positive self-adjoint $q$-symmetrization operator $P_q^{(n)}$.
* `PaperLib.ProbabilityTheory.QFockPre`, `PaperLib.ProbabilityTheory.QFockSpace`,
  `PaperLib.ProbabilityTheory.qVacuum`, `PaperLib.ProbabilityTheory.qPureTensor`,
  `PaperLib.ProbabilityTheory.inner_qPureTensor`:
  the pre-Hilbert algebraic $q$-Fock space, its Hilbert completion $\Gamma_q(\mathcal{H})$, unit
  vacuum vector $\Phi$, elementary tensor vectors $f_1 \otimes \cdots \otimes f_n$, and the
  $q$-deformed inner product formula.

Bounded creation, annihilation, and $q$-Gaussian field operators on $\Gamma_q(\mathcal{H})$ are
constructed in `PaperLib.Probability.FreeProbability.QGaussian.Operators`.

## References

* Bożejko–Speicher (1991), *An example of a generalized Brownian motion*, Comm. Math. Phys. 137:
  positive definiteness of $P_q^{(n)}$ and boundedness of $q$-creation/annihilation operators.
* Bożejko–Kümmerer–Speicher (1997), *$q$-Gaussian processes: non-commutative and classical
  aspects*, Comm. Math. Phys. 185: $q$-Fock space and $q$-Gaussian field operators.
* arXiv:math_0009023 (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped DirectSum InnerProductSpace TensorProduct

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Permutation Inversion Count and Walsh–Fourier Kernel Positivity -/

section PermInvCount

/-- Strict upper-triangular index pairs $\{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid
i < j\}$. -/
def finStrictPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2

/-- Inversion code $u(\sigma) : \mathrm{finStrictPairs}\,n \to \mathrm{Bool}$. -/
def permInvCode {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : finStrictPairs n) : Bool :=
  decide (σ⁻¹ p.val.1 < σ⁻¹ p.val.2)

@[simp] lemma card_finStrictPairs (n : ℕ) : (finStrictPairs n).card = n * (n - 1) / 2 := by
  have heq : 2 * (finStrictPairs n).card = n * (n - 1) := by
    have hpart : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2) =
        finStrictPairs n ∪ ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 < p.1) := by
      ext p; simp only [finStrictPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; exact ne_iff_lt_or_gt
    have hdisj : Disjoint (finStrictPairs n)
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 < p.1) := by
      rw [finStrictPairs, Finset.disjoint_filter]; intro _ _ hlt hgt; exact lt_asymm hlt hgt
    have hswap : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 < p.1).card =
        (finStrictPairs n).card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        fun q hq ↦ ⟨(q.2, q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    have hoff : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2).card =
        n * (n - 1) := by
      have hcompl : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2) =
          Finset.univ \ Finset.image (fun i : Fin n ↦ (i, i)) Finset.univ := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.card_fin]
      exact (Nat.mul_sub_one n n).symm
    linarith [Finset.card_union_of_disjoint hdisj, congrArg Finset.card hpart]
  rw [← heq, Nat.mul_div_right _ (by positivity)]

/-- Permutation of `Fin (n + 1)` sending `0 ↦ j` and `i.succ ↦ j.succAbove (τ i)`. -/
def finInsertPerm {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases j (j.succAbove ∘ τ)) <| by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun a b ↦ ?_, rfl⟩
    refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
    · intro _; rfl
    · exact fun h0 ↦ (Fin.succAbove_ne j (τ b') h0.symm).elim
    · exact fun h0 ↦ (Fin.succAbove_ne j (τ a') h0).elim
    · exact fun hs ↦ congrArg Fin.succ (τ.injective (Fin.succAbove_right_injective hs))

@[simp] lemma finInsertPerm_zero {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    finInsertPerm j τ 0 = j := by rfl

@[simp] lemma finInsertPerm_succ {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    finInsertPerm j τ i.succ = j.succAbove (τ i) := by rfl

/-- Bijection $\mathrm{Fin}(n+1) \times S_n \simeq S_{n+1}$ induced by `finInsertPerm`. -/
def finInsertPermEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun p ↦ finInsertPerm p.1 p.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ⟨j₁, τ₁⟩ ⟨j₂, τ₂⟩ h ↦ ?_, ?_⟩
    · have hj : j₁ = j₂ := by simpa using congr($h 0)
      subst hj; refine Prod.ext rfl (Equiv.ext fun i ↦ ?_)
      have hi : j₁.succAbove (τ₁ i) = j₁.succAbove (τ₂ i) := by simpa using congr($h i.succ)
      exact Fin.succAbove_right_injective hi
    · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_fin, Nat.factorial_succ]

@[simp] lemma finInsertPermEquiv_apply {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) :
    finInsertPermEquiv n p = finInsertPerm p.1 p.2 := by rfl

lemma invCount_finInsertPerm {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    PaperLib.Equiv.Perm.invCount (finInsertPerm j τ) =
      (j : ℕ) + PaperLib.Equiv.Perm.invCount τ := by
  let σ := finInsertPerm j τ
  let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  let S0 := S.filter fun p ↦ p.1 = 0; let S1 := S.filter fun p ↦ p.1 ≠ 0
  have hunion : S = S0 ∪ S1 := by
    ext p; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S0 S1 := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  rw [PaperLib.Equiv.Perm.invCount_eq_card_filter]
  change S.card = (j : ℕ) + PaperLib.Equiv.Perm.invCount τ
  rw [hunion, Finset.card_union_of_disjoint hdisj]; congr 1
  · have hcardj :
        ((Finset.univ : Finset (Fin n)).filter fun x ↦ x.castSucc < j).card = (j : ℕ) := by
      have heq : ((Finset.univ : Finset (Fin n)).filter fun x ↦ x.castSucc < j) =
          Finset.map ⟨fun y : Fin j ↦ ⟨y.val, lt_of_lt_of_le y.isLt (Nat.lt_succ_iff.mp j.isLt)⟩,
            fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩ Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.lt_def, Fin.val_castSucc]
        exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ by rw [← hy]; exact y.isLt⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    rw [← hcardj]
    refine Finset.card_bij (fun p hp ↦ τ (p.2.pred fun h0 ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpS, hp0⟩
        have hlt := (Finset.mem_filter.mp hpS).2.1; rw [hp0, h0] at hlt; exact lt_irrefl 0 hlt))
      ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp0⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, hlt, hinv⟩
      have hp20 : p.2 ≠ 0 := fun h0 ↦ by rw [hp0, h0] at hlt; exact lt_irrefl 0 hlt
      let k : Fin n := p.2.pred hp20
      have hinv' : j.succAbove (τ k) < j := by
        rw [hp0, (Fin.succ_pred p.2 hp20).symm] at hinv; exact hinv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; have hle : j ≤ (τ k).castSucc := not_lt.mp hge
      rw [Fin.succAbove_of_le_castSucc _ _ hle] at hinv'
      exact not_lt_of_ge (hle.trans Fin.castSucc_lt_succ.le) hinv'
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        (Fin.pred_inj.mp (τ.injective heq))
    · intro x hx
      have hlt : x.castSucc < j := (Finset.mem_filter.mp hx).2
      refine ⟨(0, (τ⁻¹ x).succ), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _, ?_⟩, rfl⟩, ?_⟩
      · change j.succAbove (τ (τ.symm x)) < j
        rw [Equiv.apply_symm_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]; exact hlt
      · change τ ((τ.symm x).succ.pred _) = x; rw [Fin.pred_succ]; exact Equiv.apply_symm_apply τ x
  · rw [PaperLib.Equiv.Perm.invCount_eq_card_filter]
    refine Finset.card_bij (fun p hp ↦
        have hp0 : p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
        have hp20 : p.2 ≠ 0 := fun h0 ↦ by
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
        (p.1.pred hp0, p.2.pred hp20)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp0⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, hlt, hinv⟩
      have hp20 : p.2 ≠ 0 := fun h0 ↦ by rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
      have hp1s := Fin.succ_pred p.1 hp0; have hp2s := Fin.succ_pred p.2 hp20
      have hinv' : j.succAbove (τ (p.2.pred hp20)) < j.succAbove (τ (p.1.pred hp0)) := by
        rw [← hp1s, ← hp2s] at hinv; exact hinv
      have hlt' : p.1.pred hp0 < p.2.pred hp20 := by
        rw [← hp1s, ← hp2s] at hlt; exact Fin.succ_lt_succ_iff.mp hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt',
        (Fin.strictMono_succAbove j).lt_iff_lt.mp hinv'⟩
    · intro _ _ _ _ heq
      have h1 := congrArg (Fin.succ ∘ Prod.fst) heq; have h2 := congrArg (Fin.succ ∘ Prod.snd) heq
      dsimp at h1 h2; rw [Fin.succ_pred, Fin.succ_pred] at h1 h2; exact Prod.ext h1 h2
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, hlt, hinv⟩
      exact ⟨(q.1.succ, q.2.succ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.succ_lt_succ_iff.mpr hlt, (Fin.strictMono_succAbove j).lt_iff_lt.mpr hinv⟩,
        Fin.succ_ne_zero _⟩, by simp⟩

/-- **Hamming-distance identity for permutation inversions**. -/
theorem invCount_mul_left_inv_eq_hamming {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) =
      ((finStrictPairs n).filter fun p ↦
        decide (σ⁻¹ p.1 < σ⁻¹ p.2) ≠ decide (τ⁻¹ p.1 < τ⁻¹ p.2)).card := by
  simp only [PaperLib.Equiv.Perm.invCount_eq_card_filter, finStrictPairs, Finset.filter_filter]
  let f : Fin n × Fin n → Fin n × Fin n := fun p ↦
    if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1)
  refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2⟩
    simp only [Equiv.Perm.mul_apply] at hp2
    have hne : τ p.1 ≠ τ p.2 := τ.injective.ne hp1.ne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hτ : τ p.1 < τ p.2
    · simp only [f, ↓reduceIte, hτ, true_and, ne_eq, decide_eq_decide]
      change ¬(σ⁻¹ (τ p.1) < σ⁻¹ (τ p.2) ↔ τ.symm (τ p.1) < τ.symm (τ p.2))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact fun hiff ↦ lt_asymm hp2 (hiff.mpr hp1)
    · have hτ' : τ p.2 < τ p.1 := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
      simp only [f, hτ, ↓reduceIte, hτ', true_and, ne_eq, decide_eq_decide]
      change ¬(σ⁻¹ (τ p.2) < σ⁻¹ (τ p.1) ↔ τ.symm (τ p.2) < τ.symm (τ p.1))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact fun hiff ↦ lt_irrefl p.1 (hp1.trans (hiff.mp hp2))
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp hp₁ with ⟨_, _, hp1_inv⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, _, hp2_inv⟩
    simp only [Equiv.Perm.mul_apply] at hp1_inv hp2_inv
    by_cases h1 : τ p₁.1 < τ p₁.2 <;> by_cases h2 : τ p₂.1 < τ p₂.2 <;>
      simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
    · exact Prod.ext (τ.injective heq.1) (τ.injective heq.2)
    · rw [τ.injective heq.1, τ.injective heq.2] at hp1_inv; exact (lt_asymm hp1_inv hp2_inv).elim
    · rw [τ.injective heq.2, τ.injective heq.1] at hp1_inv; exact (lt_asymm hp1_inv hp2_inv).elim
    · exact Prod.ext (τ.injective heq.2) (τ.injective heq.1)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, hq_lt, hq_diff⟩
    simp only [ne_eq, decide_eq_decide] at hq_diff
    by_cases hτ : τ⁻¹ q.1 < τ⁻¹ q.2
    · have hσ : ¬ σ⁻¹ q.1 < σ⁻¹ q.2 := fun h ↦ hq_diff (iff_of_true h hτ)
      have hσ' := lt_of_le_of_ne (not_lt.mp hσ) (σ⁻¹.injective.ne hq_lt.ne.symm)
      exact ⟨(τ⁻¹ q.1, τ⁻¹ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, by simpa using hσ'⟩,
        by simp [f, hq_lt]⟩
    · have hτ' := lt_of_le_of_ne (not_lt.mp hτ) (τ⁻¹.injective.ne hq_lt.ne.symm)
      have hσ : σ⁻¹ q.1 < σ⁻¹ q.2 := by by_contra h; exact hq_diff (iff_of_false h hτ)
      exact ⟨(τ⁻¹ q.2, τ⁻¹ q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ', by simpa using hσ⟩,
        by simp [f, lt_asymm hq_lt]⟩

lemma permInvCode_injective (n : ℕ) : Function.Injective (permInvCode (n := n)) := by
  intro σ τ h
  have h0 : PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) = 0 := by
    rw [invCount_mul_left_inv_eq_hamming, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp; simpa [permInvCode] using congrFun h ⟨p, hp⟩
  exact eq_of_inv_mul_eq_one (PaperLib.Equiv.Perm.invCount_eq_zero_iff.mp h0)

private def walshChar {ι : Type*} (S : Finset ι) (u : ι → Bool) : ℝ :=
  ∏ p ∈ S, if u p then (1 : ℝ) else -1

private def walshWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (S : Finset ι) : ℝ :=
  ((1 + q) / 2) ^ (Finset.univ \ S).card * ((1 - q) / 2) ^ S.card

private lemma walshWeight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : |q| ≤ 1)
    (S : Finset ι) : 0 ≤ walshWeight q S := by
  rcases abs_le.mp hq with ⟨hq1, hq2⟩
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

private lemma walshWeight_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq : |q| ≤ 1) (S : Finset ι) :
    ((1 - |q|) / 2) ^ Fintype.card ι ≤ walshWeight q S := by
  have h1 : (1 - |q|) / 2 ≤ (1 + q) / 2 := by have := neg_abs_le q; linarith
  have h2 : (1 - |q|) / 2 ≤ (1 - q) / 2 := by have := le_abs_self q; linarith
  have h0 : 0 ≤ (1 - |q|) / 2 := by linarith
  have hcard : (Finset.univ \ S).card + S.card = Fintype.card ι := by
    have hs : Finset.univ \ S = Sᶜ := by ext x; simp
    rw [hs, Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ S)]
  rw [← hcard, pow_add, walshWeight]
  exact mul_le_mul (pow_le_pow_left₀ h0 h1 _) (pow_le_pow_left₀ h0 h2 _) (pow_nonneg h0 _)
    (pow_nonneg (by linarith [abs_le.mp hq |>.1]) _)

private lemma walsh_fourier_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (u v : ι → Bool) :
    q ^ ((Finset.univ : Finset ι).filter fun p ↦ u p ≠ v p).card =
      ∑ S : Finset ι, walshWeight q S * walshChar S u * walshChar S v := by
  have hfactor : ∀ p : ι,
      (((1 - q) / 2) * ((if u p then 1 else -1) * (if v p then 1 else -1)) + (1 + q) / 2) =
        if u p ≠ v p then q else 1 := fun p ↦ by cases u p <;> cases v p <;> simp <;> ring
  have hprod : ∏ p : ι, (if u p ≠ v p then q else 1) =
      q ^ ((Finset.univ : Finset ι).filter fun p ↦ u p ≠ v p).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [← hprod]; simp_rw [← hfactor]; rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hc : (Sᶜ : Finset ι) = Finset.univ \ S := by ext x; simp
  have h1 : ∏ p ∈ Sᶜ, ((1 + q) / 2) = ((1 + q) / 2) ^ (Finset.univ \ S).card := by
    rw [Finset.prod_const, hc]
  have h2 : ∏ p ∈ S, ((1 - q) / 2 * ((if u p then (1 : ℝ) else -1) *
        (if v p then (1 : ℝ) else -1))) =
      ((1 - q) / 2) ^ S.card * walshChar S u * walshChar S v := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    simp only [walshChar, mul_assoc]
  rw [h1, h2, walshWeight]; ring

private lemma sum_walshChar_mul {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    ∑ S : Finset ι, walshChar S u * walshChar S v =
      if u = v then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have hprod : ∏ p : ι, ((if u p then (1 : ℝ) else -1) * (if v p then 1 else -1) + 1) =
      ∑ S : Finset ι, walshChar S u * walshChar S v := by
    rw [Fintype.prod_add]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]; rfl
  rw [← hprod]; split_ifs with huv
  · subst huv
    have h2 : ∀ p : ι, (if u p then (1 : ℝ) else -1) * (if u p then (1 : ℝ) else -1) + 1 = 2 := by
      intro p; cases u p <;> norm_num
    simp_rw [h2]; simp
  · have hex : ∃ p : ι, u p ≠ v p := by by_contra hall; push Not at hall; exact huv (funext hall)
    obtain ⟨p₀, hp₀⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    cases hp1 : u p₀ <;> cases hp2 : v p₀ <;>
      first | exact (hp₀ (hp1.trans hp2.symm)).elim | norm_num

private lemma norm_sq_sum_walshChar_smul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (S : Finset {p // p ∈ finStrictPairs n})
    (v : Equiv.Perm (Fin n) → E) :
    ‖∑ σ : Equiv.Perm (Fin n), (walshChar S (permInvCode σ) : ℂ) • v σ‖ ^ 2 =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        walshChar S (permInvCode σ) * walshChar S (permInvCode τ) * (⟪v σ, v τ⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]; simp_rw [inner_sum]
  change Complex.re (∑ σ, ∑ τ, _) = _; simp_rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]

private lemma walsh_fourier_perm_eq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (q : ℝ) (v : Equiv.Perm (Fin n) → E) :
    (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) * ⟪v σ, v τ⟫_ℂ).re =
      ∑ S : Finset {p // p ∈ finStrictPairs n}, walshWeight q S *
        ‖∑ σ : Equiv.Perm (Fin n), (walshChar S (permInvCode σ) : ℂ) • v σ‖ ^ 2 := by
  classical
  let ι := {p // p ∈ finStrictPairs n}
  have hham : ∀ σ τ : Equiv.Perm (Fin n),
      PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) =
        ((Finset.univ : Finset ι).filter fun p ↦ permInvCode σ p ≠ permInvCode τ p).card :=
    fun σ τ ↦ by
      rw [invCount_mul_left_inv_eq_hamming]
      refine Finset.card_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).1⟩)
        (fun p hp ↦ by simpa [permInvCode] using (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun q' hq' ↦
          ⟨q'.val, Finset.mem_filter.mpr
            ⟨q'.property, by simpa [permInvCode] using (Finset.mem_filter.mp hq').2⟩, rfl⟩
  calc
    (∑ σ, ∑ τ, (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) * ⟪v σ, v τ⟫_ℂ).re
      = ∑ σ, ∑ τ, q ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) * (⟪v σ, v τ⟫_ℂ).re := by
        simp_rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    _ = ∑ σ, ∑ τ, ∑ S : Finset ι, walshWeight q S *
          (walshChar S (permInvCode σ) * walshChar S (permInvCode τ) * (⟪v σ, v τ⟫_ℂ).re) := by
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [hham σ τ, walsh_fourier_expansion, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ σ, ∑ S : Finset ι, ∑ τ, walshWeight q S *
          (walshChar S (permInvCode σ) * walshChar S (permInvCode τ) * (⟪v σ, v τ⟫_ℂ).re) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ S : Finset ι, ∑ σ, ∑ τ, walshWeight q S *
          (walshChar S (permInvCode σ) * walshChar S (permInvCode τ) * (⟪v σ, v τ⟫_ℂ).re) :=
        Finset.sum_comm
    _ = ∑ S : Finset ι, walshWeight q S *
          ‖∑ σ : Equiv.Perm (Fin n), (walshChar S (permInvCode σ) : ℂ) • v σ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [norm_sq_sum_walshChar_smul S v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Walsh–Fourier kernel nonnegativity**. -/
theorem walsh_fourier_perm_nonneg {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} {q : ℝ} (hq : |q| ≤ 1) (v : Equiv.Perm (Fin n) → E) :
    0 ≤ (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) * ⟪v σ, v τ⟫_ℂ).re := by
  rw [walsh_fourier_perm_eq]
  exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (walshWeight_nonneg hq S) (sq_nonneg _)

/-- **Walsh–Fourier strict positivity**. -/
theorem walsh_fourier_perm_pos {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} {q : ℝ} (hq : |q| ≤ 1) (v : Equiv.Perm (Fin n) → E) :
    (1 - |q|) ^ (n * (n - 1) / 2) * ∑ σ : Equiv.Perm (Fin n), ‖v σ‖ ^ 2 ≤
      (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) * ⟪v σ, v τ⟫_ℂ).re := by
  classical
  let ι := {p // p ∈ finStrictPairs n}
  have hcard : Fintype.card ι = n * (n - 1) / 2 := by rw [Fintype.card_coe, card_finStrictPairs]
  have hparseval : ∑ S : Finset ι,
      ‖∑ σ : Equiv.Perm (Fin n), (walshChar S (permInvCode σ) : ℂ) • v σ‖ ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ σ : Equiv.Perm (Fin n), ‖v σ‖ ^ 2 := by
    simp_rw [norm_sq_sum_walshChar_smul]
    have hswap : ∑ S : Finset ι, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        walshChar S (permInvCode σ) * walshChar S (permInvCode τ) * (⟪v σ, v τ⟫_ℂ).re =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (∑ S : Finset ι, walshChar S (permInvCode σ) * walshChar S (permInvCode τ)) *
          (⟪v σ, v τ⟫_ℂ).re := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · rw [sum_walshChar_mul, ite_eq_left rfl]; congr 1
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v σ)).symm
    · intro τ _ hτσ
      rw [sum_walshChar_mul, ite_eq_right ((permInvCode_injective n).ne (Ne.symm hτσ)), zero_mul]
    · intro habs; exact (habs (Finset.mem_univ σ)).elim
  rw [walsh_fourier_perm_eq]
  calc
    (1 - |q|) ^ (n * (n - 1) / 2) * ∑ σ, ‖v σ‖ ^ 2
      = ((1 - |q|) / 2) ^ Fintype.card ι * ((2 : ℝ) ^ Fintype.card ι * ∑ σ, ‖v σ‖ ^ 2) := by
        rw [← hcard, ← mul_assoc, ← mul_pow]; ring
    _ = ∑ S : Finset ι, ((1 - |q|) / 2) ^ Fintype.card ι *
          ‖∑ σ, (walshChar S (permInvCode σ) : ℂ) • v σ‖ ^ 2 := by rw [← hparseval, Finset.mul_sum]
    _ ≤ ∑ S : Finset ι, walshWeight q S *
          ‖∑ σ, (walshChar S (permInvCode σ) : ℂ) • v σ‖ ^ 2 :=
        Finset.sum_le_sum fun S _ ↦
          mul_le_mul_of_nonneg_right (walshWeight_lower_bound hq S) (sq_nonneg _)
end PermInvCount

/-! ### Part 3: Tensor Powers, Permutation Action, and $q$-Symmetrization Operator -/

section QTensorPower
universe u

/-- Complex inner product space structure on `ULift.{u} ℂ`. -/
local instance instULiftComplexInner : InnerProductSpace ℂ (ULift.{u} ℂ) where
  inner x y := ⟪x.down, y.down⟫_ℂ
  norm_sq_eq_re_inner x := (inner_self_eq_norm_sq (𝕜 := ℂ) x.down).symm
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y c := inner_smul_left x.down y.down c

private lemma ulift_complex_inner_apply (x y : ULift.{u} ℂ) :
    ⟪x, y⟫_ℂ = starRingEnd ℂ x.down * y.down := by
  change ⟪x.down, y.down⟫_ℂ = starRingEnd ℂ x.down * y.down; simp [mul_comm]

private lemma ulift_complex_smul_apply (c : ℂ) (x : ULift.{u} ℂ) :
    c • x = ULift.up (c * x.down) := rfl

/-- Complex inner product space record in universe `u` for structural recursion on tensor powers. -/
structure QTensorPowerSpace : Type (u + 1) where
  /-- Underlying carrier type of the tensor power. -/
  carrier : Type u
  /-- Normed additive group instance on `carrier`. -/
  instNACG : NormedAddCommGroup carrier
  /-- Complex inner product space instance on `carrier`. -/
  instIPS : @InnerProductSpace ℂ carrier _ instNACG.toSeminormedAddCommGroup

/-- Recursive construction of left-prepended tensor-power inner product spaces. -/
@[expose, reducible] def qTensorPowerSpace (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : ℕ → QTensorPowerSpace.{u}
  | 0 => ⟨ULift.{u} ℂ, inferInstance, inferInstance⟩
  | n + 1 =>
    let P := qTensorPowerSpace E n
    let _ : NormedAddCommGroup P.carrier := P.instNACG
    let _ : InnerProductSpace ℂ P.carrier := P.instIPS
    ⟨E ⊗[ℂ] P.carrier, TensorProduct.instNormedAddCommGroup, TensorProduct.instInnerProductSpace⟩

/-- Left-associated complex tensor powers $E^{\otimes n}$ of a complex inner product space $E$. -/
abbrev QTensorPower (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) : Type u :=
  (qTensorPowerSpace E n).carrier

/-- Normed additive group structure on `QTensorPower E n`. -/
@[reducible] instance instNormedAddCommGroupQTensorPower (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (n : ℕ) : NormedAddCommGroup (QTensorPower E n) :=
  (qTensorPowerSpace E n).instNACG

/-- Complex inner product space structure on `QTensorPower E n`. -/
@[reducible] instance instInnerProductSpaceQTensorPower (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (n : ℕ) : InnerProductSpace ℂ (QTensorPower E n) :=
  (qTensorPowerSpace E n).instIPS

lemma qTensorPower_inner_tmul {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) (u₁ u₂ : E) (v₁ v₂ : QTensorPower E n) :
    ⟪(u₁ ⊗ₜ[ℂ] v₁ : QTensorPower E (n + 1)), (u₂ ⊗ₜ[ℂ] v₂ : QTensorPower E (n + 1))⟫_ℂ =
      ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := rfl

/-- Elementary tensor $v(0) \otimes \cdots \otimes v(n - 1) \in E^{\otimes n}$. -/
@[expose] def qTensorTuple {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    {n : ℕ} → (Fin n → E) → QTensorPower E n
  | 0, _ => ULift.up 1
  | n + 1, v => v 0 ⊗ₜ[ℂ] qTensorTuple (fun i : Fin n ↦ v i.succ)

@[simp] lemma qTensorTuple_zero {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Fin 0 → E) : qTensorTuple v = ULift.up (1 : ℂ) := rfl

@[simp] lemma qTensorTuple_succ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (v : Fin (n + 1) → E) :
    qTensorTuple v = v 0 ⊗ₜ[ℂ] qTensorTuple (fun i : Fin n ↦ v i.succ) := rfl

@[simp] lemma inner_qTensorTuple {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ∀ {n : ℕ} (u v : Fin n → E), ⟪qTensorTuple u, qTensorTuple v⟫_ℂ = ∏ i : Fin n, ⟪u i, v i⟫_ℂ
  | 0, _, _ => by rw [qTensorTuple_zero, qTensorTuple_zero, ulift_complex_inner_apply]; simp
  | n + 1, u, v => by
    rw [qTensorTuple_succ, qTensorTuple_succ, qTensorPower_inner_tmul n,
      inner_qTensorTuple, Fin.prod_univ_succ]

/-- Multilinear map $(\mathrm{Fin}\,n \to E) \to E^{\otimes n}$ sending $v$ to `qTensorTuple v`. -/
def qTensorMultilinear (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (n : ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin n ↦ E) (QTensorPower E n)
  | 0 => { toFun := qTensorTuple, map_update_add' := fun _ i ↦ Fin.elim0 i,
           map_update_smul' := fun _ i ↦ Fin.elim0 i }
  | n + 1 =>
    LinearMap.uncurryLeft
      { toFun := fun u ↦ (TensorProduct.mk ℂ E (QTensorPower E n) u).compMultilinearMap
          (qTensorMultilinear E n)
        map_add' := fun u₁ u₂ ↦ by ext m; exact TensorProduct.add_tmul u₁ u₂ _
        map_smul' := fun c u ↦ by ext m; exact TensorProduct.smul_tmul' c u _ }

@[simp] lemma qTensorMultilinear_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ∀ (n : ℕ) (v : Fin n → E), qTensorMultilinear E n v = qTensorTuple v
  | 0, _ => rfl
  | n + 1, v => by
    change v 0 ⊗ₜ[ℂ] qTensorMultilinear E n (Fin.tail v) = qTensorTuple v
    rw [qTensorMultilinear_apply n (Fin.tail v)]; rfl

/-- Universal linear map lifting a multilinear map $M : (\mathrm{Fin}\,n \to E) \to F$ to
$E^{\otimes n} \to F$. -/
def qTensorPowerLift {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℂ F] :
    (n : ℕ) → MultilinearMap (RingHom.id ℂ) (fun _ : Fin n ↦ E) F →ₗ[ℂ] (QTensorPower E n →ₗ[ℂ] F)
  | 0 =>
    { toFun := fun M ↦
        { toFun := fun c ↦ c.down • M 0
          map_add' := fun c₁ c₂ ↦ add_smul c₁.down c₂.down (M 0)
          map_smul' := fun a c ↦ mul_smul a c.down (M 0) }
      map_add' := fun M₁ M₂ ↦ by ext c; exact smul_add c.down (M₁ 0) (M₂ 0)
      map_smul' := fun a M ↦ by ext c; exact smul_comm c.down a (M 0) }
  | n + 1 =>
    { toFun := fun M ↦ TensorProduct.lift ((qTensorPowerLift n).comp M.curryLeft)
      map_add' := fun M₁ M₂ ↦ TensorProduct.ext' fun u x ↦ by
        change qTensorPowerLift n (M₁.curryLeft u + M₂.curryLeft u) x =
          qTensorPowerLift n (M₁.curryLeft u) x + qTensorPowerLift n (M₂.curryLeft u) x
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun a M ↦ TensorProduct.ext' fun u x ↦ by
        change qTensorPowerLift n (a • M.curryLeft u) x = a • qTensorPowerLift n (M.curryLeft u) x
        rw [map_smul, LinearMap.smul_apply] }

lemma qTensorPowerLift_zero_apply {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {F : Type*} [AddCommGroup F] [Module ℂ F]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 0 ↦ E) F) (c : QTensorPower E 0) :
    qTensorPowerLift 0 M c = c.down • M 0 := by rfl

lemma qTensorPowerLift_succ_tmul {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℂ F] (n : ℕ)
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) ↦ E) F) (u : E)
    (x : QTensorPower E n) :
    qTensorPowerLift (n + 1) M (u ⊗ₜ[ℂ] x) = qTensorPowerLift n (M.curryLeft u) x := by rfl

@[simp] lemma qTensorPowerLift_qTensorTuple {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {F : Type*} [AddCommGroup F] [Module ℂ F] :
    ∀ {n : ℕ} (M : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n ↦ E) F) (v : Fin n → E),
      qTensorPowerLift n M (qTensorTuple v) = M v
  | 0, M, _ => by
    rw [qTensorTuple_zero, qTensorPowerLift_zero_apply, one_smul]
    congr 1; exact Subsingleton.elim _ _
  | n + 1, M, v => by
    rw [qTensorTuple_succ, qTensorPowerLift_succ_tmul, qTensorPowerLift_qTensorTuple,
      MultilinearMap.curryLeft_apply]
    congr 1; exact Fin.cons_self_tail v

/-- Induction principle on `QTensorPower E n` reducing to `qTensorTuple` elementary tensors. -/
theorem qTensorPower_induction {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (P : QTensorPower E n → Prop) (h0 : P 0)
    (htuple : ∀ (c : ℂ) (v : Fin n → E), P (c • qTensorTuple v))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : QTensorPower E n) : P x := by
  induction n with
  | zero =>
    have hx : x = x.down • qTensorTuple (0 : Fin 0 → E) := by
      apply ULift.ext; change x.down = (x.down • (ULift.up.{u} (1 : ℂ))).down
      rw [ulift_complex_smul_apply, mul_one]
    rw [hx]; exact htuple x.down 0
  | succ n ih =>
    refine TensorProduct.inductionOn x (fun u y ↦ ?_) hadd
    refine ih (fun z ↦ P (u ⊗ₜ[ℂ] z)) (by rw [TensorProduct.tmul_zero]; exact h0) (fun c v ↦ ?_)
      (fun _ _ hy₁ hy₂ ↦ by rw [TensorProduct.tmul_add]; exact hadd _ _ hy₁ hy₂) y
    rw [TensorProduct.tmul_smul]; simpa [qTensorTuple_succ] using htuple c (Fin.cons u v)

lemma qTensorPower_linearMap_ext {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℂ F] {n : ℕ} {A B : QTensorPower E n →ₗ[ℂ] F}
    (h : ∀ v : Fin n → E, A (qTensorTuple v) = B (qTensorTuple v)) : A = B := by
  ext x; exact qTensorPower_induction (fun z ↦ A z = B z) (by rw [map_zero, map_zero])
    (fun c v ↦ by rw [map_smul, map_smul, h v])
    (fun _ _ hy₁ hy₂ ↦ by rw [map_add, map_add, hy₁, hy₂]) x

/-- Linear action of a permutation $\sigma \in S_n$ on `QTensorPower E n`. -/
def permTensorLinear {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) : QTensorPower E n →ₗ[ℂ] QTensorPower E n :=
  qTensorPowerLift n ((qTensorMultilinear E n).domDomCongr σ)

@[simp] lemma permTensorLinear_qTensorTuple {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    permTensorLinear σ (qTensorTuple v) = qTensorTuple (v ∘ σ) := by
  rw [permTensorLinear, qTensorPowerLift_qTensorTuple, MultilinearMap.domDomCongr_apply,
    qTensorMultilinear_apply]; rfl

lemma permTensorLinear_one {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) :
    permTensorLinear (1 : Equiv.Perm (Fin n)) =
      (LinearMap.id : QTensorPower E n →ₗ[ℂ] QTensorPower E n) :=
  qTensorPower_linearMap_ext fun v ↦ by simp

lemma permTensorLinear_comp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (permTensorLinear σ : QTensorPower E n →ₗ[ℂ] QTensorPower E n) ∘ₗ permTensorLinear τ =
      permTensorLinear (τ * σ) :=
  qTensorPower_linearMap_ext fun _ ↦ by
    simp only [LinearMap.comp_apply, permTensorLinear_qTensorTuple]; rfl

lemma inner_permTensorLinear {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : QTensorPower E n) :
    ⟪permTensorLinear σ x, permTensorLinear σ y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine qTensorPower_induction (fun z ↦ ⟪permTensorLinear σ z, permTensorLinear σ y⟫_ℂ = ⟪z, y⟫_ℂ)
    (by rw [map_zero, inner_zero_left, inner_zero_left]) (fun c₁ u ↦ ?_)
    (fun _ _ hx₁ hx₂ ↦ by rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]) x
  refine qTensorPower_induction
    (fun z ↦ ⟪permTensorLinear σ (c₁ • qTensorTuple u), permTensorLinear σ z⟫_ℂ =
      ⟪c₁ • qTensorTuple u, z⟫_ℂ)
    (by rw [map_zero, inner_zero_right, inner_zero_right]) (fun c₂ v ↦ ?_)
    (fun _ _ hy₁ hy₂ ↦ by rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]) y
  simp only [map_smul, inner_smul_left, inner_smul_right, permTensorLinear_qTensorTuple,
    inner_qTensorTuple]
  congr 2; exact Equiv.prod_comp σ (fun i ↦ ⟪u i, v i⟫_ℂ)

/-- Unitary permutation representation of $\sigma \in S_n$ on `QTensorPower E n`. -/
def permTensorAction {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) : QTensorPower E n →ₗᵢ[ℂ] QTensorPower E n :=
  (permTensorLinear σ).isometryOfInner (inner_permTensorLinear σ)

@[simp] lemma permTensorAction_toLinearMap {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permTensorAction σ : QTensorPower E n →ₗᵢ[ℂ] QTensorPower E n).toLinearMap =
      permTensorLinear σ := by rfl

lemma permTensorAction_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : QTensorPower E n) :
    permTensorAction σ x = permTensorLinear σ x := by rfl

@[simp] lemma permTensorAction_qTensorTuple {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    permTensorAction σ (qTensorTuple v) = qTensorTuple (v ∘ σ) :=
  permTensorLinear_qTensorTuple σ v

lemma inner_permTensorAction_left {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : QTensorPower E n) :
    ⟪permTensorAction σ x, y⟫_ℂ = ⟪x, permTensorAction σ⁻¹ y⟫_ℂ := by
  have hy : y = permTensorAction σ (permTensorAction σ⁻¹ y) := by
    change y = (permTensorLinear σ ∘ₗ permTensorLinear σ⁻¹) y
    rw [permTensorLinear_comp, inv_mul_cancel, permTensorLinear_one, LinearMap.id_apply]
  conv_lhs => rw [hy]; exact (permTensorAction σ).inner_map_map x (permTensorAction σ⁻¹ y)

lemma inner_permTensorAction_permTensorAction {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x y : QTensorPower E n) :
    ⟪permTensorAction σ x, permTensorAction τ y⟫_ℂ =
      ⟪x, permTensorAction (τ * σ⁻¹) y⟫_ℂ := by
  rw [inner_permTensorAction_left]
  change ⟪x, (permTensorLinear σ⁻¹ ∘ₗ permTensorLinear τ) y⟫_ℂ =
    ⟪x, permTensorLinear (τ * σ⁻¹) y⟫_ℂ
  rw [permTensorLinear_comp]

/-- The $q$-symmetrization operator $P_q^{(n)}$ on `QTensorPower E n`. -/
def qSymmOp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (n : ℕ) : QTensorPower E n →ₗ[ℂ] QTensorPower E n :=
  ∑ σ : Equiv.Perm (Fin n),
    (q : ℂ) ^ PaperLib.Equiv.Perm.invCount σ • (permTensorAction σ).toLinearMap

lemma qSymmOp_apply {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (n : ℕ) (x : QTensorPower E n) :
    qSymmOp q n x = ∑ σ : Equiv.Perm (Fin n),
      (q : ℂ) ^ PaperLib.Equiv.Perm.invCount σ • permTensorAction σ x := by
  rw [qSymmOp, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- `qSymmOp q n` is symmetric with respect to the untwisted tensor-power inner product. -/
theorem isSymmetric_qSymmOp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (n : ℕ) : (qSymmOp (E := E) q n).IsSymmetric := fun x y ↦ by
  rw [qSymmOp_apply, qSymmOp_apply, sum_inner, inner_sum]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_permTensorAction_left]
  simp [Equiv.inv_apply, PaperLib.Equiv.Perm.invCount_inv, ← Complex.ofReal_pow,
    Complex.conj_ofReal]

lemma inner_qSymmOp_eq_walsh_sum {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) (n : ℕ) (x : QTensorPower E n) :
    (n.factorial : ℂ) * ⟪x, qSymmOp q n x⟫_ℂ =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) *
          ⟪permTensorAction σ⁻¹ x, permTensorAction τ⁻¹ x⟫_ℂ := by
  have hconst : ∑ _σ : Equiv.Perm (Fin n), ⟪x, qSymmOp q n x⟫_ℂ =
      (n.factorial : ℂ) * ⟪x, qSymmOp q n x⟫_ℂ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← hconst]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [qSymmOp_apply, inner_sum]
  refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft σ)) _ _ fun ρ ↦ ?_
  change ⟪x, (q : ℂ) ^ PaperLib.Equiv.Perm.invCount ρ • permTensorAction ρ x⟫_ℂ =
    (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * (σ * ρ⁻¹)) *
      ⟪permTensorAction σ⁻¹ x, permTensorAction (σ * ρ⁻¹)⁻¹ x⟫_ℂ
  have h1 : σ⁻¹ * (σ * ρ⁻¹) = ρ⁻¹ := by group
  have h2 : (σ * ρ⁻¹)⁻¹ * σ⁻¹⁻¹ = ρ := by group
  rw [h1, PaperLib.Equiv.Perm.invCount_inv, inner_smul_right,
    inner_permTensorAction_permTensorAction, h2]

/-- Nonnegativity of $\mathrm{Re}\,\langle x, P_q^{(n)} x \rangle_0$ for $|q| \le 1$. -/
theorem re_inner_qSymmOp_nonneg {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : ℝ} (hq : |q| ≤ 1) (n : ℕ) (x : QTensorPower E n) :
    0 ≤ (⟪x, qSymmOp q n x⟫_ℂ).re := by
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul : (n.factorial : ℝ) * (⟪x, qSymmOp q n x⟫_ℂ).re =
      (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) *
          ⟪permTensorAction σ⁻¹ x, permTensorAction τ⁻¹ x⟫_ℂ).re := by
    have h := congrArg Complex.re (inner_qSymmOp_eq_walsh_sum q n x)
    rwa [← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h
  have hpos := walsh_fourier_perm_nonneg hq (fun σ : Equiv.Perm (Fin n) ↦ permTensorAction σ⁻¹ x)
  nlinarith

/-- Strict coercivity lower bound for $\mathrm{Re}\,\langle x, P_q^{(n)} x \rangle_0$. -/
theorem re_inner_qSymmOp_ge {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : ℝ} (hq : |q| ≤ 1) (n : ℕ) (x : QTensorPower E n) :
    (1 - |q|) ^ (n * (n - 1) / 2) * ‖x‖ ^ 2 ≤ (⟪x, qSymmOp q n x⟫_ℂ).re := by
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul : (n.factorial : ℝ) * (⟪x, qSymmOp q n x⟫_ℂ).re =
      (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (q : ℂ) ^ PaperLib.Equiv.Perm.invCount (σ⁻¹ * τ) *
          ⟪permTensorAction σ⁻¹ x, permTensorAction τ⁻¹ x⟫_ℂ).re := by
    have h := congrArg Complex.re (inner_qSymmOp_eq_walsh_sum q n x)
    rwa [← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h
  have hpos := walsh_fourier_perm_pos hq (fun σ : Equiv.Perm (Fin n) ↦ permTensorAction σ⁻¹ x)
  have hnorm_sum : ∑ σ : Equiv.Perm (Fin n), ‖permTensorAction σ⁻¹ x‖ ^ 2 =
      (n.factorial : ℝ) * ‖x‖ ^ 2 := by
    simp_rw [LinearIsometry.norm_map]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hnorm_sum, ← mul_assoc, mul_comm ((1 - |q|) ^ _), mul_assoc] at hpos
  exact le_of_mul_le_mul_left (hpos.trans_eq hmul.symm) hfac
end QTensorPower

/-! ### Part 3: Algebraic $q$-Fock Space and Hilbert Completion -/

section QFockSpace
universe u

private lemma inner_toLp_ofReal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H) :
    ⟪WithLp.toLp 2 (TauCeti.Complexification.ofReal f),
      WithLp.toLp 2 (TauCeti.Complexification.ofReal g)⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  apply Complex.ext <;>
    simp

/-- Clamped deformation parameter $\mathrm{clamp}_{[-1,1]}(q) = \max(-1, \min(1, q))$. -/
@[expose] def qClamp (q : ℝ) : ℝ := max (-1) (min 1 q)

lemma qClamp_eq_of_mem {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q ≤ 1) : qClamp q = q := by
  rw [qClamp, min_eq_right hq2, max_eq_right hq1]

lemma abs_qClamp_le_one (q : ℝ) : |qClamp q| ≤ 1 := by
  rw [qClamp, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Algebraic pre-Hilbert $q$-Fock space over a real inner product space $H$. -/
@[expose] def QFockPre (_q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Type u :=
  ⨁ n : ℕ, QTensorPower (WithLp 2 (TauCeti.Complexification H)) n

namespace QFockPre
variable {q : ℝ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Underlying graded vector in $\bigoplus_{n \ge 0} \mathcal{H}_{\mathbb{C}}^{\otimes n}$. -/
@[expose] def vec (x : QFockPre q H) :
    ⨁ n : ℕ, QTensorPower (WithLp 2 (TauCeti.Complexification H)) n := x

@[ext] lemma ext {x y : QFockPre q H} (h : ∀ n, x.vec n = y.vec n) : x = y := DFinsupp.ext h

/-- Additive commutative group structure inherited from the direct sum. -/
instance instAddCommGroup : AddCommGroup (QFockPre q H) :=
  inferInstanceAs (AddCommGroup (⨁ n : ℕ, QTensorPower (WithLp 2 (TauCeti.Complexification H)) n))

/-- Complex module structure inherited from the direct sum. -/
instance instModuleComplex : Module ℂ (QFockPre q H) :=
  inferInstanceAs (Module ℂ (⨁ n : ℕ, QTensorPower (WithLp 2 (TauCeti.Complexification H)) n))

@[simp] lemma zero_vec : (0 : QFockPre q H).vec = 0 := rfl

@[simp] lemma add_vec (x y : QFockPre q H) : (x + y).vec = x.vec + y.vec := rfl

@[simp] lemma neg_vec (x : QFockPre q H) : (-x).vec = -x.vec := rfl

@[simp] lemma sub_vec (x y : QFockPre q H) : (x - y).vec = x.vec - y.vec := rfl

@[simp] lemma smul_vec (c : ℂ) (x : QFockPre q H) : (c • x).vec = c • x.vec := rfl

/-- Degree-$n$ homogeneous inclusion into `QFockPre q H`. -/
@[expose] def single (q : ℝ) (n : ℕ) :
    QTensorPower (WithLp 2 (TauCeti.Complexification H)) n →ₗ[ℂ] QFockPre q H :=
  DirectSum.lof ℂ ℕ (QTensorPower (WithLp 2 (TauCeti.Complexification H))) n

@[simp] lemma single_vec (q : ℝ) (n : ℕ)
    (v : QTensorPower (WithLp 2 (TauCeti.Complexification H)) n) :
    (single q n v).vec =
      DirectSum.lof ℂ ℕ (QTensorPower (WithLp 2 (TauCeti.Complexification H))) n v := rfl

/-- Induction principle on `QFockPre q H` reducing to `single q n v`. -/
theorem induction_on (P : QFockPre q H → Prop) (h0 : P 0)
    (hsingle : ∀ n v, P (single q n v))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : QFockPre q H) : P x := by
  induction x using DirectSum.induction_on with
  | zero => exact h0
  | of n u => rw [← DirectSum.lof_eq_of ℂ]; exact hsingle n u
  | add v₁ v₂ ih₁ ih₂ => exact hadd v₁ v₂ ih₁ ih₂

/-- The $q$-deformed inner product on `QFockPre q H` (using `qClamp q`). -/
@[expose] def qPreInner (x y : QFockPre q H) : ℂ := by
  classical
  exact ∑ n ∈ x.vec.support ∪ y.vec.support, ⟪x.vec n, qSymmOp (qClamp q) n (y.vec n)⟫_ℂ

lemma qPreInner_eq_sum (x y : QFockPre q H) {s : Finset ℕ} (hx : ∀ n, x.vec n ≠ 0 → n ∈ s) :
    qPreInner x y = ∑ n ∈ s, ⟪x.vec n, qSymmOp (qClamp q) n (y.vec n)⟫_ℂ := by
  classical
  dsimp [qPreInner]
  have hzero : ∀ (t : Finset ℕ) (n : ℕ), n ∉ t → (∀ m, x.vec m ≠ 0 → m ∈ t) →
      ⟪x.vec n, qSymmOp (qClamp q) n (y.vec n)⟫_ℂ = 0 := fun _ n hnt ht ↦ by
    have hxn : x.vec n = 0 := by by_contra hne; exact hnt (ht n hne)
    rw [hxn, inner_zero_left]
  have h1 : ∑ n ∈ x.vec.support ∪ y.vec.support, ⟪x.vec n, qSymmOp (qClamp q) n (y.vec n)⟫_ℂ =
      ∑ n ∈ x.vec.support, ⟪x.vec n, qSymmOp (qClamp q) n (y.vec n)⟫_ℂ :=
    (Finset.sum_subset Finset.subset_union_left fun n _ hn ↦
      hzero _ n hn fun _ hm ↦ DFinsupp.mem_support_iff.mpr hm).symm
  exact h1.trans <| Finset.sum_subset (fun n hn ↦ hx n (DFinsupp.mem_support_iff.mp hn))
    fun n _ hn ↦ hzero _ n hn fun _ hm ↦ DFinsupp.mem_support_iff.mpr hm

/-- `PreInnerProductSpace.Core` structure on `QFockPre q H`. -/
@[expose, instance_reducible] def preInnerCore (q : ℝ) (H : Type u)
    {_ : NormedAddCommGroup H} {_ : InnerProductSpace ℝ H} :
    PreInnerProductSpace.Core ℂ (QFockPre q H) where
  inner := qPreInner
  conj_inner_symm x y := by
    classical
    let s := x.vec.support ∪ y.vec.support
    rw [qPreInner_eq_sum y x (s := s)
        (fun _ h ↦ Finset.mem_union_right _ (DFinsupp.mem_support_iff.mpr h)),
      qPreInner_eq_sum x y (s := s)
        (fun _ h ↦ Finset.mem_union_left _ (DFinsupp.mem_support_iff.mpr h)), map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_conj_symm, isSymmetric_qSymmOp (qClamp q) n (x.vec n) (y.vec n)]
  re_inner_nonneg x := by
    classical
    rw [qPreInner_eq_sum x x (s := x.vec.support) (fun _ h ↦ DFinsupp.mem_support_iff.mpr h),
      map_sum]
    exact Finset.sum_nonneg fun n _ ↦ re_inner_qSymmOp_nonneg (abs_qClamp_le_one q) n (x.vec n)
  add_left x y z := by
    classical
    let s := x.vec.support ∪ y.vec.support
    have hx : ∀ n, x.vec n ≠ 0 → n ∈ s :=
      fun _ h ↦ Finset.mem_union_left _ (DFinsupp.mem_support_iff.mpr h)
    have hy : ∀ n, y.vec n ≠ 0 → n ∈ s :=
      fun _ h ↦ Finset.mem_union_right _ (DFinsupp.mem_support_iff.mpr h)
    have hxy : ∀ n, (x + y).vec n ≠ 0 → n ∈ s := fun n h ↦ by
      by_contra hns
      have h1 : x.vec n = 0 := by by_contra h1; exact hns (hx n h1)
      have h2 : y.vec n = 0 := by by_contra h2; exact hns (hy n h2)
      exact h (by simp [h1, h2])
    rw [qPreInner_eq_sum (x + y) z hxy, qPreInner_eq_sum x z hx, qPreInner_eq_sum y z hy,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [inner_add_left]
  smul_left x y c := by
    classical
    have hx : ∀ n, x.vec n ≠ 0 → n ∈ x.vec.support := fun _ h ↦ DFinsupp.mem_support_iff.mpr h
    have hcx : ∀ n, (c • x).vec n ≠ 0 → n ∈ x.vec.support := fun n h ↦
      hx n fun h0 ↦ h (by rw [smul_vec, DirectSum.smul_apply, h0, smul_zero])
    rw [qPreInner_eq_sum (c • x) y hcx, qPreInner_eq_sum x y hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_vec, DirectSum.smul_apply, inner_smul_left]

/-- Local `PreInnerProductSpace.Core` instance on `QFockPre q H`. -/
local instance instPreCore : PreInnerProductSpace.Core ℂ (QFockPre q H) :=
  preInnerCore q H

/-- Seminormed additive group structure on `QFockPre q H`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (QFockPre q H) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

/-- Pre-Hilbert complex inner product space structure on `QFockPre q H`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (QFockPre q H) :=
  InnerProductSpace.ofCore (preInnerCore q H)

lemma inner_eq_sum (x y : QFockPre q H) {s : Finset ℕ} (hx : ∀ n, x.vec n ≠ 0 → n ∈ s) :
    ⟪x, y⟫_ℂ = ∑ n ∈ s, ⟪x.vec n, qSymmOp (qClamp q) n (y.vec n)⟫_ℂ :=
  qPreInner_eq_sum x y hx

@[simp] lemma inner_single_right (n : ℕ) (x : QFockPre q H)
    (v : QTensorPower (WithLp 2 (TauCeti.Complexification H)) n) :
    ⟪x, single q n v⟫_ℂ = ⟪x.vec n, qSymmOp (qClamp q) n v⟫_ℂ := by
  classical
  have hx : ∀ m, x.vec m ≠ 0 → m ∈ insert n x.vec.support :=
    fun _ hm ↦ Finset.mem_insert_of_mem (DFinsupp.mem_support_iff.mpr hm)
  rw [inner_eq_sum x _ hx, Finset.sum_eq_single n]
  · rw [single_vec, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · intro m _ hmn
    rw [single_vec, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne n m v hmn, map_zero,
      inner_zero_right]
  · intro hn; exact (hn (Finset.mem_insert_self n _)).elim

@[simp] lemma inner_single_left (n : ℕ)
    (u : QTensorPower (WithLp 2 (TauCeti.Complexification H)) n) (y : QFockPre q H) :
    ⟪single q n u, y⟫_ℂ = ⟪u, qSymmOp (qClamp q) n (y.vec n)⟫_ℂ := by
  rw [← inner_conj_symm, inner_single_right, inner_conj_symm,
    isSymmetric_qSymmOp (qClamp q) n u (y.vec n)]

lemma inner_single_single (m n : ℕ)
    (u : QTensorPower (WithLp 2 (TauCeti.Complexification H)) m)
    (v : QTensorPower (WithLp 2 (TauCeti.Complexification H)) n) :
    ⟪single q m u, single q n v⟫_ℂ =
      if h : m = n then ⟪h ▸ u, qSymmOp (qClamp q) n v⟫_ℂ else 0 := by
  rw [inner_single_right]
  split_ifs with h
  · subst h; rw [single_vec, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · rw [single_vec, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne m n u (Ne.symm h), inner_zero_left]

lemma inner_single_same (n : ℕ)
    (u v : QTensorPower (WithLp 2 (TauCeti.Complexification H)) n) :
    ⟪single q n u, single q n v⟫_ℂ = ⟪u, qSymmOp (qClamp q) n v⟫_ℂ := by
  rw [inner_single_single, dite_eq_left rfl]

lemma norm_sq_eq_sum (x : QFockPre q H) {s : Finset ℕ} (hx : ∀ n, x.vec n ≠ 0 → n ∈ s) :
    ‖x‖ ^ 2 = ∑ n ∈ s, ‖single q n (x.vec n)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_sum x x hx, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_single_same]

/-- When $-1 < q < 1$, the $q$-deformed inner product on `QFockPre q H` is strictly positive
definite: $\|x\|_q = 0 \implies x = 0$. -/
theorem eq_zero_of_norm_eq_zero {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) {x : QFockPre q H}
    (hx : ‖x‖ = 0) : x = 0 := by
  classical
  have hclamp : qClamp q = q := qClamp_eq_of_mem hq1.le hq2.le
  have habs : |q| < 1 := abs_lt.mpr ⟨hq1, hq2⟩
  have hsq : ∑ n ∈ x.vec.support, ‖single q n (x.vec n)‖ ^ 2 = 0 := by
    rw [← norm_sq_eq_sum x (fun _ h ↦ DFinsupp.mem_support_iff.mpr h), hx, sq_eq_zero_iff]
  ext n; rw [zero_vec, DirectSum.zero_apply]
  by_cases hn : n ∈ x.vec.support
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq n hn
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_single_same, hclamp] at hterm
    change (⟪x.vec n, qSymmOp q n (x.vec n)⟫_ℂ).re = 0 at hterm
    have hge := re_inner_qSymmOp_ge habs.le n (x.vec n)
    have hpow : 0 < (1 - |q|) ^ (n * (n - 1) / 2) := pow_pos (sub_pos.mpr habs) _
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  · by_contra hne; exact hn (DFinsupp.mem_support_iff.mpr hne)
end QFockPre

/-- **The $q$-deformed Fock space** $\Gamma_q(\mathcal{H})$, realized as the Hilbert completion
of `QFockPre q H`. -/
abbrev QFockSpace (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Type u :=
  UniformSpace.Completion (QFockPre q H)

/-- Canonical continuous $\mathbb{C}$-linear isometric map into `QFockSpace q H`. -/
@[expose] def toQFockSpace (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    QFockPre q H →L[ℂ] QFockSpace q H := UniformSpace.Completion.toComplL

@[simp] lemma inner_toQFockSpace {q : ℝ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : QFockPre q H) : ⟪toQFockSpace q H x, toQFockSpace q H y⟫_ℂ = ⟪x, y⟫_ℂ :=
  UniformSpace.Completion.inner_coe x y

@[simp] lemma norm_toQFockSpace {q : ℝ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : QFockPre q H) : ‖toQFockSpace q H x‖ = ‖x‖ := UniformSpace.Completion.norm_coe x

/-- For $-1 < q < 1$, `toQFockSpace q H` is injective. -/
theorem toQFockSpace_injective {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1)
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (toQFockSpace q H) := fun x y hxy ↦ by
  have hsub : toQFockSpace q H (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm : ‖x - y‖ = 0 := by rw [← norm_toQFockSpace, hsub, norm_zero]
  exact sub_eq_zero.mp (QFockPre.eq_zero_of_norm_eq_zero hq1 hq2 hnorm)

/-- Algebraic pure tensor in `QTensorPower (WithLp 2 (TauCeti.Complexification H)) fs.length`. -/
@[expose] def qListTensor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (fs : List H) → QTensorPower (WithLp 2 (TauCeti.Complexification H)) fs.length
  | [] => ULift.up 1
  | f :: fs => WithLp.toLp 2 (TauCeti.Complexification.ofReal f) ⊗ₜ[ℂ] qListTensor fs

lemma qListTensor_eq_qTensorTuple {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∀ (fs : List H),
      qListTensor fs =
        qTensorTuple (fun j : Fin fs.length ↦
          WithLp.toLp 2 (TauCeti.Complexification.ofReal fs[j]))
  | [] => rfl
  | _ :: fs => by
    simp only [qListTensor, List.length_cons, qTensorTuple_succ]
    congr 1; exact qListTensor_eq_qTensorTuple fs

/-- Pre-completed pure tensor $f_1 \otimes \cdots \otimes f_n$ in `QFockPre q H`. -/
@[expose] def qPureTensorPre (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fs : List H) : QFockPre q H := QFockPre.single q fs.length (qListTensor fs)

lemma qPureTensorPre_def (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fs : List H) : qPureTensorPre q fs = QFockPre.single q fs.length (qListTensor fs) := rfl

/-- Pre-completed vacuum vector $\Phi \in \mathrm{QFockPre}\,q\,H$. -/
@[expose] def qVacuumPre (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    QFockPre q H := qPureTensorPre q ([] : List H)

lemma qVacuumPre_def (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    qVacuumPre q H = qPureTensorPre q ([] : List H) := rfl

/-- Unit vacuum vector $\Phi \in \Gamma_q(\mathcal{H})$. -/
@[expose] def qVacuum (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    QFockSpace q H := toQFockSpace q H (qVacuumPre q H)

lemma qVacuum_def (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    qVacuum q H = toQFockSpace q H (qVacuumPre q H) := rfl

/-- Elementary tensor vector $f_1 \otimes \cdots \otimes f_n \in \Gamma_q(\mathcal{H})$. -/
@[expose] def qPureTensor (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fs : List H) : QFockSpace q H := toQFockSpace q H (qPureTensorPre q fs)

lemma qPureTensor_def (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (fs : List H) : qPureTensor q fs = toQFockSpace q H (qPureTensorPre q fs) := rfl

@[simp] lemma qPureTensor_nil (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    qPureTensor q ([] : List H) = qVacuum q H := rfl

lemma inner_qVacuum_self (q : ℝ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : ⟪qVacuum q H, qVacuum q H⟫_ℂ = 1 := by
  rw [qVacuum, inner_toQFockSpace, qVacuumPre, qPureTensorPre, QFockPre.inner_single_same,
    qSymmOp_apply]
  simp only [List.length_nil]
  rw [Finset.univ_unique, Unique.default_eq 1, Finset.sum_singleton,
    PaperLib.Equiv.Perm.invCount_one, pow_zero, one_smul, permTensorAction_apply,
    permTensorLinear_one, LinearMap.id_apply, qListTensor, ulift_complex_inner_apply]
  simp

@[simp] lemma norm_qVacuum (q : ℝ) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ‖qVacuum q H‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_qVacuum_self, RCLike.one_re]

lemma inner_qTensorTuple_qSymmOp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) {n : ℕ} (u v : Fin n → E) :
    ⟪qTensorTuple u, qSymmOp q n (qTensorTuple v)⟫_ℂ =
      ∑ σ : Equiv.Perm (Fin n),
        (q : ℂ) ^ PaperLib.Equiv.Perm.invCount σ * ∏ j : Fin n, ⟪u j, v (σ j)⟫_ℂ := by
  rw [qSymmOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [inner_smul_right, permTensorAction_qTensorTuple, inner_qTensorTuple]; rfl

private lemma inner_cast_qSymmOp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : ℝ) {m k : ℕ} (h : m = k) (u : QTensorPower E m) (v : Fin k → E) :
    ⟪h ▸ u, qSymmOp q k (qTensorTuple v)⟫_ℂ =
      ⟪u, qSymmOp q m (qTensorTuple (fun j : Fin m ↦ v ⟨j, by omega⟩))⟫_ℂ := by subst h; rfl

/-- **The $q$-deformed scalar product of elementary tensors**. -/
theorem inner_qPureTensor {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q ≤ 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (fs gs : List H) :
    ⟪qPureTensor q fs, qPureTensor q gs⟫_ℂ =
      if h : fs.length = gs.length then
        ∑ σ : Equiv.Perm (Fin fs.length),
          (q : ℂ) ^ PaperLib.Equiv.Perm.invCount σ *
            ∏ j : Fin fs.length, (⟪fs[j], gs[(σ j : ℕ)]'(by omega)⟫_ℝ : ℂ)
      else 0 := by
  rw [qPureTensor, qPureTensor, inner_toQFockSpace, qPureTensorPre, qPureTensorPre,
    QFockPre.inner_single_single]
  split_ifs with h
  · rw [qClamp_eq_of_mem hq1 hq2, qListTensor_eq_qTensorTuple gs, inner_cast_qSymmOp q h,
      qListTensor_eq_qTensorTuple fs, inner_qTensorTuple_qSymmOp]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ inner_toLp_ofReal _ _
  · rfl
end QFockSpace

end PaperLib.ProbabilityTheory
