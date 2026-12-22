module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Supernomial

import Mathlib.Tactic.Ring

/-!
# Schilling's $\mathrm{A}_1$ Fermionic Formula for Completely Symmetric $q$-Supernomials

This module establishes the binary-word $q$-binomial expansion, the monotone-block layered
inversion decomposition for Schilling's $\mathrm{A}_1$ multitableaux, supercritical vanishing for
$M > d$, and Schilling's cancellation-free $\mathrm{A}_1$ fermionic ($q$-binomial multisum)
formula for two-part completely symmetric $q$-supernomials (Schilling and Warnaar, *Ramanujan J.* 2
(1998), 459–494; Schilling, *MathPhys Odyssey 2001*, Birkhäuser, 2002, 437–454), proved under
standard Lean axioms.

Given a partition $\mu \vdash d$, any column cutoff $\ell \ge (Y_\mu)_0$, and any $M \le d$, the
modified two-part $q$-supernomial satisfies
$$\widetilde{S}_{(d - M, M), \mu}(q) = \widetilde{S}_{(M, d - M), \mu}(q)
  = \sum_{\substack{m \in \{0, \dots, M\}^\ell \\ \sum_i m_i = M}}
    q^{\Phi(Y_\mu', m)} \prod_{i = 0}^{\ell - 1}
      \binom{Y_{\mu, i}' - Y_{\mu, i + 1}' + m_{i + 1}}{m_i}_q.$$

## Main declarations

- `SymmetricFunction.wordInv`, `SymmetricFunction.qBinom_eq_sum_wordInv`,
  `SymmetricFunction.wordCoinv_add_wordInv`: binary-word inversion $q$-binomial identity and
  coinversion complement formula.
- `SymmetricFunction.schillingBlockInv`, `SymmetricFunction.monotone_schillingInv_add_blockInv`,
  `SymmetricFunction.monotone_schillingInv_eq_inter_add_wordCoinv`: internal block inversions and
  monotone-block layered decomposition of `SymmetricFunction.schillingInv`.
- `SymmetricFunction.fermionicNext`, `SymmetricFunction.fermionicVacancy`,
  `SymmetricFunction.fermionicRiggingWeight`, `SymmetricFunction.fermionicSumA1`,
  `SymmetricFunction.map_fermionicSumA1`: vacancies, quadratic rigging weights, and Schilling's
  $\mathrm{A}_1$ fermionic sum over any commutative ring.
- `SymmetricFunction.fermionicSumA1_eq_zero_of_gt`: supercritical vanishing of
  `SymmetricFunction.fermionicSumA1` when $M > d$.
- `SymmetricFunction.modifiedQSupernomial_eq_fermionicSumA1`,
  `SymmetricFunction.modifiedQSupernomial_pairContent_symm_eq_fermionicSumA1`,
  `SymmetricFunction.eval₂_modifiedQSupernomial_eq_fermionicSumA1`,
  `SymmetricFunction.eval₂_modifiedQSupernomial_symm_eq_fermionicSumA1`: Schilling's
  $\mathrm{A}_1$ fermionic formula in $\mathbb{Z}[q]$ and over arbitrary commutative rings.
- `SymmetricFunction.eval₂_qSupernomial_unit_eq_fermionicSumA1`,
  `SymmetricFunction.toLaurent_qSupernomial_eq_fermionicSumA1`: unmodified $q$-supernomial
  fermionic identities via unit and Laurent reciprocity.
- `SymmetricFunction.modifiedQSupernomial_rectTwoTwo_witness`,
  `SymmetricFunction.fermionicSumA1_rectTwoTwo_supercritical_witness`: concrete non-vacuity
  evaluations on the rectangular partition $(2, 2) \vdash 4$.

## References

* Kenny Lau, Ken Ono, *Modularity of Point Counts for the Curves $X^a=Y^b$: New
  Rogers--Ramanujan Identities*, arXiv:2608.05480 (2026) (source licensed under CC0 1.0).
-/

public section

namespace SymmetricFunction

open scoped Polynomial

/-! ### Binary-word $q$-binomial expansion and monotone-block inversion identities -/

/-- Binary-word inversion count $\mathrm{inv}(w) = \#\{i < j \mid w_i = 1 \wedge w_j = 0\}$. -/
def wordInv {N : ℕ} (w : Fin N → Fin 2) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2 ∧ w p.1 = 1 ∧ w p.2 = 0).card

/-- Explicit cardinality formula for `wordInv`. -/
theorem wordInv_def {N : ℕ} (w : Fin N → Fin 2) :
    wordInv w = ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ w p.1 = 1 ∧ w p.2 = 0).card := by rfl

/-- The empty binary word has zero inversions. -/
@[simp]
theorem wordInv_zero (w : Fin 0 → Fin 2) : wordInv w = 0 := by
  simp [wordInv_def]

private theorem wordInv_snoc {N : ℕ} (w : Fin (N + 1) → Fin 2) :
    wordInv w = wordInv (w ∘ Fin.castSucc) +
      if w (Fin.last N) = 0 then
        (Finset.univ.filter fun i : Fin N ↦ w i.castSucc = 1).card
      else 0 := by
  let S := (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter fun p ↦
    p.1 < p.2 ∧ w p.1 = 1 ∧ w p.2 = 0
  let A := S.filter fun p ↦ p.2 ≠ Fin.last N
  let B := S.filter fun p ↦ p.2 = Fin.last N
  have hsplit : S.card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hA : A.card = wordInv (w ∘ Fin.castSucc) := by
    rw [wordInv_def]
    refine (Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc))
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, hp12, hp1, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.mpr hp12, hp1, hp2⟩, Fin.castSucc_ne_last _⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h))
        (Fin.castSucc_injective _ (congrArg Prod.snd h)))
      fun q hq ↦ ?_).symm
    rcases Finset.mem_filter.mp hq with ⟨hqS, hq2_ne⟩
    rcases Finset.mem_filter.mp hqS with ⟨_, hq12, hq1, hq2⟩
    have h2lt : (q.2 : ℕ) < N := by
      have := q.2.isLt; have : (q.2 : ℕ) ≠ N := fun h ↦ hq2_ne (Fin.ext h); omega
    have h1lt : (q.1 : ℕ) < N := lt_trans hq12 h2lt
    exact ⟨(⟨q.1, h1lt⟩, ⟨q.2, h2lt⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.mk_lt_mk.mpr hq12, hq1, hq2⟩, by ext <;> rfl⟩
  have hB : B.card = if w (Fin.last N) = 0 then
      (Finset.univ.filter fun i : Fin N ↦ w i.castSucc = 1).card else 0 := by
    split_ifs with hlast
    · refine (Finset.card_bij (fun i _ ↦ (i.castSucc, Fin.last N))
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_last i, (Finset.mem_filter.mp hi).2, hlast⟩, rfl⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ (congrArg Prod.fst h))
        fun q hq ↦ ?_).symm
      rcases Finset.mem_filter.mp hq with ⟨hqS, hq2⟩
      rcases Finset.mem_filter.mp hqS with ⟨_, hq12, hq1, _⟩
      rw [hq2] at hq12
      exact ⟨⟨q.1, hq12⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩,
        Prod.ext rfl hq2.symm⟩
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hqS hq2 ↦
        hlast (hq2 ▸ (Finset.mem_filter.mp hqS).2.2.2))
  rw [wordInv_def, ← hA, ← hB, hsplit]

private theorem card_ones_snoc {N : ℕ} (w : Fin (N + 1) → Fin 2) :
    (Finset.univ.filter fun i : Fin (N + 1) ↦ w i = 1).card =
      (Finset.univ.filter fun i : Fin N ↦ w i.castSucc = 1).card +
        if w (Fin.last N) = 1 then 1 else 0 := by
  simp_rw [Finset.card_filter]; rw [Fin.sum_univ_castSucc]

/-- Standard binary-word $q$-binomial expansion
$\binom{N}{k}_q = \sum_{w \in \{0, 1\}^N,\, \sum w_i = k} q^{\mathrm{inv}(w)}$. -/
theorem qBinom_eq_sum_wordInv {R : Type*} [CommRing R] (q : R) (N k : ℕ) :
    QAnalogue.qBinom q N k =
      ∑ w ∈ (Finset.univ : Finset (Fin N → Fin 2)).filter
          (fun w ↦ (Finset.univ.filter fun i ↦ w i = 1).card = k),
        q ^ wordInv w := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [QAnalogue.qBinom_zero_right]
      have hset : ((Finset.univ : Finset (Fin 0 → Fin 2)).filter
          fun w ↦ (Finset.univ.filter fun i ↦ w i = 1).card = 0) = {default} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim w default, fun _ ↦ by simp⟩
      rw [hset, Finset.sum_singleton, wordInv_zero, pow_zero]
    | succ k =>
      rw [QAnalogue.qBinom_zero_left_succ, eq_comm]
      exact Finset.sum_eq_zero fun w hw ↦ by simp at hw
  | succ N ih =>
    cases k with
    | zero =>
      rw [QAnalogue.qBinom_zero_right]
      have hset : ((Finset.univ : Finset (Fin (N + 1) → Fin 2)).filter
          fun w ↦ (Finset.univ.filter fun i ↦ w i = 1).card = 0) = {fun _ ↦ 0} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_singleton]
        constructor
        · intro h; funext i
          have h1 := @h i trivial; have := (w i).isLt; ext; omega
        · rintro rfl _ _; simp
      have hinv0 : wordInv (fun _ : Fin (N + 1) ↦ (0 : Fin 2)) = 0 := by
        rw [wordInv_def]; simp
      rw [hset, Finset.sum_singleton, hinv0, pow_zero]
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, ih (k + 1), ih k, Finset.mul_sum]
      let W := (Finset.univ : Finset (Fin (N + 1) → Fin 2)).filter
        fun w ↦ (Finset.univ.filter fun i ↦ w i = 1).card = k + 1
      let W₀ := W.filter fun w ↦ w (Fin.last N) = 0
      let W₁ := W.filter fun w ↦ w (Fin.last N) ≠ 0
      have hW : ∑ w ∈ W, q ^ wordInv w =
          (∑ w ∈ W₀, q ^ wordInv w) + ∑ w ∈ W₁, q ^ wordInv w := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hW]; congr 1
      · refine Finset.sum_bij (fun v _ ↦ Fin.snoc v 0) (fun v hv ↦ ?_)
          (fun v₁ _ v₂ _ h ↦ funext fun i ↦ by
            simpa [Fin.snoc_castSucc] using congrFun h i.castSucc)
          (fun w hw ↦ ?_) fun v hv ↦ ?_
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [Fin.snoc_last]⟩
          rw [card_ones_snoc]; simp [Fin.snoc_last, Fin.snoc_castSucc, (Finset.mem_filter.mp hv).2]
        · rcases Finset.mem_filter.mp hw with ⟨hwW, hw0⟩
          refine ⟨w ∘ Fin.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hc := (Finset.mem_filter.mp hwW).2
            rw [card_ones_snoc, hw0] at hc; simpa using hc
          · ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [Fin.snoc_last, hw0]
            · simp [Fin.snoc_castSucc]
        · have hc := (Finset.mem_filter.mp hv).2
          have hcomp : Fin.snoc v (0 : Fin 2) ∘ Fin.castSucc = v :=
            funext fun i ↦ Fin.snoc_castSucc _ _ i
          rw [wordInv_snoc, Fin.snoc_last, hcomp]
          simp only [↓reduceIte, Fin.snoc_castSucc, hc, add_comm, pow_add]
      · refine Finset.sum_bij (fun v _ ↦ Fin.snoc v 1) (fun v hv ↦ ?_)
          (fun v₁ _ v₂ _ h ↦ funext fun i ↦ by
            simpa [Fin.snoc_castSucc] using congrFun h i.castSucc)
          (fun w hw ↦ ?_) fun v _ ↦ ?_
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [Fin.snoc_last]⟩
          rw [card_ones_snoc]; simp [Fin.snoc_last, Fin.snoc_castSucc, (Finset.mem_filter.mp hv).2]
        · rcases Finset.mem_filter.mp hw with ⟨hwW, hwn0⟩
          have hw1 : w (Fin.last N) = 1 :=
            Fin.ext (by have := (w (Fin.last N)).isLt; have : (w (Fin.last N) : ℕ) ≠ 0 :=
              fun h ↦ hwn0 (Fin.ext h); omega)
          refine ⟨w ∘ Fin.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hc := (Finset.mem_filter.mp hwW).2
            rw [card_ones_snoc, hw1] at hc; simpa using hc
          · ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [Fin.snoc_last, hw1]
            · simp [Fin.snoc_castSucc]
        · have hcomp : Fin.snoc v (1 : Fin 2) ∘ Fin.castSucc = v :=
            funext fun i ↦ Fin.snoc_castSucc _ _ i
          rw [wordInv_snoc, Fin.snoc_last, hcomp]; simp

/-- Binary-word coinversion complement identity:
`#{i < j | w_i = 0 ∧ w_j = 1} + wordInv w = #{i | w_i = 1} * #{i | w_i = 0}`. -/
theorem wordCoinv_add_wordInv {N : ℕ} (w : Fin N → Fin 2) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ w p.1 = 0 ∧ w p.2 = 1).card + wordInv w =
      (Finset.univ.filter fun i ↦ w i = 1).card *
        (Finset.univ.filter fun i ↦ w i = 0).card := by
  let S₁ := Finset.univ.filter fun i : Fin N ↦ w i = 1
  let S₀ := Finset.univ.filter fun i : Fin N ↦ w i = 0
  let A := (S₁ ×ˢ S₀).filter fun p : Fin N × Fin N ↦ p.1 < p.2
  let B := (S₁ ×ˢ S₀).filter fun p : Fin N × Fin N ↦ p.2 < p.1
  have hA : A.card = wordInv w := by
    rw [wordInv_def]; congr 1; ext p; simp [A, S₁, S₀, Finset.mem_product]; tauto
  have hB : B.card = ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
      p.1 < p.2 ∧ w p.1 = 0 ∧ w p.2 = 1).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [B, S₁, S₀, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2, hp.1.2, hp.1.1⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨_, hq12, hq0, hq1⟩
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0⟩⟩, hq12⟩, rfl⟩
  have hpart : A ∪ B = S₁ ×ˢ S₀ := by
    ext ⟨i, j⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, S₁, S₀,
      Finset.mem_univ, true_and]
    refine ⟨by rintro (h | h) <;> exact h.1, fun ⟨hi, hj⟩ ↦ ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Or.inl ⟨⟨hi, hj⟩, hlt⟩
    · exact absurd (hi.symm.trans hj) (by decide)
    · exact Or.inr ⟨⟨hi, hj⟩, hgt⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p h1 h2 ↦
    not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← hB, ← hA, add_comm, ← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_product]

/-- Internal block inversion count for a count vector `u`: pairs `p₁ < p₂` with `u p₁ > u p₂`. -/
def schillingBlockInv {r : ℕ} (u : Fin r → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦ p.1 < p.2 ∧ u p.2 < u p.1).card

/-- Explicit cardinality formula for `schillingBlockInv`. -/
theorem schillingBlockInv_def {r : ℕ} (u : Fin r → ℕ) :
    schillingBlockInv u =
      ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
        p.1 < p.2 ∧ u p.2 < u p.1).card := by rfl

private theorem sum_range_ite_ge_le (ℓ a b : ℕ) (hb : b ≤ ℓ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range ℓ, if a ≤ i + 1 ∧ i + 1 ≤ b then 1 else 0) =
      if a ≤ b then b + 1 - a else 0 := by
  have hsub : (Finset.range ℓ).filter (fun i ↦ a ≤ i + 1 ∧ i + 1 ≤ b) = Finset.Ico (a - 1) b := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
    hsub, Nat.card_Ico]; split_ifs <;> omega

private theorem pair_layer_decomp {L₁ L₂ u₁ u₂ : ℕ} (hL : L₁ ≤ L₂) (hu₁ : u₁ ≤ L₁) (hu₂ : u₂ ≤ L₂)
    (ℓ : ℕ) (hℓ : L₂ ≤ ℓ) :
    schillingPairInv L₁ L₂ u₁ u₂ + (if u₂ < u₁ then 1 else 0) =
      ∑ i ∈ Finset.range ℓ,
        if i + 1 ≤ u₁ then (if i + 1 ≤ L₁ ∧ ¬ i + 1 ≤ u₂ then 1 else 0)
        else (if i + 1 ≤ L₁ ∧ i + 1 ≤ u₂ then 1 else 0) := by
  have hterm : ∀ i ∈ Finset.range ℓ,
      (if i + 1 ≤ u₁ then (if i + 1 ≤ L₁ ∧ ¬ i + 1 ≤ u₂ then 1 else 0)
       else (if i + 1 ≤ L₁ ∧ i + 1 ≤ u₂ then 1 else 0)) =
      (if u₂ + 1 ≤ i + 1 ∧ i + 1 ≤ u₁ then 1 else 0) +
        (if u₁ + 1 ≤ i + 1 ∧ i + 1 ≤ min L₁ u₂ then 1 else 0) := fun i _ ↦ by
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_range_ite_ge_le ℓ (u₂ + 1) u₁ (hu₁.trans (hL.trans hℓ)) (by omega),
    sum_range_ite_ge_le ℓ (u₁ + 1) (min L₁ u₂) ((min_le_left _ _).trans (hL.trans hℓ)) (by omega),
    schillingPairInv_def]
  split_ifs <;> omega

/-- **Monotone-block internal inversion identity**: for `Monotone L`, `u ≤ L`, and `L p ≤ ℓ`,
$$\mathrm{inv}(u) + \#\{(p_1 < p_2) \mid u_{p_1} > u_{p_2}\} = \sum_{i < \ell} z_i (c_i - z_i).$$ -/
theorem monotone_schillingInv_add_blockInv {r ℓ : ℕ} {L u : Fin r → ℕ}
    (hL : Monotone L) (hu : ∀ p, u p ≤ L p) (hℓ : ∀ p, L p ≤ ℓ) :
    schillingInv L u + schillingBlockInv u =
      ∑ i ∈ Finset.range ℓ,
        (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ u p).card *
          (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p).card := by
  have hblk : schillingBlockInv u =
      ∑ p₁ : Fin r, ∑ p₂ : Fin r, if p₁ < p₂ then (if u p₂ < u p₁ then 1 else 0) else 0 := by
    rw [schillingBlockInv_def, Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by split_ifs <;> simp_all
  rw [schillingInv_def, hblk, ← Finset.sum_add_distrib]
  trans (∑ p₁ : Fin r, ∑ p₂ : Fin r, ∑ i ∈ Finset.range ℓ,
    if p₁ < p₂ then
      (if i + 1 ≤ u p₁ then (if i + 1 ≤ L p₁ ∧ ¬ i + 1 ≤ u p₂ then 1 else 0)
       else (if i + 1 ≤ L p₁ ∧ i + 1 ≤ u p₂ then 1 else 0)) else 0)
  · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases hp : p₁ < p₂
    · simp only [hp, ↓reduceIte]; exact pair_layer_decomp (hL hp.le) (hu p₁) (hu p₂) ℓ (hℓ p₂)
    · simp [hp]
  · trans (∑ p₁ : Fin r, ∑ i ∈ Finset.range ℓ, ∑ p₂ : Fin r,
      if p₁ < p₂ then
        (if i + 1 ≤ u p₁ then (if i + 1 ≤ L p₁ ∧ ¬ i + 1 ≤ u p₂ then 1 else 0)
         else (if i + 1 ≤ L p₁ ∧ i + 1 ≤ u p₂ then 1 else 0)) else 0)
    · exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let Z := Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ u p
      let D := Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p
      let A := (Z ×ˢ D).filter fun p : Fin r × Fin r ↦ p.1 < p.2
      let B := (Z ×ˢ D).filter fun p : Fin r × Fin r ↦ p.2 < p.1
      have hpart : A ∪ B = Z ×ˢ D := by
        ext ⟨a, b⟩
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Z, D]
        refine ⟨by rintro (h | h) <;> exact h.1, fun ⟨ha, hb, hnb⟩ ↦ ?_⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact Or.inl ⟨⟨ha, hb, hnb⟩, hlt⟩
        · exact absurd ha hnb
        · exact Or.inr ⟨⟨ha, hb, hnb⟩, hgt⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p h1 h2 ↦
        not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hAB : A.card + B.card = Z.card * D.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_product]
      have hA : A.card = ∑ p₁ : Fin r, ∑ p₂ : Fin r,
          if p₁ < p₂ then (if i + 1 ≤ u p₁ then
            (if i + 1 ≤ L p₁ ∧ ¬ i + 1 ≤ u p₂ then 1 else 0) else 0) else 0 := by
        have hA' : A = (Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
            p.1 < p.2 ∧ i + 1 ≤ u p.1 ∧ i + 1 ≤ L p.1 ∧ ¬ i + 1 ≤ u p.2 := by
          ext ⟨p₁, p₂⟩
          simp only [A, Z, D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨h1, _, hnu2⟩, h12⟩ ↦ ⟨h12, h1, h1.trans (hu p₁), hnu2⟩,
            fun ⟨h12, h1, hL1, hnu2⟩ ↦ ⟨⟨h1, hL1.trans (hL h12.le), hnu2⟩, h12⟩⟩
        rw [hA', Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by
          split_ifs <;> simp_all
      have hB : B.card = ∑ p₁ : Fin r, ∑ p₂ : Fin r,
          if p₁ < p₂ then (if i + 1 ≤ u p₁ then 0 else
            (if i + 1 ≤ L p₁ ∧ i + 1 ≤ u p₂ then 1 else 0)) else 0 := by
        have hB' : B.card = ((Finset.univ : Finset (Fin r × Fin r)).filter
            fun p ↦ p.1 < p.2 ∧ ¬ i + 1 ≤ u p.1 ∧ i + 1 ≤ L p.1 ∧ i + 1 ≤ u p.2).card :=
          Finset.card_bij (fun p _ ↦ (p.2, p.1))
            (fun p hp ↦ by
              simp only [B, Z, D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and] at hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2, hp.1.2.2, hp.1.2.1, hp.1.1⟩)
            (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            fun q hq ↦ by
              rcases Finset.mem_filter.mp hq with ⟨_, hq12, hnu1, hL1, hu2⟩
              exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL1, hnu1⟩⟩, hq12⟩, rfl⟩
        rw [hB', Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by
          split_ifs <;> simp_all
      rw [← hAB, hA, hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p₂ _ ↦ by split_ifs <;> omega

/-- **Layered decomposition of `schillingInv` on monotone row lengths**:
$$\mathrm{inv}(u) = \sum_{i < \ell} z_{i+1} (c_i - z_i) + \sum_{i < \ell}
  \#\{(p_1 < p_2) \mid u_{p_1} \le i < L_{p_1} \wedge u_{p_2} = i + 1\}.$$ -/
theorem monotone_schillingInv_eq_inter_add_wordCoinv {r ℓ : ℕ} {L u : Fin r → ℕ}
    (hL : Monotone L) (hu : ∀ p, u p ≤ L p) (hℓ : ∀ p, L p ≤ ℓ) :
    schillingInv L u =
      (∑ i ∈ Finset.range ℓ,
        (Finset.univ.filter fun p : Fin r ↦ i + 2 ≤ u p).card *
          (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p).card) +
      ∑ i ∈ Finset.range ℓ,
        ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
          p.1 < p.2 ∧ i + 1 ≤ L p.1 ∧ ¬ i + 1 ≤ u p.1 ∧ u p.2 = i + 1).card := by
  have hmain := monotone_schillingInv_add_blockInv hL hu hℓ
  have hsplit_z : ∀ i ∈ Finset.range ℓ,
      (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ u p).card =
        (Finset.univ.filter fun p : Fin r ↦ i + 2 ≤ u p).card +
        (Finset.univ.filter fun p : Fin r ↦ u p = i + 1).card := fun i _ ↦ by
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin r ↦ i + 2 ≤ u p)
        (Finset.univ.filter fun p : Fin r ↦ u p = i + 1) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hblk_decomp : schillingBlockInv u =
      ∑ i ∈ Finset.range ℓ,
        ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
          p.1 < p.2 ∧ u p.1 = i + 1 ∧ i + 1 ≤ L p.2 ∧ ¬ i + 1 ≤ u p.2).card := by
    rw [schillingBlockInv_def]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin r × Fin r ↦ u p.1 - 1)
      (t := Finset.range ℓ) fun p hp ↦ Finset.mem_range.mpr (by
        rcases (Finset.mem_filter.mp hp).2 with ⟨_, hlt⟩
        have := hu p.1; have := hℓ p.1; dsimp only; omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext ⟨p₁, p₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h12, hlt⟩, heq⟩ ↦ ⟨h12, by omega,
        by have := hu p₁; have := hL h12.le; omega, by omega⟩,
      fun ⟨h12, hu1, _, hnu2⟩ ↦ ⟨⟨h12, by omega⟩, by omega⟩⟩
  have hlevel : ∀ i ∈ Finset.range ℓ,
      (Finset.univ.filter fun p : Fin r ↦ u p = i + 1).card *
        (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p).card =
      ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
          p.1 < p.2 ∧ u p.1 = i + 1 ∧ i + 1 ≤ L p.2 ∧ ¬ i + 1 ≤ u p.2).card +
      ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
          p.1 < p.2 ∧ i + 1 ≤ L p.1 ∧ ¬ i + 1 ≤ u p.1 ∧ u p.2 = i + 1).card := fun i _ ↦ by
    let E := Finset.univ.filter fun p : Fin r ↦ u p = i + 1
    let D := Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p
    let A := (E ×ˢ D).filter fun p : Fin r × Fin r ↦ p.1 < p.2
    let B := (E ×ˢ D).filter fun p : Fin r × Fin r ↦ p.2 < p.1
    have hpart : A ∪ B = E ×ˢ D := by
      ext ⟨a, b⟩
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, E, D]
      refine ⟨by rintro (h | h) <;> exact h.1, fun ⟨ha, hb, hnb⟩ ↦ ?_⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inl ⟨⟨ha, hb, hnb⟩, hlt⟩
      · omega
      · exact Or.inr ⟨⟨ha, hb, hnb⟩, hgt⟩
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p h1 h2 ↦
      not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hA : A.card = ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
        p.1 < p.2 ∧ u p.1 = i + 1 ∧ i + 1 ≤ L p.2 ∧ ¬ i + 1 ≤ u p.2).card := by
      congr 1; ext ⟨a, b⟩; simp [A, E, D, Finset.mem_product]; tauto
    have hB : B.card = ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
        p.1 < p.2 ∧ i + 1 ≤ L p.1 ∧ ¬ i + 1 ≤ u p.1 ∧ u p.2 = i + 1).card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [B, E, D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2, hp.1.2.1, hp.1.2.2, hp.1.1⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨_, hq12, hL1, hnu1, hu2⟩
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL1, hnu1⟩⟩, hq12⟩, rfl⟩
    rw [← Finset.card_product, ← hpart, Finset.card_union_of_disjoint hdisj, hA, hB]
  have htot : (∑ i ∈ Finset.range ℓ,
      (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ u p).card *
        (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p).card) =
      (∑ i ∈ Finset.range ℓ,
        (Finset.univ.filter fun p : Fin r ↦ i + 2 ≤ u p).card *
          (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p).card) +
      schillingBlockInv u +
      ∑ i ∈ Finset.range ℓ,
        ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
          p.1 < p.2 ∧ i + 1 ≤ L p.1 ∧ ¬ i + 1 ≤ u p.1 ∧ u p.2 = i + 1).card := by
    rw [hblk_decomp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hsplit_z i hi, add_mul, hlevel i hi, add_assoc]
  omega

/-! ### Schilling's $\mathrm{A}_1$ fermionic formula -/

/-- Shifted next entry $m_{i + 1}$ of $m : \mathrm{Fin}\,\ell \to \mathbb{N}$
($0$ at $\ell - 1$). -/
def fermionicNext {ℓ : ℕ} (m : Fin ℓ → ℕ) (i : Fin ℓ) : ℕ :=
  if h : (i : ℕ) + 1 < ℓ then m ⟨(i : ℕ) + 1, h⟩ else 0

/-- Explicit formula for `fermionicNext`. -/
theorem fermionicNext_def {ℓ : ℕ} (m : Fin ℓ → ℕ) (i : Fin ℓ) :
    fermionicNext m i = if h : (i : ℕ) + 1 < ℓ then m ⟨(i : ℕ) + 1, h⟩ else 0 := by rfl

/-- At the last index `Fin.last ℓ`, `fermionicNext` vanishes. -/
@[simp]
theorem fermionicNext_last {ℓ : ℕ} (m : Fin (ℓ + 1) → ℕ) :
    fermionicNext m (Fin.last ℓ) = 0 := by
  simp [fermionicNext_def]

/-- On `i.castSucc`, `fermionicNext` shifts to `m i.succ`. -/
@[simp]
theorem fermionicNext_castSucc {ℓ : ℕ} (m : Fin (ℓ + 1) → ℕ) (i : Fin ℓ) :
    fermionicNext m i.castSucc = m i.succ := by
  rw [fermionicNext_def]
  have hi : (i.castSucc : ℕ) + 1 < ℓ + 1 := by simp
  simp only [hi, ↓reduceDIte]; rfl

/-- Vacancy parameter $T_i(c, m) = c_i - c_{i + 1} + m_{i + 1}$ for Schilling's $\mathrm{A}_1$
sum. -/
def fermionicVacancy {ℓ : ℕ} (c : ℕ → ℕ) (m : Fin ℓ → ℕ) (i : Fin ℓ) : ℕ :=
  c i - c ((i : ℕ) + 1) + fermionicNext m i

/-- Explicit formula for `fermionicVacancy`. -/
theorem fermionicVacancy_def {ℓ : ℕ} (c : ℕ → ℕ) (m : Fin ℓ → ℕ) (i : Fin ℓ) :
    fermionicVacancy c m i = c i - c ((i : ℕ) + 1) + fermionicNext m i := by rfl

/-- At the last index `Fin.last ℓ`, the vacancy parameter equals `c ℓ - c (ℓ + 1)`. -/
@[simp]
theorem fermionicVacancy_last {ℓ : ℕ} (c : ℕ → ℕ) (m : Fin (ℓ + 1) → ℕ) :
    fermionicVacancy c m (Fin.last ℓ) = c ℓ - c (ℓ + 1) := by
  simp [fermionicVacancy_def]

/-- Quadratic rigging exponent $\Phi(c, m) = \sum_{i + 1 < \ell} (c_{i + 1} - m_{i + 1}) m_i$. -/
def fermionicRiggingWeight {ℓ : ℕ} (c : ℕ → ℕ) (m : Fin ℓ → ℕ) : ℕ :=
  ∑ i : Fin ℓ, if (i : ℕ) + 1 < ℓ then (c ((i : ℕ) + 1) - fermionicNext m i) * m i else 0

/-- Explicit formula for `fermionicRiggingWeight`. -/
theorem fermionicRiggingWeight_def {ℓ : ℕ} (c : ℕ → ℕ) (m : Fin ℓ → ℕ) :
    fermionicRiggingWeight c m =
      ∑ i : Fin ℓ,
        if (i : ℕ) + 1 < ℓ then (c ((i : ℕ) + 1) - fermionicNext m i) * m i else 0 := by rfl

/-- For zero cutoff $\ell = 0$, the quadratic rigging weight vanishes. -/
@[simp]
theorem fermionicRiggingWeight_zero (c : ℕ → ℕ) (m : Fin 0 → ℕ) :
    fermionicRiggingWeight c m = 0 := by
  simp [fermionicRiggingWeight_def]

/-- **Schilling's $\mathrm{A}_1$ fermionic sum** over any commutative ring `R`, parameter `q : R`,
column-length function `c`, cutoff `ℓ`, and weight `M`. -/
def fermionicSumA1 {R : Type*} [CommRing R] (q : R) (c : ℕ → ℕ) (ℓ M : ℕ) : R :=
  ∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter (fun m ↦ ∑ i, m i = M),
    q ^ fermionicRiggingWeight c m *
      ∏ i : Fin ℓ, QAnalogue.qBinom q (fermionicVacancy c m i) (m i)

/-- Explicit unfolding of `fermionicSumA1`. -/
theorem fermionicSumA1_def {R : Type*} [CommRing R] (q : R) (c : ℕ → ℕ) (ℓ M : ℕ) :
    fermionicSumA1 q c ℓ M =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter (fun m ↦ ∑ i, m i = M),
        q ^ fermionicRiggingWeight c m *
          ∏ i : Fin ℓ, QAnalogue.qBinom q (fermionicVacancy c m i) (m i) := by rfl

/-- At weight $M = 0$, Schilling's $\mathrm{A}_1$ fermionic sum evaluates to $1$. -/
@[simp]
theorem fermionicSumA1_zero_right {R : Type*} [CommRing R] (q : R) (c : ℕ → ℕ) (ℓ : ℕ) :
    fermionicSumA1 q c ℓ 0 = 1 := by
  rw [fermionicSumA1_def]
  have hset : ((Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range 1).filter
      fun m ↦ ∑ i : Fin ℓ, m i = 0) = {fun _ ↦ 0} := by
    ext m
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_one_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨hm, _⟩ ↦ funext hm, fun h ↦ ⟨fun i ↦ by rw [h], by rw [h]; simp⟩⟩
  have hrig : fermionicRiggingWeight c (fun _ : Fin ℓ ↦ 0) = 0 := by
    simp [fermionicRiggingWeight_def]
  rw [hset, Finset.sum_singleton, hrig, pow_zero, one_mul]
  exact Finset.prod_eq_one fun _ _ ↦ QAnalogue.qBinom_zero_right q _

/-- Base change for `fermionicSumA1` along any ring homomorphism `f : R →+* S`. -/
theorem map_fermionicSumA1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    (c : ℕ → ℕ) (ℓ M : ℕ) : f (fermionicSumA1 q c ℓ M) = fermionicSumA1 (f q) c ℓ M := by
  simp only [fermionicSumA1_def, map_sum, map_mul, map_pow, map_prod, QAnalogue.map_qBinom]

private theorem fermionic_le_colLen {ℓ : ℕ} {c : ℕ → ℕ} (hc0 : c ℓ = 0)
    (hanti : ∀ i, i < ℓ → c (i + 1) ≤ c i) {m : Fin ℓ → ℕ}
    (hle : ∀ i : Fin ℓ, m i ≤ fermionicVacancy c m i) : ∀ i : Fin ℓ, m i ≤ c i := by
  suffices ∀ d : ℕ, ∀ i : Fin ℓ, ℓ - 1 - (i : ℕ) = d → m i ≤ c i from
    fun i ↦ this (ℓ - 1 - i) i rfl
  intro d; induction d with
  | zero =>
    intro i hi; have hlast : (i : ℕ) + 1 = ℓ := by have := i.isLt; omega
    have hvi := hle i
    rw [fermionicVacancy_def, fermionicNext_def, dite_eq_right_iff.mpr (by omega), hlast,
      hc0] at hvi; omega
  | succ d ih =>
    intro i hi; have hlt : (i : ℕ) + 1 < ℓ := by have := i.isLt; omega
    have hnext := ih ⟨(i : ℕ) + 1, hlt⟩ (by dsimp; omega)
    dsimp at hnext
    have hvi := hle i
    rw [fermionicVacancy_def, fermionicNext_def] at hvi
    simp only [hlt, ↓reduceDIte] at hvi
    have hc_le := hanti i i.isLt; omega

/-- **Supercritical vanishing**: for any partition $\mu \vdash d$ with $(Y_\mu)_0 \le \ell$ and
any $M > d$, Schilling's $\mathrm{A}_1$ fermionic sum vanishes identically over every commutative
ring. -/
theorem fermionicSumA1_eq_zero_of_gt {R : Type*} [CommRing R] (q : R) {d ℓ M : ℕ}
    (μ : d.Partition) (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (hM : d < M) :
    fermionicSumA1 q (YoungDiagram.ofPartition μ).colLen ℓ M = 0 := by
  let Y := YoungDiagram.ofPartition μ
  have hYℓ : Y.rowLen 0 ≤ ℓ := hℓ
  have hc0 : Y.colLen ℓ = 0 := by
    rw [← YoungDiagram.rowLen_transpose]
    exact YoungDiagram.rowLen_eq_zero_iff.mpr
      (by rw [YoungDiagram.colLen_transpose]; exact hYℓ)
  have hsum_c : ∑ i : Fin ℓ, Y.colLen i = d := by
    rw [Fin.sum_univ_eq_sum_range]
    have htr := YoungDiagram.card_eq_sum_range_rowLen Y.transpose (N := ℓ)
      (by rw [YoungDiagram.colLen_transpose]; exact hYℓ)
    simp only [YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose] at htr
    rw [← htr, YoungDiagram.card_ofPartition μ]
  rw [fermionicSumA1_def]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmsum : ∑ i : Fin ℓ, m i = M := (Finset.mem_filter.mp hm).2
  have hex : ∃ i : Fin ℓ, fermionicVacancy Y.colLen m i < m i := by
    by_contra hall; push Not at hall
    have hle := fermionic_le_colLen hc0 (fun i _ ↦ Y.colLen_anti i (i + 1) (Nat.le_succ i)) hall
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i; omega
  rcases hex with ⟨i, hi⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (QAnalogue.qBinom_eq_zero_of_lt q hi), mul_zero]

private theorem sum_pow_wordCoinv_subset {R : Type*} [CommRing R] (q : R) {α : Type*}
    [LinearOrder α] (s : Finset α) (k : ℕ) :
    ∑ t ∈ s.powersetCard k,
      q ^ ((s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ p.1 ∉ t ∧ p.2 ∈ t).card =
      QAnalogue.qBinom q s.card k := by
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let emb : Fin s.card ↪ α := ⟨fun i ↦ (e (Fin.rev i)).val,
    fun a b h ↦ Fin.rev_injective (e.injective (Subtype.ext h))⟩
  rw [qBinom_eq_sum_wordInv q s.card k]
  refine Finset.sum_bij (fun t _ i ↦ if emb i ∈ t then 1 else 0)
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun w hw ↦ ?_) fun t _ ↦ ?_
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_powersetCard.mp ht with ⟨hts, htc⟩
    rw [← htc]
    refine Finset.card_bij (fun i _ ↦ emb i)
      (fun i hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2; dsimp at h1; by_contra hm; simp [hm] at h1)
      (fun _ _ _ _ heq ↦ emb.injective heq) fun a ha ↦ ?_
    have has : a ∈ s := hts ha
    refine ⟨Fin.rev (e.symm ⟨a, has⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hemb : emb (Fin.rev (e.symm ⟨a, has⟩)) = a := by
        change (e (Fin.rev (Fin.rev (e.symm ⟨a, has⟩)))).val = a
        rw [Fin.rev_rev, OrderIso.apply_symm_apply]
      simp [hemb, ha]
    · change (e (Fin.rev (Fin.rev (e.symm ⟨a, has⟩)))).val = a
      rw [Fin.rev_rev, OrderIso.apply_symm_apply]
  · rcases Finset.mem_powersetCard.mp ht₁ with ⟨ht₁s, _⟩
    rcases Finset.mem_powersetCard.mp ht₂ with ⟨ht₂s, _⟩
    ext a; constructor <;> intro ha
    · have has := ht₁s ha
      have hi := congrFun h (Fin.rev (e.symm ⟨a, has⟩))
      have hemb : emb (Fin.rev (e.symm ⟨a, has⟩)) = a := by
        change (e (Fin.rev (Fin.rev (e.symm ⟨a, has⟩)))).val = a
        rw [Fin.rev_rev, OrderIso.apply_symm_apply]
      simp only [hemb, ha, ↓reduceIte] at hi
      by_contra hnot; simp [hnot] at hi
    · have has := ht₂s ha
      have hi := congrFun h (Fin.rev (e.symm ⟨a, has⟩))
      have hemb : emb (Fin.rev (e.symm ⟨a, has⟩)) = a := by
        change (e (Fin.rev (Fin.rev (e.symm ⟨a, has⟩)))).val = a
        rw [Fin.rev_rev, OrderIso.apply_symm_apply]
      simp only [hemb, ha, ↓reduceIte] at hi
      by_contra hnot; simp [hnot] at hi
  · let t := (Finset.univ.filter fun i : Fin s.card ↦ w i = 1).map emb
    refine ⟨t, Finset.mem_powersetCard.mpr ⟨fun a ha ↦ by
        rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩; exact (e (Fin.rev i)).property,
      by rw [Finset.card_map, (Finset.mem_filter.mp hw).2]⟩, funext fun i ↦ ?_⟩
    simp only [t, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    split_ifs with h
    · exact h.symm
    · have := (w i).isLt; ext; omega
  · congr 1; rw [wordInv_def]
    refine (Finset.card_bij (fun p _ ↦ (emb p.2, emb p.1))
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, hp12, hp1, hp2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(e (Fin.rev p.2)).property, (e (Fin.rev p.1)).property⟩,
          e.strictMono (Fin.rev_lt_rev.mpr hp12), ?_, ?_⟩
        · intro hm; simp [hm] at hp2
        · by_contra hm; simp [hm] at hp1)
      (fun _ _ _ _ h ↦ Prod.ext (emb.injective (congrArg Prod.snd h))
        (emb.injective (congrArg Prod.fst h)))
      fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqpr, hq12, hq1, hq2⟩
        rcases Finset.mem_product.mp hqpr with ⟨hq1s, hq2s⟩
        let i₁ := Fin.rev (e.symm ⟨q.2, hq2s⟩)
        let i₂ := Fin.rev (e.symm ⟨q.1, hq1s⟩)
        have hemb1 : emb i₁ = q.2 := by
          change (e (Fin.rev (Fin.rev (e.symm ⟨q.2, hq2s⟩)))).val = q.2
          rw [Fin.rev_rev, OrderIso.apply_symm_apply]
        have hemb2 : emb i₂ = q.1 := by
          change (e (Fin.rev (Fin.rev (e.symm ⟨q.1, hq1s⟩)))).val = q.1
          rw [Fin.rev_rev, OrderIso.apply_symm_apply]
        exact ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.rev_lt_rev.mpr (e.symm.strictMono hq12),
          by simp [hemb1, hq2], by simp [hemb2, hq1]⟩,
          Prod.ext hemb2 hemb1⟩).symm

private theorem monotone_level_fiber_sum {r ℓ : ℕ} {L : Fin r → ℕ} (hL : Monotone L)
    (hℓ : ∀ p, L p ≤ ℓ) (z : Fin ℓ → ℕ)
    (hz : ∀ i : Fin ℓ, z i ≤ (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card)
    (hanti : ∀ i : Fin ℓ, (h : (i : ℕ) + 1 < ℓ) → z ⟨(i : ℕ) + 1, h⟩ ≤ z i) :
    (∑ u ∈ (Fintype.piFinset fun p ↦ Finset.range (L p + 1)).filter
        (fun u ↦ ∀ i : Fin ℓ, (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card = z i),
      (Polynomial.X : ℤ[X]) ^ schillingInv L u) =
    (Polynomial.X : ℤ[X]) ^ (∑ i : Fin ℓ,
      fermionicNext z i *
        ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i)) *
      ∏ i : Fin ℓ, QAnalogue.qBinom (Polynomial.X : ℤ[X])
        ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - fermionicNext z i)
        (z i - fermionicNext z i) := by
  induction ℓ generalizing r L with
  | zero =>
    have hL0 : ∀ p, L p = 0 := fun p ↦ Nat.eq_zero_of_le_zero (hℓ p)
    have huniq : ((Fintype.piFinset fun p ↦ Finset.range (L p + 1)).filter
        (fun u ↦ ∀ i : Fin 0, (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card = z i)) =
        {fun _ ↦ 0} := by
      ext u; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton]
      exact ⟨fun ⟨hu, _⟩ ↦ funext fun p ↦ by have := hu p; have := hL0 p; omega,
        fun h ↦ ⟨fun p ↦ by simp [h], fun i ↦ i.elim0⟩⟩
    rw [huniq, Finset.sum_singleton]
    have hinv0 : schillingInv L (fun _ ↦ 0) = 0 := by
      rw [schillingInv_def]
      exact Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ by
        split_ifs; · rw [schillingPairInv_def]; simp
        · rfl
    simp [hinv0]
  | succ ℓ ih =>
    let Ctop : Finset (Fin r) := Finset.univ.filter fun p : Fin r ↦ ℓ + 1 ≤ L p
    let ztop : ℕ := z (Fin.last ℓ)
    let z' : Fin ℓ → ℕ := fun i ↦ z i.castSucc - ztop
    let F := (Fintype.piFinset fun p ↦ Finset.range (L p + 1)).filter
      fun u ↦ ∀ i : Fin (ℓ + 1), (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card = z i
    have hztop_le : ∀ i : Fin (ℓ + 1), ztop ≤ z i := fun i ↦ by
      suffices ∀ d : ℕ, ∀ j : Fin (ℓ + 1), ℓ - (j : ℕ) = d → ztop ≤ z j from
        this (ℓ - i) i rfl
      intro d; induction d with
      | zero =>
        intro j hj; have : j = Fin.last ℓ := Fin.ext (by have := j.isLt; simp; omega)
        subst this; exact le_rfl
      | succ d ihd =>
        intro j hj; have hlt : (j : ℕ) + 1 < ℓ + 1 := by have := j.isLt; omega
        exact (ihd ⟨(j : ℕ) + 1, hlt⟩ (by dsimp; omega)).trans (hanti j hlt)
    let topS : (Fin r → ℕ) → Finset (Fin r) := fun u ↦ Finset.univ.filter fun p ↦ u p = ℓ + 1
    have hmaps : ∀ u ∈ F, topS u ∈ Ctop.powersetCard ztop := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huL, huz⟩
      rw [Finset.mem_powersetCard]; refine ⟨fun p hp ↦ ?_, ?_⟩
      · have hup := (Finset.mem_filter.mp hp).2
        have hpL := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huL p))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · dsimp [ztop]; rw [← huz (Fin.last ℓ)]; congr 1; ext p
        have hpL := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huL p))
        have hℓp := hℓ p; simp only [topS, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_last]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ S ∈ Ctop.powersetCard ztop,
        (∑ u ∈ F.filter (fun u ↦ topS u = S), (Polynomial.X : ℤ[X]) ^ schillingInv L u) =
        (Polynomial.X : ℤ[X]) ^ ((∑ i : Fin ℓ,
          ztop * ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc)) +
          ((Ctop ×ˢ Ctop).filter fun p ↦ p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card) *
        ((Polynomial.X : ℤ[X]) ^ (∑ i : Fin ℓ,
          fermionicNext z' i *
            ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc)) *
          ∏ i : Fin ℓ, QAnalogue.qBinom (Polynomial.X : ℤ[X])
            ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card -
              fermionicNext z i.castSucc)
            (z i.castSucc - fermionicNext z i.castSucc)) := fun S hS ↦ by
      rcases Finset.mem_powersetCard.mp hS with ⟨hSC, hScard⟩
      let rest : Finset (Fin r) := Finset.univ \ S
      have hrest_card : rest.card = r - ztop := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hScard]
      let e : Fin (r - ztop) ≃o rest := rest.orderIsoOfFin hrest_card
      let LS : Fin (r - ztop) → ℕ := fun k ↦ min (L (e k).val) ℓ
      have hLS_mono : Monotone LS := fun a b hab ↦ min_le_min_right ℓ (hL (e.monotone hab))
      have hLS_le : ∀ k, LS k ≤ ℓ := fun k ↦ min_le_right _ _
      have hSc_card : ∀ i : Fin ℓ,
          (Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 1 ≤ LS k).card =
          (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - ztop := fun i ↦ by
        have hsub : S ⊆ Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p := fun p hp ↦ by
          have := (Finset.mem_filter.mp (hSC hp)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; omega⟩
        have hbij : (Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 1 ≤ LS k).card =
            ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p) \ S).card :=
          Finset.card_bij (fun k _ ↦ (e k).val) (fun k hk ↦ by
              have h1 := (Finset.mem_filter.mp hk).2
              have h2 := (Finset.mem_sdiff.mp (e k).property).2
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                h1.trans (min_le_left _ _)⟩, h2⟩)
            (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) fun p hp ↦ by
              rcases Finset.mem_sdiff.mp hp with ⟨hpL, hpS⟩
              have hprest : p ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩
              refine ⟨e.symm ⟨p, hprest⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              simp only [LS, OrderIso.apply_symm_apply]
              exact le_min (Finset.mem_filter.mp hpL).2 (by have := i.isLt; omega)
        rw [hbij, Finset.card_sdiff_of_subset hsub, hScard]
      have hz'_le : ∀ i : Fin ℓ,
          z' i ≤ (Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 1 ≤ LS k).card :=
        fun i ↦ by rw [hSc_card i]; exact Nat.sub_le_sub_right (hz i.castSucc) ztop
      have hz'_anti : ∀ i : Fin ℓ, (h : (i : ℕ) + 1 < ℓ) → z' ⟨(i : ℕ) + 1, h⟩ ≤ z' i :=
        fun i h ↦ Nat.sub_le_sub_right (hanti i.castSucc (by simp)) ztop
      have hih := ih hLS_mono hLS_le z' hz'_le hz'_anti
      have hrewrite_ih :
          (Polynomial.X : ℤ[X]) ^ (∑ i : Fin ℓ, fermionicNext z' i *
            ((Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 1 ≤ LS k).card - z' i)) *
            ∏ i : Fin ℓ, QAnalogue.qBinom (Polynomial.X : ℤ[X])
              ((Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 1 ≤ LS k).card -
                fermionicNext z' i) (z' i - fermionicNext z' i) =
          (Polynomial.X : ℤ[X]) ^ (∑ i : Fin ℓ, fermionicNext z' i *
            ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc)) *
            ∏ i : Fin ℓ, QAnalogue.qBinom (Polynomial.X : ℤ[X])
              ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card -
                fermionicNext z i.castSucc) (z i.castSucc - fermionicNext z i.castSucc) := by
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hSc_card i]; have := hztop_le i.castSucc; have := hz i.castSucc
          congr 1; dsimp [z']; omega
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hSc_card i]; dsimp [z', fermionicNext]
          by_cases hi : (i : ℕ) + 1 < ℓ
          · have hi' : (i : ℕ) + 1 < ℓ + 1 := Nat.lt_succ_of_lt hi
            simp only [hi, hi', ↓reduceDIte]
            have h1 := hztop_le i.castSucc
            have h2 := hztop_le ⟨(i : ℕ) + 1, hi'⟩
            have h3 := hz i.castSucc
            have h4 := hanti i.castSucc hi'
            congr 1 <;> omega
          · have hi' : (i : ℕ) + 1 = ℓ := by have := i.isLt; omega
            have hi'' : (i : ℕ) + 1 < ℓ + 1 := by omega
            simp only [hi, hi'', ↓reduceDIte]
            have hlast : (⟨(i : ℕ) + 1, hi''⟩ : Fin (ℓ + 1)) = Fin.last ℓ := Fin.ext hi'
            rw [hlast]; congr 1
      rw [← hrewrite_ih, ← hih, Finset.mul_sum]
      refine Finset.sum_bij (fun u _ ↦ fun k : Fin (r - ztop) ↦ u (e k).val)
        (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun v hv ↦ ?_) fun u hu ↦ ?_
      · rcases Finset.mem_filter.mp hu with ⟨huF, huS⟩
        rcases Finset.mem_filter.mp huF with ⟨huL, huz⟩
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr ?_,
          fun i ↦ ?_⟩
        · have hkL :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huL (e k).val))
          have hkS : (e k).val ∉ S := (Finset.mem_sdiff.mp (e k).property).2
          have hne : u (e k).val ≠ ℓ + 1 := fun h ↦
            hkS (huS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hℓk := hℓ (e k).val; dsimp [LS]; omega
        · have hsub : S ⊆ Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p := fun p hp ↦ by
            have hptop : p ∈ topS u := huS.symm ▸ hp
            have := (Finset.mem_filter.mp hptop).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; omega⟩
          have hbij : (Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 1 ≤ u (e k).val).card =
              ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p) \ S).card :=
            Finset.card_bij (fun k _ ↦ (e k).val) (fun k hk ↦
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hk).2⟩, (Finset.mem_sdiff.mp (e k).property).2⟩)
              (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) fun p hp ↦ by
                rcases Finset.mem_sdiff.mp hp with ⟨hpu, hpS⟩
                have hprest : p ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩
                exact ⟨e.symm ⟨p, hprest⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa using (Finset.mem_filter.mp hpu).2⟩, by simp⟩
          dsimp [z']; rw [hbij, Finset.card_sdiff_of_subset hsub, hScard, ← huz i.castSucc]; rfl
      · funext p
        by_cases hpS : p ∈ S
        · have hp1 : p ∈ topS u₁ := (Finset.mem_filter.mp hu₁).2.symm ▸ hpS
          have hp2 : p ∈ topS u₂ := (Finset.mem_filter.mp hu₂).2.symm ▸ hpS
          rw [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
        · have hprest : p ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩
          simpa using congrFun heq (e.symm ⟨p, hprest⟩)
      · rcases Finset.mem_filter.mp hv with ⟨hvL, hvz⟩
        let u : Fin r → ℕ := fun p ↦ if hp : p ∈ rest then v (e.symm ⟨p, hp⟩) else ℓ + 1
        have huS : topS u = S := by
          ext p; simp only [topS, u, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hp : p ∈ rest
          · have hnot : p ∉ S := (Finset.mem_sdiff.mp hp).2
            have hvle := Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Fintype.mem_piFinset.mp hvL (e.symm ⟨p, hp⟩)))
            have hle := hLS_le (e.symm ⟨p, hp⟩)
            simp only [hp, ↓reduceDIte]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h hnot⟩
          · have hmem : p ∈ S := by
              by_contra hnot; exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            simp [hp, hmem]
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p ↦
            Finset.mem_range.mpr ?_, fun i ↦ ?_⟩, huS⟩, funext fun k ↦ by simp [u, (e k).property]⟩
        · by_cases hp : p ∈ rest
          · have hvle := Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Fintype.mem_piFinset.mp hvL (e.symm ⟨p, hp⟩)))
            have hle : LS (e.symm ⟨p, hp⟩) ≤ L p := by simp [LS]
            simp only [u, hp, ↓reduceDIte]; omega
          · have hpS : p ∈ S := by
              by_contra hnot; exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            have hpL := (Finset.mem_filter.mp (hSC hpS)).2
            simp only [u, hp, ↓reduceDIte]; omega
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · dsimp [ztop] at hScard; rw [← hScard, ← huS]; congr 1; ext p
            simp only [topS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, u]
            by_cases hp : p ∈ rest
            · have hvle := Nat.lt_succ_iff.mp (Finset.mem_range.mp
                (Fintype.mem_piFinset.mp hvL (e.symm ⟨p, hp⟩)))
              have hle := hLS_le (e.symm ⟨p, hp⟩)
              simp only [hp, ↓reduceDIte]; omega
            · simp [hp]
          · have hsub : S ⊆ Finset.univ.filter fun p : Fin r ↦ (j : ℕ) + 1 ≤ u p := fun p hp ↦ by
              have hptop : p ∈ topS u := huS.symm ▸ hp
              have := (Finset.mem_filter.mp hptop).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; omega⟩
            have hdiff : ((Finset.univ.filter fun p : Fin r ↦ (j : ℕ) + 1 ≤ u p) \ S).card =
                z' j := by
              rw [← hvz j]
              exact (Finset.card_bij (fun k _ ↦ (e k).val)
                (fun k hk ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simpa [u, (e k).property] using (Finset.mem_filter.mp hk).2⟩,
                  (Finset.mem_sdiff.mp (e k).property).2⟩)
                (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
                fun p hp ↦ by
                  rcases Finset.mem_sdiff.mp hp with ⟨hpu, hpS⟩
                  have hprest : p ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩
                  exact ⟨e.symm ⟨p, hprest⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [u, hprest] using (Finset.mem_filter.mp hpu).2⟩, by simp⟩).symm
            have hsub_le : ztop ≤ (Finset.univ.filter fun p : Fin r ↦ (j : ℕ) + 1 ≤ u p).card :=
              hScard ▸ Finset.card_le_card hsub
            rw [Finset.card_sdiff_of_subset hsub, hScard] at hdiff
            have hle := hztop_le j.castSucc; dsimp [z'] at hdiff
            simp only [Fin.val_castSucc]; omega
      · rcases Finset.mem_filter.mp hu with ⟨huF, huS⟩
        rcases Finset.mem_filter.mp huF with ⟨huL, huz⟩
        have huLe : ∀ p, u p ≤ L p := fun p ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp huL p))
        let uS : Fin (r - ztop) → ℕ := fun k ↦ u (e k).val
        have huS_le : ∀ k, uS k ≤ LS k := fun k ↦ by
          have hkS : (e k).val ∉ S := (Finset.mem_sdiff.mp (e k).property).2
          have hne : u (e k).val ≠ ℓ + 1 := fun h ↦
            hkS (huS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have := huLe (e k).val; have := hℓ (e k).val; dsimp [uS, LS]; omega
        rw [← pow_add]; congr 1
        rw [monotone_schillingInv_eq_inter_add_wordCoinv hL huLe hℓ,
          monotone_schillingInv_eq_inter_add_wordCoinv hLS_mono huS_le hLS_le]
        have hinter : (∑ i ∈ Finset.range (ℓ + 1),
            (Finset.univ.filter fun p : Fin r ↦ i + 2 ≤ u p).card *
              (Finset.univ.filter fun p : Fin r ↦ i + 1 ≤ L p ∧ ¬ i + 1 ≤ u p).card) =
            (∑ i : Fin ℓ, ztop *
              ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc)) +
            (∑ i ∈ Finset.range ℓ,
              (Finset.univ.filter fun k : Fin (r - ztop) ↦ i + 2 ≤ uS k).card *
                (Finset.univ.filter fun k : Fin (r - ztop) ↦
                  i + 1 ≤ LS k ∧ ¬ i + 1 ≤ uS k).card) := by
          rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
          have htop0 : (Finset.univ.filter fun p : Fin r ↦ ℓ + 2 ≤ u p).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ by
              have := huLe p; have := hℓ p; omega)
          rw [htop0, zero_mul, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hD1 : (Finset.univ.filter fun p : Fin r ↦
                (i : ℕ) + 1 ≤ L p ∧ ¬ (i : ℕ) + 1 ≤ u p).card =
              (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc := by
            have hsub : (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p) ⊆
                Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p := fun p hp ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans (huLe p)⟩
            have huzi : (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card =
                z i.castSucc := huz i.castSucc
            rw [← huzi, ← Finset.card_sdiff_of_subset hsub]; congr 1; ext p
            simp [Finset.mem_sdiff]
          have hD2 : (Finset.univ.filter fun k : Fin (r - ztop) ↦
                (i : ℕ) + 1 ≤ LS k ∧ ¬ (i : ℕ) + 1 ≤ uS k).card =
              (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p ∧ ¬ (i : ℕ) + 1 ≤ u p).card :=
            Finset.card_bij (fun k _ ↦ (e k).val) (fun k hk ↦ by
              rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (min_le_left _ _), h2⟩)
              (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) fun p hp ↦ by
                rcases (Finset.mem_filter.mp hp).2 with ⟨hpL, hpnu⟩
                have hpS : p ∉ S := fun hmem ↦ hpnu (by
                  have hptop : p ∈ topS u := huS.symm ▸ hmem
                  have := (Finset.mem_filter.mp hptop).2; have := i.isLt; omega)
                have hprest : p ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩
                refine ⟨e.symm ⟨p, hprest⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
                  by simp⟩
                · simp only [LS, OrderIso.apply_symm_apply]
                  exact le_min hpL (by have := i.isLt; omega)
                · simpa [uS] using hpnu
          have hZ2 : (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 2 ≤ u p).card =
              ztop + (Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 2 ≤ uS k).card := by
            have hsub : S ⊆ Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 2 ≤ u p := fun p hp ↦ by
              have hptop : p ∈ topS u := huS.symm ▸ hp
              have := (Finset.mem_filter.mp hptop).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; omega⟩
            have hdiff : ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 2 ≤ u p) \ S).card =
                (Finset.univ.filter fun k : Fin (r - ztop) ↦ (i : ℕ) + 2 ≤ uS k).card :=
              (Finset.card_bij (fun k _ ↦ (e k).val) (fun k hk ↦
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hk).2⟩, (Finset.mem_sdiff.mp (e k).property).2⟩)
                (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) fun p hp ↦ by
                  rcases Finset.mem_sdiff.mp hp with ⟨hpu, hpS⟩
                  have hprest : p ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩
                  exact ⟨e.symm ⟨p, hprest⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [uS] using (Finset.mem_filter.mp hpu).2⟩, by simp⟩).symm
            have hcs := Finset.card_sdiff_of_subset hsub
            have hle := Finset.card_le_card hsub; rw [hScard] at hcs hle; omega
          rw [hD2, hZ2, add_mul, hD1]
        have hword : (∑ i ∈ Finset.range (ℓ + 1),
            ((Finset.univ : Finset (Fin r × Fin r)).filter fun p ↦
              p.1 < p.2 ∧ i + 1 ≤ L p.1 ∧ ¬ i + 1 ≤ u p.1 ∧ u p.2 = i + 1).card) =
            ((Ctop ×ˢ Ctop).filter fun p ↦ p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card +
            (∑ i ∈ Finset.range ℓ,
              ((Finset.univ : Finset (Fin (r - ztop) × Fin (r - ztop))).filter fun p ↦
                p.1 < p.2 ∧ i + 1 ≤ LS p.1 ∧ ¬ i + 1 ≤ uS p.1 ∧ uS p.2 = i + 1).card) := by
          rw [Finset.sum_range_succ, add_comm]; congr 1
          · congr 1; ext ⟨p₁, p₂⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Ctop]
            constructor
            · rintro ⟨h12, hL1, hnu1, hu2⟩
              have hp2S : p₂ ∈ S := huS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩
              have hp1S : p₁ ∉ S := fun h ↦ hnu1 (by
                have hp1top : p₁ ∈ topS u := huS.symm ▸ h
                have := (Finset.mem_filter.mp hp1top).2; omega)
              exact ⟨⟨hL1, (Finset.mem_filter.mp (hSC hp2S)).2⟩, h12, hp1S, hp2S⟩
            · rintro ⟨⟨hL1, _⟩, h12, hp1S, hp2S⟩
              have hp2top : p₂ ∈ topS u := huS.symm ▸ hp2S
              have hu2 : u p₂ = ℓ + 1 := (Finset.mem_filter.mp hp2top).2
              have hnu1 : ¬ ℓ + 1 ≤ u p₁ := fun h ↦ by
                have := huLe p₁; have := hℓ p₁
                exact hp1S (huS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              exact ⟨h12, hL1, hnu1, hu2⟩
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i < ℓ := Finset.mem_range.mp hi
            refine (Finset.card_bij (fun p _ ↦ ((e p.1).val, (e p.2).val)) (fun p hp ↦ ?_)
              (fun _ _ _ _ h ↦ Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst h)))
                (e.injective (Subtype.ext (congrArg Prod.snd h)))) fun q hq ↦ ?_).symm
            · rcases (Finset.mem_filter.mp hp).2 with ⟨h12, hL1, hnu1, hu2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.strictMono h12,
                hL1.trans (min_le_left _ _), hnu1, hu2⟩
            · rcases (Finset.mem_filter.mp hq).2 with ⟨h12, hL1, hnu1, hu2⟩
              have h1S : q.1 ∉ S := fun h ↦ hnu1 (by
                have h1top : q.1 ∈ topS u := huS.symm ▸ h
                have := (Finset.mem_filter.mp h1top).2; omega)
              have h2S : q.2 ∉ S := fun h ↦ by
                have h2top : q.2 ∈ topS u := huS.symm ▸ h
                have := (Finset.mem_filter.mp h2top).2; omega
              have h1r : q.1 ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1S⟩
              have h2r : q.2 ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2S⟩
              refine ⟨(e.symm ⟨q.1, h1r⟩, e.symm ⟨q.2, h2r⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm.strictMono h12, ?_, ?_, ?_⟩,
                by ext <;> simp⟩
              · simp only [LS, OrderIso.apply_symm_apply]; exact le_min hL1 (by omega)
              · simpa [uS] using hnu1
              · simpa [uS] using hu2
        omega
    rw [Finset.sum_congr rfl hfiber]
    simp_rw [pow_add, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_pow_wordCoinv_subset (Polynomial.X : ℤ[X]) Ctop ztop, Fin.prod_univ_castSucc,
      Fin.sum_univ_castSucc]
    have hlast_next : fermionicNext z (Fin.last ℓ) = 0 := by simp [fermionicNext_def]
    have hlast_c : Ctop.card =
        (Finset.univ.filter fun p : Fin r ↦ (Fin.last ℓ : ℕ) + 1 ≤ L p).card := rfl
    have hexp_eq : (∑ i : Fin ℓ,
        ztop * ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc)) +
      (∑ i : Fin ℓ, fermionicNext z' i *
        ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc)) =
      (∑ i : Fin ℓ, fermionicNext z i.castSucc *
        ((Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card - z i.castSucc)) +
      fermionicNext z (Fin.last ℓ) *
        ((Finset.univ.filter fun p : Fin r ↦
          (Fin.last ℓ : ℕ) + 1 ≤ L p).card - z (Fin.last ℓ)) := by
      rw [hlast_next, zero_mul, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_mul]; congr 1
      dsimp [z', fermionicNext]
      by_cases hi : (i : ℕ) + 1 < ℓ
      · have hi' : (i : ℕ) + 1 < ℓ + 1 := Nat.lt_succ_of_lt hi
        simp only [hi, hi', ↓reduceDIte]
        have hle := hztop_le ⟨(i : ℕ) + 1, hi'⟩
        omega
      · have hi' : (i : ℕ) + 1 = ℓ := by have := i.isLt; omega
        have hi'' : (i : ℕ) + 1 < ℓ + 1 := by omega
        simp only [hi, hi'', ↓reduceDIte, add_zero]
        exact congrArg z (Fin.ext hi'.symm)
    simp only [Fin.val_castSucc]
    rw [← Finset.mul_sum] at hexp_eq
    rw [← hexp_eq, pow_add, hlast_next, Nat.sub_zero, Nat.sub_zero, ← hlast_c]; ring

/-- **Schilling's $\mathrm{A}_1$ fermionic formula in $\mathbb{Z}[q]$**: for any partition
$\mu \vdash d$, any cutoff $\ell \ge (Y_\mu)_0$, and any $M \le d$,
$$\widetilde{S}_{(d - M, M), \mu}(q) = \sum_{\substack{m : \mathrm{Fin}\,\ell \to \{0, \dots, M\} \\
  \sum_i m_i = M}} q^{\Phi(\mu', m)} \prod_{i : \mathrm{Fin}\,\ell}
  \binom{\mu'_i - \mu'_{i + 1} + m_{i + 1}}{m_i}_q.$$ -/
theorem modifiedQSupernomial_eq_fermionicSumA1 {d ℓ M : ℕ} (μ : d.Partition)
    (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (hM : M ≤ d) :
    modifiedQSupernomial (pairContent (d - M) M) μ =
      fermionicSumA1 (Polynomial.X : ℤ[X]) (YoungDiagram.ofPartition μ).colLen ℓ M := by
  let Y := YoungDiagram.ofPartition μ
  have hYℓ : Y.rowLen 0 ≤ ℓ := hℓ
  let r := Y.colLen 0
  let L : Fin r → ℕ := fun j ↦ Y.rowLen (Fin.rev j)
  have hL_mono : Monotone L := fun _ _ h ↦ Y.rowLen_anti _ _ (Fin.rev_le_rev.mpr h)
  have hL_le : ∀ p, L p ≤ ℓ := fun p ↦ (Y.rowLen_anti 0 _ (Nat.zero_le _)).trans hYℓ
  have hL_parts : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = μ.parts := by
    have h1 : (Finset.univ : Finset (Fin r)).val.map Fin.rev = Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := r)))
    have hmap : Multiset.map L Finset.univ.val =
        Multiset.map (fun j : Fin r ↦ Y.rowLen j) Finset.univ.val := by
      calc Multiset.map L Finset.univ.val
          = Multiset.map (fun j : Fin r ↦ Y.rowLen j) (Multiset.map Fin.rev Finset.univ.val) := by
            rw [Multiset.map_map]; rfl
        _ = _ := by rw [h1]
    rw [hmap]; exact rowLen_filter_eq_parts μ
  have hc_eq : ∀ k : ℕ, (Finset.univ.filter fun p : Fin r ↦ k + 1 ≤ L p).card = Y.colLen k :=
    fun k ↦ by
      have hcol : Y.colLen k ≤ r := Y.colLen_anti 0 k (Nat.zero_le _)
      refine (Finset.card_bij (t := Finset.range (Y.colLen k)) (fun j _ ↦ (Fin.rev j : ℕ))
        (fun j hj ↦ Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hj).2)))
        (fun _ _ _ _ e ↦ Fin.rev_injective (Fin.ext e))
        fun i hi ↦ ⟨Fin.rev ⟨i, (Finset.mem_range.mp hi).trans_le hcol⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change k + 1 ≤
              Y.rowLen ↑(Fin.rev (Fin.rev (⟨i, (Finset.mem_range.mp hi).trans_le hcol⟩ : Fin r)))
            rw [Fin.rev_rev]
            exact YoungDiagram.mem_iff_lt_rowLen.mp
              (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))⟩,
          by rw [Fin.rev_rev]⟩).trans (Finset.card_range _)
  have hc0 : Y.colLen ℓ = 0 := by
    rw [← YoungDiagram.rowLen_transpose]
    exact YoungDiagram.rowLen_eq_zero_iff.mpr
      (by rw [YoungDiagram.colLen_transpose]; exact hYℓ)
  have hsum_c : ∑ i : Fin ℓ, Y.colLen i = d := by
    rw [Fin.sum_univ_eq_sum_range]
    have htr := YoungDiagram.card_eq_sum_range_rowLen Y.transpose (N := ℓ)
      (by rw [YoungDiagram.colLen_transpose]; exact hYℓ)
    simp only [YoungDiagram.card_transpose, YoungDiagram.rowLen_transpose] at htr
    rw [← htr, YoungDiagram.card_ofPartition μ]
  have hsup : modifiedQSupernomial (pairContent (d - M) M) μ =
      schillingMultitableauPoly L (d - M) := by
    have h := modifiedQSupernomial_pairContent_symm_eq_schillingMultitableauPoly μ
      (Nat.sub_le d M) hL_parts
    rwa [Nat.sub_sub_self hM] at h
  rw [hsup, schillingMultitableauPoly_eq_sum_schillingCountFinset, fermionicSumA1_def]
  let prof : (Fin r → ℕ) → Fin ℓ → ℕ := fun u i ↦
    Y.colLen i - (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card
  let Mset := (Fintype.piFinset fun _ : Fin ℓ ↦ Finset.range (M + 1)).filter
    fun m ↦ ∑ i : Fin ℓ, m i = M
  have hmaps : ∀ u ∈ schillingCountFinset L (d - M), prof u ∈ Mset := fun u hu ↦ by
    rcases mem_schillingCountFinset.mp hu with ⟨huL, hus⟩
    have hle_i : ∀ i : Fin ℓ,
        (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card ≤ Y.colLen i := fun i ↦ by
      rw [← hc_eq i]; exact Finset.card_le_card fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans (huL p)⟩
    have hsum_z : ∑ i : Fin ℓ, (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card =
        d - M := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm, ← hus]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k + 1 ≤ u p then (1 : ℕ) else 0) ℓ,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : (Finset.range ℓ).filter (fun i ↦ i + 1 ≤ u p) = Finset.range (u p) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        have := huL p; have := hL_le p; omega
      rw [hsub, Finset.card_range]
    have hsum_m : ∑ i : Fin ℓ, prof u i = M := by
      have hadd : (∑ i : Fin ℓ, prof u i) +
          (∑ i : Fin ℓ, (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card) =
          ∑ i : Fin ℓ, Y.colLen i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_i i)
      omega
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, hsum_m⟩
    have := Finset.single_le_sum (f := prof u) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmsum : ∑ i : Fin ℓ, m i = M := (Finset.mem_filter.mp hm).2
  by_cases hadm : ∀ i : Fin ℓ, m i ≤ fermionicVacancy Y.colLen m i
  · have hm_le_c := fermionic_le_colLen hc0
      (fun i _ ↦ Y.colLen_anti i (i + 1) (Nat.le_succ i)) hadm
    let z : Fin ℓ → ℕ := fun i ↦ Y.colLen i - m i
    have hz_le : ∀ i : Fin ℓ, z i ≤ (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ L p).card :=
      fun i ↦ by rw [hc_eq i]; exact Nat.sub_le _ _
    have hz_anti : ∀ i : Fin ℓ, (h : (i : ℕ) + 1 < ℓ) → z ⟨(i : ℕ) + 1, h⟩ ≤ z i := fun i h ↦ by
      have hvi := hadm i
      rw [fermionicVacancy_def, fermionicNext_def] at hvi
      simp only [h, ↓reduceDIte] at hvi
      have h1 := hm_le_c i; have h2 := hm_le_c ⟨(i : ℕ) + 1, h⟩
      dsimp at h2
      have h3 := Y.colLen_anti i (i + 1) (Nat.le_succ i); dsimp [z]; omega
    have hfilt_eq : (schillingCountFinset L (d - M)).filter (fun u ↦ prof u = m) =
        (Fintype.piFinset fun p ↦ Finset.range (L p + 1)).filter
          fun u ↦ ∀ i : Fin ℓ,
            (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card = z i := by
      ext u; simp only [Finset.mem_filter, mem_schillingCountFinset, Fintype.mem_piFinset,
        Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨huL, _⟩, hpm⟩
        refine ⟨huL, fun i ↦ ?_⟩
        have hle : (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card ≤ Y.colLen i := by
          rw [← hc_eq i]; exact Finset.card_le_card fun p hp ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans (huL p)⟩
        have hmi := congrFun hpm i; dsimp [prof] at hmi; dsimp [z]; omega
      · rintro ⟨huL, huz⟩
        refine ⟨⟨huL, ?_⟩, funext fun i ↦ ?_⟩
        · have hsum_z : ∑ i : Fin ℓ, z i = d - M := by
            have hadd : (∑ i : Fin ℓ, z i) + ∑ i : Fin ℓ, m i = ∑ i : Fin ℓ, Y.colLen i := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hm_le_c i)
            omega
          rw [← hsum_z]; simp_rw [← huz, Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k + 1 ≤ u p then (1 : ℕ) else 0) ℓ,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
          have hsub : (Finset.range ℓ).filter (fun i ↦ i + 1 ≤ u p) = Finset.range (u p) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]
            have := huL p; have := hL_le p; omega
          rw [hsub, Finset.card_range]
        · dsimp [prof]; rw [huz i]; dsimp [z]; have := hm_le_c i; omega
    rw [hfilt_eq, monotone_level_fiber_sum hL_mono hL_le z hz_le hz_anti]
    congr 1
    · congr 1; rw [fermionicRiggingWeight_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hc_eq i]; dsimp [z, fermionicNext]
      by_cases hi : (i : ℕ) + 1 < ℓ
      · simp only [hi, ↓reduceDIte, ↓reduceIte]; have := hm_le_c i; congr 1; omega
      · simp [hi]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hc_eq i]
      have hTi : Y.colLen i - fermionicNext z i = fermionicVacancy Y.colLen m i := by
        rw [fermionicVacancy_def]; dsimp [z, fermionicNext]
        by_cases hi : (i : ℕ) + 1 < ℓ
        · simp only [hi, ↓reduceDIte]
          have h2 := hm_le_c ⟨(i : ℕ) + 1, hi⟩; dsimp at h2
          have := Y.colLen_anti i (i + 1) (Nat.le_succ i); omega
        · have hlast : (i : ℕ) + 1 = ℓ := by have := i.isLt; omega
          simp only [hi, ↓reduceDIte, Nat.sub_zero, add_zero]; rw [hlast, hc0, Nat.sub_zero]
      have hki : z i - fermionicNext z i = fermionicVacancy Y.colLen m i - m i := by
        rw [← hTi]; dsimp [z, fermionicNext]
        by_cases hi : (i : ℕ) + 1 < ℓ
        · simp only [hi, ↓reduceDIte]
          have h1 := hm_le_c i; have h2 := hm_le_c ⟨(i : ℕ) + 1, hi⟩; dsimp at h2
          have h3 := Y.colLen_anti i (i + 1) (Nat.le_succ i); omega
        · simp only [hi, ↓reduceDIte, Nat.sub_zero]
      rw [hTi, hki, QAnalogue.qBinom_sub_self (Polynomial.X : ℤ[X]) (hadm i)]
  · push Not at hadm; rcases hadm with ⟨i₀, hi₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (QAnalogue.qBinom_eq_zero_of_lt _ hi₀), mul_zero]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rcases Finset.mem_filter.mp hu with ⟨huF, hpm⟩
    rcases mem_schillingCountFinset.mp huF with ⟨huL, _⟩
    have hm_eq : ∀ i : Fin ℓ, m i =
        Y.colLen i - (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card :=
      fun i ↦ (congrFun hpm i).symm
    have hle_i : ∀ i : Fin ℓ,
        (Finset.univ.filter fun p : Fin r ↦ (i : ℕ) + 1 ≤ u p).card ≤ Y.colLen i := fun i ↦ by
      rw [← hc_eq i]; exact Finset.card_le_card fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans (huL p)⟩
    have hcontra : m i₀ ≤ fermionicVacancy Y.colLen m i₀ := by
      rw [fermionicVacancy_def, hm_eq i₀]; dsimp [fermionicNext]
      by_cases hi : (i₀ : ℕ) + 1 < ℓ
      · simp only [hi, ↓reduceDIte]; rw [hm_eq ⟨(i₀ : ℕ) + 1, hi⟩]; dsimp
        have hanti_u : (Finset.univ.filter fun p : Fin r ↦ (i₀ : ℕ) + 1 + 1 ≤ u p).card ≤
            (Finset.univ.filter fun p : Fin r ↦ (i₀ : ℕ) + 1 ≤ u p).card :=
          Finset.card_le_card fun p hp ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have := (Finset.mem_filter.mp hp).2; omega⟩
        have h1 := hle_i i₀; have h2 := hle_i ⟨(i₀ : ℕ) + 1, hi⟩; dsimp at h2
        have h3 := Y.colLen_anti i₀ (i₀ + 1) (Nat.le_succ i₀); omega
      · have hlast : (i₀ : ℕ) + 1 = ℓ := by have := i₀.isLt; omega
        simp only [hi, ↓reduceDIte, add_zero]; rw [hlast, hc0, Nat.sub_zero]; exact Nat.sub_le _ _
    omega

/-- Symmetric-content variant of Schilling's $\mathrm{A}_1$ fermionic formula in $\mathbb{Z}[q]$:
$\widetilde{S}_{(M, d - M), \mu}(q) = F_{\mathrm{A}_1}(q; Y_\mu', \ell, M)$ for $M \le d$. -/
theorem modifiedQSupernomial_pairContent_symm_eq_fermionicSumA1 {d ℓ M : ℕ} (μ : d.Partition)
    (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (hM : M ≤ d) :
    modifiedQSupernomial (pairContent M (d - M)) μ =
      fermionicSumA1 (Polynomial.X : ℤ[X]) (YoungDiagram.ofPartition μ).colLen ℓ M := by
  rw [modifiedQSupernomial_pairContent_comm]
  exact modifiedQSupernomial_eq_fermionicSumA1 μ hℓ hM

/-- **Schilling's $\mathrm{A}_1$ fermionic formula over any commutative ring `R`**: for any
partition $\mu \vdash d$, cutoff $\ell \ge (Y_\mu)_0$, $M \le d$, and parameter $q \in R$,
$$\widetilde{S}_{(d - M, M), \mu}(q) = \sum_{\substack{m : \mathrm{Fin}\,\ell \to \{0, \dots, M\} \\
  \sum_i m_i = M}} q^{\Phi(\mu', m)} \prod_{i : \mathrm{Fin}\,\ell}
  \binom{\mu'_i - \mu'_{i + 1} + m_{i + 1}}{m_i}_q.$$ -/
theorem eval₂_modifiedQSupernomial_eq_fermionicSumA1 {R : Type*} [CommRing R] (q : R)
    {d ℓ M : ℕ} (μ : d.Partition) (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (hM : M ≤ d) :
    Polynomial.eval₂ (Int.castRingHom R) q (modifiedQSupernomial (pairContent (d - M) M) μ) =
      fermionicSumA1 q (YoungDiagram.ofPartition μ).colLen ℓ M := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q)
    (modifiedQSupernomial_eq_fermionicSumA1 μ hℓ hM)
  simpa only [Polynomial.coe_eval₂RingHom, map_fermionicSumA1, Polynomial.eval₂_X] using h

/-- Symmetric-content ring evaluation $\widetilde{S}_{(M, d - M), \mu}(q) =
F_{\mathrm{A}_1}(q; Y_\mu', \ell, M)$ over any commutative ring `R`. -/
theorem eval₂_modifiedQSupernomial_symm_eq_fermionicSumA1 {R : Type*} [CommRing R] (q : R)
    {d ℓ M : ℕ} (μ : d.Partition) (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (hM : M ≤ d) :
    Polynomial.eval₂ (Int.castRingHom R) q (modifiedQSupernomial (pairContent M (d - M)) μ) =
      fermionicSumA1 q (YoungDiagram.ofPartition μ).colLen ℓ M := by
  rw [modifiedQSupernomial_pairContent_comm]
  exact eval₂_modifiedQSupernomial_eq_fermionicSumA1 q μ hℓ hM

/-- Unmodified $q$-supernomial fermionic formula over any commutative ring `R` at a unit `q : Rˣ`:
$S_{(d - M, M), \mu}(q) = q^{n(\mu)} F_{\mathrm{A}_1}(q^{-1}; Y_\mu', \ell, M)$. -/
theorem eval₂_qSupernomial_unit_eq_fermionicSumA1 {R : Type*} [CommRing R] (q : Rˣ)
    {d ℓ M : ℕ} (μ : d.Partition) (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (hM : M ≤ d) :
    Polynomial.eval₂ (Int.castRingHom R) (q : R) (qSupernomial (pairContent (d - M) M) μ) =
      (q : R) ^ (YoungDiagram.ofPartition μ).rowWeight *
        fermionicSumA1 ((q⁻¹ : Rˣ) : R) (YoungDiagram.ofPartition μ).colLen ℓ M := by
  rw [eval₂_qSupernomial_unit R (pairContent (d - M) M) μ q,
    eval₂_modifiedQSupernomial_eq_fermionicSumA1 ((q⁻¹ : Rˣ) : R) μ hℓ hM]

/-- Laurent-polynomial fermionic formula for the unmodified two-part $q$-supernomial:
$S_{(d - M, M), \mu}(T) = T^{n(\mu)} F_{\mathrm{A}_1}(T^{-1}; Y_\mu', \ell, M)$. -/
theorem toLaurent_qSupernomial_eq_fermionicSumA1 {d ℓ M : ℕ} (μ : d.Partition)
    (hℓ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ ℓ) (hM : M ≤ d) :
    Polynomial.toLaurent (qSupernomial (pairContent (d - M) M) μ) =
      LaurentPolynomial.T ((YoungDiagram.ofPartition μ).rowWeight : ℤ) *
        fermionicSumA1 (LaurentPolynomial.T (-1)) (YoungDiagram.ofPartition μ).colLen ℓ M := by
  rw [toLaurent_qSupernomial,
    eval₂_modifiedQSupernomial_eq_fermionicSumA1 (LaurentPolynomial.T (-1)) μ hℓ hM]

/-! ### Concrete non-vacuity witnesses -/

private def rectTwoTwoPartition : (4 : ℕ).Partition where
  parts := [2, 2]
  parts_pos {x} hx := by simp at hx; omega
  parts_sum := by simp

private theorem rectTwoTwo_rowLen_zero :
    (YoungDiagram.ofPartition rectTwoTwoPartition).rowLen 0 ≤ 2 := by
  let Y := YoungDiagram.ofPartition rectTwoTwoPartition
  by_cases h0 : Y.rowLen 0 = 0
  · change Y.rowLen 0 ≤ 2; omega
  · have hc0 : 0 < Y.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0))
    have hmem : Y.rowLen 0 ∈ (Multiset.map (fun j : Fin (Y.colLen 0) ↦ Y.rowLen j)
        Finset.univ.val).filter (· ≠ 0) :=
      Multiset.mem_filter.mpr
        ⟨Multiset.mem_map.mpr ⟨⟨0, hc0⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩, h0⟩
    rw [rowLen_filter_eq_parts] at hmem
    change Y.rowLen 0 ∈ ([2, 2] : Multiset ℕ) at hmem
    simp at hmem; change Y.rowLen 0 ≤ 2; omega

/-- Concrete non-vacuity evaluation on $\mu = (2, 2) \vdash 4$ at weight $M = 2$:
$\widetilde{S}_{(2, 2), (2, 2)}(q) = F_{\mathrm{A}_1}(q; Y_{(2, 2)}', 2, 2) = 1 + q + q^2$. -/
theorem modifiedQSupernomial_rectTwoTwo_witness :
    ∃ μ : (4 : ℕ).Partition,
      (YoungDiagram.ofPartition μ).rowLen 0 ≤ 2 ∧
      modifiedQSupernomial (pairContent 2 2) μ =
        fermionicSumA1 (Polynomial.X : ℤ[X]) (YoungDiagram.ofPartition μ).colLen 2 2 ∧
      modifiedQSupernomial (pairContent 2 2) μ = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  refine ⟨rectTwoTwoPartition, rectTwoTwo_rowLen_zero,
    modifiedQSupernomial_eq_fermionicSumA1 (M := 2) rectTwoTwoPartition rectTwoTwo_rowLen_zero
      (by decide), ?_⟩
  have hparts : (Multiset.map ![2, 2] Finset.univ.val).filter (· ≠ 0) =
      rectTwoTwoPartition.parts := by decide
  rw [modifiedQSupernomial_pairContent_eq_schillingMultitableauPoly rectTwoTwoPartition
    (M := 2) (by decide) hparts, schillingMultitableauPoly_eq_sum_schillingCountFinset]
  have hset : schillingCountFinset ![2, 2] 2 = {![2, 0], ![1, 1], ![0, 2]} := by
    ext u
    simp only [mem_schillingCountFinset, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h0, h1⟩, hsum⟩
      have hu : u = ![u 0, u 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hu]
      rcases (show u 0 = 2 ∧ u 1 = 0 ∨ u 0 = 1 ∧ u 1 = 1 ∨ u 0 = 0 ∧ u 1 = 2 by omega) with
        ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;> simp [h0', h1']
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  have hi1 : schillingInv ![2, 2] ![2, 0] = 1 := by
    rw [schillingInv_def, Fin.sum_univ_two]; simp [Fin.sum_univ_two, schillingPairInv_def]
  have hi2 : schillingInv ![2, 2] ![1, 1] = 0 := by
    rw [schillingInv_def, Fin.sum_univ_two]; simp [Fin.sum_univ_two, schillingPairInv_def]
  have hi3 : schillingInv ![2, 2] ![0, 2] = 2 := by
    rw [schillingInv_def, Fin.sum_univ_two]; simp [Fin.sum_univ_two, schillingPairInv_def]
  rw [hi1, hi2, hi3]; ring

/-- Concrete supercritical vanishing witness on $\mu = (2, 2) \vdash 4$ at weight $M = 5 > 4$. -/
theorem fermionicSumA1_rectTwoTwo_supercritical_witness :
    ∃ μ : (4 : ℕ).Partition,
      fermionicSumA1 (Polynomial.X : ℤ[X]) (YoungDiagram.ofPartition μ).colLen 2 5 = 0 := by
  exact ⟨rectTwoTwoPartition,
    fermionicSumA1_eq_zero_of_gt _ rectTwoTwoPartition rectTwoTwo_rowLen_zero (by decide)⟩

end SymmetricFunction
