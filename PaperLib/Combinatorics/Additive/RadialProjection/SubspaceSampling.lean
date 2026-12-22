module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finiteness

/-!
# Subspace Sampling and Quotient Collision Bounds over Finite Fields

This module develops the Grassmannian double-counting and Markov subspace-sampling machinery for
controlling fiber collisions and preserving set cardinalities under linear quotient projections
`Submodule.mkQ Γ`:
- **Gaussian $q$-binomial absorption identities**: natural-number step-absorption identities
  `PaperLib.Nat.qBinom_succ_succ_mul_pow_sub_one` and `PaperLib.Nat.qBinom_mul_pow_sub_one_pred`
  relating $\binom{n}{m}_q (q^m - 1)$ and $\binom{n-1}{m-1}_q (q^n - 1)$.
- **Ordered quotient collision counts and Cauchy–Schwarz bound**: for a submodule $\Gamma \le V$
  and subset $X \subseteq V$, `PaperLib.Submodule.mkQPairCount Γ X` counts ordered pairs of
  distinct points of $X$ lying in the same coset modulo $\Gamma$, and satisfies the Cauchy–Schwarz
  fiber inequality $|X|^2 \le |\pi_\Gamma(X)| (\mathrm{mkQPairCount}(\Gamma, X) + |X|)$
  (`PaperLib.Submodule.ncard_sq_le_ncard_mkQ_image_mul`).
- **Grassmannian collision double-counting**: over a finite field $F$ of cardinality $q$, summing
  `PaperLib.Submodule.mkQPairCount Γ X` over all $m$-dimensional subspaces $\Gamma \le V$
  ($1 \le m$) yields $|X|(|X| - 1)\binom{\dim_F V - 1}{m - 1}_q$
  (`PaperLib.Submodule.sum_mkQPairCount_finrank_eq`), whence
  $(q^{\dim_F V} - 1)\sum_{\dim_F \Gamma = m} \mathrm{mkQPairCount}(\Gamma, X) =
  \binom{\dim_F V}{m}_q (q^m - 1) |X|(|X| - 1)$
  (`PaperLib.Submodule.mul_sum_mkQPairCount_finrank_eq`).
- **Simultaneous Markov subspace sampling and size preservation**: for $k < \dim_F V$ and any two
  sets $A, B \subseteq V$, Markov's inequality over the Grassmannian of $(\dim_F V - k - 1)$-planes
  produces a single subspace $\Gamma$ simultaneously bounding collisions on both $A$ and $B$ within
  a factor $4 q^{-(k+1)}$ (`PaperLib.Submodule.exists_finrank_eq_and_mkQPairCount_le`), and hence
  preserving up to constants $(1 + 4\alpha)^{-1}$, $(1 + 4\beta)^{-1}$ (and $5^{-1}$ when
  $|A|, |B| \le q^{k+1}$) the cardinalities of $\pi_\Gamma(A)$ and $\pi_\Gamma(B)$
  (`PaperLib.Submodule.exists_finrank_eq_and_ncard_mkQ_image_ge_of_bound`,
  `PaperLib.Submodule.exists_finrank_eq_and_ncard_mkQ_image_ge`).
- **Concrete witnesses over $\mathbb{F}_2^3$**: exact collision sum evaluation and simultaneous
  $1$-dimensional subspace sampling on `Fin 3 → ZMod 2`
  (`PaperLib.Submodule.sum_mkQPairCount_finrank_one_zmod_two_fin_three`,
  `PaperLib.Submodule.exists_finrank_one_and_ncard_mkQ_image_ge_zmod_two_fin_three`).

## Main declarations

- `PaperLib.Nat.qBinom_succ_succ_mul_pow_sub_one`, `PaperLib.Nat.qBinom_mul_pow_sub_one_pred`:
  multiplicative step-absorption identities for natural-number Gaussian $q$-binomial coefficients.
- `PaperLib.Submodule.mkQPairCount`, `PaperLib.Submodule.mkQPairCount_def`,
  `PaperLib.Submodule.mkQPairCount_empty`, `PaperLib.Submodule.mkQPairCount_singleton`,
  `PaperLib.Submodule.mkQPairCount_bot`, `PaperLib.Submodule.mkQPairCount_top`: ordered quotient
  collision pair count and boundary evaluations.
- `PaperLib.Submodule.ncard_sq_le_ncard_mkQ_image_mul`: Cauchy–Schwarz fiber lower bound relating
  `X.ncard`, `(Submodule.mkQ Γ '' X).ncard`, and `PaperLib.Submodule.mkQPairCount Γ X`.
- `PaperLib.Submodule.sum_mkQPairCount_finrank_eq`,
  `PaperLib.Submodule.mul_sum_mkQPairCount_finrank_eq`: exact Grassmannian double-counting
  identities for quotient collisions.
- `PaperLib.Submodule.exists_finrank_eq_and_mkQPairCount_le`: simultaneous Markov subspace sampling
  theorem for two subsets of a finite-dimensional vector space over a finite field.
- `PaperLib.Submodule.exists_finrank_eq_and_ncard_mkQ_image_ge_of_bound`,
  `PaperLib.Submodule.exists_finrank_eq_and_ncard_mkQ_image_ge`: simultaneous quotient
  size-preservation corollaries.
- `PaperLib.Submodule.sum_mkQPairCount_finrank_one_zmod_two_fin_three`,
  `PaperLib.Submodule.exists_finrank_one_and_ncard_mkQ_image_ge_zmod_two_fin_three`: concrete
  evaluation and non-vacuity witnesses on `Fin 3 → ZMod 2`.

## References

* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

section GaussianBinomialStep

namespace PaperLib.Nat

/-- Multiplicative step-absorption identity for natural-number Gaussian $q$-binomial coefficients:
for all $q, n', m' \in \mathbb{N}$,
$\binom{n'+1}{m'+1}_q (q^{m'+1} - 1) = \binom{n'}{m'}_q (q^{n'+1} - 1)$. -/
theorem qBinom_succ_succ_mul_pow_sub_one (q n' m' : ℕ) :
    qBinom q (n' + 1) (m' + 1) * (q ^ (m' + 1) - 1) = qBinom q n' m' * (q ^ (n' + 1) - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [zero_pow (Nat.succ_ne_zero m'), zero_pow (Nat.succ_ne_zero n'), Nat.zero_sub, mul_zero,
      mul_zero]
  · rcases lt_or_ge n' m' with hlt | hmn
    · rw [qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hlt), qBinom_eq_zero_of_lt q hlt, zero_mul,
        zero_mul]
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      have hm1 : 1 ≤ q ^ (m' + 1) := Nat.one_le_pow (m' + 1) q hq1
      have hmn_pow : q ^ (m' + 1) ≤ q ^ (n' + 1) :=
        Nat.pow_le_pow_right hq1 (Nat.succ_le_succ hmn)
      have hexp : m' + 1 + (n' - m') = n' + 1 := by omega
      calc
        qBinom q (n' + 1) (m' + 1) * (q ^ (m' + 1) - 1)
            = q ^ (m' + 1) * (qBinom q n' (m' + 1) * (q ^ (m' + 1) - 1)) +
                qBinom q n' m' * (q ^ (m' + 1) - 1) := by
              rw [qBinom_succ_succ, add_mul, mul_assoc]
        _ = q ^ (m' + 1) * (qBinom q n' m' * (q ^ (n' - m') - 1)) +
              qBinom q n' m' * (q ^ (m' + 1) - 1) := by
              rw [qBinom_mul_pow_sub_one]
        _ = qBinom q n' m' *
              (q ^ (m' + 1) * (q ^ (n' - m') - 1) + (q ^ (m' + 1) - 1)) := by
              ring
        _ = qBinom q n' m' * (q ^ (n' + 1) - 1) := by
              congr 1
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hexp]
              omega

/-- Predecessor form of the multiplicative step-absorption identity for natural-number Gaussian
$q$-binomial coefficients: for $1 \le m \le n$,
$\binom{n}{m}_q (q^m - 1) = \binom{n-1}{m-1}_q (q^n - 1)$. -/
theorem qBinom_mul_pow_sub_one_pred (q : ℕ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    qBinom q n m * (q ^ m - 1) = qBinom q (n - 1) (m - 1) * (q ^ n - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (hm.trans hmn)
  exact qBinom_succ_succ_mul_pow_sub_one q n' m'

end PaperLib.Nat

end GaussianBinomialStep

section CollisionPairCount

namespace PaperLib.Submodule

open _root_.Submodule

variable {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]

/-- For a submodule $\Gamma \le V$ and a subset $X \subseteq V$,
`PaperLib.Submodule.mkQPairCount Γ X` is the `Set.ncard` of ordered pairs $(u, v) \in X \times X$
with $u \ne v$ and $\mathrm{mkQ}\,\Gamma\,u = \mathrm{mkQ}\,\Gamma\,v$ (equivalently,
$u - v \in \Gamma$). -/
noncomputable def mkQPairCount (Γ : Submodule F V) (X : Set V) : ℕ :=
  {p : V × V | p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2}.ncard

/-- Explicit set-cardinality characterization of `PaperLib.Submodule.mkQPairCount`. -/
theorem mkQPairCount_def (Γ : Submodule F V) (X : Set V) :
    mkQPairCount Γ X =
      {p : V × V |
        p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2}.ncard := by
  rfl

/-- The empty set has zero ordered quotient collision pairs modulo any submodule $\Gamma$. -/
@[simp, grind =]
theorem mkQPairCount_empty (Γ : Submodule F V) : mkQPairCount Γ (∅ : Set V) = 0 := by
  simp [mkQPairCount_def]

/-- A singleton set $\{x\}$ has zero ordered quotient collision pairs modulo any submodule
$\Gamma$. -/
@[simp, grind =]
theorem mkQPairCount_singleton (Γ : Submodule F V) (x : V) : mkQPairCount Γ {x} = 0 := by
  have heq :
      {p : V × V |
        p.1 ∈ ({x} : Set V) ∧ p.2 ∈ ({x} : Set V) ∧ p.1 ≠ p.2 ∧
          Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2} = ∅ := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro rfl rfl hne
    exact absurd rfl hne
  rw [mkQPairCount_def, heq, Set.ncard_empty]

/-- Modulo the trivial submodule $\bot$, distinct points never collide under `Submodule.mkQ`, so
`PaperLib.Submodule.mkQPairCount ⊥ X = 0`. -/
@[simp, grind =]
theorem mkQPairCount_bot (X : Set V) : mkQPairCount (⊥ : Submodule F V) X = 0 := by
  have heq :
      {p : V × V |
        p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧
          Submodule.mkQ (⊥ : Submodule F V) p.1 = Submodule.mkQ (⊥ : Submodule F V) p.2} = ∅ := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ hne hmk
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_bot,
      sub_eq_zero] at hmk
    exact hne hmk
  rw [mkQPairCount_def, heq, Set.ncard_empty]

private lemma mkQPairCount_eq_card_filter_offDiag (Γ : Submodule F V) {X : Set V} (hX : X.Finite)
    [DecidableEq (V ⧸ Γ)] :
    mkQPairCount Γ X =
      (hX.toFinset.offDiag.filter (fun p ↦ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2)).card := by
  have heq :
      {p : V × V |
        p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2} =
        ↑(hX.toFinset.offDiag.filter (fun p ↦ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag,
      Set.Finite.mem_toFinset]
    tauto
  rw [mkQPairCount_def, heq, Set.ncard_coe_finset]

/-- Modulo the full submodule $\top$, all ordered pairs of distinct elements of $X$ collide, so
`PaperLib.Submodule.mkQPairCount ⊤ X = X.ncard * (X.ncard - 1)` (with both sides equal to $0$ when
$X$ is infinite). -/
@[simp, grind =]
theorem mkQPairCount_top (X : Set V) :
    mkQPairCount (⊤ : Submodule F V) X = X.ncard * (X.ncard - 1) := by
  classical
  by_cases hX : X.Finite
  · rw [mkQPairCount_eq_card_filter_offDiag (⊤ : Submodule F V) hX]
    have hsub : Subsingleton (V ⧸ (⊤ : Submodule F V)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have hfilt :
        hX.toFinset.offDiag.filter
          (fun p ↦ Submodule.mkQ (⊤ : Submodule F V) p.1 = Submodule.mkQ (⊤ : Submodule F V) p.2) =
          hX.toFinset.offDiag :=
      Finset.filter_true_of_mem fun p _ ↦ Subsingleton.elim _ _
    rw [hfilt, Finset.offDiag_card, ← Set.ncard_eq_toFinset_card X hX, Nat.mul_sub_one]
  · have hinf : Set.Infinite X := hX
    obtain ⟨x, hx⟩ := hinf.nonempty
    have hdiff_inf : (X \ {x}).Infinite := hinf.sdiff (Set.finite_singleton x)
    have hpairs_inf :
        {p : V × V |
          p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧
            Submodule.mkQ (⊤ : Submodule F V) p.1 =
              Submodule.mkQ (⊤ : Submodule F V) p.2}.Infinite := by
      have hsub : Subsingleton (V ⧸ (⊤ : Submodule F V)) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      refine (hdiff_inf.image (f := fun y : V ↦ (x, y))
        (fun a _ b _ hab ↦ (Prod.mk.inj hab).2)).mono ?_
      rintro _ ⟨y, ⟨hyX, hyx⟩, rfl⟩
      exact ⟨hx, hyX, Ne.symm (Set.mem_singleton_iff.not.mp hyx), Subsingleton.elim _ _⟩
    rw [mkQPairCount_def, hpairs_inf.ncard, hinf.ncard, zero_mul]

/-- **Cauchy–Schwarz Fiber Lower Bound**: for any submodule $\Gamma \le V$ and subset
$X \subseteq V$,
$|X|^2 \le |\mathrm{mkQ}\,\Gamma(X)| \cdot (\mathrm{mkQPairCount}(\Gamma, X) + |X|)$. -/
theorem ncard_sq_le_ncard_mkQ_image_mul (Γ : Submodule F V) (X : Set V) :
    X.ncard ^ 2 ≤ (Submodule.mkQ Γ '' X).ncard * (mkQPairCount Γ X + X.ncard) := by
  classical
  by_cases hX : X.Finite
  · let s : Finset V := hX.toFinset
    let t : Finset (V ⧸ Γ) := s.image (Submodule.mkQ Γ)
    have hs_card : X.ncard = s.card := Set.ncard_eq_toFinset_card X hX
    have ht_eq : (↑t : Set (V ⧸ Γ)) = Submodule.mkQ Γ '' X := by
      simp [t, s]
    have ht_card : (Submodule.mkQ Γ '' X).ncard = t.card := by
      rw [← ht_eq, Set.ncard_coe_finset]
    have hsum_fib : ∑ y ∈ t, (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).card = s.card :=
      Finset.card_eq_sum_card_image (Submodule.mkQ Γ) s |>.symm
    have hcs :
        s.card ^ 2 ≤ t.card * ∑ y ∈ t, (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).card ^ 2 := by
      rw [← hsum_fib]
      exact sq_sum_le_card_mul_sum_sq
    have hsum_sq :
        ∑ y ∈ t, (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).card ^ 2 =
          mkQPairCount Γ X + s.card := by
      have hsq_split :
          ∀ m : ℕ, m ^ 2 = (m * m - m) + m := fun m ↦ by
        rcases m with _ | m
        · simp
        · simp [sq, Nat.add_one_mul, Nat.mul_add_one]
      have hfib_offDiag :
          ∑ y ∈ t, (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag.card =
            (s.offDiag.filter (fun p ↦ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2)).card := by
        have hbiU :
            s.offDiag.filter (fun p ↦ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2) =
              t.biUnion (fun y ↦ (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
            t]
          refine ⟨fun ⟨⟨hu, hv, hne⟩, hmk⟩ ↦ ⟨Submodule.mkQ Γ u, ⟨u, hu, rfl⟩,
            ⟨hu, rfl⟩, ⟨hv, hmk.symm⟩, hne⟩, ?_⟩
          rintro ⟨y, -, ⟨hu, rfl⟩, ⟨hv, hmk⟩, hne⟩
          exact ⟨⟨hu, hv, hne⟩, hmk.symm⟩
        have hdisj :
            (↑t : Set (V ⧸ Γ)).PairwiseDisjoint
              (fun y ↦ (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag) := by
          intro y₁ _ y₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
          simp only [Finset.mem_offDiag, Finset.mem_filter] at hp₁ hp₂
          exact hne (hp₁.1.2.symm.trans hp₂.1.2)
        rw [hbiU, Finset.card_biUnion hdisj]
      calc
        ∑ y ∈ t, (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).card ^ 2
            = ∑ y ∈ t, ((s.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag.card +
                (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).card) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.offDiag_card, hsq_split]
        _ = (∑ y ∈ t, (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).offDiag.card) +
              ∑ y ∈ t, (s.filter (fun x ↦ Submodule.mkQ Γ x = y)).card :=
              Finset.sum_add_distrib
        _ = mkQPairCount Γ X + s.card := by
              rw [hfib_offDiag, ← mkQPairCount_eq_card_filter_offDiag Γ hX, hsum_fib]
    rw [hs_card, ht_card, ← hsum_sq]
    exact hcs
  · have hinf : Set.Infinite X := hX
    rw [hinf.ncard, zero_pow two_ne_zero]
    exact Nat.zero_le _

end PaperLib.Submodule

end CollisionPairCount

section DoubleCounting

namespace PaperLib.Submodule

open _root_.Submodule

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- **Grassmannian Collision Double-Counting Identity**: over a finite field $F$ of cardinality
$q = |F|$, for any finite vector space $V$, integer $m \ge 1$, and subset $X \subseteq V$,
summing `PaperLib.Submodule.mkQPairCount Γ X` over all $m$-dimensional subspaces $\Gamma \le V$
gives $|X|(|X| - 1)\binom{\dim_F V - 1}{m - 1}_q$. -/
theorem sum_mkQPairCount_finrank_eq {m : ℕ} (hm : 1 ≤ m) (X : Set V) :
    ∑ Γ ∈ Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m),
      mkQPairCount Γ X =
      X.ncard * (X.ncard - 1) *
        qBinom (Fintype.card F) (Module.finrank F V - 1) (m - 1) := by
  classical
  have hX : X.Finite := Set.toFinite X
  let G : Finset (Submodule F V) :=
    Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m)
  have hterm :
      ∀ Γ ∈ G,
        mkQPairCount Γ X =
          ∑ p ∈ hX.toFinset.offDiag,
            if Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2 then 1 else 0 := by
    intro Γ _
    rw [mkQPairCount_eq_card_filter_offDiag Γ hX, Finset.card_filter]
  change ∑ Γ ∈ G, mkQPairCount Γ X = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hpair :
      ∀ p ∈ hX.toFinset.offDiag,
        (∑ Γ ∈ G, if Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2 then 1 else 0) =
          qBinom (Fintype.card F) (Module.finrank F V - 1) (m - 1) := by
    intro p hp
    rw [← Finset.card_filter]
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hne
    have hspan_dim : Module.finrank F ↥(F ∙ (p.1 - p.2)) = 1 := finrank_span_singleton hsub
    have hfilt :
        G.filter (fun Γ : Submodule F V ↦ Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2) =
          Finset.univ.filter
            (fun Γ : Submodule F V ↦
              (F ∙ (p.1 - p.2)) ≤ Γ ∧ Γ ≤ ⊤ ∧
                Module.finrank F Γ = Module.finrank F ↥(F ∙ (p.1 - p.2)) + (m - 1)) := by
      ext Γ
      have hmk_iff : Submodule.mkQ Γ p.1 = Submodule.mkQ Γ p.2 ↔ (F ∙ (p.1 - p.2)) ≤ Γ := by
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          ← Submodule.span_singleton_le_iff_mem]
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, le_top, hspan_dim,
        Nat.add_sub_of_le hm, hmk_iff]
      tauto
    rw [hfilt, Submodule.card_le_and_le_and_finrank_eq (le_top : (F ∙ (p.1 - p.2)) ≤ ⊤) (m - 1),
      finrank_top, hspan_dim]
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
    ← Set.ncard_eq_toFinset_card X hX, Nat.mul_sub_one]

/-- Multiplied expectation form of Grassmannian collision double-counting: for every $m \in
\mathbb{N}$ and $X \subseteq V$,
$(q^{\dim_F V} - 1) \sum_{\dim_F \Gamma = m} \mathrm{mkQPairCount}(\Gamma, X) =
\binom{\dim_F V}{m}_q (q^m - 1) |X|(|X| - 1)$. -/
theorem mul_sum_mkQPairCount_finrank_eq (m : ℕ) (X : Set V) :
    (Fintype.card F ^ Module.finrank F V - 1) *
        ∑ Γ ∈ Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m),
          mkQPairCount Γ X =
      qBinom (Fintype.card F) (Module.finrank F V) m * (Fintype.card F ^ m - 1) *
        (X.ncard * (X.ncard - 1)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero :
        ∑ Γ ∈ Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = 0),
          mkQPairCount Γ X = 0 := by
      refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ
      rw [Submodule.finrank_eq_zero.mp hΓ, mkQPairCount_bot]
    rw [hzero, mul_zero, pow_zero, Nat.sub_self, mul_zero, zero_mul]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rcases le_or_gt m (Module.finrank F V) with hmn | hgt
    · rw [sum_mkQPairCount_finrank_eq hm X]
      calc
        (Fintype.card F ^ Module.finrank F V - 1) *
            (X.ncard * (X.ncard - 1) *
              qBinom (Fintype.card F) (Module.finrank F V - 1) (m - 1))
            = (qBinom (Fintype.card F) (Module.finrank F V - 1) (m - 1) *
                (Fintype.card F ^ Module.finrank F V - 1)) *
                (X.ncard * (X.ncard - 1)) := by ring
        _ = qBinom (Fintype.card F) (Module.finrank F V) m * (Fintype.card F ^ m - 1) *
              (X.ncard * (X.ncard - 1)) := by
              rw [← PaperLib.Nat.qBinom_mul_pow_sub_one_pred (Fintype.card F) hm hmn]
    · have hempty :
          Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun Γ _ hΓ ↦ ?_
        have hle := Submodule.finrank_le Γ
        omega
      rw [hempty, Finset.sum_empty, mul_zero, qBinom_eq_zero_of_lt _ hgt, zero_mul, zero_mul]

private lemma pow_mul_sum_mkQPairCount_le {k : ℕ} (hk : k < Module.finrank F V) (X : Set V) :
    Fintype.card F ^ (k + 1) *
        ∑ Γ ∈ Finset.univ.filter
            (fun Γ : Submodule F V ↦ Module.finrank F Γ = Module.finrank F V - k - 1),
          mkQPairCount Γ X ≤
      (Finset.univ.filter
          (fun Γ : Submodule F V ↦ Module.finrank F Γ = Module.finrank F V - k - 1)).card *
        (X.ncard * (X.ncard - 1)) := by
  let q := Fintype.card F
  let n := Module.finrank F V
  let m := n - k - 1
  have hq1 : 1 < q := Fintype.one_lt_card
  have hn1 : 1 ≤ n := by omega
  have hqn_gt : 1 < q ^ n := Nat.one_lt_pow (by omega : n ≠ 0) hq1
  have hqn_pos : 0 < q ^ n - 1 := Nat.sub_pos_of_lt hqn_gt
  have hpow_le : q ^ (k + 1) * (q ^ m - 1) ≤ q ^ n - 1 := by
    have hexp : k + 1 + m = n := by omega
    have hqk_pos : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q (Nat.le_of_lt hq1)
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hexp]
    omega
  have hsum := mul_sum_mkQPairCount_finrank_eq (F := F) (V := V) m X
  rw [← Submodule.card_finrank_eq (F := F) (V := V) m] at hsum
  refine Nat.le_of_mul_le_mul_left ?_ hqn_pos
  calc
    (q ^ n - 1) *
        (q ^ (k + 1) *
          ∑ Γ ∈ Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m),
            mkQPairCount Γ X)
        = q ^ (k + 1) *
            ((q ^ n - 1) *
              ∑ Γ ∈ Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m),
                mkQPairCount Γ X) := by ring
    _ = (Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m)).card *
          (q ^ (k + 1) * (q ^ m - 1)) * (X.ncard * (X.ncard - 1)) := by
          rw [hsum]
          ring
    _ ≤ (Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m)).card *
          (q ^ n - 1) * (X.ncard * (X.ncard - 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
    _ = (q ^ n - 1) *
          ((Finset.univ.filter (fun Γ : Submodule F V ↦ Module.finrank F Γ = m)).card *
            (X.ncard * (X.ncard - 1))) := by ring

private lemma four_mul_card_bad_lt {k : ℕ} (hk : k < Module.finrank F V) (X : Set V) :
    4 * ((Finset.univ.filter
          (fun Γ : Submodule F V ↦ Module.finrank F Γ = Module.finrank F V - k - 1)).filter
        (fun Γ ↦ 4 * (X.ncard * (X.ncard - 1)) <
          Fintype.card F ^ (k + 1) * mkQPairCount Γ X)).card <
      (Finset.univ.filter
        (fun Γ : Submodule F V ↦ Module.finrank F Γ = Module.finrank F V - k - 1)).card := by
  let G := Finset.univ.filter
    (fun Γ : Submodule F V ↦ Module.finrank F Γ = Module.finrank F V - k - 1)
  let M := X.ncard * (X.ncard - 1)
  let bad := G.filter (fun Γ ↦ 4 * M < Fintype.card F ^ (k + 1) * mkQPairCount Γ X)
  have hG_pos : 0 < G.card := by
    rw [Submodule.card_finrank_eq]
    exact Nat.qBinom_pos _ (by omega)
  have hmarkov : bad.card * (4 * M + 1) ≤ G.card * M := by
    calc
      bad.card * (4 * M + 1)
          = ∑ _Γ ∈ bad, (4 * M + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ Γ ∈ bad, Fintype.card F ^ (k + 1) * mkQPairCount Γ X := by
            refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
            exact Nat.succ_le_of_lt (Finset.mem_filter.mp hΓ).2
      _ ≤ ∑ Γ ∈ G, Fintype.card F ^ (k + 1) * mkQPairCount Γ X :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ G)
      _ = Fintype.card F ^ (k + 1) * ∑ Γ ∈ G, mkQPairCount Γ X := by rw [Finset.mul_sum]
      _ ≤ G.card * M := pow_mul_sum_mkQPairCount_le hk X
  change 4 * bad.card < G.card
  rcases eq_or_ne bad.card 0 with h0 | hne
  · rw [h0, mul_zero]
    exact hG_pos
  · by_contra! hge
    have hbad_pos : 1 ≤ bad.card := Nat.one_le_iff_ne_zero.mpr hne
    have hlt : G.card * M < bad.card * (4 * M + 1) := by
      calc
        G.card * M ≤ (4 * bad.card) * M := Nat.mul_le_mul_right M hge
        _ < (4 * bad.card) * M + bad.card := Nat.lt_add_of_pos_right hbad_pos
        _ = bad.card * (4 * M + 1) := by ring
    exact (not_le_of_gt hlt) hmarkov

end PaperLib.Submodule

end DoubleCounting

section FiberRatioBound

namespace PaperLib.Submodule

open _root_.Submodule

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]

private lemma inv_one_add_four_mul_ncard_le_of_mkQPairCount_le {k : ℕ} {Γ : Submodule F V}
    {X : Set V} {γ : ℝ} (hγ : 0 ≤ γ)
    (hX : (X.ncard : ℝ) ≤ γ * (Fintype.card F : ℝ) ^ (k + 1))
    (hpair : (mkQPairCount Γ X : ℝ) ≤
      4 * ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * ((X.ncard * (X.ncard - 1) : ℕ) : ℝ)) :
    (1 + 4 * γ)⁻¹ * (X.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' X).ncard : ℝ) := by
  rcases eq_or_ne X.ncard 0 with h0 | hne
  · rw [h0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · have hx_pos : (0 : ℝ) < (X.ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hQ_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (k + 1) :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (k + 1)
    have hden_pos : (0 : ℝ) < 1 + 4 * γ := by linarith
    have hpair_sq :
        ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) ≤ (X.ncard : ℝ) * (X.ncard : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left X.ncard (Nat.sub_le X.ncard 1)
    have hQx : ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * (X.ncard : ℝ) ≤ γ := by
      calc
        ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * (X.ncard : ℝ)
            ≤ ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * (γ * (Fintype.card F : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hX (inv_nonneg.mpr hQ_pos.le)
        _ = γ := by rw [ mul_comm γ, inv_mul_cancel_left₀ hQ_pos.ne' ]
    have hpair_lin : (mkQPairCount Γ X : ℝ) ≤ 4 * γ * (X.ncard : ℝ) := by
      calc
        (mkQPairCount Γ X : ℝ)
            ≤ 4 * ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * ((X.ncard : ℝ) * (X.ncard : ℝ)) :=
              hpair.trans (mul_le_mul_of_nonneg_left hpair_sq (by positivity))
        _ = (4 * (((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * (X.ncard : ℝ))) * (X.ncard : ℝ) := by ring
        _ ≤ (4 * γ) * (X.ncard : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hx_pos.le
              linarith
    have hcs_real :
        (X.ncard : ℝ) * (X.ncard : ℝ) ≤
          ((Submodule.mkQ Γ '' X).ncard : ℝ) * ((mkQPairCount Γ X : ℝ) + (X.ncard : ℝ)) := by
      have hcs_nat := ncard_sq_le_ncard_mkQ_image_mul Γ X
      rw [sq] at hcs_nat
      exact_mod_cast hcs_nat
    have hprod_le :
        (X.ncard : ℝ) * (X.ncard : ℝ) ≤
          (((Submodule.mkQ Γ '' X).ncard : ℝ) * (1 + 4 * γ)) * (X.ncard : ℝ) := by
      calc
        (X.ncard : ℝ) * (X.ncard : ℝ)
            ≤ ((Submodule.mkQ Γ '' X).ncard : ℝ) * ((mkQPairCount Γ X : ℝ) + (X.ncard : ℝ)) :=
              hcs_real
        _ ≤ ((Submodule.mkQ Γ '' X).ncard : ℝ) * ((1 + 4 * γ) * (X.ncard : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              linarith
        _ = (((Submodule.mkQ Γ '' X).ncard : ℝ) * (1 + 4 * γ)) * (X.ncard : ℝ) := by ring
    have hx_le : (X.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' X).ncard : ℝ) * (1 + 4 * γ) :=
      le_of_mul_le_mul_right hprod_le hx_pos
    calc
      (1 + 4 * γ)⁻¹ * (X.ncard : ℝ)
          ≤ (1 + 4 * γ)⁻¹ * (((Submodule.mkQ Γ '' X).ncard : ℝ) * (1 + 4 * γ)) :=
            mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr hden_pos.le)
      _ = ((Submodule.mkQ Γ '' X).ncard : ℝ) := by
            rw [mul_comm _ (1 + 4 * γ), inv_mul_cancel_left₀ hden_pos.ne']

end PaperLib.Submodule

end FiberRatioBound

section SubspaceSampling

namespace PaperLib.Submodule

open _root_.Submodule

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Simultaneous Markov Subspace Sampling Theorem**: let $V$ be a finite-dimensional vector space
over a finite field $F$ of cardinality $q = |F|$, and let $k < \dim_F V$. For any two subsets
$A, B \subseteq V$, there exists a $(\dim_F V - k - 1)$-dimensional subspace $\Gamma \le V$ such
that $\mathrm{mkQPairCount}(\Gamma, A) \le 4 q^{-(k+1)} |A|(|A| - 1)$ and
$\mathrm{mkQPairCount}(\Gamma, B) \le 4 q^{-(k+1)} |B|(|B| - 1)$. -/
theorem exists_finrank_eq_and_mkQPairCount_le {k : ℕ} (hk : k < Module.finrank F V)
    (A B : Set V) :
    ∃ Γ : Submodule F V,
      Module.finrank F Γ = Module.finrank F V - k - 1 ∧
        (mkQPairCount Γ A : ℝ) ≤
          4 * ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * ((A.ncard * (A.ncard - 1) : ℕ) : ℝ) ∧
        (mkQPairCount Γ B : ℝ) ≤
          4 * ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * ((B.ncard * (B.ncard - 1) : ℕ) : ℝ) := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let G := Finset.univ.filter
    (fun Γ : Submodule F V ↦ Module.finrank F Γ = Module.finrank F V - k - 1)
  let badA := G.filter
    (fun Γ ↦ 4 * (A.ncard * (A.ncard - 1)) < Fintype.card F ^ (k + 1) * mkQPairCount Γ A)
  let badB := G.filter
    (fun Γ ↦ 4 * (B.ncard * (B.ncard - 1)) < Fintype.card F ^ (k + 1) * mkQPairCount Γ B)
  have hA_lt : 4 * badA.card < G.card := four_mul_card_bad_lt hk A
  have hB_lt : 4 * badB.card < G.card := four_mul_card_bad_lt hk B
  have hunion_lt : (badA ∪ badB).card < G.card := by
    have hunion_le := Finset.card_union_le badA badB
    omega
  have hnot_sub : ¬ G ⊆ badA ∪ badB := fun hsub ↦
    (not_le_of_gt hunion_lt) (Finset.card_le_card hsub)
  obtain ⟨Γ, hΓG, hΓnot⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_union, not_or] at hΓnot
  have hΓ_dim : Module.finrank F Γ = Module.finrank F V - k - 1 := (Finset.mem_filter.mp hΓG).2
  have hΓA_nat : Fintype.card F ^ (k + 1) * mkQPairCount Γ A ≤ 4 * (A.ncard * (A.ncard - 1)) := by
    by_contra! hgt
    exact hΓnot.1 (Finset.mem_filter.mpr ⟨hΓG, hgt⟩)
  have hΓB_nat : Fintype.card F ^ (k + 1) * mkQPairCount Γ B ≤ 4 * (B.ncard * (B.ncard - 1)) := by
    by_contra! hgt
    exact hΓnot.2 (Finset.mem_filter.mpr ⟨hΓG, hgt⟩)
  have hQ_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (k + 1) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (k + 1)
  have toRealBound :
      ∀ {X : Set V},
        Fintype.card F ^ (k + 1) * mkQPairCount Γ X ≤ 4 * (X.ncard * (X.ncard - 1)) →
          (mkQPairCount Γ X : ℝ) ≤
            4 * ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) := by
    intro X hnat
    have hcast :
        ((Fintype.card F : ℝ) ^ (k + 1)) * (mkQPairCount Γ X : ℝ) ≤
          4 * ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc
      (mkQPairCount Γ X : ℝ)
          = ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ *
              (((Fintype.card F : ℝ) ^ (k + 1)) * (mkQPairCount Γ X : ℝ)) := by
            rw [inv_mul_cancel_left₀ hQ_pos.ne']
      _ ≤ ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * (4 * ((X.ncard * (X.ncard - 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr hQ_pos.le)
      _ = 4 * ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ * ((X.ncard * (X.ncard - 1) : ℕ) : ℝ) := by
            ring
  exact ⟨Γ, hΓ_dim, toRealBound hΓA_nat, toRealBound hΓB_nat⟩

/-- **Parametric Quotient Size-Preservation Corollary**: for $k < \dim_F V$ and $A, B \subseteq V$
satisfying $|A| \le \alpha q^{k+1}$ ($\alpha \ge 0$) and $|B| \le \beta q^{k+1}$ ($\beta \ge 0$),
there exists a $(\dim_F V - k - 1)$-dimensional subspace $\Gamma \le V$ with
$|\mathrm{mkQ}\,\Gamma(A)| \ge (1 + 4\alpha)^{-1} |A|$ and
$|\mathrm{mkQ}\,\Gamma(B)| \ge (1 + 4\beta)^{-1} |B|$. -/
theorem exists_finrank_eq_and_ncard_mkQ_image_ge_of_bound {k : ℕ} {A B : Set V} {α β : ℝ}
    (hk : k < Module.finrank F V) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : (A.ncard : ℝ) ≤ α * (Fintype.card F : ℝ) ^ (k + 1))
    (hB : (B.ncard : ℝ) ≤ β * (Fintype.card F : ℝ) ^ (k + 1)) :
    ∃ Γ : Submodule F V,
      Module.finrank F Γ = Module.finrank F V - k - 1 ∧
        (1 + 4 * α)⁻¹ * (A.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' A).ncard : ℝ) ∧
        (1 + 4 * β)⁻¹ * (B.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' B).ncard : ℝ) := by
  obtain ⟨Γ, hdim, hpairA, hpairB⟩ := exists_finrank_eq_and_mkQPairCount_le hk A B
  exact ⟨Γ, hdim, inv_one_add_four_mul_ncard_le_of_mkQPairCount_le hα hA hpairA,
    inv_one_add_four_mul_ncard_le_of_mkQPairCount_le hβ hB hpairB⟩

/-- **Simultaneous Subspace Sampling Size-Preservation Theorem**: for $k < \dim_F V$ and subsets
$A, B \subseteq V$ satisfying $|A| \le q^{k+1}$ and $|B| \le q^{k+1}$, there exists a
$(\dim_F V - k - 1)$-dimensional subspace $\Gamma \le V$ such that
$|\mathrm{mkQ}\,\Gamma(A)| \ge 5^{-1} |A|$ and $|\mathrm{mkQ}\,\Gamma(B)| \ge 5^{-1} |B|$. -/
theorem exists_finrank_eq_and_ncard_mkQ_image_ge {k : ℕ} {A B : Set V}
    (hk : k < Module.finrank F V)
    (hA : A.ncard ≤ Fintype.card F ^ (k + 1))
    (hB : B.ncard ≤ Fintype.card F ^ (k + 1)) :
    ∃ Γ : Submodule F V,
      Module.finrank F Γ = Module.finrank F V - k - 1 ∧
        5⁻¹ * (A.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' A).ncard : ℝ) ∧
        5⁻¹ * (B.ncard : ℝ) ≤ ((Submodule.mkQ Γ '' B).ncard : ℝ) := by
  have hA' : (A.ncard : ℝ) ≤ 1 * (Fintype.card F : ℝ) ^ (k + 1) := by
    rw [one_mul]
    exact_mod_cast hA
  have hB' : (B.ncard : ℝ) ≤ 1 * (Fintype.card F : ℝ) ^ (k + 1) := by
    rw [one_mul]
    exact_mod_cast hB
  obtain ⟨Γ, hdim, himA, himB⟩ :=
    exists_finrank_eq_and_ncard_mkQ_image_ge_of_bound hk zero_le_one zero_le_one hA' hB'
  have hfive : (1 + 4 * (1 : ℝ))⁻¹ = 5⁻¹ := by norm_num
  rw [hfive] at himA himB
  exact ⟨Γ, hdim, himA, himB⟩

end PaperLib.Submodule

end SubspaceSampling

section Witnesses

namespace PaperLib.Submodule

open _root_.Submodule

private lemma ncard_coord_zero_zmod_two_fin_three (i : Fin 3) :
    ({v : Fin 3 → ZMod 2 | v i = 0} : Set (Fin 3 → ZMod 2)).ncard = 4 := by
  classical
  let K : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.ker (LinearMap.proj i)
  have hcard : Nat.card K = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj i : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    have hsurj : Function.Surjective (LinearMap.proj i : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
      Function.surjective_eval i
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn
    change 1 + Module.finrank (ZMod 2) K = 3 at hrn
    have hdim : Module.finrank (ZMod 2) K = 2 := by omega
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := K), hdim,
      ZMod.card]
    rfl
  exact (Set.ncard_ofPred (fun v : Fin 3 → ZMod 2 ↦ v i = 0)).trans hcard

/-- Concrete Grassmannian collision double-counting witness on $\mathbb{F}_2^3$: for the
$4$-element coordinate plane $A = \{v \in \mathbb{F}_2^3 \mid v_0 = 0\}$, the sum of ordered
quotient collision pair counts over all $1$-dimensional lines $\Gamma \le \mathbb{F}_2^3$ is
$4 \cdot 3 \cdot \binom{2}{0}_2 = 12$. -/
theorem sum_mkQPairCount_finrank_one_zmod_two_fin_three :
    ∑ Γ ∈ Finset.univ.filter
        (fun Γ : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) Γ = 1),
      mkQPairCount Γ {v : Fin 3 → ZMod 2 | v 0 = 0} = 12 := by
  rw [sum_mkQPairCount_finrank_eq (F := ZMod 2) (V := Fin 3 → ZMod 2) le_rfl,
    ncard_coord_zero_zmod_two_fin_three 0, ZMod.card, Module.finrank_fin_fun]
  simp

/-- Concrete non-vacuity witness on $\mathbb{F}_2^3$ at parameter $k = 1$: for the two distinct
$4$-element coordinate planes $A = \{v \mid v_0 = 0\}$ and $B = \{v \mid v_2 = 0\}$ (attaining the
threshold $q^{k+1} = 2^2 = 4$), `PaperLib.Submodule.exists_finrank_eq_and_ncard_mkQ_image_ge`
produces a genuine $1$-dimensional line $\Gamma \le \mathbb{F}_2^3$ preserving at least $4/5$
(and hence at least $1$, in fact $\ge 2$) of both quotient images. -/
theorem exists_finrank_one_and_ncard_mkQ_image_ge_zmod_two_fin_three :
    ∃ Γ : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      Module.finrank (ZMod 2) Γ = 1 ∧
        (4 : ℝ) / 5 ≤
          ((Submodule.mkQ Γ '' {v : Fin 3 → ZMod 2 | v 0 = 0}).ncard : ℝ) ∧
        (4 : ℝ) / 5 ≤
          ((Submodule.mkQ Γ '' {v : Fin 3 → ZMod 2 | v 2 = 0}).ncard : ℝ) := by
  have hk : 1 < Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [Module.finrank_fin_fun]
    omega
  have hA : ({v : Fin 3 → ZMod 2 | v 0 = 0} : Set (Fin 3 → ZMod 2)).ncard ≤
      Fintype.card (ZMod 2) ^ (1 + 1) := by
    rw [ncard_coord_zero_zmod_two_fin_three 0, ZMod.card]
    decide
  have hB : ({v : Fin 3 → ZMod 2 | v 2 = 0} : Set (Fin 3 → ZMod 2)).ncard ≤
      Fintype.card (ZMod 2) ^ (1 + 1) := by
    rw [ncard_coord_zero_zmod_two_fin_three 2, ZMod.card]
    decide
  obtain ⟨Γ, hdim, himA, himB⟩ := exists_finrank_eq_and_ncard_mkQ_image_ge hk hA hB
  rw [Module.finrank_fin_fun] at hdim
  rw [ncard_coord_zero_zmod_two_fin_three 0] at himA
  rw [ncard_coord_zero_zmod_two_fin_three 2] at himB
  refine ⟨Γ, hdim, ?_, ?_⟩ <;> linarith

end PaperLib.Submodule

end Witnesses
