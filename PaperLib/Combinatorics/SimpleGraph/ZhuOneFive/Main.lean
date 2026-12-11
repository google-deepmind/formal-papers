/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TotalListWeighting
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.OneFiveChoosable
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Total-Weight (1,5)-Choosability of Graphs Without Isolated Edges

From algebraic `(1,5)`-choosability (`algCh_four`) to list weightings.

Put $N_v = y_v + \sum_{e \ni v} z_e$ in variables $y_v$ (vertices) and $z_e$ (edges), and
$P = \prod_{e = uv} (N_u - N_v)$, the substitution of $N$ into $Q_E$. A single edge factor
$(x_a + x_b)$ of $H^K$ acts on $Q_E$ through $\partial_a + \partial_b$, which the substitution
turns into $\partial / \partial z_e$ (`pderiv_inr_aeval`). Hence
$\langle H^K, Q_E \rangle = \langle z^K, P \rangle$ (`factorialPair_edgeH_eq`), so the coefficient
of $z^K$ in $P$ is nonzero, and the Combinatorial Nullstellensatz gives weights
from lists of sizes $1$ (vertices) and $5$ (edges), since $K \le 4$.

## Main results

* `isTotalListChoosable_one_five`: every finite graph without isolated edges is total-weight
  `(1,5)`-choosable over `ℝ`.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Theorem 1.
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}

/-! ### 1. The Substitution -/

/-- `N_v = y_v + ∑_{e ∈ E, v ∈ e} z_e`. -/
private noncomputable def nVar (E : Finset (Sym2 V)) (v : V) : MvPolynomial (V ⊕ Sym2 V) ℝ :=
  X (Sum.inl v) + ∑ e ∈ E.filter (v ∈ ·), X (Sum.inr e)

/-- `P = Q_E(N)`. -/
private noncomputable def bigP (E : Finset (Sym2 V)) : MvPolynomial (V ⊕ Sym2 V) ℝ :=
  aeval (nVar E) (edgeQ E)

private theorem pderiv_inr_nVar {e : Sym2 V} (he : e ∈ E) (v : V) :
    pderiv (Sum.inr e) (nVar E v) = if v ∈ e then 1 else 0 := by
  simp only [nVar, map_add, map_sum, pderiv_X]
  simp [Pi.single_apply, he]

private theorem constantCoeff_aeval_nVar (f : MvPolynomial V ℝ) :
    constantCoeff (aeval (nVar E) f) = constantCoeff f := by
  have : (constantCoeff : MvPolynomial (V ⊕ Sym2 V) ℝ →+* ℝ).comp
      (aeval (nVar E) : MvPolynomial V ℝ →ₐ[ℝ] _).toRingHom = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun v ↦ ?_)
    · simp
    · simp [nVar, constantCoeff_X]
  exact congrArg (fun φ : MvPolynomial V ℝ →+* ℝ ↦ φ f) this

/-- The chain rule: `∂/∂z_e ∘ (· ∘ N) = (· ∘ N) ∘ (∂_a + ∂_b)` for an edge `e = ab ∈ E`. -/
private theorem pderiv_inr_aeval {e : Sym2 V} (he : e ∈ E) (hd : ¬ e.IsDiag)
    (f : MvPolynomial V ℝ) :
    pderiv (Sum.inr e) (aeval (nVar E) f) = aeval (nVar E)
      ((pderiv (Quot.out e).fst + pderiv (Quot.out e).snd :
        Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ)) f) := by
  have hab : (Quot.out e).fst ≠ (Quot.out e).snd := by
    intro h; apply hd; rw [← Sym2.mk_fst_out_snd_out e, h]; exact Sym2.mk_isDiag_iff.mpr rfl
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    have hmem : v ∈ e ↔ v = (Quot.out e).fst ∨ v = (Quot.out e).snd := by
      conv_lhs => rw [← Sym2.mk_fst_out_snd_out e]
      exact Sym2.mem_iff
    have hX : (pderiv (Quot.out e).fst + pderiv (Quot.out e).snd :
        Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ)) (X v) =
        if v ∈ e then 1 else 0 := by
      rw [add_apply, pderiv_X, pderiv_X]
      by_cases h1 : v = (Quot.out e).fst
      · subst h1; simp [hab, hmem]
      · by_cases h2 : v = (Quot.out e).snd
        · subst h2; simp [h1, hmem]
        · simp [h1, h2, hmem]
    have hA : aeval (nVar E) (if v ∈ e then (1 : MvPolynomial V ℝ) else 0) =
        if v ∈ e then 1 else 0 := by
      split_ifs <;> simp
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, aeval_X, pderiv_inr_nVar he, hX]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, hA]

private theorem pderiv_inr_iterate_aeval {e : Sym2 V} (he : e ∈ E) (hd : ¬ e.IsDiag) (n : ℕ)
    (f : MvPolynomial V ℝ) :
    (pderiv (Sum.inr e))^[n] (aeval (nVar E) f) = aeval (nVar E)
      ((pderiv (Quot.out e).fst + pderiv (Quot.out e).snd :
        Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      pderiv_inr_aeval he hd, ih]

/-! ### 2. Pairings With Monomials and Linear Forms -/

section Pairing

variable {σ : Type*}

private theorem factorialPair_mul_X_pow (v : σ) (n : ℕ) (h g : MvPolynomial σ ℝ) :
    factorialPair (h * X v ^ n) g = factorialPair h ((pderiv v)^[n] g) :=
  factorialPair_mul_pow_of_adjoint (factorialPair_mul_X v) n h g

private theorem factorialPair_mul_X_add_X_iterate (a b : σ) (n : ℕ) (h g : MvPolynomial σ ℝ) :
    factorialPair (h * (X a + X b) ^ n) g = factorialPair h
      ((pderiv a + pderiv b : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ))^[n] g) :=
  factorialPair_mul_pow_of_adjoint (factorialPair_mul_X_add_X a b) n h g

end Pairing

/-! ### 3. `⟨H^K, Q⟩ = ⟨z^K, Q(N)⟩` -/

private theorem factorialPair_edgeH_eq (hE : ∀ e ∈ E, ¬ e.IsDiag) (K : Sym2 V →₀ ℕ)
    (hK : ∀ e, K e ≠ 0 → e ∈ E) (f : MvPolynomial V ℝ) :
    factorialPair (edgeH K) f =
      factorialPair (monomial (K.mapDomain Sum.inr) 1) (aeval (nVar E) f) := by
  revert hK f
  refine Finsupp.induction K ?_ ?_
  · intro _ f
    rw [edgeH_zero, Finsupp.mapDomain_zero, show (1 : MvPolynomial V ℝ) = monomial 0 1 by simp,
      factorialPair_monomial_one, factorialPair_monomial_one, ← constantCoeff_eq,
      ← constantCoeff_eq, constantCoeff_aeval_nVar, multiFactorial, multiFactorial,
      Finsupp.prod_zero_index, Finsupp.prod_zero_index]
  · intro e n K' he hn ih hK f
    have heE : e ∈ E := hK e (by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp he]
      simpa using hn)
    have hK' : ∀ e', K' e' ≠ 0 → e' ∈ E := fun e' h' ↦ hK e' (by
      rw [Finsupp.add_apply]; omega)
    rw [edgeH_add, edgeH_single, mul_comm, edgeSum, factorialPair_mul_X_add_X_iterate, ih hK',
      ← pderiv_inr_iterate_aeval heE (hE e heE), ← factorialPair_mul_X_pow,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, monomial_single_add, mul_comm]

/-- Algebraic `(1,5)`-choosability gives a monomial `z^K`, `K ≤ 4`, with nonzero coefficient in
`P = Q_E(N)`. -/
private theorem exists_coeff_bigP_ne_zero (hE : ∀ e ∈ E, ¬ e.IsDiag) (h : AlgCh E 4) :
    ∃ K : Sym2 V →₀ ℕ, (∀ e, K e ≤ 4) ∧ (∀ e ∉ E, K e = 0) ∧
      (bigP E).coeff (K.mapDomain Sum.inr) ≠ 0 := by
  obtain ⟨K, hK4, hKE, F, hF, hne⟩ := h
  obtain ⟨K', hK'K, hK'⟩ : ∃ K' ≤ K, factorialPair (edgeH K') (edgeQ E) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    clear hne
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨K', hK', rfl⟩ := hx
      exact hc K' hK'
    | zero => exact factorialPair_zero_left _
    | add x y _ _ hx hy => rw [factorialPair_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [factorialPair_smul_left, hx, mul_zero]
  refine ⟨K', fun e ↦ (hK'K e).trans (hK4 e), fun e he ↦ ?_, ?_⟩
  · exact Nat.eq_zero_of_le_zero ((hK'K e).trans (hKE e he).le)
  · have hsupp : ∀ e, K' e ≠ 0 → e ∈ E := fun e h ↦ by
      by_contra he
      exact h (Nat.eq_zero_of_le_zero ((hK'K e).trans (hKE e he).le))
    rw [factorialPair_edgeH_eq hE K' hsupp, factorialPair_monomial_one] at hK'
    exact right_ne_zero_of_mul hK'

private theorem isHomogeneous_bigP : IsHomogeneous (bigP E) E.card := by
  have hN : ∀ v, (nVar E v).IsHomogeneous 1 := fun v ↦
    (isHomogeneous_X ℝ _).add (IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_X ℝ _)
  rw [bigP, edgeQ, map_prod, card_eq_sum_ones]
  refine IsHomogeneous.prod _ _ _ fun e _ ↦ ?_
  rw [edgeDiff, map_sub, aeval_X, aeval_X]
  exact (hN _).sub (hN _)

/-! ### 4. Graphs Without Isolated Edges -/

omit [DecidableEq V] in
private theorem nice_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    (hno : G.HasNoIsolatedEdge) :
    Nice G.edgeFinset := by
  classical
  refine ⟨fun e he ↦ G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he),
    fun e he hiso ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
  have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
  rcases (SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj G).mp hno u v huv with
    ⟨x, hxv, hux⟩ | ⟨x, hxu, hvx⟩
  · refine hiso s(u, x) (SimpleGraph.mem_edgeFinset.mpr hux) (fun h ↦ hxv ?_) u
      (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u x)
    exact Sym2.congr_right.mp h
  · refine hiso s(v, x) (SimpleGraph.mem_edgeFinset.mpr hvx) (fun h ↦ hxu ?_) v
      (Sym2.mem_mk_right u v) (Sym2.mem_mk_left v x)
    rw [Sym2.eq_swap (a := u)] at h
    exact Sym2.congr_right.mp h

/-! ### 5. Zhu's Theorem -/

omit [DecidableEq V] in
/-- **Zhu's `(1,5)`-choosability theorem**: every finite graph without isolated edges is
total-weight `(1,5)`-choosable over `ℝ`. -/
theorem isTotalListChoosable_one_five [Finite V] (G : SimpleGraph V)
    (hno : G.HasNoIsolatedEdge) : G.IsTotalListChoosable ℝ 1 5 := by
  classical
  have := Fintype.ofFinite V
  rw [SimpleGraph.isTotalListChoosable_iff]
  intro L_V L_E hV hE
  set E := G.edgeFinset with hEdef
  have hnice : Nice E := nice_edgeFinset hno
  obtain ⟨K, hK4, hKE, hc⟩ := exists_coeff_bigP_ne_zero hnice.left (algCh_four hnice)
  set t : V ⊕ Sym2 V →₀ ℕ := K.mapDomain Sum.inr with ht
  have ht_inl : ∀ v, t (Sum.inl v) = 0 := fun v ↦
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨e, he⟩; cases he)
  have ht_inr : ∀ e, t (Sum.inr e) = K e := fun e ↦
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _
  have hdeg : (bigP E).totalDegree = t.degree := by
    have hne : bigP E ≠ 0 := fun h ↦ hc (by simp [h])
    rw [isHomogeneous_bigP.totalDegree hne]
    have := isHomogeneous_bigP (E := E) hc
    rw [← this, Finsupp.degree_eq_weight_one]
    rfl
  let U : V ⊕ Sym2 V → Finset ℝ :=
    Sum.elim L_V fun e ↦ if he : e ∈ G.edgeSet then L_E ⟨e, he⟩ else {0}
  have hU : ∀ i, t i < (U i).card := by
    rintro (v | e)
    · rw [ht_inl]; exact hV v
    · rw [ht_inr]
      by_cases he : e ∈ G.edgeSet
      · simp only [U, Sum.elim_inr, he, ↓reduceDIte]
        have := hE ⟨e, he⟩
        have := hK4 e
        omega
      · simp only [U, Sum.elim_inr, he, ↓reduceDIte, card_singleton]
        rw [hKE e (by rwa [hEdef, SimpleGraph.mem_edgeFinset])]
        exact Nat.one_pos
  obtain ⟨s, hsU, hs⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero (bigP E) t hc hdeg U hU
  let ω : G.TotalWeighting ℝ :=
    { vertex := fun v ↦ s (Sum.inl v)
      edge := fun e ↦ s (Sum.inr e.val) }
  have heval : ∀ w : V, eval s (nVar E w) = ω.weightedDegree w := by
    intro w
    rw [nVar, map_add, eval_X, map_sum, SimpleGraph.TotalWeighting.weightedDegree_def,
      SimpleGraph.EdgeLabeling.weightedDegree_def]
    congr 1
    symm
    refine Finset.sum_bij (fun u _ ↦ s(w, u.val))
      (fun u _ ↦ mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        ((G.mem_neighborFinset w u.val).mp u.property), Sym2.mem_mk_left w u.val⟩)
      (fun u₁ _ u₂ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact Subtype.ext h2
        · exact False.elim (G.ne_of_adj ((G.mem_neighborFinset w u₂.val).mp u₂.property) h1))
      (fun e he ↦ ?_)
      (fun u _ ↦ by rw [eval_X]; rfl)
    obtain ⟨heE, hwe⟩ := mem_filter.mp he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heE
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact ⟨⟨b, (G.mem_neighborFinset _ b).mpr hab⟩, mem_attach _ _, rfl⟩
      · exact ⟨⟨a, (G.mem_neighborFinset _ a).mpr hab.symm⟩, mem_attach _ _, Sym2.eq_swap⟩
  have hfac : ∀ e ∈ E, ω.weightedDegree (Quot.out e).fst ≠ ω.weightedDegree (Quot.out e).snd := by
    intro e he heq
    apply hs
    rw [bigP, edgeQ, map_prod, map_prod]
    refine prod_eq_zero he ?_
    rw [edgeDiff, map_sub, aeval_X, aeval_X, map_sub, heval, heval, heq, sub_self]
  refine ⟨ω, ⟨fun v ↦ hsU (Sum.inl v), fun e ↦ ?_⟩, fun u w hadj ↦ ?_⟩
  · have := hsU (Sum.inr e.val)
    simp only [U, Sum.elim_inr, e.property, ↓reduceDIte] at this
    exact this
  · have h := hfac s(u, w) (SimpleGraph.mem_edgeFinset.mpr hadj)
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, w)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at h
    · rw [h1, h2] at h
      exact h.symm

end PaperLib.ZhuOneFive
