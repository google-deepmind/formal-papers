module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackPoly

import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetrization of Nonsymmetric Jack Polynomials and Bernstein–Zelevinsky Commutation

This module establishes the action of the Knop–Sahi shift operator $\Phi$ on arbitrary
nonsymmetric Jack polynomials $E_\eta$, proves the Bernstein–Zelevinsky commutation of elementary
symmetric polynomials in the Cherednik operators with the symmetric group $S_N$ and its
symmetrization operator $\mathrm{Sym}_N$, and deduces that $\mathrm{Sym}_N(E_\eta)$ is a strictly
positive scalar multiple of the symmetric Jack polynomial $P_{\mathrm{sort}(\eta)}$.

## Main declarations

- `TauCeti.symmetrizePoly`: the $S_N$-symmetrization linear map on `MvPolynomial (Fin N) ℝ`,
  with `isSymmetric_symmetrizePoly`, `symmetrizePoly_of_isSymmetric`, and
  `eval_one_symmetrizePoly`.
- `TauCeti.knopSahiPhi_nonsymmJack`: $\Phi(E_\eta) = E_{\Phi(\eta)}$ for all $\theta > 0$ and
  all compositions $\eta : \mathrm{Fin}\, N \to \mathbb{N}$.
- `TauCeti.evalCherednik_esymm_comm_adjSwap`, `TauCeti.evalCherednik_esymm_comm_rename`,
  `TauCeti.evalCherednik_esymm_comm_symmetrizePoly`: commutation of $e_k(\xi_0, \dots, \xi_{N-1})$
  with variable permutations and $S_N$-symmetrization.
- `TauCeti.exists_smul_jackPoly_of_evalCherednik_esymm`: spectral characterization of scalar
  multiples of `TauCeti.jackPoly`.
- `TauCeti.symmetrizePoly_nonsymmJack`: for $\theta > 0$ and any $\eta$,
  $\mathrm{Sym}_N(E_\eta) = c \cdot P_{\mathrm{sort}(\eta)}$ with $c > 0$.

## References

* Cesar Cuenca, Maciej Dołęga, *Discrete $N$-particle systems at high temperature through Jack
  generating functions*, arXiv:2502.13098 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-- The $S_N$-symmetrization operator $\mathrm{Sym}_N(f) = \frac{1}{N!} \sum_{\sigma \in S_N}
\sigma \cdot f$ on `MvPolynomial (Fin N) ℝ`. -/
noncomputable def symmetrizePoly (N : ℕ) :
    MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ :=
  ((N.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), (MvPolynomial.rename σ).toLinearMap

/-- Definitional expansion of `TauCeti.symmetrizePoly`. -/
theorem symmetrizePoly_def (N : ℕ) (f : MvPolynomial (Fin N) ℝ) :
    symmetrizePoly N f =
      ((N.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ f := by
  simp [symmetrizePoly, LinearMap.sum_apply]

/-- `symmetrizePoly N f` is symmetric for every polynomial `f`. -/
theorem isSymmetric_symmetrizePoly (N : ℕ) (f : MvPolynomial (Fin N) ℝ) :
    (symmetrizePoly N f).IsSymmetric := by
  intro τ
  rw [symmetrizePoly_def, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  rw [MvPolynomial.rename_rename]; rfl

/-- `symmetrizePoly N` acts as the identity on symmetric polynomials. -/
theorem symmetrizePoly_of_isSymmetric {N : ℕ} {f : MvPolynomial (Fin N) ℝ}
    (hf : f.IsSymmetric) : symmetrizePoly N f = f := by
  rw [symmetrizePoly_def]
  have hsum : ∑ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ f = (N.factorial : ℝ) • f := by
    have hcongr : ∑ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ f =
        ∑ _σ : Equiv.Perm (Fin N), f := Finset.sum_congr rfl fun σ _ ↦ hf σ
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [hsum, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Evaluation at `(1, ..., 1)` is invariant under `symmetrizePoly N`. -/
theorem eval_one_symmetrizePoly (N : ℕ) (f : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (symmetrizePoly N f) =
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) f := by
  rw [symmetrizePoly_def, smul_eq_C_mul, map_mul, eval_C, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (MvPolynomial.rename σ f) =
        MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) f := fun σ ↦ by
    rw [eval_rename]; rfl
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- The Knop–Sahi shift operator maps every nonsymmetric Jack polynomial $E_\eta$ to
$E_{\Phi(\eta)}$ for all $\theta > 0$ and all compositions $\eta$. -/
theorem knopSahiPhi_nonsymmJack {N : ℕ} [NeZero N] {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ) :
    knopSahiPhi N (nonsymmJack N θ η) = nonsymmJack N θ (knopSahiComp η) := by
  refine eq_nonsymmJack_of_cherednikOp_eq hθ (knopSahiComp η) (fun k ↦ ?_) ?_
  · by_cases hk : k.val + 1 < N
    · rw [cherednikOp_comp_knopSahiPhi_castSucc θ k hk, cherednikOp_nonsymmJack hθ η,
        LinearMap.map_smul, cherednikEigenvalue_knopSahi_lt]
    · have hlast : k = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
        ext; dsimp; have := k.isLt; omega
      subst hlast
      rw [cherednikOp_last_comp_knopSahiPhi θ, cherednikOp_nonsymmJack hθ η 0,
        cherednikEigenvalue_knopSahi_last, add_smul, one_smul, LinearMap.map_add,
        LinearMap.map_smul]
  · have hmap : Finsupp.equivFunOnFinite.symm (knopSahiComp η) =
        (Finsupp.equivFunOnFinite.symm η).mapDomain (fun j : Fin N ↦ j - 1) +
          Finsupp.single ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ 1 := by
      let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
      let e : Equiv.Perm (Fin N) := Equiv.subRight (1 : Fin N)
      have he_symm : ∀ j : Fin N, e.symm j = j + 1 := fun _ ↦ rfl
      ext j
      rw [add_apply]
      change knopSahiComp η j =
        ((Finsupp.equivFunOnFinite.symm η).mapDomain e) j + Finsupp.single last 1 j
      rw [Finsupp.mapDomain_equiv_apply, he_symm, Finsupp.single_apply]
      change knopSahiComp η j = η (j + 1) + if j = last then 1 else 0
      by_cases hj : j = last
      · subst hj
        rw [ite_eq_left rfl, knopSahiComp_last]
        have hzero : last + 1 = 0 := by
          ext; rw [Fin.val_add, Fin.val_zero]
          rcases eq_or_ne N 1 with rfl | hN
          · simp
          · have h1 : 1 < N := Nat.lt_of_le_of_ne (NeZero.pos N) hN.symm
            rw [Fin.val_one', Nat.mod_eq_of_lt h1]
            change (N - 1 + 1) % N = 0
            rw [Nat.sub_add_cancel (NeZero.pos N), Nat.mod_self]
        rw [hzero]
      · rw [ite_eq_right hj, add_zero, knopSahiComp_of_ne_last η hj]
    rw [hmap, coeff_knopSahiPhi_monomial, coeff_nonsymmJack_self hθ η]

private lemma evalCherednik_add_pair_comm_adjSwap {N : ℕ} (θ : ℝ) (i : Fin N)
    (hi : i.val + 1 < N) (f : MvPolynomial (Fin N) ℝ) :
    evalCherednik N θ (X i + X ⟨i.val + 1, hi⟩) (adjSwap i hi f) =
      adjSwap i hi (evalCherednik N θ (X i + X ⟨i.val + 1, hi⟩) f) := by
  simp only [map_add, LinearMap.add_apply, evalCherednik_X]
  have h1 := eq_add_of_sub_eq (cherednikOp_comp_adjSwap θ i hi f)
  have h2 := eq_add_of_sub_eq (cherednikOp_succ_comp_adjSwap θ i hi f)
  rw [h1, h2]
  abel

private lemma evalCherednik_mul_pair_comm_adjSwap {N : ℕ} (θ : ℝ) (i : Fin N)
    (hi : i.val + 1 < N) (f : MvPolynomial (Fin N) ℝ) :
    evalCherednik N θ (X i * X ⟨i.val + 1, hi⟩) (adjSwap i hi f) =
      adjSwap i hi (evalCherednik N θ (X i * X ⟨i.val + 1, hi⟩) f) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  simp only [map_mul, evalCherednik_X, mul_apply_eq_comp]
  have h2 : cherednikOp N θ i' (adjSwap i hi f) =
      adjSwap i hi (cherednikOp N θ i f) - θ • f := by
    have h := eq_add_of_sub_eq (cherednikOp_succ_comp_adjSwap θ i hi f)
    rw [h, neg_add_eq_sub]
  have h1 : cherednikOp N θ i (adjSwap i hi (cherednikOp N θ i f)) =
      θ • cherednikOp N θ i f + adjSwap i hi (cherednikOp N θ i' (cherednikOp N θ i f)) :=
    eq_add_of_sub_eq (cherednikOp_comp_adjSwap θ i hi (cherednikOp N θ i f))
  change cherednikOp N θ i (cherednikOp N θ i' (adjSwap i hi f)) =
    adjSwap i hi (cherednikOp N θ i (cherednikOp N θ i' f))
  rw [h2, map_sub, h1, map_smul, add_sub_cancel_left, cherednikOp_comm θ i' i f]

private lemma esymm_eq_sum_prod_X {N : ℕ} (k : ℕ) :
    esymm (Fin N) ℝ k = ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, X j := by
  have hmon : ∀ s : Finset (Fin N),
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) (1 : ℝ) = ∏ j ∈ s, X j := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [esymm_eq_sum_monomial]
  exact Finset.sum_congr rfl fun s _ ↦ hmon s

private lemma esymm_split_pair {N : ℕ} (i : Fin N) (hi : i.val + 1 < N) (k : ℕ) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    let U : Finset (Fin N) := (univ.erase i).erase i'
    esymm (Fin N) ℝ k =
      (∑ s ∈ U.powersetCard k, ∏ j ∈ s, X j) +
      (if 1 ≤ k then (X i + X i') * ∑ s ∈ U.powersetCard (k - 1), ∏ j ∈ s, X j else 0) +
      (if 2 ≤ k then (X i * X i') * ∑ s ∈ U.powersetCard (k - 2), ∏ j ∈ s, X j else 0) := by
  intro i' U
  have hii' : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
  have hi_notU : i ∉ U := by simp [U]
  have hi'_notU : i' ∉ U := by simp [U]
  have hmemU : ∀ s : Finset (Fin N), i ∉ s → i' ∉ s → s ⊆ U := fun s h1 h2 x hx ↦
    mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hx), mem_erase.mpr ⟨fun h ↦ h1 (h ▸ hx), mem_univ x⟩⟩
  rw [esymm_eq_sum_prod_X]
  let P := (univ : Finset (Fin N)).powersetCard k
  have hsplit1 : ∑ s ∈ P, ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) =
      (∑ s ∈ P.filter (fun s ↦ i ∉ s), ∏ j ∈ s, X j) +
      (∑ s ∈ P.filter (fun s ↦ i ∈ s), ∏ j ∈ s, X j) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hsplit2 : ∑ s ∈ P.filter (fun s ↦ i ∉ s), ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) =
      (∑ s ∈ (P.filter (fun s ↦ i ∉ s)).filter (fun s ↦ i' ∉ s), ∏ j ∈ s, X j) +
      (∑ s ∈ (P.filter (fun s ↦ i ∉ s)).filter (fun s ↦ i' ∈ s), ∏ j ∈ s, X j) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hsplit3 : ∑ s ∈ P.filter (fun s ↦ i ∈ s), ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) =
      (∑ s ∈ (P.filter (fun s ↦ i ∈ s)).filter (fun s ↦ i' ∉ s), ∏ j ∈ s, X j) +
      (∑ s ∈ (P.filter (fun s ↦ i ∈ s)).filter (fun s ↦ i' ∈ s), ∏ j ∈ s, X j) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  change ∑ s ∈ P, ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) = _
  rw [hsplit1, hsplit2, hsplit3]
  have h00 : ∑ s ∈ (P.filter (fun s ↦ i ∉ s)).filter (fun s ↦ i' ∉ s),
        ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) = ∑ s ∈ U.powersetCard k, ∏ j ∈ s, X j := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s; simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨⟨hc, h1⟩, h2⟩ ↦ ⟨hmemU s h1 h2, hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨⟨hc, fun h ↦ hi_notU (hsub h)⟩, fun h ↦ hi'_notU (hsub h)⟩⟩
  have h10 : ∑ s ∈ (P.filter (fun s ↦ i ∈ s)).filter (fun s ↦ i' ∉ s),
        ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) =
      if 1 ≤ k then X i * ∑ s ∈ U.powersetCard (k - 1), ∏ j ∈ s, X j else 0 := by
    split_ifs with hk
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ s.erase i) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (fun t ht ↦ ?_) (fun s hs ↦ ?_)
      · simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and] at hs
        refine mem_powersetCard.mpr ⟨hmemU _ (notMem_erase i s)
          (fun h ↦ hs.2 (mem_of_mem_erase h)), ?_⟩
        rw [Finset.card_erase_of_mem hs.1.2, hs.1.1]
      · simp only [P, mem_filter] at hs₁ hs₂
        rw [← Finset.insert_erase hs₁.1.2, ← Finset.insert_erase hs₂.1.2, h]
      · rw [mem_powersetCard] at ht
        have hi_t : i ∉ t := fun h ↦ hi_notU (ht.1 h)
        have hi'_t : i' ∉ t := fun h ↦ hi'_notU (ht.1 h)
        refine ⟨insert i t, ?_, Finset.erase_insert hi_t⟩
        simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert, true_or,
          not_or]
        exact ⟨⟨by rw [Finset.card_insert_of_notMem hi_t, ht.2]; omega, trivial⟩, hii'.symm, hi'_t⟩
      · simp only [P, mem_filter] at hs
        rw [Finset.mul_prod_erase _ _ hs.1.2]
    · refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [P, mem_filter, mem_powersetCard] at hs
      have := Finset.card_pos.mpr ⟨i, hs.1.2⟩; omega
  have h01 : ∑ s ∈ (P.filter (fun s ↦ i ∉ s)).filter (fun s ↦ i' ∈ s),
        ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) =
      if 1 ≤ k then X i' * ∑ s ∈ U.powersetCard (k - 1), ∏ j ∈ s, X j else 0 := by
    split_ifs with hk
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ s.erase i') (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (fun t ht ↦ ?_) (fun s hs ↦ ?_)
      · simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and] at hs
        refine mem_powersetCard.mpr ⟨hmemU _ (fun h ↦ hs.1.2 (mem_of_mem_erase h))
          (notMem_erase i' s), ?_⟩
        rw [Finset.card_erase_of_mem hs.2, hs.1.1]
      · simp only [P, mem_filter] at hs₁ hs₂
        rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, h]
      · rw [mem_powersetCard] at ht
        have hi_t : i ∉ t := fun h ↦ hi_notU (ht.1 h)
        have hi'_t : i' ∉ t := fun h ↦ hi'_notU (ht.1 h)
        refine ⟨insert i' t, ?_, Finset.erase_insert hi'_t⟩
        simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert, true_or,
          not_or]
        exact ⟨⟨by rw [Finset.card_insert_of_notMem hi'_t, ht.2]; omega, hii', hi_t⟩, trivial⟩
      · simp only [P, mem_filter] at hs
        rw [Finset.mul_prod_erase _ _ hs.2]
    · refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [P, mem_filter, mem_powersetCard] at hs
      have := Finset.card_pos.mpr ⟨i', hs.2⟩; omega
  have h11 : ∑ s ∈ (P.filter (fun s ↦ i ∈ s)).filter (fun s ↦ i' ∈ s),
        ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℝ) =
      if 2 ≤ k then (X i * X i') * ∑ s ∈ U.powersetCard (k - 2), ∏ j ∈ s, X j else 0 := by
    split_ifs with hk
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ (s.erase i).erase i') (fun s hs ↦ ?_)
        (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun t ht ↦ ?_) (fun s hs ↦ ?_)
      · simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and] at hs
        refine mem_powersetCard.mpr ⟨hmemU _ (fun h ↦ notMem_erase i s (mem_of_mem_erase h))
          (notMem_erase i' _), ?_⟩
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hii'.symm, hs.2⟩),
          Finset.card_erase_of_mem hs.1.2, hs.1.1]; omega
      · simp only [P, mem_filter] at hs₁ hs₂
        have h1 : s₁.erase i = s₂.erase i := by
          rw [← Finset.insert_erase (mem_erase.mpr ⟨hii'.symm, hs₁.2⟩),
            ← Finset.insert_erase (mem_erase.mpr ⟨hii'.symm, hs₂.2⟩), h]
        rw [← Finset.insert_erase hs₁.1.2, ← Finset.insert_erase hs₂.1.2, h1]
      · rw [mem_powersetCard] at ht
        have hi_t : i ∉ t := fun h ↦ hi_notU (ht.1 h)
        have hi'_t : i' ∉ t := fun h ↦ hi'_notU (ht.1 h)
        refine ⟨insert i (insert i' t), ?_, ?_⟩
        · simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert, true_or,
            or_true]
          have hi_it : i ∉ insert i' t := by simp [hii', hi_t]
          rw [Finset.card_insert_of_notMem hi_it, Finset.card_insert_of_notMem hi'_t, ht.2]
          exact ⟨⟨by omega, trivial⟩, trivial⟩
        · have hi_it : i ∉ insert i' t := by simp [hii', hi_t]
          rw [Finset.erase_insert hi_it, Finset.erase_insert hi'_t]
      · simp only [P, mem_filter] at hs
        rw [mul_assoc, Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hii'.symm, hs.2⟩),
          Finset.mul_prod_erase _ _ hs.1.2]
    · refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [P, mem_filter, mem_powersetCard] at hs
      have hsub : ({i, i'} : Finset (Fin N)) ⊆ s := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact hs.1.2; exact hs.2]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hii', hs.1.1.2] at hcard; omega
  rw [h00, h10, h01, h11]
  split_ifs <;> ring

/-- **Bernstein–Zelevinsky commutation**: every elementary symmetric polynomial in the Cherednik
operators commutes with every adjacent transposition `adjSwap i hi` on all polynomials. -/
theorem evalCherednik_esymm_comm_adjSwap {N : ℕ} (θ : ℝ) (k : ℕ) (i : Fin N) (hi : i.val + 1 < N)
    (f : MvPolynomial (Fin N) ℝ) :
    evalCherednik N θ (esymm (Fin N) ℝ k) (adjSwap i hi f) =
      adjSwap i hi (evalCherednik N θ (esymm (Fin N) ℝ k) f) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let U : Finset (Fin N) := (univ.erase i).erase i'
  have hU_comm : ∀ (s : Finset (Fin N)), s ⊆ U → ∀ g : MvPolynomial (Fin N) ℝ,
      evalCherednik N θ (∏ j ∈ s, X j) (adjSwap i hi g) =
        adjSwap i hi (evalCherednik N θ (∏ j ∈ s, X j) g) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => intro g; simp
    | insert a s ha ih =>
      intro g
      have haU : a ∈ U := hs (mem_insert_self a s)
      have ha_ne1 : a ≠ i := (mem_erase.mp (mem_erase.mp haU).2).1
      have ha_ne2 : a.val ≠ i.val + 1 := fun h ↦ (mem_erase.mp haU).1 (Fin.ext h)
      rw [Finset.prod_insert ha, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        ih (Subset.trans (subset_insert a s) hs), evalCherednik_X,
        cherednikOp_comp_adjSwap_of_ne θ a i hi ha_ne1 ha_ne2]
  have hsum_comm : ∀ (m : ℕ) (g : MvPolynomial (Fin N) ℝ),
      evalCherednik N θ (∑ s ∈ U.powersetCard m, ∏ j ∈ s, X j) (adjSwap i hi g) =
        adjSwap i hi (evalCherednik N θ (∑ s ∈ U.powersetCard m, ∏ j ∈ s, X j) g) := by
    intro m g
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s hs ↦ hU_comm s (mem_powersetCard.mp hs).1 g
  rw [esymm_split_pair i hi k]
  simp only [map_add, LinearMap.add_apply]
  congr 1
  · congr 1
    · exact hsum_comm k f
    · split_ifs
      · rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hsum_comm,
          evalCherednik_add_pair_comm_adjSwap]
      · simp
  · split_ifs
    · rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hsum_comm,
        evalCherednik_mul_pair_comm_adjSwap]
    · simp

private lemma comm_rename_of_comm_adjSwap {N : ℕ}
    (T : MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ)
    (hadj : ∀ (i : Fin N) (hi : i.val + 1 < N) (f : MvPolynomial (Fin N) ℝ),
      T (adjSwap i hi f) = adjSwap i hi (T f))
    (σ : Equiv.Perm (Fin N)) (f : MvPolynomial (Fin N) ℝ) :
    T (MvPolynomial.rename σ f) = MvPolynomial.rename σ (T f) := by
  cases N with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim σ 1
    rw [hσ]; simp
  | succ m =>
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun j : Fin m ↦ Equiv.swap j.castSucc j.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]
      exact Submonoid.mem_top σ
    refine Submonoid.closure_induction
      (motive := fun (τ : Equiv.Perm (Fin (m + 1))) _ ↦
        ∀ g, T (MvPolynomial.rename (⇑τ) g) = MvPolynomial.rename (⇑τ) (T g))
      ?_ (fun g ↦ by simp)
      (fun a b _ _ ha hb g ↦ by
        rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, ha, hb,
          MvPolynomial.rename_rename]) hmem f
    rintro _ ⟨j, rfl⟩ g
    have hj : j.castSucc.val + 1 < m + 1 := by simp [j.isLt]
    have hstep := hadj j.castSucc hj g
    rw [adjSwap_apply, swapVar_apply, adjSwap_apply, swapVar_apply] at hstep
    have heq : (⟨j.castSucc.val + 1, hj⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp)
    rwa [heq] at hstep

/-- Every `evalCherednik N θ (esymm (Fin N) ℝ k)` commutes with `MvPolynomial.rename σ`. -/
theorem evalCherednik_esymm_comm_rename {N : ℕ} (θ : ℝ) (k : ℕ) (σ : Equiv.Perm (Fin N))
    (f : MvPolynomial (Fin N) ℝ) :
    evalCherednik N θ (esymm (Fin N) ℝ k) (MvPolynomial.rename σ f) =
      MvPolynomial.rename σ (evalCherednik N θ (esymm (Fin N) ℝ k) f) :=
  comm_rename_of_comm_adjSwap _ (evalCherednik_esymm_comm_adjSwap θ k) σ f

/-- Every `evalCherednik N θ (esymm (Fin N) ℝ k)` commutes with `symmetrizePoly N`. -/
theorem evalCherednik_esymm_comm_symmetrizePoly {N : ℕ} (θ : ℝ) (k : ℕ)
    (f : MvPolynomial (Fin N) ℝ) :
    evalCherednik N θ (esymm (Fin N) ℝ k) (symmetrizePoly N f) =
      symmetrizePoly N (evalCherednik N θ (esymm (Fin N) ℝ k) f) := by
  rw [symmetrizePoly_def, symmetrizePoly_def, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ evalCherednik_esymm_comm_rename θ k σ f

/-- Any symmetric simultaneous eigenfunction of `evalCherednik N θ (esymm (Fin N) ℝ k)` with
eigenvalues `e_k(λ_0, λ_1 - θ, ...)` is a scalar multiple of `jackPoly N θ lam`. -/
theorem exists_smul_jackPoly_of_evalCherednik_esymm {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {lam : Fin N → ℕ} (hlam : Antitone lam) {g : MvPolynomial (Fin N) ℝ} (hsym : g.IsSymmetric)
    (heig : ∀ k : ℕ, evalCherednik N θ (esymm (Fin N) ℝ k) g =
      MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) (esymm (Fin N) ℝ k) • g) :
    g = g.coeff (Finsupp.equivFunOnFinite.symm lam) • jackPoly N θ lam := by
  set c := g.coeff (Finsupp.equivFunOnFinite.symm lam)
  by_cases hc : c = 0
  · have hsum : g + jackPoly N θ lam = jackPoly N θ lam := by
      refine eq_jackPoly_of_evalCherednik_esymm hθ hlam
        (hsym.add (isSymmetric_jackPoly hθ lam)) (fun k ↦ ?_) ?_
      · rw [map_add, heig k, evalCherednik_jackPoly hθ hlam (esymm_isSymmetric (Fin N) ℝ k),
          smul_add]
      · rw [AddMonoidAlgebra.coeff_add, add_apply,
          show g.coeff (Finsupp.equivFunOnFinite.symm lam) = c from rfl, hc,
          coeff_jackPoly_self hθ hlam, zero_add]
    have hg0 : g = 0 := add_eq_right.mp hsum
    rw [hg0, hc, zero_smul]
  · have hscaled : c⁻¹ • g = jackPoly N θ lam := by
      refine eq_jackPoly_of_evalCherednik_esymm hθ hlam ?_ (fun k ↦ ?_) ?_
      · intro σ; rw [map_smul, hsym σ]
      · rw [map_smul, heig k, smul_comm]
      · rw [smul_eq_C_mul, coeff_C_mul, inv_mul_cancel₀ hc]
    calc g = c • (c⁻¹ • g) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c • jackPoly N θ lam := by rw [hscaled]

/-- **Symmetrization of nonsymmetric Jack polynomials**: for $\theta > 0$ and any composition
$\eta$, `symmetrizePoly N (nonsymmJack N θ η)` is a strictly positive scalar multiple of
`jackPoly N θ (compSortDesc η)`. -/
theorem symmetrizePoly_nonsymmJack {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ) :
    ∃ c : ℝ, 0 < c ∧ symmetrizePoly N (nonsymmJack N θ η) =
      c • jackPoly N θ (compSortDesc η) := by
  let lam := compSortDesc η
  have hlam : Antitone lam := Tuple.antitone_sortDesc η
  have hsym : (symmetrizePoly N (nonsymmJack N θ η)).IsSymmetric :=
    isSymmetric_symmetrizePoly N _
  have heig : ∀ k : ℕ, evalCherednik N θ (esymm (Fin N) ℝ k)
      (symmetrizePoly N (nonsymmJack N θ η)) =
      MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) (esymm (Fin N) ℝ k) •
        symmetrizePoly N (nonsymmJack N θ η) := fun k ↦ by
    rw [evalCherednik_esymm_comm_symmetrizePoly,
      evalCherednik_of_cherednikOp_eigen (cherednikOp_nonsymmJack hθ η), map_smul]
    congr 1
    let σ := Tuple.sortDesc η
    have hdesc := Tuple.eq_sortDesc_iff.mp (rfl : σ = Tuple.sortDesc η)
    have h1 := congrArg (MvPolynomial.eval (cherednikEigenvalue θ η))
      (esymm_isSymmetric (Fin N) ℝ k σ)
    rw [eval_rename] at h1
    rw [← h1]
    refine congrArg (fun v : Fin N → ℝ ↦ MvPolynomial.eval v (esymm (Fin N) ℝ k))
      (funext fun j ↦ ?_)
    have hcard : ∀ (u : Fin N → ℕ) (a : Fin N),
        #{b : Fin N | b < a ∧ u a ≤ u b} + #{b : Fin N | a < b ∧ u a < u b} =
          #{b : Fin N | u a < u b ∨ (u a = u b ∧ b < a)} := fun u a ↦ by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext b; simp only [mem_union, mem_filter, mem_univ, true_and]
        rcases lt_trichotomy b a with hlt | rfl | hgt
        · constructor
          · rintro (⟨_, hle⟩ | ⟨hgt', _⟩)
            · rcases eq_or_lt_of_le hle with h | h
              · exact Or.inr ⟨h, hlt⟩
              · exact Or.inl h
            · exact absurd hlt (lt_asymm hgt')
          · rintro (hlt' | ⟨heq, _⟩)
            · exact Or.inl ⟨hlt, hlt'.le⟩
            · exact Or.inl ⟨hlt, heq.le⟩
        · simp
        · constructor
          · rintro (⟨hlt', _⟩ | ⟨_, hlt'⟩)
            · exact absurd hgt (lt_asymm hlt')
            · exact Or.inl hlt'
          · rintro (hlt' | ⟨_, hlt'⟩)
            · exact Or.inr ⟨hgt, hlt'⟩
            · exact absurd hgt (lt_asymm hlt')
      · rw [Finset.disjoint_left]; intro b hb1 hb2
        exact lt_asymm (mem_filter.mp hb1).2.1 (mem_filter.mp hb2).2.1
    change cherednikEigenvalue θ η (σ j) = (η (σ j) : ℝ) - θ * (j.val : ℝ)
    rw [cherednikEigenvalue_apply, hcard]
    congr 2; norm_cast
    have hbij : #{b : Fin N | η (σ j) < η b ∨ (η (σ j) = η b ∧ b < σ j)} =
        #{m : Fin N | m < j} := by
      refine Finset.card_bij (fun b _ ↦ σ.symm b) (fun b hb ↦ ?_)
        (fun a _ b _ hab ↦ σ.symm.injective hab) (fun m hm ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hb ⊢
        by_contra hge; rw [not_lt] at hge
        have heq : σ (σ.symm b) = b := σ.apply_symm_apply b
        have hle : η b ≤ η (σ j) := by simpa [heq] using hdesc.1 hge
        rcases hb with hlt | ⟨heqv, hbj⟩
        · exact not_lt_of_ge hle hlt
        · have hleσ : σ j ≤ σ (σ.symm b) := hdesc.2 hge (by simp [heq, heqv])
          rw [heq] at hleσ; exact not_lt_of_ge hleσ hbj
      · simp only [mem_filter, mem_univ, true_and] at hm ⊢
        refine ⟨σ m, ?_, σ.symm_apply_apply m⟩
        have hle : η (σ j) ≤ η (σ m) := hdesc.1 hm.le
        rcases hle.lt_or_eq with hlt | heqv
        · exact Or.inl hlt
        · exact Or.inr ⟨heqv, lt_of_le_of_ne (hdesc.2 hm.le heqv.symm) (σ.injective.ne hm.ne)⟩
    rw [hbij]
    have hval : ((univ.filter (fun m : Fin N ↦ m < j)).image Fin.val) = Finset.range j.val := by
      ext a; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
      exact ⟨fun ⟨m, hm, hma⟩ ↦ hma ▸ hm, fun ha ↦ ⟨⟨a, lt_trans ha j.isLt⟩, ha, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]
  have hmul := exists_smul_jackPoly_of_evalCherednik_esymm hθ hlam hsym heig
  set c := (symmetrizePoly N (nonsymmJack N θ η)).coeff (Finsupp.equivFunOnFinite.symm lam)
  refine ⟨c, ?_, hmul⟩
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ))) hmul
  rw [eval_one_symmetrizePoly, smul_eq_C_mul, map_mul, eval_C] at hev
  have hE_pos : 0 < MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (nonsymmJack N θ η) := by
    rw [MvPolynomial.eval_eq']
    have hη_mem : Finsupp.equivFunOnFinite.symm η ∈ (nonsymmJack N θ η).support :=
      mem_support_iff.mpr (by rw [coeff_nonsymmJack_self hθ η]; exact one_ne_zero)
    have hterm : ∀ m ∈ (nonsymmJack N θ η).support,
        (nonsymmJack N θ η).coeff m * ∏ i : Fin N, (1 : ℝ) ^ m i =
          (nonsymmJack N θ η).coeff m := fun m _ ↦ by simp
    rw [Finset.sum_congr rfl hterm]
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = (nonsymmJack N θ η).coeff (Finsupp.equivFunOnFinite.symm η) :=
          (coeff_nonsymmJack_self hθ η).symm
      _ ≤ ∑ m ∈ (nonsymmJack N θ η).support, (nonsymmJack N θ η).coeff m :=
          Finset.single_le_sum (fun m _ ↦ coeff_nonsymmJack_nonneg hθ η m) hη_mem
  have hP_pos : 0 < MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam) :=
    eval_one_jackPoly_pos hθ hlam
  nlinarith

end TauCeti
