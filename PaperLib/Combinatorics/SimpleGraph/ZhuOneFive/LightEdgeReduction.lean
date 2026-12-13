/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Cover.Basic
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.BlockSufficiency
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Degree
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Removing a Light Edge

Let `uv` be an edge, `D` the set of edges at `u` or `v`, and `m = |D| - 1`. If `u` has a
neighbour `w ≠ v` and `G - {u, v}` (the edges outside `D`) is algebraically `(1, b+1)`-choosable
with `m ≤ b`, then so is `G`: put `m` on `uv` and `1` on `uw`.

The proof multiplies the polynomial `F'` of `G - {u, v}` by `(x_u + x_v)^m (x_u + x_w)`. By
adjointness, pairing with `Q_E = Q' · (x_u - x_v) · R` turns these factors into the operators
`L = ∂_u + ∂_v` and `∂_u + ∂_w`. Since `L` kills `x_u - x_v` and `Q'`, and sends every factor of
`R` to `±1`, the result is `± m! · Q'` plus a multiple of `x_u - x_v`, which pairs to `0` with
`F'`. [Zhu2022] treats the cases `m = 1, 2, 3` separately.

## Main results

* `algCh_of_light_edge`: the reduction above.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 4
  (Lemma 6 (1), Lemma 6 (2) and Lemma 7, in one general form).
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {V : Type*}

/-! ### 1. Linear Factors and Derivations -/

/-- `⟨f (x_a + x_b)ⁿ, g⟩ = ⟨f, (∂_a + ∂_b)ⁿ g⟩`. -/
private theorem factorialPair_mul_X_add_X_pow (a b : V) (n : ℕ) (f g : MvPolynomial V ℝ) :
    factorialPair (f * (X a + X b) ^ n) g = factorialPair f
      ((((pderiv a + pderiv b : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ)) :
        Module.End ℝ (MvPolynomial V ℝ)) ^ n) g) := by
  rw [pow_apply_eq_iterate]
  exact factorialPair_mul_pow_of_adjoint (factorialPair_mul_X_add_X a b) n f g

section Derivation

variable (D : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ))

private theorem derivation_pow_mul_of_eq_zero {h : MvPolynomial V ℝ} (hh : D h = 0) (n : ℕ)
    (g : MvPolynomial V ℝ) :
    ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ n) (h * g) =
      h * ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ n) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp]
    set y := ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ n) g
    -- the power applied to `h * g` is `D` applied to `h * y` by `pow_succ'`
    change D (h * y) = h * D y
    rw [Derivation.leibniz, hh, smul_zero, add_zero, smul_eq_mul]

private theorem derivation_mul_of_eq_C {ℓ : MvPolynomial V ℝ} {c : ℝ} (hℓ : D ℓ = C c)
    (g : MvPolynomial V ℝ) : D (ℓ * g) = ℓ * D g + c • g := by
  rw [Derivation.leibniz, hℓ, smul_eq_mul, smul_eq_mul, mul_comm g, ← smul_eq_C_mul]

private theorem derivation_pow_succ_mul_of_eq_C {ℓ : MvPolynomial V ℝ} {c : ℝ} (hℓ : D ℓ = C c)
    (n : ℕ) (g : MvPolynomial V ℝ) :
    ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ (n + 1)) (ℓ * g) =
      ℓ * ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ (n + 1)) g +
        ((n + 1 : ℝ) * c) • ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ n) g := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_apply_eq_self, Nat.cast_zero, zero_add, one_mul]
    exact derivation_mul_of_eq_C D hℓ g
  | succ n ih =>
    rw [pow_succ' _ (n + 1), mul_apply_eq_comp, ih, mul_apply_eq_comp, map_add, map_smul]
    set y := ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ (n + 1)) g with hy
    have hz : (D : Module.End ℝ (MvPolynomial V ℝ)) (((D : Module.End ℝ (MvPolynomial V ℝ)) ^ n) g)
        = y := by
      rw [hy, pow_succ', mul_apply_eq_comp]
    rw [hz]
    -- the endomorphism power unfolds to `D` applied to `ℓ * y` by `pow_succ'`
    change D (ℓ * y) + _ = ℓ * D y + _
    rw [derivation_mul_of_eq_C D hℓ, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- If `D ℓₖ = cₖ` for every factor, then `Dⁿ (∏ₖ ℓₖ) = n! ∏ₖ cₖ` and `Dⁿ⁺¹ (∏ₖ ℓₖ) = 0`,
where `n` is the number of factors. -/
private theorem derivation_pow_prod {ι : Type*} (s : Finset ι)
    (ℓ : ι → MvPolynomial V ℝ) (c : ι → ℝ) (h : ∀ k ∈ s, D (ℓ k) = C (c k)) :
    ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ s.card) (∏ k ∈ s, ℓ k) =
        C ((s.card.factorial : ℝ) * ∏ k ∈ s, c k) ∧
      ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ (s.card + 1)) (∏ k ∈ s, ℓ k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [card_empty, zero_add, pow_one, prod_empty]
    exact Derivation.map_one_eq_zero D
  | insert a s ha ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun k hk ↦ h k (mem_insert_of_mem hk)
    have hℓ := h a (mem_insert_self a s)
    have ih₃ : ((D : Module.End ℝ (MvPolynomial V ℝ)) ^ (s.card + 1 + 1)) (∏ k ∈ s, ℓ k) = 0 := by
      rw [pow_succ', mul_apply_eq_comp, ih₂, map_zero]
    rw [prod_insert ha, card_insert_of_notMem ha, prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [derivation_pow_succ_mul_of_eq_C D hℓ, ih₂, mul_zero, zero_add, ih₁, smul_eq_C_mul,
        ← C_mul, Nat.factorial_succ]
      congr 1
      push_cast
      ring
    · rw [derivation_pow_succ_mul_of_eq_C D hℓ, ih₃, ih₂, smul_zero, add_zero, mul_zero]

end Derivation

/-! ### 2. The Reduction -/

/-- `∂_u + ∂_v` sends `x_p - x_q` to a nonzero constant for every edge `pq ≠ uv` that meets
`{u, v}`. -/
private theorem derivation_edgeDiff_eq_C [DecidableEq V] {E : Finset (Sym2 V)} {u v : V}
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) (hne : u ≠ v) :
    ∀ e ∈ (E.filter fun e ↦ u ∈ e ∨ v ∈ e).erase s(u, v), ∃ c : ℝ, c ≠ 0 ∧
      (pderiv u + pderiv v : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ)) (edgeDiff e) =
        C c := by
  set L : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ) := pderiv u + pderiv v with hL
  have hLu : L (X u) = 1 := by rw [hL, add_apply, pderiv_X_self, pderiv_X_of_ne hne, add_zero]
  have hLv : L (X v) = 1 := by
    rw [hL, add_apply, pderiv_X_self, pderiv_X_of_ne hne.symm, zero_add]
  have hLX : ∀ t, L (X t) = C (if u = t ∨ v = t then 1 else 0) := by
    intro t
    by_cases htu : u = t
    · subst htu; rw [hLu]; simp
    by_cases htv : v = t
    · subst htv; rw [hLv]; simp
    rw [hL, add_apply, pderiv_X_of_ne (Ne.symm htu), pderiv_X_of_ne (Ne.symm htv), add_zero]
    simp [htu, htv]
  intro e he
  obtain ⟨hne', he⟩ := mem_erase.mp he
  obtain ⟨heE, hin⟩ := mem_filter.mp he
  induction e using Sym2.ind with
  | h p q =>
  simp only [Sym2.mem_iff] at hin
  have hd : p ≠ q := fun h ↦ hloop _ heE (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hone : (u = p ∨ v = p) ∨ (u = q ∨ v = q) := by tauto
  have hnot : ¬ ((u = p ∨ v = p) ∧ (u = q ∨ v = q)) := by
    rintro ⟨hp, hq⟩
    apply hne'
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | exact absurd rfl hd | rfl | exact Sym2.eq_swap
  have hc : ((if u = p ∨ v = p then 1 else 0) - (if u = q ∨ v = q then 1 else 0) : ℝ) ≠ 0 := by
    by_cases hp : u = p ∨ v = p <;> by_cases hq : u = q ∨ v = q
    · exact absurd ⟨hp, hq⟩ hnot
    · simp [hp, hq]
    · simp [hp, hq]
    · exact absurd hone (by tauto)
  rcases edgeDiff_mk p q with h | h <;> rw [h]
  · exact ⟨_, hc, by rw [map_sub, hLX, hLX, ← C_sub]⟩
  · exact ⟨_, neg_ne_zero.mpr hc, by rw [map_neg, map_sub, hLX, hLX, ← C_sub, ← C_neg]⟩

/-- Removing a light edge: if `uv` is an edge, `u` has another neighbour `w`, at most `b + 1`
edges meet `{u, v}`, and the remaining edges form an algebraically `(1, b+1)`-choosable graph,
then so does `E`. -/
theorem algCh_of_light_edge [DecidableEq V] {E : Finset (Sym2 V)} {b : ℕ} {u v w : V}
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) (huv : s(u, v) ∈ E) (huw : s(u, w) ∈ E) (hwv : w ≠ v)
    (hb : (E.filter fun e ↦ u ∈ e ∨ v ∈ e).card ≤ b + 1)
    (h' : AlgCh (E.filter fun e ↦ ¬ (u ∈ e ∨ v ∈ e)) b) : AlgCh E b := by
  obtain ⟨K', hK'b, hK'0, F', hF'W, hF'Q⟩ := h'
  set Dg := E.filter fun e ↦ u ∈ e ∨ v ∈ e with hDg
  set E' := E.filter fun e ↦ ¬ (u ∈ e ∨ v ∈ e) with hE'
  have hne : u ≠ v := fun h ↦ hloop _ huv (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hwu : w ≠ u := fun h ↦ hloop _ huw (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have huvD : s(u, v) ∈ Dg := mem_filter.mpr ⟨huv, Or.inl (Sym2.mem_mk_left _ _)⟩
  have huwD : s(u, w) ∈ Dg := mem_filter.mpr ⟨huw, Or.inl (Sym2.mem_mk_left _ _)⟩
  have hvw : s(u, v) ≠ s(u, w) := fun h ↦ hwv (by
    rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact absurd h.symm hwu)
  set m := Dg.card - 1 with hm
  have hm1 : 1 ≤ m := by
    have : 2 ≤ Dg.card := by
      have := card_le_card (show ({s(u, v), s(u, w)} : Finset (Sym2 V)) ⊆ Dg by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact huvD
        · rw [mem_singleton.mp hx]; exact huwD)
      rwa [card_pair hvw] at this
    omega
  have hmb : m ≤ b := by omega
  have hK'D : ∀ e ∈ Dg, K' e = 0 := fun e he ↦
    hK'0 e fun he' ↦ (mem_filter.mp he').right (mem_filter.mp he).right
  refine ⟨K' + Finsupp.single s(u, v) m + Finsupp.single s(u, w) 1, fun e ↦ ?_, fun e he ↦ ?_,
    F' * (X u + X v) ^ m * (X u + X w), ?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_apply]
    have := hK'b e
    split_ifs with h₁ h₂ h₂
    · exact absurd (h₁.trans h₂.symm) hvw
    · rw [← h₁, hK'D _ huvD]; omega
    · rw [← h₂, hK'D _ huwD]; omega
    · omega
  · have h₁ : s(u, v) ≠ e := fun h ↦ he (h ▸ huv)
    have h₂ : s(u, w) ≠ e := fun h ↦ he (h ▸ huw)
    simp [hK'0 e fun he' ↦ he (mem_filter.mp he').left, h₁, h₂]
  · refine edgeW_mul_mem (edgeW_mul_mem hF'W ?_) ?_
    · have := edgeSum_pow_mem_edgeW s(u, v) m
      rwa [edgeSum_mk] at this
    · have := edgeSum_pow_mem_edgeW s(u, w) 1
      rwa [edgeSum_mk, pow_one] at this
  -- the decomposition `Q_E = Q' · (x_u - x_v)^± · R`
  set S : Set V := {t | t ≠ u ∧ t ≠ v} with hS
  have hE'S : ∀ e ∈ E', ∀ t ∈ e, t ∈ S := fun e he t ht ↦ by
    have h := (mem_filter.mp he).right
    push Not at h
    exact ⟨fun h' ↦ h.left (h' ▸ ht), fun h' ↦ h.right (h' ▸ ht)⟩
  have hF'S : F' ∈ supported ℝ S := edgeW_le_supported (fun e he t ht ↦ hE'S e (by
    by_contra h; exact he (hK'0 e h)) t ht) hF'W
  have hQ'S : edgeQ E' ∈ supported ℝ S := edgeQ_mem_supported hE'S
  have hQ : edgeQ E = edgeQ E' * (edgeDiff s(u, v) * edgeQ (Dg.erase s(u, v))) := by
    have hun : Dg ∪ E' = E := filter_union_filter_not_eq _ _
    rw [← hun, edgeQ_union (disjoint_filter_filter_not _ _ _), mul_comm (edgeQ Dg)]
    congr 1
    rw [edgeQ, edgeQ]
    exact (mul_prod_erase _ _ huvD).symm
  -- the derivations `L = ∂_u + ∂_v` and `L₂ = ∂_u + ∂_w`
  set L : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ) := pderiv u + pderiv v with hL
  set L₂ : Derivation ℝ (MvPolynomial V ℝ) (MvPolynomial V ℝ) := pderiv u + pderiv w with hL₂
  have hLu : L (X u) = 1 := by rw [hL, add_apply, pderiv_X_self, pderiv_X_of_ne hne, add_zero]
  have hLv : L (X v) = 1 := by
    rw [hL, add_apply, pderiv_X_self, pderiv_X_of_ne hne.symm, zero_add]
  have hL0 : ∀ p ∈ supported ℝ S, L p = 0 := by
    intro p hp
    rw [mem_supported] at hp
    have hu : u ∉ p.vars := fun h ↦ (hp h).left rfl
    have hv : v ∉ p.vars := fun h ↦ (hp h).right rfl
    rw [hL, add_apply, pderiv_eq_zero_of_notMem_vars hu, pderiv_eq_zero_of_notMem_vars hv,
      add_zero]
  have hLuv : L (X u - X v) = 0 := by rw [map_sub, hLu, hLv, sub_self]
  have hL₂uv : L₂ (X u - X v) = 1 := by
    rw [hL₂, add_apply, map_sub, map_sub, pderiv_X_self, pderiv_X_of_ne hne.symm,
      pderiv_X_of_ne hwu.symm, pderiv_X_of_ne hwv.symm, sub_zero, sub_self, add_zero]
  -- every factor of `R` is sent to `±1`
  choose! c hc0 hcL using derivation_edgeDiff_eq_C hloop hne
  have hRL := derivation_pow_prod L (Dg.erase s(u, v)) edgeDiff c hcL
  rw [card_erase_of_mem huvD, ← hm] at hRL
  set κ : ℝ := (m.factorial : ℝ) * ∏ k ∈ Dg.erase s(u, v), c k with hκ
  have hκ0 : κ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (prod_ne_zero_iff.mpr hc0)
  -- the core computation
  set Q' := edgeQ E' with hQ'
  set R := edgeQ (Dg.erase s(u, v)) with hR
  have hz : ∀ y, factorialPair ((X u - X v) * y) F' = 0 := fun y ↦ by
    refine factorialPair_eq_zero_of_jDegGE_of_jDegLT (J := {u, v}) (d := 1) ?_ ?_
    · exact ((jDegGE_X_sub_X (mem_insert_self _ _)
        (mem_insert_of_mem (mem_singleton_self _))).mul (jDegGE_zero y)).mono le_rfl
    · exact (jDegLE_zero_of_mem_supported (J := {u, v}) (fun t ht hts ↦ by
        rcases mem_insert.mp ht with rfl | ht
        · exact hts.left rfl
        · exact hts.right (mem_singleton.mp ht)) hF'S).jDegLT
  have h₁ : L₂ ((X u - X v) * (Q' * R)) = (X u - X v) * L₂ (Q' * R) + Q' * R := by
    rw [Derivation.leibniz, hL₂uv, smul_eq_mul, smul_eq_mul, mul_one]
  have h₂ : ((L : Module.End ℝ (MvPolynomial V ℝ)) ^ m) (Q' * R) = κ • Q' := by
    rw [derivation_pow_mul_of_eq_zero L (hL0 _ hQ'S), hR, edgeQ, hRL.left, mul_comm,
        ← smul_eq_C_mul]
  have hcore : factorialPair (F' * (X u + X v) ^ m * (X u + X w)) (Q' * ((X u - X v) * R)) =
      κ * factorialPair F' Q' := by
    rw [show Q' * ((X u - X v) * R) = (X u - X v) * (Q' * R) by ring,
      factorialPair_mul_X_add_X, factorialPair_mul_X_add_X_pow, ← hL, ← hL₂, h₁, map_add,
      derivation_pow_mul_of_eq_zero L hLuv, h₂, factorialPair_add_right, factorialPair_comm,
      hz, zero_add, factorialPair_smul_right]
  rw [hQ]
  rcases edgeDiff_mk u v with hd | hd <;> rw [hd]
  · rw [hcore]; exact mul_ne_zero hκ0 hF'Q
  · rw [neg_mul, mul_neg, factorialPair_neg_right, hcore]
    exact neg_ne_zero.mpr (mul_ne_zero hκ0 hF'Q)

end PaperLib.ZhuOneFive
