module

public import PaperLib.Computability.QuantumQuery.PartialBitQuery

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted and Bipartite Ambainis Quantum Adversary Lower Bounds

This module proves the general Høyer–Neerbek–Shi weighted quantum adversary theorem, its symmetric
specialization, Ambainis' bipartite geometric-mean and unweighted quantum adversary lower bounds,
and the optimal $\Omega(\sqrt{n})$ quantum query lower bound for $n$-bit Boolean disjunction under
standard Lean axioms.

## Main declarations

- `QuantumQuery.le_partialQueryComplexity_of_weightedAdversary`: general weighted quantum adversary
  lower bound.
- `QuantumQuery.le_partialQueryComplexity_of_symmWeightedAdversary`: symmetric weighted quantum
  adversary lower bound.
- `QuantumQuery.le_partialQueryComplexity_of_bipartiteGeomAdversary`: bipartite geometric-mean
  quantum adversary lower bound.
- `QuantumQuery.le_partialQueryComplexity_of_ambainisAdversary`: Ambainis' unweighted bipartite
  quantum adversary lower bound.
- `QuantumQuery.boolOr`, `QuantumQuery.quantum_or_lower_bound`,
  `QuantumQuery.partialQueryComplexity_boolOr_zero`: $n$-bit Boolean disjunction $\Omega(\sqrt{n})$
  lower bound and $n = 0$ sharpness witness.

## References

* Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev, *Complexity of learning matchings and half
  graphs via edge queries*, arXiv:2507.03151 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QuantumQuery

/-! ### General weighted and bipartite Ambainis quantum adversary bounds -/

private lemma sum_mul_le_sqrt_mul_sqrt {α : Type*} (s : Finset α) (a b : α → ℝ) :
    ∑ x ∈ s, a x * b x ≤ Real.sqrt (∑ x ∈ s, a x ^ 2) * Real.sqrt (∑ x ∈ s, b x ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)

private lemma two_mul_sqrt_mul_sqrt_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    2 * Real.sqrt a * Real.sqrt b ≤ c * a + c⁻¹ * b := by
  have h1 : (Real.sqrt c * Real.sqrt a) ^ 2 = c * a := by
    rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt ha]
  have h2 : (Real.sqrt c⁻¹ * Real.sqrt b) ^ 2 = c⁻¹ * b := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le), Real.sq_sqrt hb]
  have h3 : Real.sqrt c * Real.sqrt c⁻¹ = 1 := by
    rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one]
  nlinarith [sq_nonneg (Real.sqrt c * Real.sqrt a - Real.sqrt c⁻¹ * Real.sqrt b), h1, h2, h3]

private lemma norm_inner_finalState_le_of_disjoint_prob {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f₁ f₂ : D → R) {C₁ C₂ : Set G}
    (hdisj : Disjoint C₁ C₂) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (hp₁ : 1 - θ ≤ A.prob f₁ C₁) (hp₂ : 1 - θ ≤ A.prob f₂ C₂) :
    ‖@inner ℂ _ _ (A.finalState f₁) (A.finalState f₂)‖ ≤ 2 * Real.sqrt (θ * (1 - θ)) := by
  classical
  let u := A.finalState f₁; let v := A.finalState f₂
  let s₁ : Finset (Fin (2 ^ A.query.m)) := Finset.univ.filter fun k ↦ A.output k ∈ C₁
  let p : ℝ := ∑ k ∈ s₁, ‖u.ofLp k‖ ^ 2; let q : ℝ := ∑ k ∈ s₁, ‖v.ofLp k‖ ^ 2
  have hp_eq : p = A.prob f₁ C₁ := (A.prob_def f₁ C₁).symm
  have hq_eq : q = A.prob f₂ C₁ := (A.prob_def f₂ C₁).symm
  have hp_ge : 1 - θ ≤ p := hp_eq ▸ hp₁
  have hp_le : p ≤ 1 := hp_eq ▸ A.prob_le_one f₁ C₁
  have hq_nonneg : 0 ≤ q := hq_eq ▸ A.prob_nonneg f₂ C₁
  have hq_le : q ≤ θ := by
    linarith [hq_eq, hp₂, A.prob_disjoint_add f₂ hdisj, A.prob_le_one f₂ (C₁ ∪ C₂)]
  have hp_compl : ∑ k ∈ s₁ᶜ, ‖u.ofLp k‖ ^ 2 = 1 - p := by
    linarith [Finset.sum_add_sum_compl s₁ (fun k ↦ ‖u.ofLp k‖ ^ 2), A.sum_norm_sq_finalState f₁]
  have hq_compl : ∑ k ∈ s₁ᶜ, ‖v.ofLp k‖ ^ 2 = 1 - q := by
    linarith [Finset.sum_add_sum_compl s₁ (fun k ↦ ‖v.ofLp k‖ ^ 2), A.sum_norm_sq_finalState f₂]
  have hcs_sub : ∀ s : Finset (Fin (2 ^ A.query.m)),
      ‖∑ k ∈ s, @inner ℂ _ _ (u.ofLp k) (v.ofLp k)‖ ≤
        Real.sqrt (∑ k ∈ s, ‖u.ofLp k‖ ^ 2) * Real.sqrt (∑ k ∈ s, ‖v.ofLp k‖ ^ 2) := fun s ↦
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ norm_inner_le_norm _ _).trans <|
      sum_mul_le_sqrt_mul_sqrt s _ _
  have hnorm_le :
      ‖@inner ℂ _ _ u v‖ ≤ Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) := by
    rw [PiLp.inner_apply, ← Finset.sum_add_sum_compl s₁]
    refine (norm_add_le _ _).trans (add_le_add (hcs_sub s₁) ?_)
    have h2 := hcs_sub s₁ᶜ; rwa [hp_compl, hq_compl] at h2
  have hp0 : 0 ≤ p := by linarith
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1q0 : 0 ≤ 1 - q := by linarith
  have hθ10 : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
  have hsq_bound :
      (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 ≤
        (2 * Real.sqrt (θ * (1 - θ))) ^ 2 := by
    have hpq1 : p * q + (1 - p) * (1 - q) ≤ 2 * θ * (1 - θ) := by
      nlinarith [mul_nonneg (show 0 ≤ p - (1 - θ) by linarith) (show 0 ≤ 1 - 2 * q by linarith),
        mul_nonneg (show 0 ≤ θ - q by linarith) (show 0 ≤ 1 - 2 * θ by linarith)]
    have hp_prod : p * (1 - p) ≤ θ * (1 - θ) := by
      nlinarith [mul_nonneg (show 0 ≤ p - (1 - θ) by linarith) (show 0 ≤ p - θ by linarith)]
    have hq_prod : q * (1 - q) ≤ θ * (1 - θ) := by
      nlinarith [mul_nonneg (show 0 ≤ θ - q by linarith) (show 0 ≤ 1 - θ - q by linarith)]
    have hcross : Real.sqrt p * Real.sqrt q * (Real.sqrt (1 - p) * Real.sqrt (1 - q)) ≤
        θ * (1 - θ) := by
      rw [show Real.sqrt p * Real.sqrt q * (Real.sqrt (1 - p) * Real.sqrt (1 - q)) =
            (Real.sqrt p * Real.sqrt (1 - p)) * (Real.sqrt q * Real.sqrt (1 - q)) by ring,
        ← Real.sqrt_mul hp0, ← Real.sqrt_mul hq_nonneg, ← Real.sqrt_mul (mul_nonneg hp0 h1p0)]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hθ10)
      rw [sq]; exact mul_le_mul hp_prod hq_prod (mul_nonneg hq_nonneg h1q0) hθ10
    have hL : (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 =
        p * q + (1 - p) * (1 - q) +
          2 * (Real.sqrt p * Real.sqrt q * (Real.sqrt (1 - p) * Real.sqrt (1 - q))) := by
      ring_nf; rw [Real.sq_sqrt hp0, Real.sq_sqrt hq_nonneg, Real.sq_sqrt h1p0, Real.sq_sqrt h1q0]
      ring
    rw [hL, mul_pow, Real.sq_sqrt hθ10]; linarith
  refine hnorm_le.trans ?_
  nlinarith [sq_nonneg (2 * Real.sqrt (θ * (1 - θ)) -
    (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q))), hsq_bound,
    show 0 ≤ Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q) by positivity,
    show 0 ≤ 2 * Real.sqrt (θ * (1 - θ)) by positivity]

private lemma queryPerm_symm_fst_eq {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    (k : Fin (2 ^ Q.m)) :
    (registerEquiv Q.hm ((Q.queryPerm f).symm k)).1 = (registerEquiv Q.hm k).1 := by
  obtain ⟨⟨i, x, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective k
  by_cases hi : i ∈ Q.Z
  · rw [Q.queryPerm_symm_apply_register_mem f hi x y, registerEquiv_symm_apply,
      registerEquiv_symm_apply]
  · rw [Q.queryPerm_symm_apply_register_notMem f hi x y, registerEquiv_symm_apply]

private noncomputable def coordSupport {D R : Type*} (Q : QuantumQuery D R) (d : D) :
    Finset (Fin (2 ^ Q.m)) := by
  classical
  exact Finset.univ.filter fun k ↦
    ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z, Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩ = d

private lemma mem_coordSupport_iff {D R : Type*} (Q : QuantumQuery D R) (d : D)
    (k : Fin (2 ^ Q.m)) :
    k ∈ coordSupport Q d ↔
      ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z, Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩ = d := by
  classical
  simp [coordSupport]

private lemma sum_norm_sq_coordSupport_queryPerm_symm {D R : Type*} (Q : QuantumQuery D R)
    (d : D) (f : D → R) (u : QubitHilbert Q.m) :
    ∑ k ∈ coordSupport Q d, ‖u.ofLp ((Q.queryPerm f).symm k)‖ ^ 2 =
      ∑ k ∈ coordSupport Q d, ‖u.ofLp k‖ ^ 2 := by
  refine Finset.sum_nbij (fun k ↦ (Q.queryPerm f).symm k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; simpa only [Finset.mem_coe, mem_coordSupport_iff, queryPerm_symm_fst_eq] using hk
  · intro _ _ _ _ h; exact (Q.queryPerm f).symm.injective h
  · intro k hk
    refine ⟨Q.queryPerm f k, ?_, Equiv.symm_apply_apply _ k⟩
    simp only [Finset.mem_coe, mem_coordSupport_iff] at hk ⊢
    have hfst := queryPerm_symm_fst_eq Q f (Q.queryPerm f k)
    rw [Equiv.symm_apply_apply] at hfst
    rwa [← hfst]

private lemma sum_coordSupport_le_one {D R : Type*} [Fintype D] (Q : QuantumQuery D R)
    (u : QubitHilbert Q.m) (hu : ‖u‖ = 1) :
    ∑ d : D, ∑ k ∈ coordSupport Q d, ‖u.ofLp k‖ ^ 2 ≤ 1 := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset D)) (coordSupport Q) := by
    intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
    rcases (mem_coordSupport_iff Q d₁ k).mp hk₁ with ⟨_, h₁⟩
    rcases (mem_coordSupport_iff Q d₂ k).mp hk₂ with ⟨_, h₂⟩
    exact hne (h₁.symm.trans h₂)
  rw [← Finset.sum_biUnion hdisj]
  have hnorm : ∑ k : Fin (2 ^ Q.m), ‖u.ofLp k‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h; exact h.symm
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ sq_nonneg _).trans_eq hnorm

private lemma norm_inner_unitary_sub_le_sum_diff {D R : Type*} [Fintype D]
    (Q : QuantumQuery D R) (f₁ f₂ : D → R) [DecidablePred fun d : D ↦ f₁ d ≠ f₂ d]
    (u v : QubitHilbert Q.m) :
    ‖@inner ℂ _ _ (Q.unitary f₁ u) (Q.unitary f₂ v) - @inner ℂ _ _ u v‖ ≤
      ∑ d ∈ Finset.univ.filter (fun d : D ↦ f₁ d ≠ f₂ d),
        2 * Real.sqrt (∑ k ∈ coordSupport Q d, ‖u.ofLp k‖ ^ 2) *
          Real.sqrt (∑ k ∈ coordSupport Q d, ‖v.ofLp k‖ ^ 2) := by
  classical
  let π₁ := Q.queryPerm f₁; let π₂ := Q.queryPerm f₂
  let Ddiff : Finset D := Finset.univ.filter fun d : D ↦ f₁ d ≠ f₂ d
  have hdisj : Set.PairwiseDisjoint (↑Ddiff) (coordSupport Q) := by
    intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
    rcases (mem_coordSupport_iff Q d₁ k).mp hk₁ with ⟨_, h₁⟩
    rcases (mem_coordSupport_iff Q d₂ k).mp hk₂ with ⟨_, h₂⟩
    exact hne (h₁.symm.trans h₂)
  have hQ_inner : @inner ℂ _ _ (Q.unitary f₁ u) (Q.unitary f₂ v) =
      ∑ k : Fin (2 ^ Q.m), @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₂.symm k)) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, π₁, π₂]
  have huv_inner : @inner ℂ _ _ u v =
      ∑ k : Fin (2 ^ Q.m), @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₁.symm k)) := by
    rw [PiLp.inner_apply]
    exact (Equiv.sum_comp π₁.symm fun k ↦ @inner ℂ _ _ (u.ofLp k) (v.ofLp k)).symm
  have hdiff : @inner ℂ _ _ (Q.unitary f₁ u) (Q.unitary f₂ v) - @inner ℂ _ _ u v =
      ∑ d ∈ Ddiff, ∑ k ∈ coordSupport Q d,
        (@inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₂.symm k)) -
          @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₁.symm k))) := by
    rw [hQ_inner, huv_inner, ← Finset.sum_sub_distrib, ← Finset.sum_biUnion hdisj]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hpeq : π₂.symm k = π₁.symm k := by
      obtain ⟨⟨i, r, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective k
      by_cases hi : i ∈ Q.Z
      · have heq : f₁ (Q.τ ⟨i, hi⟩) = f₂ (Q.τ ⟨i, hi⟩) := by
          by_contra hne; apply hk
          exact Finset.mem_biUnion.mpr ⟨Q.τ ⟨i, hi⟩, by simp [Ddiff, hne],
            (mem_coordSupport_iff Q _ _).mpr ⟨by simpa using hi, by simp⟩⟩
        simp only [π₁, π₂]
        rw [Q.queryPerm_symm_apply_register_mem f₂ hi r y,
          Q.queryPerm_symm_apply_register_mem f₁ hi r y, heq]
      · simp only [π₁, π₂]
        rw [Q.queryPerm_symm_apply_register_notMem f₂ hi r y,
          Q.queryPerm_symm_apply_register_notMem f₁ hi r y]
    rw [hpeq, sub_self]
  rw [hdiff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  have hbd : ∀ f : D → R,
      ‖∑ k ∈ coordSupport Q d, @inner ℂ _ _ (u.ofLp (π₁.symm k))
          (v.ofLp ((Q.queryPerm f).symm k))‖ ≤
        Real.sqrt (∑ k ∈ coordSupport Q d, ‖u.ofLp k‖ ^ 2) *
          Real.sqrt (∑ k ∈ coordSupport Q d, ‖v.ofLp k‖ ^ 2) := fun f ↦
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ norm_inner_le_norm _ _).trans <|
      (sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq (by
        rw [sum_norm_sq_coordSupport_queryPerm_symm Q d f₁ u,
          sum_norm_sq_coordSupport_queryPerm_symm Q d f v])
  rw [Finset.sum_sub_distrib]
  have htri := norm_sub_le
    (∑ k ∈ coordSupport Q d, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₂.symm k)))
    (∑ k ∈ coordSupport Q d, @inner ℂ _ _ (u.ofLp (π₁.symm k)) (v.ofLp (π₁.symm k)))
  linarith [htri, hbd f₂, hbd f₁]

private lemma general_weighted_adversary_alg_bound {D R O : Type*} [Finite D] [DecidableEq R]
    {S : Set (D → R)} [Fintype S] {f : S → O} {θ Λ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hΛ : 0 < Λ)
    (Γ : S → S → ℝ) (w : S → S → D → ℝ) (bL bR : S → ℝ)
    (hΓ_nonneg : ∀ x y : S, 0 ≤ Γ x y) (hΓ_disj : ∀ x y : S, f x = f y → Γ x y = 0)
    (hΓ_pos : ∃ x y : S, 0 < Γ x y)
    (hw_pos : ∀ (x y : S) (d : D), 0 < Γ x y → x.val d ≠ y.val d → 0 < w x y d)
    (hbL_nonneg : ∀ x : S, 0 ≤ bL x) (hbR_nonneg : ∀ y : S, 0 ≤ bR y)
    (hloadL : ∀ (x : S) (d : D),
      (∑ y : S, if x.val d ≠ y.val d then Γ x y * w x y d else 0) ≤ bL x)
    (hloadR : ∀ (y : S) (d : D),
      (∑ x : S, if x.val d ≠ y.val d then Γ x y / w x y d else 0) ≤ bR y)
    (hsumL : ∑ x : S, bL x ≤ Λ * ∑ x : S, ∑ y : S, Γ x y)
    (hsumR : ∑ y : S, bR y ≤ Λ * ∑ x : S, ∑ y : S, Γ x y)
    (A : QuantumAlgorithm D R O) (hprob : ∀ x : S, 1 - θ ≤ A.prob x.val {f x}) :
    (1 - 2 * Real.sqrt (θ * (1 - θ))) / (2 * Λ) ≤ (A.numQueries : ℝ) := by
  let _ : Fintype D := Fintype.ofFinite D
  let W : ℝ := ∑ x : S, ∑ y : S, Γ x y
  have hW_pos : 0 < W := by
    rcases hΓ_pos with ⟨x₀, y₀, hpos⟩
    have h1 : Γ x₀ y₀ ≤ ∑ y : S, Γ x₀ y :=
      Finset.single_le_sum (fun y _ ↦ hΓ_nonneg x₀ y) (Finset.mem_univ y₀)
    have h2 : ∑ y : S, Γ x₀ y ≤ W :=
      Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hΓ_nonneg x y)
        (Finset.mem_univ x₀)
    linarith
  let v₀ : QubitHilbert A.query.m := EuclideanSpace.single A.initState 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, EuclideanSpace.single, PiLp.norm_single]
  have hprog : ∀ (t : ℕ) (U : Fin (t + 1) → (QubitHilbert A.query.m ≃ₗᵢ[ℂ] QubitHilbert A.query.m)),
      ∑ x : S, ∑ y : S, Γ x y *
        ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux A.query x.val t U v₀)
          (evalOpAux A.query y.val t U v₀)‖ ≤ 2 * Λ * (t : ℝ) * W := by
    intro t; induction t with
    | zero =>
      intro U
      have h0 : ∀ x y : S, ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux A.query x.val 0 U v₀)
          (evalOpAux A.query y.val 0 U v₀)‖ = 0 := fun x y ↦ by
        rw [evalOpAux_zero, evalOpAux_zero, LinearIsometryEquiv.inner_map_map,
          inner_self_eq_norm_sq_to_K, hv₀]; simp
      simp_rw [h0]; simp
    | succ t ih =>
      intro U
      let U' := fun j : Fin (t + 1) ↦ U j.castSucc
      let ψ : S → QubitHilbert A.query.m := fun x ↦ evalOpAux A.query x.val t U' v₀
      let α : S → D → ℝ := fun x d ↦ ∑ k ∈ coordSupport A.query d, ‖(ψ x).ofLp k‖ ^ 2
      have hψ_norm : ∀ x : S, ‖ψ x‖ = 1 := fun x ↦ by rw [LinearIsometryEquiv.norm_map, hv₀]
      have hα0 : ∀ x d, 0 ≤ α x d := fun x d ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hside : ∀ (c : S → D → ℝ) (b : S → ℝ),
          (∀ x, 0 ≤ b x) → (∀ x d, c x d ≤ b x) → (∑ x : S, b x ≤ Λ * W) →
          ∑ x : S, ∑ d : D, c x d * α x d ≤ Λ * W := fun c b hb0 hcb hsb ↦
        calc _ ≤ ∑ x : S, ∑ d : D, b x * α x d := Finset.sum_le_sum fun x _ ↦
              Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right (hcb x d) (hα0 x d)
          _ = ∑ x : S, b x * ∑ d : D, α x d :=
              Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ x : S, b x * 1 := Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (sum_coordSupport_le_one A.query (ψ x) (hψ_norm x)) (hb0 x)
          _ ≤ Λ * W := by simpa using hsb
      have hstep : ∀ x y : S,
          Γ x y * ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux A.query x.val (t + 1) U v₀)
              (evalOpAux A.query y.val (t + 1) U v₀)‖ ≤
            Γ x y * ‖(1 : ℂ) - @inner ℂ _ _ (ψ x) (ψ y)‖ +
              ∑ d : D, ((if x.val d ≠ y.val d then Γ x y * w x y d else 0) * α x d +
                (if x.val d ≠ y.val d then Γ x y / w x y d else 0) * α y d) := by
        intro x y
        by_cases hΓ0 : Γ x y = 0
        · simp [hΓ0]
        have hΓp : 0 < Γ x y := lt_of_le_of_ne (hΓ_nonneg x y) (Ne.symm hΓ0)
        rw [evalOpAux_succ, evalOpAux_succ]
        simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_map]
        have htri : ‖(1 : ℂ) - @inner ℂ _ _ (A.query.unitary x.val (ψ x))
              (A.query.unitary y.val (ψ y))‖ ≤
            ‖(1 : ℂ) - @inner ℂ _ _ (ψ x) (ψ y)‖ +
              ∑ d ∈ Finset.univ.filter (fun d : D ↦ x.val d ≠ y.val d),
                2 * Real.sqrt (α x d) * Real.sqrt (α y d) := by
          have hdec : (1 : ℂ) - @inner ℂ _ _ (A.query.unitary x.val (ψ x))
                (A.query.unitary y.val (ψ y)) =
              ((1 : ℂ) - @inner ℂ _ _ (ψ x) (ψ y)) -
                (@inner ℂ _ _ (A.query.unitary x.val (ψ x)) (A.query.unitary y.val (ψ y)) -
                  @inner ℂ _ _ (ψ x) (ψ y)) := by ring
          rw [hdec]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl
            (norm_inner_unitary_sub_le_sum_diff A.query x.val y.val (ψ x) (ψ y)))
        have hmul := mul_le_mul_of_nonneg_left htri hΓp.le
        rw [mul_add, Finset.mul_sum, Finset.sum_filter] at hmul
        refine hmul.trans (add_le_add le_rfl (Finset.sum_le_sum fun d _ ↦ ?_))
        by_cases hne : x.val d ≠ y.val d
        · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
          have ham := two_mul_sqrt_mul_sqrt_le (hα0 x d) (hα0 y d) (hw_pos x y d hΓp hne)
          calc Γ x y * (2 * Real.sqrt (α x d) * Real.sqrt (α y d))
              ≤ Γ x y * (w x y d * α x d + (w x y d)⁻¹ * α y d) :=
                mul_le_mul_of_nonneg_left ham hΓp.le
            _ = Γ x y * w x y d * α x d + Γ x y / w x y d * α y d := by
              rw [div_eq_mul_inv]; ring
        · simp [hne]
      have hL_bound : ∑ x : S, ∑ y : S, ∑ d : D,
          (if x.val d ≠ y.val d then Γ x y * w x y d else 0) * α x d ≤ Λ * W := by
        rw [show (∑ x : S, ∑ y : S, ∑ d : D,
              (if x.val d ≠ y.val d then Γ x y * w x y d else 0) * α x d) =
            ∑ x : S, ∑ d : D,
              (∑ y : S, if x.val d ≠ y.val d then Γ x y * w x y d else 0) * α x d by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]]
        exact hside _ bL hbL_nonneg hloadL hsumL
      have hR_bound : ∑ x : S, ∑ y : S, ∑ d : D,
          (if x.val d ≠ y.val d then Γ x y / w x y d else 0) * α y d ≤ Λ * W := by
        rw [show (∑ x : S, ∑ y : S, ∑ d : D,
              (if x.val d ≠ y.val d then Γ x y / w x y d else 0) * α y d) =
            ∑ y : S, ∑ d : D,
              (∑ x : S, if x.val d ≠ y.val d then Γ x y / w x y d else 0) * α y d by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]]
        exact hside _ bR hbR_nonneg hloadR hsumR
      have hsum_step : ∑ x : S, ∑ y : S, Γ x y *
            ‖(1 : ℂ) - @inner ℂ _ _ (evalOpAux A.query x.val (t + 1) U v₀)
              (evalOpAux A.query y.val (t + 1) U v₀)‖ ≤
          (∑ x : S, ∑ y : S, Γ x y * ‖(1 : ℂ) - @inner ℂ _ _ (ψ x) (ψ y)‖) +
            (∑ x : S, ∑ y : S, ∑ d : D,
                (if x.val d ≠ y.val d then Γ x y * w x y d else 0) * α x d) +
            (∑ x : S, ∑ y : S, ∑ d : D,
                (if x.val d ≠ y.val d then Γ x y / w x y d else 0) * α y d) :=
        (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hstep x y).trans_eq
          (by simp_rw [Finset.sum_add_distrib]; ring)
      have hcast : 2 * Λ * (t : ℝ) * W + Λ * W + Λ * W = 2 * Λ * ((t + 1 : ℕ) : ℝ) * W := by
        push_cast; ring
      linarith [hsum_step, ih U', hL_bound, hR_bound, hcast]
  have hlb : (1 - 2 * Real.sqrt (θ * (1 - θ))) * W ≤
      ∑ x : S, ∑ y : S, Γ x y *
        ‖(1 : ℂ) - @inner ℂ _ _ (A.finalState x.val) (A.finalState y.val)‖ := by
    rw [show (1 - 2 * Real.sqrt (θ * (1 - θ))) * W =
        ∑ x : S, ∑ y : S, Γ x y * (1 - 2 * Real.sqrt (θ * (1 - θ))) by
      simp [W, Finset.mul_sum, mul_comm]]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hΓ0 : Γ x y = 0
    · simp [hΓ0]
    have hne : f x ≠ f y := fun heq ↦ hΓ0 (hΓ_disj x y heq)
    have hinner := norm_inner_finalState_le_of_disjoint_prob A x.val y.val
      (Set.disjoint_singleton.mpr hne) hθ0 hθ (hprob x) (hprob y)
    have hsub := norm_sub_norm_le (1 : ℂ) (@inner ℂ _ _ (A.finalState x.val) (A.finalState y.val))
    simp only [norm_one] at hsub
    exact mul_le_mul_of_nonneg_left (by linarith) (hΓ_nonneg x y)
  have hcancel : 1 - 2 * Real.sqrt (θ * (1 - θ)) ≤ 2 * Λ * (A.numQueries : ℝ) :=
    le_of_mul_le_mul_right (hlb.trans (hprog A.numQueries A.unitaries)) hW_pos
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **General Weighted Quantum Adversary Theorem** (Høyer–Neerbek–Shi): for a nonnegative
adversary weight matrix `Γ` supported on pairs `(x, y)` with `f x ≠ f y` and positive balancing
weights `w x y d` whose left and right query loads are bounded by `Λ`, any bounded-error quantum
query algorithm with error `θ ∈ [0, 1/2)` requires at least
`(1 - 2 √(θ (1 - θ))) / (2 Λ)` queries. -/
theorem le_partialQueryComplexity_of_weightedAdversary {D R O : Type*}
    [Finite D] [Nonempty D] [Nonempty O] [DecidableEq R]
    {S : Set (D → R)} [Fintype S] {f : S → O} {θ Λ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hΛ : 0 < Λ)
    (Γ : S → S → ℝ) (w : S → S → D → ℝ)
    (hΓ_nonneg : ∀ x y : S, 0 ≤ Γ x y)
    (hΓ_disj : ∀ x y : S, f x = f y → Γ x y = 0)
    (hΓ_pos : ∃ x y : S, 0 < Γ x y)
    (hw_pos : ∀ (x y : S) (d : D), 0 < Γ x y → x.val d ≠ y.val d → 0 < w x y d)
    (hload_left : ∀ (x : S) (d : D),
      (∑ y : S, if x.val d ≠ y.val d then Γ x y * w x y d else 0) ≤ Λ * ∑ y : S, Γ x y)
    (hload_right : ∀ (y : S) (d : D),
      (∑ x : S, if x.val d ≠ y.val d then Γ x y / w x y d else 0) ≤ Λ * ∑ x : S, Γ x y) :
    (1 - 2 * Real.sqrt (θ * (1 - θ))) / (2 * Λ) ≤ (partialQueryComplexity θ S f : ℝ) := by
  let _ : Fintype D := Fintype.ofFinite D
  have _ : Finite S := Finite.of_fintype S
  rw [partialQueryComplexity_def]
  let T := {t : ℕ | ∃ A : QuantumAlgorithm D R O,
    (∀ x : S, 1 - θ ≤ A.prob x.val {f x}) ∧ A.numQueries ≤ t}
  rcases exists_alg_of_finite_set S f with ⟨A₀, _, hp₀⟩
  rcases Nat.sInf_mem (s := T) ⟨A₀.numQueries, A₀, fun x ↦ by linarith [hp₀ x], le_rfl⟩ with
    ⟨A, hprob, ht⟩
  have hbd := general_weighted_adversary_alg_bound hθ0 hθ hΛ Γ w
    (fun x ↦ Λ * ∑ y : S, Γ x y) (fun y ↦ Λ * ∑ x : S, Γ x y)
    hΓ_nonneg hΓ_disj hΓ_pos hw_pos
    (fun x ↦ mul_nonneg hΛ.le (Finset.sum_nonneg fun y _ ↦ hΓ_nonneg x y))
    (fun y ↦ mul_nonneg hΛ.le (Finset.sum_nonneg fun x _ ↦ hΓ_nonneg x y))
    hload_left hload_right (by simp [Finset.mul_sum]) (by rw [← Finset.mul_sum, Finset.sum_comm])
    A hprob
  exact hbd.trans (Nat.cast_le.mpr ht)

/-- **Symmetric Weighted Quantum Adversary Theorem** (Høyer–Neerbek–Shi): specialization of
`le_partialQueryComplexity_of_weightedAdversary` to symmetric `Γ` and reciprocal balancing weights
`w y x d = (w x y d)⁻¹`, requiring only the one-sided load bound `hload`. -/
theorem le_partialQueryComplexity_of_symmWeightedAdversary {D R O : Type*}
    [Finite D] [Nonempty D] [Nonempty O] [DecidableEq R]
    {S : Set (D → R)} [Fintype S] {f : S → O} {θ Λ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hΛ : 0 < Λ)
    (Γ : S → S → ℝ) (w : S → S → D → ℝ)
    (hΓ_nonneg : ∀ x y : S, 0 ≤ Γ x y)
    (hΓ_symm : ∀ x y : S, Γ x y = Γ y x)
    (hΓ_disj : ∀ x y : S, f x = f y → Γ x y = 0)
    (hΓ_pos : ∃ x y : S, 0 < Γ x y)
    (hw_pos : ∀ (x y : S) (d : D), 0 < Γ x y → x.val d ≠ y.val d → 0 < w x y d)
    (hw_symm : ∀ (x y : S) (d : D), 0 < Γ x y → x.val d ≠ y.val d → w y x d = (w x y d)⁻¹)
    (hload : ∀ (x : S) (d : D),
      (∑ y : S, if x.val d ≠ y.val d then Γ x y * w x y d else 0) ≤ Λ * ∑ y : S, Γ x y) :
    (1 - 2 * Real.sqrt (θ * (1 - θ))) / (2 * Λ) ≤ (partialQueryComplexity θ S f : ℝ) := by
  refine le_partialQueryComplexity_of_weightedAdversary hθ0 hθ hΛ Γ w
    hΓ_nonneg hΓ_disj hΓ_pos hw_pos hload fun y d ↦ ?_
  have hL : (∑ x : S, if x.val d ≠ y.val d then Γ x y / w x y d else 0) =
      ∑ x : S, if y.val d ≠ x.val d then Γ y x * w y x d else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hne : x.val d ≠ y.val d
    · simp only [ne_eq, hne, hne.symm, not_false_eq_true, ↓reduceIte]
      by_cases hΓ0 : Γ x y = 0
      · simp [hΓ0, ← hΓ_symm x y]
      have hΓp : 0 < Γ x y := lt_of_le_of_ne (hΓ_nonneg x y) (Ne.symm hΓ0)
      rw [hΓ_symm x y, hw_symm x y d hΓp hne, div_eq_mul_inv]
    · push Not at hne; simp [hne]
  rw [hL, Finset.sum_congr rfl fun x _ ↦ hΓ_symm x y]
  exact hload y d

/-- **Ambainis Bipartite Geometric-Mean Quantum Adversary Theorem**: given disjoint input subsets
`X, Y ⊆ S` with `f x ≠ f y` for `(x, y) ∈ X × Y` and a nonempty relation `Rel ⊆ X × Y` with
minimum left degree `m`, minimum right degree `m'`, and differing-coordinate degree product at
most `L ≥ 1`, every bounded-error quantum algorithm with error `θ ∈ [0, 1/2)` requires at least
`((1 - 2 √(θ (1 - θ))) / 2) * √(m * m' / L)` queries. -/
theorem le_partialQueryComplexity_of_bipartiteGeomAdversary {D R O : Type*}
    [Finite D] [Nonempty D] [Nonempty O] [DecidableEq R]
    {S : Set (D → R)} [Finite S] [DecidableEq S] {f : S → O} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (X Y : Finset S) (hXY : ∀ x ∈ X, ∀ y ∈ Y, f x ≠ f y)
    (Rel : Finset (S × S)) (hRel_ne : Rel.Nonempty)
    (hRel_sub : ∀ p ∈ Rel, p.1 ∈ X ∧ p.2 ∈ Y)
    {m m' L : ℕ} (hL : 1 ≤ L)
    (hm : ∀ x ∈ X, m ≤ (Y.filter fun y ↦ (x, y) ∈ Rel).card)
    (hm' : ∀ y ∈ Y, m' ≤ (X.filter fun x ↦ (x, y) ∈ Rel).card)
    (hprod : ∀ p ∈ Rel, ∀ d : D, p.1.val d ≠ p.2.val d →
      (Y.filter fun y ↦ (p.1, y) ∈ Rel ∧ p.1.val d ≠ y.val d).card *
        (X.filter fun x ↦ (x, p.2) ∈ Rel ∧ x.val d ≠ p.2.val d).card ≤ L) :
    (1 - 2 * Real.sqrt (θ * (1 - θ))) / 2 * Real.sqrt ((m * m' : ℝ) / (L : ℝ)) ≤
      (partialQueryComplexity θ S f : ℝ) := by
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Fintype S := Fintype.ofFinite S
  by_cases hm0 : m = 0 ∨ m' = 0
  · rcases hm0 with rfl | rfl <;> simp
  push Not at hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0.1)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0.2)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let Λ : ℝ := Real.sqrt ((L : ℝ) / ((m : ℝ) * (m' : ℝ)))
  have hΛ_pos : 0 < Λ := Real.sqrt_pos.mpr (div_pos hL_pos (mul_pos hm_pos hm'_pos))
  let Γ : S → S → ℝ := fun x y ↦ if (x, y) ∈ Rel then 1 else 0
  let degX (x : S) (d : D) : ℕ := (Y.filter fun y ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d).card
  let degY (y : S) (d : D) : ℕ := (X.filter fun x ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d).card
  let w : S → S → D → ℝ := fun x _ d ↦ Real.sqrt ((L : ℝ) * (m : ℝ) / (m' : ℝ)) / (degX x d : ℝ)
  let bL : S → ℝ := fun x ↦ if x ∈ X then Real.sqrt ((L : ℝ) * (m : ℝ) / (m' : ℝ)) else 0
  let bR : S → ℝ := fun y ↦ if y ∈ Y then Real.sqrt ((L : ℝ) * (m' : ℝ) / (m : ℝ)) else 0
  have hW_eq : ∑ x : S, ∑ y : S, Γ x y = (Rel.card : ℝ) := by
    rw [← Fintype.sum_prod_type']; simp [Γ]
  have hRel_eq : Rel = (X ×ˢ Y).filter (fun p ↦ p ∈ Rel) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h ↦ ⟨hRel_sub _ h, h⟩, fun h ↦ h.2⟩
  have hXcard : (X.card : ℝ) * (m : ℝ) ≤ (Rel.card : ℝ) := by
    have hle : ∑ _x ∈ X, m ≤ ∑ x ∈ X, (Y.filter fun y ↦ (x, y) ∈ Rel).card :=
      Finset.sum_le_sum fun x hx ↦ hm x hx
    have hsum : ∑ x ∈ X, (Y.filter fun y ↦ (x, y) ∈ Rel).card = Rel.card := by
      conv_rhs => rw [hRel_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_const, smul_eq_mul, hsum] at hle; exact_mod_cast hle
  have hYcard : (Y.card : ℝ) * (m' : ℝ) ≤ (Rel.card : ℝ) := by
    have hle : ∑ _y ∈ Y, m' ≤ ∑ y ∈ Y, (X.filter fun x ↦ (x, y) ∈ Rel).card :=
      Finset.sum_le_sum fun y hy ↦ hm' y hy
    have hsum : ∑ y ∈ Y, (X.filter fun x ↦ (x, y) ∈ Rel).card = Rel.card := by
      conv_rhs => rw [hRel_eq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_const, smul_eq_mul, hsum] at hle; exact_mod_cast hle
  rw [partialQueryComplexity_def]
  let T := {t : ℕ | ∃ A : QuantumAlgorithm D R O,
    (∀ x : S, 1 - θ ≤ A.prob x.val {f x}) ∧ A.numQueries ≤ t}
  rcases exists_alg_of_finite_set S f with ⟨A₀, _, hp₀⟩
  rcases Nat.sInf_mem (s := T) ⟨A₀.numQueries, A₀, fun x ↦ by linarith [hp₀ x], le_rfl⟩ with
    ⟨A, hprob, ht⟩
  have hbd := general_weighted_adversary_alg_bound hθ0 hθ hΛ_pos Γ w bL bR
    (fun x y ↦ by dsimp [Γ]; split_ifs <;> norm_num)
    (fun x y hfeq ↦ by
      dsimp [Γ]; split_ifs with hrel
      · exact absurd hfeq (hXY x (hRel_sub _ hrel).1 y (hRel_sub _ hrel).2)
      · rfl)
    (by rcases hRel_ne with ⟨⟨x, y⟩, hxy⟩; exact ⟨x, y, by simp [Γ, hxy]⟩)
    (fun x y d hΓp hne ↦ by
      have hrel : (x, y) ∈ Rel := by by_contra h; simp [Γ, h] at hΓp
      have hdeg_pos : 0 < degX x d :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(hRel_sub _ hrel).2, hrel, hne⟩⟩
      exact div_pos (Real.sqrt_pos.mpr (div_pos (mul_pos hL_pos hm_pos) hm'_pos))
        (Nat.cast_pos.mpr hdeg_pos))
    (fun x ↦ by dsimp [bL]; split_ifs <;> positivity)
    (fun y ↦ by dsimp [bR]; split_ifs <;> positivity)
    (fun x d ↦ by
      have hsum : (∑ y : S, if x.val d ≠ y.val d then Γ x y * w x y d else 0) =
          ∑ y ∈ Y.filter (fun y ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d),
            Real.sqrt ((L : ℝ) * (m : ℝ) / (m' : ℝ)) / (degX x d : ℝ) := by
        rw [Finset.sum_filter]
        refine (Finset.sum_subset (Finset.subset_univ Y) fun y _ hy ↦ ?_).symm.trans
          (Finset.sum_congr rfl fun y _ ↦ ?_)
        · have hnot : (x, y) ∉ Rel := fun hr ↦ hy (hRel_sub _ hr).2
          simp [Γ, hnot]
        · by_cases hr : (x, y) ∈ Rel <;> by_cases hne : x.val d ≠ y.val d <;> simp [Γ, w, hr, hne]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : degX x d = 0
      · simp only [degX] at h0; rw [h0]
        simp only [CharP.cast_eq_zero, zero_mul]; dsimp [bL]; split_ifs <;> positivity
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hx : x ∈ X := (hRel_sub _ (Finset.mem_filter.mp hy).2.1).1
        dsimp only [bL]; simp only [hx, ↓reduceIte]
        exact le_of_eq (mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)).ne'))
    (fun y d ↦ by
      have hsum : (∑ x : S, if x.val d ≠ y.val d then Γ x y / w x y d else 0) =
          ∑ x ∈ X.filter (fun x ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d), Γ x y / w x y d := by
        rw [Finset.sum_filter]
        refine (Finset.sum_subset (Finset.subset_univ X) fun x _ hx ↦ ?_).symm.trans
          (Finset.sum_congr rfl fun x _ ↦ ?_)
        · have hnot : (x, y) ∉ Rel := fun hr ↦ hx (hRel_sub _ hr).1
          simp [Γ, hnot]
        · by_cases hr : (x, y) ∈ Rel <;> by_cases hne : x.val d ≠ y.val d <;> simp [Γ, hr, hne]
      rw [hsum]
      have hstepR : ∀ x ∈ X.filter (fun x ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d),
          Γ x y / w x y d ≤ Real.sqrt ((L : ℝ) * (m' : ℝ) / (m : ℝ)) / (degY y d : ℝ) := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxX, hrel, hne⟩
        have hdegY_pos : (0 : ℝ) < (degY y d : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hrel, hne⟩⟩)
        have hpr : (degX x d : ℝ) * (degY y d : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast hprod (x, y) hrel d hne
        simp only [Γ, hrel, ↓reduceIte, w, one_div, inv_div]
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (div_pos (mul_pos hL_pos hm_pos) hm'_pos))
          hdegY_pos]
        have hsq : Real.sqrt ((L : ℝ) * (m' : ℝ) / (m : ℝ)) *
            Real.sqrt ((L : ℝ) * (m : ℝ) / (m' : ℝ)) = (L : ℝ) := by
          rw [← Real.sqrt_mul (by positivity),
            show ((L : ℝ) * (m' : ℝ) / (m : ℝ)) * ((L : ℝ) * (m : ℝ) / (m' : ℝ)) =
              (L : ℝ) ^ 2 by field_simp [hm_pos.ne', hm'_pos.ne'], Real.sqrt_sq hL_pos.le]
        linarith
      refine (Finset.sum_le_sum hstepR).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : degY y d = 0
      · simp only [degY] at h0; rw [h0]
        simp only [CharP.cast_eq_zero, zero_mul]; dsimp [bR]; split_ifs <;> positivity
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hy : y ∈ Y := (hRel_sub _ (Finset.mem_filter.mp hx).2.1).2
        dsimp only [bR]; simp only [hy, ↓reduceIte]
        exact le_of_eq (mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)).ne'))
    (by
      rw [hW_eq, show ∑ x : S, bL x = (X.card : ℝ) * Real.sqrt ((L : ℝ) * (m : ℝ) / (m' : ℝ))
          by simp [bL, Finset.sum_ite_mem],
        show Real.sqrt ((L : ℝ) * (m : ℝ) / (m' : ℝ)) = (m : ℝ) * Λ by
          rw [show (L : ℝ) * (m : ℝ) / (m' : ℝ) = (m : ℝ) ^ 2 * ((L : ℝ) / ((m : ℝ) * (m' : ℝ)))
              by field_simp [hm_pos.ne', hm'_pos.ne'],
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm_pos.le],
        ← mul_assoc, mul_comm Λ]
      exact mul_le_mul_of_nonneg_right hXcard hΛ_pos.le)
    (by
      rw [hW_eq, show ∑ y : S, bR y = (Y.card : ℝ) * Real.sqrt ((L : ℝ) * (m' : ℝ) / (m : ℝ))
          by simp [bR, Finset.sum_ite_mem],
        show Real.sqrt ((L : ℝ) * (m' : ℝ) / (m : ℝ)) = (m' : ℝ) * Λ by
          rw [show (L : ℝ) * (m' : ℝ) / (m : ℝ) = (m' : ℝ) ^ 2 * ((L : ℝ) / ((m : ℝ) * (m' : ℝ)))
              by field_simp [hm_pos.ne', hm'_pos.ne'],
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm'_pos.le],
        ← mul_assoc, mul_comm Λ]
      exact mul_le_mul_of_nonneg_right hYcard hΛ_pos.le)
    A hprob
  have hinv : (1 - 2 * Real.sqrt (θ * (1 - θ))) / 2 * Real.sqrt ((m * m' : ℝ) / (L : ℝ)) =
      (1 - 2 * Real.sqrt (θ * (1 - θ))) / (2 * Λ) := by
    rw [show Real.sqrt ((m * m' : ℝ) / (L : ℝ)) = Λ⁻¹ by rw [← Real.sqrt_inv, inv_div]]
    field_simp [hΛ_pos.ne']
  rw [hinv]; exact hbd.trans (Nat.cast_le.mpr ht)

/-- **Ambainis Unweighted Quantum Adversary Theorem** (Ambainis, *J. Comput. Syst. Sci.* 2002):
given `X, Y ⊆ S` with `f x ≠ f y` on `X × Y` and a nonempty relation `Rel ⊆ X × Y` with minimum
degrees `m, m'` and maximum differing-coordinate degrees `ℓ, ℓ'` (with `1 ≤ ℓ`, `1 ≤ ℓ'`),
`((1 - 2 √(θ (1 - θ))) / 2) * √(m * m' / (ℓ * ℓ')) ≤ partialQueryComplexity θ S f`. -/
theorem le_partialQueryComplexity_of_ambainisAdversary {D R O : Type*}
    [Finite D] [Nonempty D] [Nonempty O] [DecidableEq R]
    {S : Set (D → R)} [Finite S] [DecidableEq S] {f : S → O} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (X Y : Finset S) (hXY : ∀ x ∈ X, ∀ y ∈ Y, f x ≠ f y)
    (Rel : Finset (S × S)) (hRel_ne : Rel.Nonempty)
    (hRel_sub : ∀ p ∈ Rel, p.1 ∈ X ∧ p.2 ∈ Y)
    {m m' ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ')
    (hm : ∀ x ∈ X, m ≤ (Y.filter fun y ↦ (x, y) ∈ Rel).card)
    (hm' : ∀ y ∈ Y, m' ≤ (X.filter fun x ↦ (x, y) ∈ Rel).card)
    (hℓ_bd : ∀ x ∈ X, ∀ d : D, (Y.filter fun y ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d).card ≤ ℓ)
    (hℓ'_bd : ∀ y ∈ Y, ∀ d : D, (X.filter fun x ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d).card ≤ ℓ') :
    (1 - 2 * Real.sqrt (θ * (1 - θ))) / 2 * Real.sqrt ((m * m' : ℝ) / ((ℓ * ℓ' : ℕ) : ℝ)) ≤
      (partialQueryComplexity θ S f : ℝ) :=
  le_partialQueryComplexity_of_bipartiteGeomAdversary hθ0 hθ X Y hXY Rel hRel_ne hRel_sub
    (Nat.mul_pos hℓ hℓ') hm hm' fun p hp d _ ↦
      Nat.mul_le_mul (hℓ_bd p.1 (hRel_sub p hp).1 d) (hℓ'_bd p.2 (hRel_sub p hp).2 d)


/-- $n$-bit Boolean disjunction `boolOr n x = true` iff `∃ i : Fin n, x i = true`. -/
def boolOr (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true)

theorem boolOr_def (n : ℕ) (x : Fin n → Bool) :
    boolOr n x = decide (∃ i : Fin n, x i = true) := by rfl

@[simp, grind =]
theorem boolOr_eq_true_iff (n : ℕ) (x : Fin n → Bool) :
    boolOr n x = true ↔ ∃ i : Fin n, x i = true := by
  simp [boolOr]

/-- Optimal $\Omega(\sqrt{n})$ quantum query lower bound for $n$-bit Boolean disjunction via
Ambainis' unweighted adversary method (`le_partialQueryComplexity_of_ambainisAdversary`). -/
theorem quantum_or_lower_bound {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    (1 - 2 * Real.sqrt (θ * (1 - θ))) / 2 * Real.sqrt (n : ℝ) ≤
      (partialQueryComplexity θ (Set.univ : Set (Fin n → Bool)) (fun x ↦ boolOr n x.val) : ℝ) := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S : Set (Fin n → Bool) := Set.univ
  let z : S := ⟨fun _ ↦ false, trivial⟩
  let e (i : Fin n) : S := ⟨fun j ↦ decide (j = i), trivial⟩
  have he_inj : Function.Injective e := fun i j h ↦ by
    have := congrFun (congrArg Subtype.val h) i; simpa [e] using this
  let X : Finset S := {z}
  let Y : Finset S := Finset.univ.image e
  let Rel : Finset (S × S) := X ×ˢ Y
  have hY_card : Y.card = n := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
  have hadv := le_partialQueryComplexity_of_ambainisAdversary
    (D := Fin n) (R := Bool) (O := Bool) (S := S) (f := fun x ↦ boolOr n x.val)
    hθ0 hθ X Y
    (fun x hx y hy ↦ by
      rw [Finset.mem_singleton.mp hx]
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      have hz : boolOr n z.val = false := by simp [boolOr, z]
      have hei : boolOr n (e i).val = true := (boolOr_eq_true_iff n _).mpr ⟨i, by simp [e]⟩
      rw [hz, hei]; decide)
    Rel
    ⟨(z, e ⟨0, by omega⟩), Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    (fun p hp ↦ Finset.mem_product.mp hp)
    (m := n) (m' := 1) (ℓ := 1) (ℓ' := 1) le_rfl le_rfl
    (fun x hx ↦ by
      have : Y.filter (fun y ↦ (x, y) ∈ Rel) = Y :=
        Finset.filter_true_of_mem fun y hy ↦ Finset.mem_product.mpr ⟨hx, hy⟩
      rw [this, hY_card])
    (fun y hy ↦ by
      have : X.filter (fun x ↦ (x, y) ∈ Rel) = {z} := by ext x; simp [X, Rel, hy, eq_comm]
      rw [this]; simp)
    (fun x hx d ↦ by
      rw [Finset.mem_singleton.mp hx]
      have hsub : Y.filter (fun y ↦ (z, y) ∈ Rel ∧ z.val d ≠ y.val d) ⊆ {e d} := fun y hy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨hyY, _, hne⟩
        rcases Finset.mem_image.mp hyY with ⟨i, _, rfl⟩
        have hdi : d = i := by simpa [z, e] using hne
        simp [hdi]
      exact (Finset.card_le_card hsub).trans (by simp))
    (fun y _ d ↦ (Finset.card_filter_le X _).trans (by simp [X]))
  simpa [S] using hadv


/-- Sharpness witness at $n = 0$: $0$-bit disjunction is constant `false` and requires $0$ queries
on any nonempty ambient domain `D` (and trivially $0$ on `Fin 0 → Bool` when `θ = 0` via constant
simulation on `Fin 1`). -/
theorem partialQueryComplexity_boolOr_zero {D : Type*} [Nonempty D] {θ : ℝ} (hθ : 0 ≤ θ) :
    partialQueryComplexity θ (Set.univ : Set (D → Bool)) (fun _ ↦ boolOr 0 Fin.elim0) = 0 :=
  partialQueryComplexity_const hθ Set.univ (boolOr 0 Fin.elim0)

end QuantumQuery

end
