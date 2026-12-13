/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Fischer
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Basic.Real.Basic

/-!
# Edge Polynomials and the Spaces They Span

For an edge `e` of a graph on the vertex type `σ` (an element of `Sym2 σ`, with the fixed but
arbitrary orientation `(e.out.1, e.out.2)`) put `edgeDiff e = x_{e.out.1} - x_{e.out.2}` and
`edgeSum e = x_{e.out.1} + x_{e.out.2}`. The degree index of [Zhu2022, Lemma 1] is dropped from
`edgeW`, since the pairing with `edgeQ E` makes it unnecessary.

## Main definitions

* `edgeQ E`: the graph polynomial `∏_{e ∈ E} edgeDiff e`.
* `edgeH K`: the product `∏ₑ (edgeSum e) ^ K e` for `K : Sym2 σ →₀ ℕ`.
* `edgeW K`: the span of the `edgeH K'` with `K' ≤ K`.
* `IsSufficient E K`: some `F ∈ edgeW K` has `factorialPair F (edgeQ E) ≠ 0`.

## Main results

* `edgeW_mul_mem`: `edgeW K₁ * edgeW K₂ ⊆ edgeW (K₁ + K₂)`.
* `pderiv_mem_edgeW`: `edgeW K` is closed under every partial derivative.
* `exists_mem_edgeW_factorialPair_eq_monomial_mul`: multiplying the second argument of the pairing
  by a monomial can be absorbed into the first argument without leaving `edgeW K`.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 2
  (Lemma 1, Observation 2 and Lemma 10).
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {σ : Type*}

/-! ### 1. Edge Polynomials -/

/-- `edgeDiff e = x_a - x_b` for the fixed orientation `(a, b) = e.out` of the edge `e`. -/
@[expose] noncomputable def edgeDiff (e : Sym2 σ) : MvPolynomial σ ℝ :=
  X (Quot.out e).fst - X (Quot.out e).snd

/-- `edgeSum e = x_a + x_b` for the endpoints `a, b` of `e`. -/
@[expose] noncomputable def edgeSum (e : Sym2 σ) : MvPolynomial σ ℝ :=
  X (Quot.out e).fst + X (Quot.out e).snd

/-- Zhu's `Q_E = ∏_{e ∈ E} (x_a - x_b)`. -/
@[expose] noncomputable def edgeQ (E : Finset (Sym2 σ)) : MvPolynomial σ ℝ :=
  ∏ e ∈ E, edgeDiff e

/-- Zhu's `H^K = ∏ₑ (x_a + x_b)^{K e}`. -/
noncomputable def edgeH (K : Sym2 σ →₀ ℕ) : MvPolynomial σ ℝ :=
  K.prod fun e n ↦ edgeSum e ^ n

/-- Zhu's `W^K = span {H^{K'} : K' ≤ K}`. -/
@[expose] noncomputable def edgeW (K : Sym2 σ →₀ ℕ) : Submodule ℝ (MvPolynomial σ ℝ) :=
  Submodule.span ℝ {f | ∃ K' ≤ K, f = edgeH K'}

/-- `K` is *sufficient* for the edge set `E`: some `F ∈ W^K` pairs nontrivially with `Q_E`. -/
@[expose] def IsSufficient (E : Finset (Sym2 σ)) (K : Sym2 σ →₀ ℕ) : Prop :=
  ∃ F ∈ edgeW K, factorialPair F (edgeQ E) ≠ 0

theorem edgeH_def (K : Sym2 σ →₀ ℕ) : edgeH K = K.prod fun e n ↦ edgeSum e ^ n := by
  rfl

@[simp]
theorem edgeH_zero : edgeH (0 : Sym2 σ →₀ ℕ) = 1 := Finsupp.prod_zero_index

theorem edgeH_add (K₁ K₂ : Sym2 σ →₀ ℕ) : edgeH (K₁ + K₂) = edgeH K₁ * edgeH K₂ :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

@[simp]
theorem edgeH_single (e : Sym2 σ) (n : ℕ) : edgeH (Finsupp.single e n) = edgeSum e ^ n :=
  Finsupp.prod_single_index (pow_zero _)

@[simp]
theorem edgeQ_empty : edgeQ (∅ : Finset (Sym2 σ)) = 1 := Finset.prod_empty

theorem edgeQ_insert [DecidableEq σ] {e : Sym2 σ} {E : Finset (Sym2 σ)} (he : e ∉ E) :
    edgeQ (insert e E) = edgeDiff e * edgeQ E := prod_insert he

theorem edgeQ_union [DecidableEq σ] {E₁ E₂ : Finset (Sym2 σ)} (h : Disjoint E₁ E₂) :
    edgeQ (E₁ ∪ E₂) = edgeQ E₁ * edgeQ E₂ := prod_union h

/-! ### 2. The Spaces `W^K` -/

theorem edgeH_mem_edgeW {K' K : Sym2 σ →₀ ℕ} (h : K' ≤ K) : edgeH K' ∈ edgeW K :=
  Submodule.subset_span ⟨K', h, rfl⟩

@[gcongr]
theorem edgeW_mono {K₁ K₂ : Sym2 σ →₀ ℕ} (h : K₁ ≤ K₂) : edgeW K₁ ≤ edgeW K₂ :=
  Submodule.span_mono fun _ ⟨K', hK', hf⟩ ↦ ⟨K', hK'.trans h, hf⟩

theorem IsSufficient.mono {E : Finset (Sym2 σ)} {K K' : Sym2 σ →₀ ℕ}
    (h : IsSufficient E K) (hK : K ≤ K') : IsSufficient E K' :=
  let ⟨F, hF, hne⟩ := h
  ⟨F, edgeW_mono hK hF, hne⟩

theorem one_mem_edgeW (K : Sym2 σ →₀ ℕ) : (1 : MvPolynomial σ ℝ) ∈ edgeW K := by
  simpa [edgeH_zero] using edgeH_mem_edgeW (K' := 0) (K := K) zero_le

theorem edgeSum_pow_mem_edgeW (e : Sym2 σ) (n : ℕ) :
    edgeSum e ^ n ∈ edgeW (Finsupp.single e n) := by
  rw [← edgeH_single]
  exact edgeH_mem_edgeW le_rfl

/-- [Zhu2022, Observation 2]: `W^{K₁} · W^{K₂} ⊆ W^{K₁ + K₂}`. -/
theorem edgeW_mul_mem {K₁ K₂ : Sym2 σ →₀ ℕ} {f g : MvPolynomial σ ℝ} (hf : f ∈ edgeW K₁)
    (hg : g ∈ edgeW K₂) : f * g ∈ edgeW (K₁ + K₂) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨K', hK', rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨K'', hK'', rfl⟩ := hb
      rw [← edgeH_add]
      exact edgeH_mem_edgeW (add_le_add hK' hK'')

private theorem edgeW_mul_mem' {K₁ K₂ K : Sym2 σ →₀ ℕ} {f g : MvPolynomial σ ℝ} (hf : f ∈ edgeW K₁)
    (hg : g ∈ edgeW K₂) (h : K₁ + K₂ ≤ K) : f * g ∈ edgeW K :=
  edgeW_mono h (edgeW_mul_mem hf hg)

theorem prod_mem_edgeW {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (K : ι → Sym2 σ →₀ ℕ) (h : ∀ i ∈ s, f i ∈ edgeW (K i)) :
    ∏ i ∈ s, f i ∈ edgeW (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_edgeW 0
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact edgeW_mul_mem (h a (mem_insert_self a s))
      (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-! ### 3. Closure under Partial Derivatives -/

private theorem pderiv_X_mul_mem {K : Sym2 σ →₀ ℕ} (v w : σ) {g : MvPolynomial σ ℝ}
    (hg : g ∈ edgeW K) : pderiv v (X w) * g ∈ edgeW K := by
  classical
  rw [pderiv_X]
  by_cases h : v = w
  · subst h; simpa using hg
  · rw [Pi.single_eq_of_ne' h, zero_mul]; exact zero_mem _

private theorem pderiv_edgeSum_mul_mem {K : Sym2 σ →₀ ℕ} (v : σ) (e : Sym2 σ)
    {g : MvPolynomial σ ℝ} (hg : g ∈ edgeW K) : pderiv v (edgeSum e) * g ∈ edgeW K := by
  rw [edgeSum, map_add, add_mul]
  exact add_mem (pderiv_X_mul_mem _ _ hg) (pderiv_X_mul_mem _ _ hg)

theorem pderiv_edgeH_mem (v : σ) (K : Sym2 σ →₀ ℕ) : pderiv v (edgeH K) ∈ edgeW K := by
  classical
  induction K using Finsupp.induction with
  | zero => rw [edgeH_zero, Derivation.map_one_eq_zero]; exact zero_mem _
  | single_add e n K _ _ ih =>
    rw [edgeH_add, edgeH_single, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem ?_ ?_
    · exact edgeW_mul_mem (edgeSum_pow_mem_edgeW e n) ih
    · rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
      have hK : edgeH K ∈ edgeW K := edgeH_mem_edgeW le_rfl
      have h1 : edgeSum e ^ (n - 1) * edgeH K ∈ edgeW (Finsupp.single e n + K) :=
        edgeW_mul_mem' (edgeSum_pow_mem_edgeW e (n - 1)) hK (by gcongr; exact Nat.sub_le n 1)
      have := pderiv_edgeSum_mul_mem v e h1
      have e₁ : edgeH K * ((n : MvPolynomial σ ℝ) * (edgeSum e ^ (n - 1) * pderiv v (edgeSum e)))
          = (n : ℝ) • (pderiv v (edgeSum e) * (edgeSum e ^ (n - 1) * edgeH K)) := by
        rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_eq_natCast]; ring
      rw [e₁]
      exact Submodule.smul_mem _ _ this

/-- `W^K` is closed under every partial derivative. -/
theorem pderiv_mem_edgeW (v : σ) {K : Sym2 σ →₀ ℕ} {f : MvPolynomial σ ℝ} (hf : f ∈ edgeW K) :
    pderiv v f ∈ edgeW K := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨K', hK', rfl⟩ := ha
    exact edgeW_mono hK' (pderiv_edgeH_mem v K')

/-- Multiplying the second argument of the pairing by a monomial can be absorbed into the first
argument without leaving `W^K`. This replaces [Zhu2022, Lemma 10]. -/
theorem exists_mem_edgeW_factorialPair_eq_monomial_mul {K : Sym2 σ →₀ ℕ}
    (m : σ →₀ ℕ) {F : MvPolynomial σ ℝ} (hF : F ∈ edgeW K) :
    ∃ F' ∈ edgeW K, ∀ g, factorialPair F' g = factorialPair F (monomial m 1 * g) := by
  classical
  induction m using Finsupp.induction generalizing F with
  | zero => exact ⟨F, hF, fun g ↦ by simp⟩
  | single_add a n m _ _ ih =>
    have hiter : ∀ k : ℕ, ∀ G ∈ edgeW K, ∃ G' ∈ edgeW K,
        ∀ g, factorialPair G' g = factorialPair G (X a ^ k * g) := by
      intro k
      induction k with
      | zero => exact fun G hG ↦ ⟨G, hG, fun g ↦ by simp⟩
      | succ k ihk =>
        intro G hG
        obtain ⟨G', hG', hG'eq⟩ := ihk (pderiv a G) (pderiv_mem_edgeW a hG)
        refine ⟨G', hG', fun g ↦ ?_⟩
        rw [hG'eq, factorialPair_pderiv_left]
        congr 1
        ring
    obtain ⟨G, hG, hGeq⟩ := hiter n F hF
    obtain ⟨G', hG', hG'eq⟩ := ih hG
    refine ⟨G', hG', fun g ↦ ?_⟩
    rw [hG'eq, hGeq, monomial_single_add, mul_assoc]

end PaperLib.ZhuOneFive
