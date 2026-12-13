/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.EdgeSpan
public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.GramNonsingular
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Degree

/-!
# Sufficiency From Four Blocks of Edges

Split an edge set `E` into four parts. The edges of `E₁` live on a set `A` of vertices, the edges
of `E₂` are vertex-disjoint and live on a set `B`, the edges of `E₃` have exactly one end in a
finite set `J`, and the edges of `E₄` have both ends in `J`; the sets `A`, `B`, `J` are pairwise
disjoint. Suppose

- `F₁ ∈ edgeW K₁` uses only the variables of `A` and `factorialPair F₁ (edgeQ E₁) ≠ 0`;
- each `e ∈ E₂` comes with an end `iE e ∈ e` and a vertex `jE e ∈ J` (so that `s(iE e, jE e)`
  is the covering edge of `e`);
- `φ ∈ edgeW K₃` for the polynomial `φ = zhuPhi P u v tp tm` on vertices
  of `J`, where `u p ≠ v p` for every `p ∈ P` and the partner `ψ` dominates the monomial
  `∏_{e ∈ E₃} x_{J-end of e}`;
- for each `e ∈ E₄` and each end `w` of `e`, `x_w ∈ edgeW (K₄ e)`;
- no edge of `E₂` or `E₄` is a loop.

Then `K₁ + K₂ + K₃ + ∑_{e ∈ E₄} K₄ e` is sufficient for `E`, where `K₂` counts the covering edges
`s(iE e, jE e)`. The degree conditions of [Zhu2022, Lemma 2] are absorbed by the adjointness of
the pairing: we pair with `x ^ m * edgeQ E` for a monomial `x ^ m` in the variables of `J`, and then
move `x ^ m` to the other side.

## Main results

* `factorialPair_prod_prod_of_supported`: the pairing is multiplicative over factors that live on
  pairwise disjoint blocks of variables.
* `isSufficient_of_blocks`: the sufficiency statement above.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Lemma 2 (the
  Key Lemma), whose algebraic core this file proves.
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {σ ι : Type*}

/-! ### 1. Supports and Products over Disjoint Blocks -/

theorem edgeDiff_mem_supported {S : Set σ} {e : Sym2 σ} (h : ∀ w ∈ e, w ∈ S) :
    edgeDiff e ∈ supported ℝ S :=
  sub_mem (X_mem_supported.mpr (h _ (Sym2.out_fst_mem e)))
    (X_mem_supported.mpr (h _ (Sym2.out_snd_mem e)))

theorem edgeQ_mem_supported {S : Set σ} {E : Finset (Sym2 σ)} (h : ∀ e ∈ E, ∀ w ∈ e, w ∈ S) :
    edgeQ E ∈ supported ℝ S :=
  Subalgebra.prod_mem _ fun e he ↦ edgeDiff_mem_supported (h e he)

theorem zhuPhi_mem_supported {S : Set σ} {P : Finset ι} {u v : ι → σ} (tp tm : ι → ℕ)
    (hu : ∀ p ∈ P, u p ∈ S) (hv : ∀ p ∈ P, v p ∈ S) :
    zhuPhi P u v tp tm ∈ supported ℝ S :=
  Subalgebra.prod_mem _ fun p hp ↦ mul_mem
    (pow_mem (sub_mem (X_mem_supported.mpr (hu p hp)) (X_mem_supported.mpr (hv p hp))) _)
    (pow_mem (add_mem (X_mem_supported.mpr (hu p hp)) (X_mem_supported.mpr (hv p hp))) _)

theorem zhuPsi_mem_supported {S : Set σ} {P : Finset ι} {u v : ι → σ} (tp tm : ι → ℕ)
    (hu : ∀ p ∈ P, u p ∈ S) (hv : ∀ p ∈ P, v p ∈ S) :
    zhuPsi P u v tp tm ∈ supported ℝ S :=
  Subalgebra.prod_mem _ fun p hp ↦
    pow_mem (mul_mem (X_mem_supported.mpr (hu p hp)) (X_mem_supported.mpr (hv p hp))) _

@[simp]
theorem factorialPair_one_one : factorialPair (1 : MvPolynomial σ ℝ) 1 = 1 := by
  classical
  rw [one_def, factorialPair_monomial_monomial]
  simp

/-- The pairing is multiplicative over factors that live on pairwise disjoint blocks. -/
theorem factorialPair_prod_prod_of_supported (s : Finset ι) (f g : ι → MvPolynomial σ ℝ)
    (A : ι → Set σ) (hA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j))
    (hf : ∀ i ∈ s, f i ∈ supported ℝ (A i)) (hg : ∀ i ∈ s, g i ∈ supported ℝ (A i)) :
    factorialPair (∏ i ∈ s, f i) (∏ i ∈ s, g i) = ∏ i ∈ s, factorialPair (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factorialPair_one_one]
  | insert a s ha ih =>
    have hsub : ∀ i ∈ s, A i ⊆ (A a)ᶜ := fun i hi x hx ↦
      Set.disjoint_left.mp (hA i (mem_insert_of_mem hi) a (mem_insert_self a s)
        (by rintro rfl; exact ha hi)) hx
    rw [prod_insert ha, prod_insert ha, prod_insert ha,
      factorialPair_mul_mul_of_supported (A := A a) (hf a (mem_insert_self a s))
        (hg a (mem_insert_self a s))
        (Subalgebra.prod_mem _ fun i hi ↦ supported_mono (hsub i hi) (hf i (mem_insert_of_mem hi)))
        (Subalgebra.prod_mem _ fun i hi ↦ supported_mono (hsub i hi) (hg i (mem_insert_of_mem hi))),
      ih (fun i hi j hj ↦ hA i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
        (fun i hi ↦ hf i (mem_insert_of_mem hi)) fun i hi ↦ hg i (mem_insert_of_mem hi)]

private theorem factorialPair_X_X [DecidableEq σ] (a b : σ) :
    factorialPair (X a : MvPolynomial σ ℝ) (X b) = if a = b then 1 else 0 := by
  rw [X, X, factorialPair_monomial_monomial]
  by_cases h : a = b
  · subst h; simp
  · simp [Finsupp.single_left_inj one_ne_zero, h]

/-- `⟨x_a, Q_{\{a, b\}}⟩ = ± 1` for an edge `{a, b}` with `a ≠ b`. -/
private theorem factorialPair_X_edgeDiff_ne_zero {a : σ} {e : Sym2 σ} (ha : a ∈ e)
    (he : ¬ e.IsDiag) :
    factorialPair (X a) (edgeDiff e) ≠ 0 := by
  classical
  obtain ⟨o, rfl⟩ := Sym2.mem_iff_exists.mp ha
  have hne : a ≠ o := by rwa [Sym2.mk_isDiag_iff] at he
  rcases edgeDiff_mk a o with h | h <;> rw [h]
  · simp [factorialPair_sub_right, factorialPair_X_X, hne]
  · simp [factorialPair_sub_right, factorialPair_X_X, hne]

/-! ### 2. The Core Computation -/

private theorem edges_disjoint {S T : Finset (Sym2 σ)} (p : σ → Prop) (hS : ∀ e ∈ S, ∀ w ∈ e, p w)
    (hT : ∀ e ∈ T, ∃ w ∈ e, ¬ p w) : Disjoint S T :=
  Finset.disjoint_left.mpr fun e heS heT ↦ by
    obtain ⟨w, hw, hpw⟩ := hT e heT
    exact hpw (hS e heS w hw)

private theorem exists_not_of_forall {S : Finset (Sym2 σ)} (p : σ → Prop)
    (h : ∀ e ∈ S, ∀ w ∈ e, ¬ p w) : ∀ e ∈ S, ∃ w ∈ e, ¬ p w :=
  fun e he ↦ ⟨_, Sym2.out_fst_mem e, h e he _ (Sym2.out_fst_mem e)⟩

/-- The four edge blocks of `isSufficient_of_blocks` are pairwise disjoint, so their `Q`
polynomials multiply. -/
private theorem edgeQ_union_blocks [DecidableEq σ] {J : Finset σ} {A B : Set σ}
    (hAJ : ∀ w ∈ J, w ∉ A) (hBJ : ∀ w ∈ J, w ∉ B) (hAB : Disjoint A B)
    {E₁ E₂ E₃ E₄ : Finset (Sym2 σ)} (hE₁ : ∀ e ∈ E₁, ∀ w ∈ e, w ∈ A)
    (hE₂ : ∀ e ∈ E₂, ∀ w ∈ e, w ∈ B) (jt : Sym2 σ → σ)
    (hE₃ : ∀ e ∈ E₃, jt e ∈ J ∧ ∃ o ∉ J, e = s(jt e, o)) (hE₄ : ∀ e ∈ E₄, ∀ w ∈ e, w ∈ J) :
    edgeQ (E₁ ∪ E₂ ∪ E₃ ∪ E₄) = edgeQ E₁ * edgeQ E₂ * edgeQ E₃ * edgeQ E₄ := by
  have hE₃' : ∀ e ∈ E₃, ∃ w ∈ e, w ∈ J := fun e he ↦ by
    obtain ⟨hj, o, ho, he'⟩ := hE₃ e he
    exact ⟨jt e, by nth_rw 1 [he']; exact Sym2.mem_mk_left _ _, hj⟩
  have hE₃'' : ∀ e ∈ E₃, ∃ w ∈ e, w ∉ J := fun e he ↦ by
    obtain ⟨hj, o, ho, he'⟩ := hE₃ e he
    exact ⟨o, by rw [he']; exact Sym2.mem_mk_right _ _, ho⟩
  have hA' : ∀ e ∈ E₁, ∀ w ∈ e, w ∉ J := fun e he w hw hwJ ↦ hAJ w hwJ (hE₁ e he w hw)
  have hB' : ∀ e ∈ E₂, ∀ w ∈ e, w ∉ J := fun e he w hw hwJ ↦ hBJ w hwJ (hE₂ e he w hw)
  have d12 : Disjoint E₁ E₂ := edges_disjoint (· ∈ A) hE₁ fun e he ↦
    ⟨_, Sym2.out_fst_mem e, Set.disjoint_right.mp hAB (hE₂ e he _ (Sym2.out_fst_mem e))⟩
  have d13 : Disjoint E₁ E₃ := edges_disjoint (· ∉ J) hA' fun e he ↦ by simpa using hE₃' e he
  have d23 : Disjoint E₂ E₃ := edges_disjoint (· ∉ J) hB' fun e he ↦ by simpa using hE₃' e he
  have d14 : Disjoint E₁ E₄ := edges_disjoint (· ∉ J) hA'
    (exists_not_of_forall _ fun e he w hw h ↦ h (hE₄ e he w hw))
  have d24 : Disjoint E₂ E₄ := edges_disjoint (· ∉ J) hB'
    (exists_not_of_forall _ fun e he w hw h ↦ h (hE₄ e he w hw))
  have d34 : Disjoint E₃ E₄ := (edges_disjoint (· ∈ J) hE₄ hE₃'').symm
  rw [edgeQ_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩),
    edgeQ_union (disjoint_union_left.mpr ⟨d13, d23⟩), edgeQ_union d12]

/-- For edges `e = {jt e, o}` with `jt e ∈ J` and `o ∉ J`, `Q_{E₃} = c ∏ₑ x_{jt e} + R` with
`c ≠ 0` and `R` of `J`-degree less than `|E₃|`. -/
private theorem exists_edgeQ_eq_C_mul_prod_add {J : Finset σ} {E₃ : Finset (Sym2 σ)}
    (jt : Sym2 σ → σ) (hE₃ : ∀ e ∈ E₃, jt e ∈ J ∧ ∃ o ∉ J, e = s(jt e, o)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ R, JDegLT J E₃.card R ∧ edgeQ E₃ = C c * ∏ e ∈ E₃, X (jt e) + R := by
  classical
  set s₃ : Sym2 σ → ℝ := fun e ↦ if (Quot.out e).fst ∈ J then 1 else -1 with hs₃
  have hQ₃split : ∀ e ∈ E₃, edgeDiff e = C (s₃ e) * X (jt e) + (edgeDiff e - C (s₃ e) * X (jt e))
    := fun e _ ↦ by ring
  have ha₃ : ∀ e ∈ E₃, JDegLE J 1 (C (s₃ e) * X (jt e)) := fun e _ ↦ by
    rw [← smul_eq_C_mul]; exact (jDegLE_X _).smul _
  have hb₃ : ∀ e ∈ E₃, JDegLE J 0 (edgeDiff e - C (s₃ e) * X (jt e)) := by
    intro e he
    obtain ⟨hj, o, ho, he'⟩ := hE₃ e he
    have hout : s((Quot.out e).fst, (Quot.out e).snd) = s(jt e, o) :=
      (Sym2.mk_fst_out_snd_out e).trans he'
    rw [Sym2.eq_iff] at hout
    have key : edgeDiff e - C (s₃ e) * X (jt e) = C (-(s₃ e)) * X o := by
      simp only [hs₃, edgeDiff]
      rcases hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]; simp [hj]
      · rw [h₁, h₂]; simp [ho]
    rw [key, ← smul_eq_C_mul]
    exact (jDegLE_X_of_notMem ho).smul _
  obtain ⟨R₃, lR₃, hR₃⟩ := exists_prod_add_eq_of_jDegLE (J := J) E₃ _ _ ha₃ hb₃
  refine ⟨∏ e ∈ E₃, s₃ e, prod_ne_zero_iff.mpr fun e _ ↦ ?_, R₃, lR₃, ?_⟩
  · simp only [hs₃]; split_ifs <;> norm_num
  · rw [map_prod, ← prod_mul_distrib, ← hR₃]
    exact prod_congr rfl fun e he ↦ hQ₃split e he

/-- The `J`-degree of `φ` is at least `|Ψ|_J`, the `J`-degree of the exponent of `ψ`. -/
private theorem jDegGE_zhuPhi {J : Finset σ} {P : Finset ι} {u v : ι → σ} (tp tm : ι → ℕ)
    (hu : ∀ p ∈ P, u p ∈ J) (hv : ∀ p ∈ P, v p ∈ J) :
    JDegGE J (jdeg J (zhuPsiExp P u v tp tm)) (zhuPhi P u v tp tm) := by
  have jΨ : jdeg J (zhuPsiExp P u v tp tm) = ∑ p ∈ P, (tp p + tm p) * 2 := by
    rw [zhuPsiExp, jdeg_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [jdeg_nsmul, jdeg_add, jdeg_single_of_mem (hu p hp), jdeg_single_of_mem (hv p hp)]
  rw [jΨ]
  refine (jDegGE_prod (J := J) P _ (fun p ↦ 2 * tp p * 1 + 2 * tm p * 1) fun p hp ↦
    ((jDegGE_X_sub_X (hu p hp) (hv p hp)).pow _).mul ((jDegGE_X_add_smul_X (hu p hp) (hv p hp)
      (1 : ℝ)).pow _ |> fun h ↦ by simpa using h)).mono (le_of_eq ?_)
  refine sum_congr rfl fun p _ ↦ ?_
  ring

/-- A sum of single exponents at points of `J`, one per edge, has `J`-degree `|E|`. -/
private theorem jdeg_sum_single {J : Finset σ} {E : Finset (Sym2 σ)} {f : Sym2 σ → σ}
    (h : ∀ e ∈ E, f e ∈ J) : jdeg J (∑ e ∈ E, Finsupp.single (f e) 1) = E.card := by
  rw [jdeg_sum, card_eq_sum_ones]
  exact sum_congr rfl fun e he ↦ jdeg_single_of_mem (h e he) 1

/-- The graph polynomial `edgeQ E` has `J`-degree at most `|E|`, at most one per factor. -/
private theorem jDegLE_edgeQ (J : Finset σ) (E : Finset (Sym2 σ)) : JDegLE J E.card (edgeQ E) := by
  have h : JDegLE J E.card (∏ e ∈ E, edgeDiff e) := by
    simpa using jDegLE_prod (J := J) E edgeDiff (fun _ ↦ 1) fun e _ ↦ jDegLE_edgeDiff e
  exact h

/-- `x^{ψ_E} x^m = ψ` when the exponents add up to `Ψ`. -/
private theorem prod_X_mul_monomial_eq_zhuPsi {P : Finset ι} {u v : ι → σ} {tp tm : ι → ℕ}
    (jt : Sym2 σ → σ) {E : Finset (Sym2 σ)} {m : σ →₀ ℕ}
    (hm : ∑ e ∈ E, Finsupp.single (jt e) 1 + m = zhuPsiExp P u v tp tm) :
    (∏ e ∈ E, X (jt e)) * monomial m (1 : ℝ) = zhuPsi P u v tp tm := by
  rw [zhuPsi_eq_monomial, ← hm, show (monomial (∑ e ∈ E, Finsupp.single (jt e) 1 + m)) (1 : ℝ) =
      monomial (∑ e ∈ E, Finsupp.single (jt e) 1) 1 * monomial m 1 by
    rw [monomial_mul_monomial, mul_one]]
  congr 1
  rw [monomial_sum_one]; rfl

/-- Pairing `∏ₑ x_{i e}` with `∏ₑ (x_{e.out.1} - x_{e.out.2})` over vertex-disjoint edges, with
`i e ∈ e`, gives a nonzero number. -/
private theorem factorialPair_prod_X_prod_edgeDiff_ne_zero {E : Finset (Sym2 σ)} (iE : Sym2 σ → σ)
    (hEd : ∀ e ∈ E, ¬ e.IsDiag) (hEdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ w ∈ e, w ∉ f)
    (hiE : ∀ e ∈ E, iE e ∈ e) :
    factorialPair (∏ e ∈ E, X (iE e)) (∏ e ∈ E, edgeDiff e) ≠ 0 := by
  rw [factorialPair_prod_prod_of_supported (A := fun e ↦ {w | w ∈ e})]
  · exact prod_ne_zero_iff.mpr fun e he ↦ factorialPair_X_edgeDiff_ne_zero (hiE e he) (hEd e he)
  · intro e he f hf hef
    exact Set.disjoint_left.mpr fun x hx hxf ↦ hEdisj e he f hf hef x hx hxf
  · exact fun e he ↦ X_mem_supported.mpr (hiE e he)
  · exact fun e _ ↦ edgeDiff_mem_supported fun x hx ↦ hx

/-- Algebraic core of [Zhu2022, Lemma 2]. See the module docstring for the hypotheses. -/
theorem isSufficient_of_blocks [DecidableEq σ] {J : Finset σ} {A B : Set σ}
    (hAJ : ∀ w ∈ J, w ∉ A) (hBJ : ∀ w ∈ J, w ∉ B) (hAB : Disjoint A B)
    {E₁ E₂ E₃ E₄ : Finset (Sym2 σ)}
    -- block `A`
    {K₁ : Sym2 σ →₀ ℕ} {F₁ : MvPolynomial σ ℝ} (hF₁ : F₁ ∈ edgeW K₁)
    (hF₁A : F₁ ∈ supported ℝ A) (hF₁Q : factorialPair F₁ (edgeQ E₁) ≠ 0)
    (hE₁ : ∀ e ∈ E₁, ∀ w ∈ e, w ∈ A)
    -- block `B`: isolated edges and their covering edges
    (iE jE : Sym2 σ → σ) (hE₂ : ∀ e ∈ E₂, ∀ w ∈ e, w ∈ B) (hE₂d : ∀ e ∈ E₂, ¬ e.IsDiag)
    (hE₂disj : ∀ e ∈ E₂, ∀ f ∈ E₂, e ≠ f → ∀ w ∈ e, w ∉ f)
    (hiE : ∀ e ∈ E₂, iE e ∈ e) (hjE : ∀ e ∈ E₂, jE e ∈ J)
    -- edges with one end in `J`
    (jt : Sym2 σ → σ) (hE₃ : ∀ e ∈ E₃, jt e ∈ J ∧ ∃ o ∉ J, e = s(jt e, o))
    -- edges inside `J`
    (hE₄ : ∀ e ∈ E₄, ∀ w ∈ e, w ∈ J) (hE₄d : ∀ e ∈ E₄, ¬ e.IsDiag)
    (K₄ : Sym2 σ → Sym2 σ →₀ ℕ) (hK₄ : ∀ e ∈ E₄, ∀ w ∈ e, X w ∈ edgeW (K₄ e))
    -- the paths: Zhu's `φ`
    {P : Finset ι} {u v : ι → σ} {tp tm : ι → ℕ} (hu : ∀ p ∈ P, u p ∈ J)
    (hv : ∀ p ∈ P, v p ∈ J) (huv : ∀ p ∈ P, u p ≠ v p) {K₃ : Sym2 σ →₀ ℕ}
    (hF₃ : zhuPhi P u v tp tm ∈ edgeW K₃)
    (hψ : ∑ e ∈ E₃, Finsupp.single (jt e) 1 ≤ zhuPsiExp P u v tp tm) :
    IsSufficient (E₁ ∪ E₂ ∪ E₃ ∪ E₄)
      (K₁ + ∑ e ∈ E₂, Finsupp.single s(iE e, jE e) 1 + K₃ + ∑ e ∈ E₄, K₄ e) := by
  classical
  -- Split `Q₃ = c₃ ∏ₑ x_{jt e} + R₃` with `R₃` of smaller `J`-degree.
  obtain ⟨c₃, hc₃, R₃, lR₃, hQ₃'⟩ := exists_edgeQ_eq_C_mul_prod_add jt hE₃
  -- Notation.
  set Ψ := zhuPsiExp P u v tp tm
  set ψe : σ →₀ ℕ := ∑ e ∈ E₃, Finsupp.single (jt e) 1
  set m : σ →₀ ℕ := Ψ - ψe with hm
  have hmψ : ψe + m = Ψ := by rw [hm, add_tsub_cancel_of_le hψ]
  set Q₁ := edgeQ E₁
  set Q₂ := edgeQ E₂
  set Q₃ := edgeQ E₃
  set Q₄ := edgeQ E₄
  set X₂ : MvPolynomial σ ℝ := ∏ e ∈ E₂, X (iE e) with hX₂
  set F₂ : MvPolynomial σ ℝ := ∏ e ∈ E₂, edgeSum s(iE e, jE e) with hF₂
  set φ := zhuPhi P u v tp tm
  -- [Zhu2022, Lemma 11] gives the monomial `x^L` of `Q_{E₄}`.
  have hQ₄ : Q₄ ≠ 0 := edgeQ_ne_zero hE₄d
  obtain ⟨L, hL, hLne⟩ := exists_mem_support_factorialPair_zhuPhi_ne_zero huv tp tm hQ₄
  obtain ⟨w, hw, rfl⟩ := exists_eq_sum_single_of_mem_support_edgeQ hL
  set F₄ : MvPolynomial σ ℝ := ∏ e ∈ E₄, X (w e) with hF₄
  have hF₄eq : monomial (∑ e ∈ E₄, Finsupp.single (w e) 1) (1 : ℝ) = F₄ := by
    rw [monomial_sum_one]; rfl
  rw [hF₄eq] at hLne
  -- Membership of `F = F₁ F₂ φ F₄` in `W`.
  set F := F₁ * F₂ * φ * F₄ with hF
  have hFW : F ∈ edgeW
      (K₁ + ∑ e ∈ E₂, Finsupp.single s(iE e, jE e) 1 + K₃ + ∑ e ∈ E₄, K₄ e) := by
    refine edgeW_mul_mem (edgeW_mul_mem (edgeW_mul_mem hF₁ ?_) hF₃) ?_
    · exact prod_mem_edgeW _ _ _ fun e _ ↦ by simpa using edgeSum_pow_mem_edgeW s(iE e, jE e) 1
    · exact prod_mem_edgeW _ _ _ fun e he ↦ hK₄ e he (w e) (hw e he)
  obtain ⟨F', hF'W, hF'eq⟩ := exists_mem_edgeW_factorialPair_eq_monomial_mul m hFW
  refine ⟨F', hF'W, ?_⟩
  rw [hF'eq]
  rw [edgeQ_union_blocks hAJ hBJ hAB hE₁ hE₂ jt hE₃ hE₄]
  -- Supports.
  have hJA : (J : Set σ) ⊆ Aᶜ := fun x hx ↦ hAJ x hx
  have hJB : (J : Set σ) ⊆ Bᶜ := fun x hx ↦ hBJ x hx
  have hBA : B ⊆ Aᶜ := fun x hx hxA ↦ Set.disjoint_left.mp hAB hxA hx
  have sQ₁ : Q₁ ∈ supported ℝ A := edgeQ_mem_supported hE₁
  have sQ₂ : Q₂ ∈ supported ℝ B := edgeQ_mem_supported hE₂
  have sQ₄ : Q₄ ∈ supported ℝ (J : Set σ) := edgeQ_mem_supported hE₄
  have sX₂ : X₂ ∈ supported ℝ B :=
    Subalgebra.prod_mem _ fun e he ↦ X_mem_supported.mpr (hE₂ e he _ (hiE e he))
  have sF₄ : F₄ ∈ supported ℝ (J : Set σ) :=
    Subalgebra.prod_mem _ fun e he ↦ X_mem_supported.mpr (hE₄ e he _ (hw e he))
  have sφ : φ ∈ supported ℝ (J : Set σ) := zhuPhi_mem_supported tp tm hu hv
  have sψ : zhuPsi P u v tp tm ∈ supported ℝ (J : Set σ) := zhuPsi_mem_supported tp tm hu hv
  -- `J`-degrees.
  have jψe : jdeg J ψe = E₃.card := jdeg_sum_single fun e he ↦ (hE₃ e he).left
  have jm : jdeg J m + E₃.card = jdeg J Ψ := by rw [← jψe, add_comm, ← jdeg_add, hmψ]
  have jL : jdeg J (∑ e ∈ E₄, Finsupp.single (w e) 1) = E₄.card :=
    jdeg_sum_single fun e he ↦ hE₄ e he _ (hw e he)
  set D := jdeg J Ψ + E₄.card with hD
  have gφ : JDegGE J (jdeg J Ψ) φ := jDegGE_zhuPhi tp tm hu hv
  have gF₄ : JDegGE J E₄.card F₄ := by
    rw [← hF₄eq, ← jL]; exact jDegGE_monomial _ _
  have lQ₁ : JDegLE J 0 Q₁ := jDegLE_zero_of_mem_supported (fun x hx h ↦ hAJ x hx h) sQ₁
  have lQ₂ : JDegLE J 0 Q₂ := jDegLE_zero_of_mem_supported (fun x hx h ↦ hBJ x hx h) sQ₂
  have lQ₃ : JDegLE J E₃.card Q₃ := jDegLE_edgeQ J E₃
  have lQ₄ : JDegLE J E₄.card Q₄ := jDegLE_edgeQ J E₄
  have lM : JDegLE J (jdeg J m) (monomial m (1 : ℝ)) := jDegLE_monomial _ _
  -- Split `F₂ = X₂ + R₂`.
  obtain ⟨R₂, gR₂, hR₂⟩ := exists_prod_add_eq_of_jDegGE (α := ℝ) (J := J) E₂ (fun e ↦ X (iE e))
    (fun e ↦ X (jE e)) fun e he ↦ jDegGE_X (hjE e he)
  have hF₂' : F₂ = X₂ + R₂ := by
    rw [hF₂, ← hR₂]; exact prod_congr rfl fun e _ ↦ edgeSum_mk _ _
  have hψM : (∏ e ∈ E₃, X (jt e)) * monomial m (1 : ℝ) = zhuPsi P u v tp tm :=
    prod_X_mul_monomial_eq_zhuPsi jt hmψ
  -- Kill the terms of wrong `J`-degree.
  have gG₀ : JDegGE J D (F₁ * X₂ * φ * F₄) := by
    have := (((jDegGE_zero F₁).mul (jDegGE_zero X₂)).mul gφ).mul gF₄
    simpa [hD] using this
  have gG₁ : JDegGE J (D + 1) (F₁ * R₂ * φ * F₄) := by
    have := (((jDegGE_zero F₁).mul gR₂).mul gφ).mul gF₄
    exact this.mono (by omega)
  have lQall : JDegLE J D (monomial m 1 * (Q₁ * Q₂ * Q₃ * Q₄)) := by
    have := lM.mul (((lQ₁.mul lQ₂).mul lQ₃).mul lQ₄)
    exact this.mono (by omega)
  have lQrest : JDegLT J D (monomial m 1 * (Q₁ * Q₂ * R₃ * Q₄)) := by
    have := lM.mul_lt (((lQ₁.mul lQ₂).mul_lt lR₃).mul_le lQ₄)
    exact this.mono (by omega)
  have step₁ : factorialPair F (monomial m 1 * (Q₁ * Q₂ * Q₃ * Q₄)) =
      factorialPair (F₁ * X₂ * φ * F₄)
        (monomial m 1 * (Q₁ * Q₂ * (C c₃ * ∏ e ∈ E₃, X (jt e)) * Q₄)) := by
    have e₁ : F = F₁ * X₂ * φ * F₄ + F₁ * R₂ * φ * F₄ := by
      rw [hF, hF₂']; ring
    have e₂ : monomial m 1 * (Q₁ * Q₂ * Q₃ * Q₄) =
        monomial m 1 * (Q₁ * Q₂ * (C c₃ * ∏ e ∈ E₃, X (jt e)) * Q₄) +
          monomial m 1 * (Q₁ * Q₂ * R₃ * Q₄) := by
      rw [hQ₃']; ring
    rw [e₁, factorialPair_add_left,
      factorialPair_eq_zero_of_jDegGE_of_jDegLT gG₁ lQall.jDegLT, add_zero, e₂,
      factorialPair_add_right, factorialPair_eq_zero_of_jDegGE_of_jDegLT gG₀ lQrest, add_zero]
  rw [step₁]
  -- Split into the blocks `A`, `B`, `J`.
  have e₃ : monomial m 1 * (Q₁ * Q₂ * (C c₃ * ∏ e ∈ E₃, X (jt e)) * Q₄) =
      Q₁ * (Q₂ * (C c₃ * (zhuPsi P u v tp tm * Q₄))) := by
    rw [← hψM]; ring
  have e₄ : F₁ * X₂ * φ * F₄ = F₁ * (X₂ * (φ * F₄)) := by ring
  have sJ₁ : φ * F₄ ∈ supported ℝ (J : Set σ) := mul_mem sφ sF₄
  have sJ₂ : C c₃ * (zhuPsi P u v tp tm * Q₄) ∈ supported ℝ (J : Set σ) :=
    mul_mem (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _) (mul_mem sψ sQ₄)
  rw [e₃, e₄, factorialPair_mul_mul_of_supported (A := A) hF₁A sQ₁
      (mul_mem (supported_mono hBA sX₂) (supported_mono hJA sJ₁))
      (mul_mem (supported_mono hBA sQ₂) (supported_mono hJA sJ₂)),
    factorialPair_mul_mul_of_supported (A := B) sX₂ sQ₂ (supported_mono hJB sJ₁)
      (supported_mono hJB sJ₂)]
  refine mul_ne_zero hF₁Q (mul_ne_zero ?_ ?_)
  · exact factorialPair_prod_X_prod_edgeDiff_ne_zero iE hE₂d hE₂disj hiE
  · rw [← smul_eq_C_mul, factorialPair_smul_right]
    exact mul_ne_zero hc₃ hLne

end PaperLib.ZhuOneFive
