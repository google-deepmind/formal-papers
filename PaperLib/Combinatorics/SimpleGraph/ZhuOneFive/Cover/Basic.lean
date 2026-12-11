/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.EdgeSpan
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.BlockSufficiency
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Degree
import Mathlib.GroupTheory.Perm.List

/-!
# Covering Families and Algebraic Choosability

We work with a graph given by its finite set `E` of edges (elements of `Sym2 V`). For a finite set
`J` of vertices the edges split into those with both ends in `J`, those with exactly one end in `J`,
and the isolated and non-isolated edges of `G - J`.

The covering-family criterion is stated for families whose path part is doubled (every path is used
twice), which is how such families are built later. Doubling makes the parity condition of
[Zhu2022] automatic and lets the product of the path factors be exactly `zhuPhi`.

## Main definitions

* `walkK l`: the edge multiplicities of the walk through the list `l` of vertices.
* `edgesJ1 E J`, `edgesJ2 E J`, `edgesJ3 E J`, `edgesJ4 E J`: the non-isolated edges of `G - J`, the
  isolated edges of `G - J`, the edges with one end in `J`, the edges inside `J`.
* `AlgCh E b`: the graph is algebraically `(1, b+1)`-choosable, that is, some sufficient `K` is at
  most `b` on every edge and vanishes off `E`.
* `coverK`: the edge multiplicities of a doubled covering family.

## Main results

* `algCh_of_cover`: a doubled covering family with multiplicities at most `b` lifts algebraic
  `(1, b+1)`-choosability from `edgesJ1 E J` to `E`.
* `AlgCh.mono`: algebraic choosability is monotone in the bound.
* `exists_perm_fpf`, `X_mem_edgeW_triangle`: fixed-point-free permutations and triangles, used to
  build covering families.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 2
  (Definitions 4 and 5, Observation 1, Lemma 1 and Corollary 1).
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {V ι : Type*}

/-! ### 1. Walks -/

/-- The edge multiplicities of a walk given by its list of vertices. -/
@[expose] noncomputable def walkK : List V → Sym2 V →₀ ℕ
  | a :: b :: l => Finsupp.single s(a, b) 1 + walkK (b :: l)
  | _ => 0

/-- Telescoping: for a walk `a = v₀, v₁, …, vₙ`,
`x_{v₀} - (-1)ⁿ x_{vₙ} = ∑ₗ (-1)^{l-1} (x_{v_{l-1}} + x_{v_l}) ∈ W^{K_walk}`. -/
theorem walk_mem_edgeW (a : V) (l : List V) :
    X a - (-1) ^ l.length * X ((a :: l).getLast (List.cons_ne_nil a l)) ∈
      edgeW (walkK (a :: l)) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have e₁ : (a :: b :: l).getLast (List.cons_ne_nil a _) =
        (b :: l).getLast (List.cons_ne_nil b l) := List.getLast_cons _
    have e₂ : X a - (-1) ^ (b :: l).length * X ((b :: l).getLast (List.cons_ne_nil b l)) =
        edgeSum s(a, b) - (X b - (-1) ^ l.length *
          X ((b :: l).getLast (List.cons_ne_nil b l)) : MvPolynomial V ℝ) := by
      rw [edgeSum_mk, List.length_cons, pow_succ]; ring
    rw [e₁, e₂, walkK]
    refine sub_mem (edgeW_mono (le_add_right le_rfl) ?_) (edgeW_mono (le_add_left le_rfl) (ih b))
    simpa using edgeSum_pow_mem_edgeW s(a, b) 1

theorem walkK_eq_zero_of_chain {E : Finset (Sym2 V)} {a : V} {l : List V}
    (h : List.IsChain (fun x y ↦ s(x, y) ∈ E) (a :: l)) {f : Sym2 V} (hf : f ∉ E) :
    walkK (a :: l) f = 0 := by
  classical
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    rw [walkK, Finsupp.add_apply, ih h.right, Finsupp.single_apply]
    split_ifs with h'
    · subst h'; exact absurd h.left hf
    · rfl

/-! ### 2. Splitting the Edges by `J` -/

/-- The edges of `G - J`. -/
@[expose] noncomputable def outEdges (E : Finset (Sym2 V)) (J : Finset V) : Finset (Sym2 V) := by
  classical exact E.filter fun e ↦ ∀ w ∈ e, w ∉ J

/-- `e` shares no vertex with any other edge of `S`. -/
@[expose] def IsIsolatedIn (S : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∀ f ∈ S, f ≠ e → ∀ w ∈ e, w ∉ f

/-- `E_{J,1}`: the non-isolated edges of `G - J`. -/
@[expose] noncomputable def edgesJ1 (E : Finset (Sym2 V)) (J : Finset V) : Finset (Sym2 V) := by
  classical exact (outEdges E J).filter fun e ↦ ¬ IsIsolatedIn (outEdges E J) e

/-- `E_{J,2}`: the isolated edges of `G - J`. -/
@[expose] noncomputable def edgesJ2 (E : Finset (Sym2 V)) (J : Finset V) : Finset (Sym2 V) := by
  classical exact (outEdges E J).filter fun e ↦ IsIsolatedIn (outEdges E J) e

/-- `E_{J,3}`: the edges with exactly one end in `J`. -/
@[expose] noncomputable def edgesJ3 (E : Finset (Sym2 V)) (J : Finset V) : Finset (Sym2 V) := by
  classical exact E.filter fun e ↦ (∃ w ∈ e, w ∈ J) ∧ ∃ w ∈ e, w ∉ J

/-- `E_{J,4}`: the edges with both ends in `J`. -/
@[expose] noncomputable def edgesJ4 (E : Finset (Sym2 V)) (J : Finset V) : Finset (Sym2 V) := by
  classical exact E.filter fun e ↦ ∀ w ∈ e, w ∈ J

/-- The end of an edge that lies in `J` (meaningful for edges of `E_{J,3}`). -/
@[expose] noncomputable def jEnd (J : Finset V) (e : Sym2 V) : V := by
  classical exact if (Quot.out e).fst ∈ J then (Quot.out e).fst else (Quot.out e).snd

variable {E : Finset (Sym2 V)} {J : Finset V}

theorem mem_outEdges {e : Sym2 V} : e ∈ outEdges E J ↔ e ∈ E ∧ ∀ w ∈ e, w ∉ J := by
  simp [outEdges]

theorem mem_edgesJ1 {e : Sym2 V} :
    e ∈ edgesJ1 E J ↔ e ∈ outEdges E J ∧ ¬ IsIsolatedIn (outEdges E J) e := by
  simp [edgesJ1]

theorem mem_edgesJ2 {e : Sym2 V} :
    e ∈ edgesJ2 E J ↔ e ∈ outEdges E J ∧ IsIsolatedIn (outEdges E J) e := by
  simp [edgesJ2]

theorem mem_edgesJ3 {e : Sym2 V} :
    e ∈ edgesJ3 E J ↔ e ∈ E ∧ (∃ w ∈ e, w ∈ J) ∧ ∃ w ∈ e, w ∉ J := by
  simp [edgesJ3]

theorem mem_edgesJ4 {e : Sym2 V} : e ∈ edgesJ4 E J ↔ e ∈ E ∧ ∀ w ∈ e, w ∈ J := by
  simp [edgesJ4]

theorem edgesJ1_subset : edgesJ1 E J ⊆ E := fun _ he ↦
    (mem_outEdges.mp (mem_edgesJ1.mp he).left).left

theorem union_edgesJ [DecidableEq V] :
    edgesJ1 E J ∪ edgesJ2 E J ∪ edgesJ3 E J ∪ edgesJ4 E J = E := by
  ext e
  simp only [mem_union, mem_edgesJ1, mem_edgesJ2, mem_edgesJ3, mem_edgesJ4, mem_outEdges]
  constructor
  · rintro (((⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro he
    by_cases h₁ : ∀ w ∈ e, w ∉ J
    · by_cases h₂ : IsIsolatedIn (outEdges E J) e
      · exact Or.inl (Or.inl (Or.inr ⟨⟨he, h₁⟩, h₂⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨⟨he, h₁⟩, h₂⟩))
    · by_cases h₃ : ∀ w ∈ e, w ∈ J
      · exact Or.inr ⟨he, h₃⟩
      · push Not at h₁ h₃
        exact Or.inl (Or.inr ⟨he, h₁, h₃⟩)

theorem jEnd_spec {e : Sym2 V} (he : e ∈ edgesJ3 E J) :
    jEnd J e ∈ J ∧ ∃ o ∉ J, e = s(jEnd J e, o) := by
  classical
  obtain ⟨-, -, w, hw, hwJ⟩ := mem_edgesJ3.mp he
  obtain ⟨-, ⟨w', hw', hw'J⟩, -⟩ := mem_edgesJ3.mp he
  have hout := Sym2.mk_fst_out_snd_out e
  have hmem : ∀ x ∈ e, x = (Quot.out e).fst ∨ x = (Quot.out e).snd := fun x hx ↦ by
    rw [← hout] at hx; simpa using hx
  unfold jEnd
  split_ifs with h
  · refine ⟨h, (Quot.out e).snd, fun h₂ ↦ ?_, hout.symm⟩
    rcases hmem w hw with rfl | rfl <;> contradiction
  · refine ⟨?_, (Quot.out e).fst, h, by rw [Sym2.eq_swap]; exact hout.symm⟩
    rcases hmem w' hw' with rfl | rfl
    · contradiction
    · exact hw'J

/-! ### 3. Algebraic Choosability -/

/-- `G` (with edge set `E`) is algebraically `(1, b+1)`-choosable. -/
@[expose] def AlgCh (E : Finset (Sym2 V)) (b : ℕ) : Prop :=
  ∃ K : Sym2 V →₀ ℕ, (∀ e, K e ≤ b) ∧ (∀ e ∉ E, K e = 0) ∧ IsSufficient E K

theorem edgeW_le_supported {K : Sym2 V →₀ ℕ} {S : Set V}
    (h : ∀ e, K e ≠ 0 → ∀ w ∈ e, w ∈ S) {f : MvPolynomial V ℝ} (hf : f ∈ edgeW K) :
    f ∈ supported ℝ S := by
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (supported ℝ S))).mpr ?_ hf
  rintro _ ⟨K', hK', rfl⟩
  refine Subalgebra.prod_mem _ fun e he ↦ pow_mem ?_ _
  have hKe : K e ≠ 0 := fun h0 ↦ by
    have := hK' e; rw [h0] at this
    exact Finsupp.mem_support_iff.mp he (Nat.le_zero.mp this)
  exact add_mem (X_mem_supported.mpr (h e hKe _ (Sym2.out_fst_mem e)))
    (X_mem_supported.mpr (h e hKe _ (Sym2.out_snd_mem e)))

/-- The edge multiplicities of a doubled covering family. -/
@[expose] noncomputable def coverK (J : Finset V) (E : Finset (Sym2 V)) (iE jE : Sym2 V → V)
    (P : Finset ι) (a : ι → V) (l : ι → List V) (K₄ : Sym2 V → Sym2 V →₀ ℕ) : Sym2 V →₀ ℕ :=
  ∑ e ∈ edgesJ2 E J, Finsupp.single s(iE e, jE e) 1 + 2 • ∑ p ∈ P, walkK (a p :: l p) +
    ∑ e ∈ edgesJ4 E J, K₄ e

/-- The last vertex of the path `a p :: l p`. -/
@[expose] def pathEnd (a : ι → V) (l : ι → List V) (p : ι) : V :=
  (a p :: l p).getLast (List.cons_ne_nil _ _)

/-- [Zhu2022, Corollary 1], for doubled covering families. -/
theorem algCh_of_cover (hE : ∀ e ∈ E, ¬ e.IsDiag) {b : ℕ} (h₁ : AlgCh (edgesJ1 E J) b)
    -- covering edges of `E_{J,2}`
    (iE jE : Sym2 V → V) (hiE : ∀ e ∈ edgesJ2 E J, iE e ∈ e)
    (hjE : ∀ e ∈ edgesJ2 E J, jE e ∈ J) (hijE : ∀ e ∈ edgesJ2 E J, s(iE e, jE e) ∈ E)
    -- the paths, each used twice
    (P : Finset ι) (a : ι → V) (l : ι → List V) (ha : ∀ p ∈ P, a p ∈ J)
    (hz : ∀ p ∈ P, pathEnd a l p ∈ J) (hne : ∀ p ∈ P, a p ≠ pathEnd a l p)
    (hchain : ∀ p ∈ P, List.IsChain (fun x y ↦ s(x, y) ∈ E) (a p :: l p))
    (hψ : ∑ e ∈ edgesJ3 E J, Finsupp.single (jEnd J e) 1 ≤
      ∑ p ∈ P, (Finsupp.single (a p) 1 + Finsupp.single (pathEnd a l p) 1))
    -- odd closed walks through the edges of `E_{J,4}`
    (K₄ : Sym2 V → Sym2 V →₀ ℕ) (hK₄ : ∀ e ∈ edgesJ4 E J, ∀ w ∈ e, X w ∈ edgeW (K₄ e))
    (hK₄E : ∀ e ∈ edgesJ4 E J, ∀ f ∉ E, K₄ e f = 0)
    -- bounds
    (hb : ∀ f, coverK J E iE jE P a l K₄ f ≤ b)
    (hb₁ : ∀ f ∈ edgesJ1 E J, coverK J E iE jE P a l K₄ f = 0) :
    AlgCh E b := by
  classical
  obtain ⟨K, hKb, hK0, F₁, hF₁W, hF₁Q⟩ := h₁
  set A : Set V := {v | ∃ e ∈ edgesJ1 E J, v ∈ e}
  set B : Set V := {v | ∃ e ∈ edgesJ2 E J, v ∈ e}
  have hAJ : ∀ w ∈ J, w ∉ A := by
    rintro w hw ⟨e, he, hwe⟩
    exact (mem_outEdges.mp (mem_edgesJ1.mp he).left).right w hwe hw
  have hBJ : ∀ w ∈ J, w ∉ B := by
    rintro w hw ⟨e, he, hwe⟩
    exact (mem_outEdges.mp (mem_edgesJ2.mp he).left).right w hwe hw
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨e, he, hve⟩ ⟨f, hf, hvf⟩
    obtain ⟨hfo, hfi⟩ := mem_edgesJ2.mp hf
    have hef : e ≠ f := by
      rintro rfl; exact (mem_edgesJ1.mp he).right hfi
    exact hfi e (mem_edgesJ1.mp he).left hef v hvf hve
  have hF₁A : F₁ ∈ supported ℝ A := edgeW_le_supported (fun e he w hw ↦ by
    by_contra h'
    exact he (hK0 e fun h ↦ h' ⟨e, h, hw⟩)) hF₁W
  -- the path factors and Zhu's `φ`
  set n : ι → ℕ := fun p ↦ (l p).length
  set tp : ι → ℕ := fun p ↦ if Even (n p) then 1 else 0
  set tm : ι → ℕ := fun p ↦ if Even (n p) then 0 else 1
  have hφ : zhuPhi P a (pathEnd a l) tp tm =
      ∏ p ∈ P, ((X (a p) - (-1) ^ n p * X (pathEnd a l p)) *
        (X (a p) - (-1) ^ n p * X (pathEnd a l p))) := by
    refine prod_congr rfl fun p _ ↦ ?_
    simp only [tp, tm]
    split_ifs with h
    · rw [h.neg_one_pow]; ring
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  have hF₃ : (1 : ℝ) • zhuPhi P a (pathEnd a l) tp tm ∈
      edgeW (2 • ∑ p ∈ P, walkK (a p :: l p)) := by
    rw [one_smul, hφ]
    have h := prod_mem_edgeW (σ := V) P (fun p ↦ (X (a p) - (-1) ^ n p * X (pathEnd a l p)) *
        (X (a p) - (-1) ^ n p * X (pathEnd a l p)))
      (fun p ↦ walkK (a p :: l p) + walkK (a p :: l p))
      fun p _ ↦ edgeW_mul_mem (walk_mem_edgeW _ _) (walk_mem_edgeW _ _)
    rwa [sum_add_distrib, ← two_nsmul] at h
  have hΨ : ∑ e ∈ edgesJ3 E J, Finsupp.single (jEnd J e) 1 ≤
      zhuPsiExp P a (pathEnd a l) tp tm := by
    refine hψ.trans_eq (sum_congr rfl fun p _ ↦ ?_)
    have : tp p + tm p = 1 := by simp only [tp, tm]; split_ifs <;> rfl
    rw [this, one_smul]
  have key := isSufficient_of_blocks (ι := ι) hAJ hBJ hAB hF₁W hF₁A hF₁Q
    (fun e he w hw ↦ ⟨e, he, hw⟩) iE jE (fun e he w hw ↦ ⟨e, he, hw⟩)
    (fun e he ↦ hE e ((mem_outEdges.mp (mem_edgesJ2.mp he).left).left))
    (fun e he f hf hef w hw hwf ↦ (mem_edgesJ2.mp hf).right e (mem_edgesJ2.mp he).left hef w hwf hw)
    hiE hjE (jEnd J) (fun e he ↦ jEnd_spec he) (fun e he ↦ (mem_edgesJ4.mp he).right)
    (fun e he ↦ hE e (mem_edgesJ4.mp he).left) K₄ hK₄ ha hz hne one_ne_zero hF₃ hΨ
  rw [union_edgesJ] at key
  refine ⟨_, fun f ↦ ?_, fun f hf ↦ ?_, key⟩
  · have hKC := hb f
    simp only [coverK, Finsupp.add_apply] at hKC ⊢
    by_cases hf : f ∈ edgesJ1 E J
    · have h0 := hb₁ f hf
      simp only [coverK, Finsupp.add_apply] at h0
      have := hKb f; omega
    · have := hK0 f hf; omega
  · have h1 : K f = 0 := hK0 f fun h ↦ hf (edgesJ1_subset h)
    simp only [Finsupp.add_apply, h1, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, zero_add]
    rw [sum_eq_zero, sum_eq_zero, sum_eq_zero]
    · simp
    · exact fun e he ↦ hK₄E e he f hf
    · exact fun p hp ↦ walkK_eq_zero_of_chain (hchain p hp) hf
    · intro e he
      rw [Finsupp.single_apply]
      split_ifs with h'
      · subst h'; exact absurd (hijE e he) hf
      · rfl

/-- Algebraic choosability is monotone in the bound. -/
theorem AlgCh.mono {E : Finset (Sym2 V)} {b b' : ℕ} (h : AlgCh E b) (hb : b ≤ b') : AlgCh E b' := by
  obtain ⟨K, hK, hK0, hS⟩ := h
  exact ⟨K, fun e ↦ (hK e).trans hb, hK0, hS⟩

/-- The graph without edges is algebraically `(1, b+1)`-choosable for every `b`. -/
theorem algCh_empty (b : ℕ) : AlgCh (∅ : Finset (Sym2 V)) b :=
  ⟨0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, 1, one_mem_edgeW 0, by
    simp [edgeQ, factorialPair_one_one]⟩

/-! ### 4. Fixed-Point-Free Permutations and Triangles -/

/-- Two distinct elements `x, y` of a finset `T` admit a permutation that maps `x` to `y`, maps `T`
to itself and fixes no element of `T`. -/
theorem exists_perm_fpf {T : Finset V} {x y : V} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm V, σ x = y ∧ ∀ t ∈ T, σ t ∈ T ∧ σ.symm t ∈ T ∧ σ t ≠ t := by
  classical
  set l := x :: y :: ((T.erase x).erase y).toList
  have hl : l.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_toList _⟩⟩
    · simp [hxy]
    · simp
  have hmem : ∀ t, t ∈ l ↔ t ∈ T := by
    intro t
    simp only [l, List.mem_cons, mem_toList, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨-, -, h⟩) <;> assumption
    · intro ht
      by_cases h₁ : t = x
      · exact Or.inl h₁
      by_cases h₂ : t = y
      · exact Or.inr (Or.inl h₂)
      exact Or.inr (Or.inr ⟨h₂, h₁, ht⟩)
  refine ⟨l.formPerm, List.formPerm_apply_head x y _ hl, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hmem _).mp (List.formPerm_apply_mem_of_mem ((hmem t).mpr ht))
  · rw [← hmem, ← List.formPerm_mem_iff_mem, Equiv.apply_symm_apply]
    exact (hmem t).mpr ht
  · exact (List.formPerm_apply_mem_ne_self_iff _ hl t ((hmem t).mpr ht)).mpr (by simp [l])

theorem walkK_triangle (a b i : V) :
    walkK [a, b, i, a] =
      Finsupp.single s(a, b) 1 + Finsupp.single s(b, i) 1 + Finsupp.single s(i, a) 1 := by
  simp only [walkK, add_zero, add_assoc]

/-- On the triangle `a b i a`, the variables `x_a` and `x_b` lie in the span `edgeW` of the
triangle's walk multiset. -/
theorem X_mem_edgeW_triangle (a b i : V) :
    X a ∈ edgeW (walkK [a, b, i, a]) ∧ X b ∈ edgeW (walkK [a, b, i, a]) := by
  have half : ∀ (v : V) (K : Sym2 V →₀ ℕ),
      X v - (-1) ^ 3 * X v ∈ edgeW K → (X v : MvPolynomial V ℝ) ∈ edgeW K := fun v K h ↦ by
    have e : X v - (-1) ^ 3 * X v = (2 : ℝ) • (X v : MvPolynomial V ℝ) := by
      rw [two_smul]; ring
    rw [e] at h
    have := Submodule.smul_mem _ (1 / 2 : ℝ) h
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
  refine ⟨half a _ (walk_mem_edgeW a [b, i, a]), half b _ ?_⟩
  have h := walk_mem_edgeW b [i, a, b]
  have e : walkK [b, i, a, b] = walkK [a, b, i, a] := by
    simp only [walkK]; abel
  rwa [e] at h

end PaperLib.ZhuOneFive
