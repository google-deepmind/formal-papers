module

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Alternating Euler Sums, Arbitrary-Depth Convergence, and Depth-One Evaluations

This module formalizes alternating Euler sums and Euler star sums as limits of finite alternating
multiple harmonic sums, establishes unconditional and absolute convergence in arbitrary depth for
all admissible weight tuples via comparison with `MultipleZeta.boundedAntitoneSum`, relates positive
signed Euler sums to unsigned multiple zeta values, and evaluates the depth-$1$ alternating Euler
series $\zeta(\overline{1}) = -\log 2$ and $\zeta(\overline{s}) = (2^{1-s} - 1)\,\zeta(s)$ for
$s \ge 2$.

## Main declarations

- `MultipleZeta.unsignedZetaStarFrom_one`: identification of `MultipleZeta.unsignedZetaStarFrom` at
  lower endpoint $m = 1$ with `MultipleZeta.multipleZetaStar`
- `MultipleZeta.eulerSum`, `MultipleZeta.eulerStarSum`, `MultipleZeta.eulerSumTerm`,
  `MultipleZeta.eulerStarSumTerm`: alternating Euler sums, Euler star sums, and their infinite
  series summands
- `MultipleZeta.summable_multipleZetaStar`, `MultipleZeta.summable_multipleZeta`,
  `MultipleZeta.summable_unsignedZetaStarFrom`, `MultipleZeta.tendsto_unsignedHarmonicStar`,
  `MultipleZeta.tendsto_unsignedHarmonicStarIcc`: arbitrary-depth summability and monotone
  convergence of unsigned multiple harmonic star sums
- `MultipleZeta.summable_norm_eulerStarSumTerm`, `MultipleZeta.summable_norm_eulerSumTerm`,
  `MultipleZeta.tendsto_multipleHarmonic`, `MultipleZeta.tendsto_multipleHarmonicStar`,
  `MultipleZeta.eulerSum_eq_tsum`, `MultipleZeta.eulerStarSum_eq_tsum`: absolute summability and
  series representations of alternating Euler and Euler star sums
- `MultipleZeta.eulerSum_neg_one`, `MultipleZeta.eulerStarSum_neg_one`,
  `MultipleZeta.eulerSum_neg_of_two_le`, `MultipleZeta.eulerSum_neg_eq_riemannZeta`: depth-$1$
  alternating Euler evaluations
-/

@[expose] public section

namespace MultipleZeta

section Convergence

open Filter Finset
open scoped Topology

/-- At lower bound $m = 1$, `MultipleZeta.unsignedZetaStarFrom` agrees with
`MultipleZeta.multipleZetaStar`. -/
@[simp, grind =]
theorem unsignedZetaStarFrom_one (s : List ℕ) :
    unsignedZetaStarFrom 1 s = multipleZetaStar s := by
  rw [unsignedZetaStarFrom_def, multipleZetaStar_def]
  refine tsum_congr fun k ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast
  rfl

/-- The alternating Euler sum
$\zeta(s_1, \dots, s_r) = \lim_{n \to \infty} H_n(s_1, \dots, s_r),$
defined as the limit of `MultipleZeta.multipleHarmonic` along `Filter.atTop`. -/
noncomputable def eulerSum (s : List SignedIndex) : ℝ :=
  limUnder atTop (fun n ↦ multipleHarmonic n s)

/-- Explicit limit definition of the alternating Euler sum $\zeta(s_1, \dots, s_r)$ as the limit of
the finite alternating multiple harmonic sums along `Filter.atTop`. -/
theorem eulerSum_def (s : List SignedIndex) :
    eulerSum s = limUnder atTop (fun n ↦ multipleHarmonic n s) := rfl

/-- The alternating Euler star sum
$\zeta^\star(s_1, \dots, s_r) = \lim_{n \to \infty} H_n^\star(s_1, \dots, s_r),$
defined as the limit of `MultipleZeta.multipleHarmonicStar` along `Filter.atTop`. -/
noncomputable def eulerStarSum (s : List SignedIndex) : ℝ :=
  limUnder atTop (fun n ↦ multipleHarmonicStar n s)

/-- Explicit limit definition of the alternating Euler star sum $\zeta^\star(s_1, \dots, s_r)$ as
the limit of the finite alternating multiple harmonic star sums along `Filter.atTop`. -/
theorem eulerStarSum_def (s : List SignedIndex) :
    eulerStarSum s = limUnder atTop (fun n ↦ multipleHarmonicStar n s) := rfl

/-- The summand of the strict alternating Euler series at strictly antitone tuple $k$. -/
noncomputable def eulerSumTerm (s : List SignedIndex)
    (k : {k : Fin s.length → ℕ // StrictAnti k}) : ℝ :=
  ∏ i : Fin s.length, s[i].sgn ^ (k.val i + 1) / ((k.val i + 1 : ℝ) ^ s[i].abs)

/-- Explicit product formula for `MultipleZeta.eulerSumTerm` at $(s, k)$. -/
theorem eulerSumTerm_def (s : List SignedIndex)
    (k : {k : Fin s.length → ℕ // StrictAnti k}) :
    eulerSumTerm s k =
      ∏ i : Fin s.length, s[i].sgn ^ (k.val i + 1) / ((k.val i + 1 : ℝ) ^ s[i].abs) := rfl

/-- The summand of the non-strict alternating Euler star series at antitone tuple $k$. -/
noncomputable def eulerStarSumTerm (s : List SignedIndex)
    (k : {k : Fin s.length → ℕ // Antitone k}) : ℝ :=
  ∏ i : Fin s.length, s[i].sgn ^ (k.val i + 1) / ((k.val i + 1 : ℝ) ^ s[i].abs)

/-- Explicit product formula for `MultipleZeta.eulerStarSumTerm` at $(s, k)$. -/
theorem eulerStarSumTerm_def (s : List SignedIndex)
    (k : {k : Fin s.length → ℕ // Antitone k}) :
    eulerStarSumTerm s k =
      ∏ i : Fin s.length, s[i].sgn ^ (k.val i + 1) / ((k.val i + 1 : ℝ) ^ s[i].abs) := rfl

/-- At empty index list, `MultipleZeta.eulerSum` evaluates to $1$. -/
@[simp, grind =]
theorem eulerSum_nil : eulerSum [] = 1 := by
  rw [eulerSum_def]
  simp_rw [multipleHarmonic_nil]
  exact tendsto_const_nhds.limUnder_eq

/-- At empty index list, `MultipleZeta.eulerStarSum` evaluates to $1$. -/
@[simp, grind =]
theorem eulerStarSum_nil : eulerStarSum [] = 1 := by
  rw [eulerStarSum_def]
  simp_rw [multipleHarmonicStar_nil]
  exact tendsto_const_nhds.limUnder_eq

/-- Exhaustion of an unconditionally summable series over antitone $r$-tuples in $\mathbb{N}$ by
finite sums over antitone $r$-tuples in $\mathrm{Fin}\,n$ as $n \to \infty$. -/
theorem tendsto_sum_finAntitone_tsum {r : ℕ}
    {f : {v : Fin r → ℕ // Antitone v} → ℝ} (hf : Summable f) :
    Tendsto
      (fun n : ℕ ↦
        ∑ u : {u : Fin r → Fin n // Antitone u},
          f ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩)
      atTop (𝓝 (∑' v, f v)) := by
  let emb : ∀ n : ℕ, {u : Fin r → Fin n // Antitone u} ↪ {v : Fin r → ℕ // Antitone v} :=
    fun n ↦
      ⟨fun u ↦ ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩,
        fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have hS : Tendsto (fun n : ℕ ↦ Finset.univ.map (emb n)) atTop atTop := by
    rw [tendsto_atTop]
    intro F
    refine eventually_atTop.mpr
      ⟨F.sup (fun v ↦ Finset.univ.sup (fun i ↦ v.val i + 1)), fun n hn v hv ↦ ?_⟩
    have hlt : ∀ i : Fin r, v.val i < n := by
      intro i
      have h1 : v.val i + 1 ≤ Finset.univ.sup (fun j ↦ v.val j + 1) :=
        Finset.le_sup (f := fun j ↦ v.val j + 1) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j ↦ v.val j + 1) ≤
          F.sup (fun w ↦ Finset.univ.sup (fun j ↦ w.val j + 1)) :=
        Finset.le_sup (f := fun w ↦ Finset.univ.sup (fun j ↦ w.val j + 1)) hv
      omega
    exact Finset.mem_map.mpr
      ⟨⟨fun i ↦ ⟨v.val i, hlt i⟩, fun _ _ hij ↦ v.property hij⟩, Finset.mem_univ _, rfl⟩
  refine (hf.hasSum.comp hS).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Finset.sum_map]
  rfl

/-- Exhaustion of an unconditionally summable series over strictly antitone $r$-tuples in
$\mathbb{N}$ by finite sums over strictly antitone $r$-tuples in $\mathrm{Fin}\,n$ as
$n \to \infty$. -/
theorem tendsto_sum_finStrictAnti_tsum {r : ℕ}
    {f : {v : Fin r → ℕ // StrictAnti v} → ℝ} (hf : Summable f) :
    Tendsto
      (fun n : ℕ ↦
        ∑ u : {u : Fin r → Fin n // StrictAnti u},
          f ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩)
      atTop (𝓝 (∑' v, f v)) := by
  let emb : ∀ n : ℕ, {u : Fin r → Fin n // StrictAnti u} ↪ {v : Fin r → ℕ // StrictAnti v} :=
    fun n ↦
      ⟨fun u ↦ ⟨fun i ↦ (u.val i : ℕ), fun _ _ hij ↦ u.property hij⟩,
        fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (congrFun (Subtype.mk.inj h) i))⟩
  have hS : Tendsto (fun n : ℕ ↦ Finset.univ.map (emb n)) atTop atTop := by
    rw [tendsto_atTop]
    intro F
    refine eventually_atTop.mpr
      ⟨F.sup (fun v ↦ Finset.univ.sup (fun i ↦ v.val i + 1)), fun n hn v hv ↦ ?_⟩
    have hlt : ∀ i : Fin r, v.val i < n := by
      intro i
      have h1 : v.val i + 1 ≤ Finset.univ.sup (fun j ↦ v.val j + 1) :=
        Finset.le_sup (f := fun j ↦ v.val j + 1) (Finset.mem_univ i)
      have h2 : Finset.univ.sup (fun j ↦ v.val j + 1) ≤
          F.sup (fun w ↦ Finset.univ.sup (fun j ↦ w.val j + 1)) :=
        Finset.le_sup (f := fun w ↦ Finset.univ.sup (fun j ↦ w.val j + 1)) hv
      omega
    exact Finset.mem_map.mpr
      ⟨⟨fun i ↦ ⟨v.val i, hlt i⟩, fun _ _ hij ↦ v.property hij⟩, Finset.mem_univ _, rfl⟩
  refine (hf.hasSum.comp hS).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Finset.sum_map]
  rfl

/-- Summability of the multiple zeta star series at the extremal admissible weight tuple
$(2, 1, \dots, 1)$ of depth $r + 1$. -/
theorem summable_multipleZetaStar_two_cons_replicate (r : ℕ) :
    Summable (fun k : {k : Fin (r + 1) → ℕ // Antitone k} ↦
      (1 / ((k.val 0 + 1 : ℝ) ^ 2)) * ∏ i : Fin r, (1 / (k.val i.succ + 1 : ℝ))) := by
  rw [← (antitoneSuccEquiv r).symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun z ↦ by
      dsimp only [Function.comp_apply]
      positivity)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have hsum : (fun x : ℕ ↦ ∑' y : BoundedAntitone r x,
      ((fun k : {k : Fin (r + 1) → ℕ // Antitone k} ↦
          (1 / ((k.val 0 + 1 : ℝ) ^ 2)) * ∏ i : Fin r, (1 / (k.val i.succ + 1 : ℝ))) ∘
        (antitoneSuccEquiv r).symm) ⟨x, y⟩) =
      fun x : ℕ ↦ boundedAntitoneSum x r / ((x + 1 : ℝ) ^ 1) := by
    ext x
    rw [tsum_fintype, pow_one, boundedAntitoneSum_def]
    simp only [Function.comp_apply, antitoneSuccEquiv_symm_apply_zero,
      antitoneSuccEquiv_symm_apply_succ]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sq, ← div_div, div_mul_eq_mul_div]
  rw [hsum]
  exact summable_boundedAntitoneSum_div_pow le_rfl r

/-- For any admissible weight list $s$ (positive integer entries with leading entry $\ge 2$ when
nonempty), the series defining `MultipleZeta.multipleZetaStar` is summable. -/
theorem summable_multipleZetaStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Summable (fun k : {k : Fin s.length → ℕ // Antitone k} ↦
      ∏ i : Fin s.length, 1 / ((k.val i + 1 : ℝ) ^ s[i])) := by
  rcases s with _ | ⟨c, t⟩
  · dsimp only [List.length_nil]
    let : Fintype {k : Fin 0 → ℕ // Antitone k} := Fintype.ofEquiv Unit antitoneFinZeroEquiv.symm
    exact (hasSum_fintype _).summable
  · have hc : 2 ≤ c := hhead (List.cons_ne_nil c t)
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx ↦ hs x (List.mem_cons_of_mem c hx)
    dsimp only [List.length_cons]
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      (fun k ↦ ?_) (summable_multipleZetaStar_two_cons_replicate t.length)
    rw [Fin.prod_univ_succ]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    · have h1 : (1 : ℝ) ≤ k.val 0 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k.val 0)]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 hc)
    · refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg zero_le_one (by positivity)) fun i _ ↦ ?_
      have h1 : (1 : ℝ) ≤ k.val i.succ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k.val i.succ)]
      have hti : 1 ≤ t[i] := ht t[i] (List.getElem_mem _)
      have hpow : (k.val i.succ + 1 : ℝ) ^ 1 ≤ (k.val i.succ + 1 : ℝ) ^ t[i] :=
        pow_le_pow_right₀ h1 hti
      rw [pow_one] at hpow
      dsimp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
      exact one_div_le_one_div_of_le (by positivity) hpow

/-- For any admissible weight list $s$ (positive integer entries with leading entry $\ge 2$ when
nonempty), the series defining `MultipleZeta.multipleZeta` is summable. -/
theorem summable_multipleZeta {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Summable (fun k : {k : Fin s.length → ℕ // StrictAnti k} ↦
      ∏ i : Fin s.length, 1 / ((k.val i + 1 : ℝ) ^ s[i])) := by
  let g : {k : Fin s.length → ℕ // StrictAnti k} → {k : Fin s.length → ℕ // Antitone k} :=
    fun k ↦ ⟨k.val, k.property.antitone⟩
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact ((summable_multipleZetaStar hs hhead).comp_injective hg).congr fun _ ↦ rfl

/-- For $m \ge 1$ and any admissible weight list $s$, the shifted series defining
`MultipleZeta.unsignedZetaStarFrom` is summable. -/
theorem summable_unsignedZetaStarFrom {m : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hs : ∀ c ∈ s, 1 ≤ c) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Summable (fun k : {k : Fin s.length → ℕ // Antitone k} ↦
      ∏ i : Fin s.length, 1 / (((k.val i + m : ℕ) : ℝ) ^ s[i])) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun k ↦ ?_) (summable_multipleZetaStar hs hhead)
  refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg zero_le_one (by positivity)) fun i _ ↦ ?_
  have hle : (k.val i + 1 : ℝ) ≤ ((k.val i + m : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left hm (k.val i)
  have hpos : (0 : ℝ) < (k.val i + 1 : ℝ) ^ s[i] := by positivity
  exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hle s[i])

/-- For every weight list $s$, the sequence $n \mapsto H_n^\star(s)$ of unsigned multiple harmonic
star sums is monotone in $n$. -/
theorem monotone_unsignedHarmonicStar (s : List ℕ) :
    Monotone (fun n ↦ unsignedHarmonicStar n s) := by
  intro m n hmn
  dsimp only
  rw [unsignedHarmonicStar_def, unsignedHarmonicStar_def]
  let emb : {k : Fin s.length → Fin m // Antitone k} ↪
      {k : Fin s.length → Fin n // Antitone k} :=
    ⟨fun k ↦ ⟨fun i ↦ Fin.castLE hmn (k.val i), fun _ _ hij ↦ k.property hij⟩,
      fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ by
        have hi : (Fin.castLE hmn (k₁.val i) : ℕ) = (Fin.castLE hmn (k₂.val i) : ℕ) :=
          congrArg Fin.val (congrFun (Subtype.mk.inj h) i)
        exact Fin.ext hi)⟩
  have heq : (∑ k : {k : Fin s.length → Fin m // Antitone k},
        ∏ i : Fin s.length, 1 / (((k.val i : ℕ) + 1 : ℝ) ^ s[i])) =
      ∑ k ∈ Finset.univ.map emb,
        ∏ i : Fin s.length, 1 / (((k.val i : ℕ) + 1 : ℝ) ^ s[i]) := by
    rw [Finset.sum_map]
    rfl
  rw [heq]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For any admissible weight list $s$, the finite unsigned harmonic star sums $H_n^\star(s)$
converge to `MultipleZeta.multipleZetaStar` as $n \to \infty$. -/
theorem tendsto_unsignedHarmonicStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Tendsto (fun n ↦ unsignedHarmonicStar n s) atTop (𝓝 (multipleZetaStar s)) := by
  rw [multipleZetaStar_def]
  simp_rw [unsignedHarmonicStar_def]
  exact (tendsto_sum_finAntitone_tsum (summable_multipleZetaStar hs hhead)).congr fun n ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl

/-- For any admissible weight list $s$ and every $n \in \mathbb{N}$, the finite unsigned harmonic
star sum is bounded above by `MultipleZeta.multipleZetaStar`. -/
theorem unsignedHarmonicStar_le_multipleZetaStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) (n : ℕ) :
    unsignedHarmonicStar n s ≤ multipleZetaStar s :=
  (monotone_unsignedHarmonicStar s).ge_of_tendsto (tendsto_unsignedHarmonicStar hs hhead) n

/-- Monotonicity in the upper endpoint $n$ of `MultipleZeta.unsignedHarmonicStarIcc`. -/
theorem monotone_unsignedHarmonicStarIcc (m : ℕ) (s : List ℕ) :
    Monotone (fun n ↦ unsignedHarmonicStarIcc m n s) := by
  intro n₁ n₂ hn
  dsimp only
  rw [unsignedHarmonicStarIcc_def, unsignedHarmonicStarIcc_def]
  let emb : {k : Fin s.length → Finset.Icc m n₁ // Antitone k} ↪
      {k : Fin s.length → Finset.Icc m n₂ // Antitone k} :=
    ⟨fun k ↦ ⟨fun i ↦ ⟨(k.val i).val, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (k.val i).property).1, le_trans (Finset.mem_Icc.mp
            (k.val i).property).2 hn⟩⟩,
      fun _ _ hij ↦ k.property hij⟩,
      fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦
        Subtype.ext (Subtype.mk.inj (congrFun (Subtype.mk.inj h) i)))⟩
  have heq : (∑ k : {k : Fin s.length → Finset.Icc m n₁ // Antitone k},
        ∏ i : Fin s.length, 1 / (((k.val i : ℕ) : ℝ) ^ s[i])) =
      ∑ k ∈ Finset.univ.map emb,
        ∏ i : Fin s.length, 1 / (((k.val i : ℕ) : ℝ) ^ s[i]) := by
    rw [Finset.sum_map]
    rfl
  rw [heq]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For $m \ge 1$ and any admissible weight list $s$, `MultipleZeta.unsignedHarmonicStarIcc`
converges to `MultipleZeta.unsignedZetaStarFrom` as $n \to \infty$. -/
theorem tendsto_unsignedHarmonicStarIcc {m : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hs : ∀ c ∈ s, 1 ≤ c) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Tendsto (fun n ↦ unsignedHarmonicStarIcc m n s) atTop (𝓝 (unsignedZetaStarFrom m s)) := by
  have hshift : Tendsto (fun N : ℕ ↦ unsignedHarmonicStarIcc m (m + N - 1) s) atTop
      (𝓝 (unsignedZetaStarFrom m s)) := by
    rw [unsignedZetaStarFrom_def]
    refine (tendsto_sum_finAntitone_tsum (summable_unsignedZetaStarFrom hm hs hhead)).congr
      fun N ↦ ?_
    rw [unsignedHarmonicStarIcc_def]
    let e : {u : Fin s.length → Fin N // Antitone u} ≃
        {k : Fin s.length → Finset.Icc m (m + N - 1) // Antitone k} :=
      { toFun := fun u ↦
          ⟨fun i ↦ ⟨(u.val i : ℕ) + m,
              Finset.mem_Icc.mpr ⟨by omega, by have := (u.val i).isLt; omega⟩⟩,
            fun i j hij ↦ Subtype.mk_le_mk.mpr (Nat.add_le_add_right (u.property hij) m)⟩
        invFun := fun k ↦
          ⟨fun i ↦ ⟨(k.val i : ℕ) - m, by
              have hmem := Finset.mem_Icc.mp (k.val i).property
              omega⟩,
            fun i j hij ↦ Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (k.property hij) m)⟩
        left_inv := fun u ↦ Subtype.ext (funext fun i ↦ Fin.ext (Nat.add_sub_cancel _ m))
        right_inv := fun k ↦ Subtype.ext (funext fun i ↦
          Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp (k.val i).property).1)) }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rfl
  have hidx : Tendsto (fun n : ℕ ↦ n + 1 - m) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + m, fun n hn ↦ by omega⟩
  have hsub : (fun n : ℕ ↦ unsignedHarmonicStarIcc m n s) =ᶠ[atTop]
      fun n : ℕ ↦ unsignedHarmonicStarIcc m (m + (n + 1 - m) - 1) s := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have heq : m + (n + 1 - m) - 1 = n := by omega
    rw [heq]
  exact Tendsto.congr' hsub.symm (hshift.comp hidx)

/-- For $m \ge 1$ and any admissible weight list $s$, every interval harmonic star sum is bounded
above by `MultipleZeta.unsignedZetaStarFrom`. -/
theorem unsignedHarmonicStarIcc_le_unsignedZetaStarFrom {m : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hs : ∀ c ∈ s, 1 ≤ c) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) (n : ℕ) :
    unsignedHarmonicStarIcc m n s ≤ unsignedZetaStarFrom m s :=
  (monotone_unsignedHarmonicStarIcc m s).ge_of_tendsto
    (tendsto_unsignedHarmonicStarIcc hm hs hhead) n

/-- Absolute summability of the non-strict alternating Euler star series when the leading weight
has absolute value $\ge 2$. -/
theorem summable_norm_eulerStarSumTerm {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Summable (fun k : {k : Fin s.length → ℕ // Antitone k} ↦ ‖eulerStarSumTerm s k‖) := by
  have hs_pos : ∀ c ∈ s.map SignedIndex.abs, 1 ≤ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
    exact x.one_le_abs
  have hs_head : ∀ hne : s.map SignedIndex.abs ≠ [], 2 ≤ (s.map SignedIndex.abs).head hne := by
    rcases s with _ | ⟨x, xs⟩
    · intro hne
      exact (hne rfl).elim
    · intro _
      exact hhead (List.cons_ne_nil x xs)
  have hsum := summable_multipleZetaStar hs_pos hs_head
  have hlen : (s.map SignedIndex.abs).length = s.length := List.length_map _
  let e : {k : Fin s.length → ℕ // Antitone k} ≃
      {k : Fin (s.map SignedIndex.abs).length → ℕ // Antitone k} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.val (i.cast hlen), fun _ _ hij ↦ k.property hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.val (i.cast hlen.symm), fun _ _ hij ↦ k.property hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (e.summable_iff.mpr hsum).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [eulerStarSumTerm_def, Real.norm_eq_abs, Finset.abs_prod, ← (finCongr hlen.symm).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos : (0 : ℝ) < (k.val i + 1 : ℝ) ^ s[i.val].abs := by positivity
  change 1 / ((k.val i + 1 : ℝ) ^ (s.map SignedIndex.abs)[i]) =
    |s[i.val].sgn ^ (k.val i + 1) / ((k.val i + 1 : ℝ) ^ s[i.val].abs)|
  rw [Fin.getElem_fin, List.getElem_map, abs_div, SignedIndex.abs_sgn_pow, abs_of_pos hpos]

/-- Summability of the non-strict alternating Euler star series when the leading weight has
absolute value $\ge 2$. -/
theorem summable_eulerStarSumTerm {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Summable (eulerStarSumTerm s) :=
  (summable_norm_eulerStarSumTerm hhead).of_norm

/-- Absolute summability of the strict alternating Euler series when the leading weight has
absolute value $\ge 2$. -/
theorem summable_norm_eulerSumTerm {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Summable (fun k : {k : Fin s.length → ℕ // StrictAnti k} ↦ ‖eulerSumTerm s k‖) := by
  let g : {k : Fin s.length → ℕ // StrictAnti k} → {k : Fin s.length → ℕ // Antitone k} :=
    fun k ↦ ⟨k.val, k.property.antitone⟩
  have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact ((summable_norm_eulerStarSumTerm hhead).comp_injective hg).congr fun _ ↦ rfl

/-- Summability of the strict alternating Euler series when the leading weight has absolute value
$\ge 2$. -/
theorem summable_eulerSumTerm {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Summable (eulerSumTerm s) :=
  (summable_norm_eulerSumTerm hhead).of_norm

/-- Convergence of the finite alternating harmonic sums $H_n(s)$ to the infinite series of
`MultipleZeta.eulerSumTerm` when the leading weight has absolute value $\ge 2$. -/
theorem tendsto_multipleHarmonic {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Tendsto (fun n ↦ multipleHarmonic n s) atTop (𝓝 (∑' k, eulerSumTerm s k)) := by
  refine (tendsto_sum_finStrictAnti_tsum (summable_eulerSumTerm hhead)).congr fun n ↦ ?_
  rw [multipleHarmonic_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eulerSumTerm_def]

/-- Convergence of the finite alternating harmonic star sums $H_n^\star(s)$ to the infinite series
of `MultipleZeta.eulerStarSumTerm` when the leading weight has absolute value $\ge 2$. -/
theorem tendsto_multipleHarmonicStar {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Tendsto (fun n ↦ multipleHarmonicStar n s) atTop (𝓝 (∑' k, eulerStarSumTerm s k)) := by
  refine (tendsto_sum_finAntitone_tsum (summable_eulerStarSumTerm hhead)).congr fun n ↦ ?_
  rw [multipleHarmonicStar_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eulerStarSumTerm_def]

/-- Series representation of `MultipleZeta.eulerSum` when the leading weight has absolute value
$\ge 2$. -/
theorem eulerSum_eq_tsum {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    eulerSum s = ∑' k, eulerSumTerm s k := by
  rw [eulerSum_def]
  exact (tendsto_multipleHarmonic hhead).limUnder_eq

/-- Series representation of `MultipleZeta.eulerStarSum` when the leading weight has absolute
value $\ge 2$. -/
theorem eulerStarSum_eq_tsum {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    eulerStarSum s = ∑' k, eulerStarSumTerm s k := by
  rw [eulerStarSum_def]
  exact (tendsto_multipleHarmonicStar hhead).limUnder_eq

/-- On an admissible list of positive weights lifted via `MultipleZeta.SignedIndex.ofPosList`,
`MultipleZeta.eulerSum` agrees with `MultipleZeta.multipleZeta`. -/
theorem eulerSum_pos_eq_multipleZeta {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    eulerSum (SignedIndex.ofPosList s hs) = multipleZeta s := by
  have hhead' : ∀ hne : SignedIndex.ofPosList s hs ≠ [],
      2 ≤ ((SignedIndex.ofPosList s hs).head hne).abs := by
    rcases s with _ | ⟨c, t⟩
    · intro hne
      exact (hne rfl).elim
    · intro _
      exact hhead (List.cons_ne_nil c t)
  rw [eulerSum_eq_tsum hhead', multipleZeta_def]
  simp_rw [eulerSumTerm_def]
  have hlen : (SignedIndex.ofPosList s hs).length = s.length :=
    SignedIndex.length_ofPosList s hs
  let e : {k : Fin s.length → ℕ // StrictAnti k} ≃
      {k : Fin (SignedIndex.ofPosList s hs).length → ℕ // StrictAnti k} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.val (i.cast hlen), fun _ _ hij ↦ k.property hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.val (i.cast hlen.symm), fun _ _ hij ↦ k.property hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [← (finCongr hlen.symm).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (SignedIndex.ofPosList s hs)[i.cast hlen.symm].sgn ^ (k.val i + 1) /
      ((k.val i + 1 : ℝ) ^ (SignedIndex.ofPosList s hs)[i.cast hlen.symm].abs) =
    1 / ((k.val i + 1 : ℝ) ^ s[i])
  rw [SignedIndex.getElem_ofPosList_sgn, SignedIndex.getElem_ofPosList_abs, one_pow]

/-- On an admissible list of positive weights lifted via `MultipleZeta.SignedIndex.ofPosList`,
`MultipleZeta.eulerStarSum` agrees with `MultipleZeta.multipleZetaStar`. -/
theorem eulerStarSum_pos_eq_multipleZetaStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    eulerStarSum (SignedIndex.ofPosList s hs) = multipleZetaStar s := by
  rw [eulerStarSum_def]
  simp_rw [multipleHarmonicStar_ofPosList]
  exact (tendsto_unsignedHarmonicStar hs hhead).limUnder_eq

/-- On an admissible list of `PNat` weights mapped by `MultipleZeta.SignedIndex.pos`,
`MultipleZeta.eulerSum` agrees with `MultipleZeta.multipleZeta`. -/
theorem eulerSum_map_pos_eq_multipleZeta {l : List ℕ+}
    (hhead : ∀ hne : l ≠ [], 2 ≤ (l.head hne : ℕ)) :
    eulerSum (l.map SignedIndex.pos) = multipleZeta (l.map PNat.val) := by
  have hs : ∀ c ∈ l.map PNat.val, 1 ≤ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
    exact x.property
  have hhead' : ∀ hne : l.map PNat.val ≠ [], 2 ≤ (l.map PNat.val).head hne := by
    rcases l with _ | ⟨x, xs⟩
    · intro hne
      exact (hne rfl).elim
    · intro _
      exact hhead (List.cons_ne_nil x xs)
  rw [SignedIndex.map_pos_eq_ofPosList l hs, eulerSum_pos_eq_multipleZeta hs hhead']

/-- On an admissible list of `PNat` weights mapped by `MultipleZeta.SignedIndex.pos`,
`MultipleZeta.eulerStarSum` agrees with `MultipleZeta.multipleZetaStar`. -/
theorem eulerStarSum_map_pos_eq_multipleZetaStar {l : List ℕ+}
    (hhead : ∀ hne : l ≠ [], 2 ≤ (l.head hne : ℕ)) :
    eulerStarSum (l.map SignedIndex.pos) = multipleZetaStar (l.map PNat.val) := by
  rw [eulerStarSum_def]
  simp_rw [multipleHarmonicStar_map_pos]
  have hs : ∀ c ∈ l.map PNat.val, 1 ≤ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
    exact x.property
  have hhead' : ∀ hne : l.map PNat.val ≠ [], 2 ≤ (l.map PNat.val).head hne := by
    rcases l with _ | ⟨x, xs⟩
    · intro hne
      exact (hne rfl).elim
    · intro _
      exact hhead (List.cons_ne_nil x xs)
  exact (tendsto_unsignedHarmonicStar hs hhead').limUnder_eq

end Convergence

section DepthOneEvaluations

open Filter Finset
open scoped Topology

/-- In depth $1$, the alternating Euler star sum and strict alternating Euler sum coincide:
$\zeta^\star(x) = \zeta(x)$. -/
theorem eulerStarSum_singleton (x : SignedIndex) :
    eulerStarSum [x] = eulerSum [x] := by
  rw [eulerStarSum_def, eulerSum_def]
  simp_rw [multipleHarmonicStar_singleton]

/-- Even-index partial sums of the alternating harmonic series satisfy
$H_{2n}(\overline{1}) = H_n - H_{2n}$. -/
theorem multipleHarmonic_two_mul_neg_one (n : ℕ) :
    multipleHarmonic (2 * n) [SignedIndex.neg 1] =
      (harmonic n : ℝ) - (harmonic (2 * n) : ℝ) := by
  induction n with
  | zero =>
    simp [multipleHarmonic_singleton, harmonic_zero]
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [multipleHarmonic_singleton, h2, Finset.sum_range_succ, Finset.sum_range_succ,
      ← multipleHarmonic_singleton, ih, harmonic_succ, harmonic_succ (2 * n + 1),
      harmonic_succ (2 * n)]
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, (even_two_mul n).neg_pow, one_pow, one_mul]
    have heven : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
      have h2n : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [h2n, (even_two_mul (n + 1)).neg_pow, one_pow]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one, hodd, heven,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    field_simp
    ring

/-- The alternating harmonic partial sums $H_n(\overline{1})$ converge to $-\log 2$ as
$n \to \infty$. -/
theorem tendsto_multipleHarmonic_neg_one :
    Tendsto (fun n ↦ multipleHarmonic n [SignedIndex.neg 1]) atTop (𝓝 (-Real.log 2)) := by
  have heven : Tendsto (fun n : ℕ ↦ multipleHarmonic (2 * n) [SignedIndex.neg 1])
      atTop (𝓝 (-Real.log 2)) := by
    have hmul2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
    have hlim : Tendsto (fun n : ℕ ↦
          ((harmonic n : ℝ) - Real.log n) -
            ((harmonic (2 * n) : ℝ) - Real.log ((2 * n : ℕ) : ℝ)) - Real.log 2)
        atTop (𝓝 (-Real.log 2)) := by
      have h1 := Real.tendsto_harmonic_sub_log
      have h2 : Tendsto (fun n : ℕ ↦ (harmonic (2 * n) : ℝ) - Real.log ((2 * n : ℕ) : ℝ))
          atTop (𝓝 Real.eulerMascheroniConstant) :=
        Real.tendsto_harmonic_sub_log.comp hmul2
      have h3 := (h1.sub h2).sub (tendsto_const_nhds (x := Real.log 2))
      rwa [sub_self, zero_sub] at h3
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [multipleHarmonic_two_mul_neg_one, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hn)]
    ring
  have hodd : Tendsto (fun n : ℕ ↦ multipleHarmonic (2 * n + 1) [SignedIndex.neg 1])
      atTop (𝓝 (-Real.log 2)) := by
    have hstep : ∀ n : ℕ, multipleHarmonic (2 * n + 1) [SignedIndex.neg 1] =
        multipleHarmonic (2 * n) [SignedIndex.neg 1] - 1 / ((2 * n + 1 : ℕ) : ℝ) := by
      intro n
      rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]
      have hpow : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, (even_two_mul n).neg_pow, one_pow, one_mul]
      simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one, hpow]
      push_cast
      ring
    simp_rw [hstep]
    have h2n1 : Tendsto (fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
    have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h2n1
    have h4 := heven.sub hzero
    rwa [sub_zero] at h4
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := heven ε hε
  obtain ⟨N₁, hN₁⟩ := hodd ε hε
  refine ⟨max (2 * N₀) (2 * N₁ + 1), fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hN₀ m (by omega)
  · exact hN₁ m (by omega)

/-- Euler evaluation at weight $\overline{1}$: $\zeta(\overline{1}) = -\log 2$. -/
@[simp, grind =]
theorem eulerSum_neg_one : eulerSum [SignedIndex.neg 1] = -Real.log 2 := by
  rw [eulerSum_def]
  exact tendsto_multipleHarmonic_neg_one.limUnder_eq

/-- Euler star evaluation at weight $\overline{1}$: $\zeta^\star(\overline{1}) = -\log 2$. -/
@[simp, grind =]
theorem eulerStarSum_neg_one : eulerStarSum [SignedIndex.neg 1] = -Real.log 2 := by
  rw [eulerStarSum_singleton, eulerSum_neg_one]

/-- Depth-$1$ alternating Euler evaluation for integer weights $s \ge 2$:
$\zeta(\overline{s}) = (2^{1-s} - 1)\,\zeta(s)$. -/
theorem eulerSum_neg_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    eulerSum [SignedIndex.ofNeg (by omega : 1 ≤ s)] =
      ((2 : ℝ) ^ (1 - (s : ℤ)) - 1) * multipleZeta [s] := by
  have hs1 : 1 ≤ s := by omega
  have hhead : ∀ hne : [SignedIndex.ofNeg hs1] ≠ [],
      2 ≤ ([SignedIndex.ofNeg hs1].head hne).abs := fun _ ↦ hs
  have heuler : eulerSum [SignedIndex.ofNeg hs1] =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ s) := by
    rw [eulerSum_eq_tsum hhead]
    simp_rw [eulerSumTerm_def]
    dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [← strictAntiFinOneEquiv.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Fin.prod_univ_one]
    simp
  have hb : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ s)) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ s)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by omega : 1 < s)
    exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by simp [one_div]
  have ha : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ s)) := by
    refine hb.of_norm_bounded fun k ↦ ?_
    have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ s := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos]
  have hsum : eulerSum [SignedIndex.ofNeg hs1] + multipleZeta [s] =
      (2 : ℝ) ^ (1 - (s : ℤ)) * multipleZeta [s] := by
    rw [heuler, multipleZeta_singleton, ← ha.tsum_add hb]
    let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) ^ s) + 1 / ((k + 1 : ℝ) ^ s)
    have hf : Summable f := ha.add hb
    have hev : Summable (fun m : ℕ ↦ f (2 * m)) :=
      hf.comp_injective fun _ _ h ↦ by omega
    have hod : Summable (fun m : ℕ ↦ f (2 * m + 1)) :=
      hf.comp_injective fun _ _ h ↦ by omega
    rw [← tsum_even_add_odd hev hod]
    have hev_zero : (∑' m : ℕ, f (2 * m)) = 0 := by
      refine (tsum_congr fun m ↦ ?_).trans tsum_zero
      dsimp only [f]
      have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, (even_two_mul m).neg_pow, one_pow, one_mul]
      rw [hpow]
      ring
    have hod_eq : (∑' m : ℕ, f (2 * m + 1)) =
        (2 : ℝ) ^ (1 - (s : ℤ)) * ∑' m : ℕ, 1 / ((m + 1 : ℝ) ^ s) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [f]
      have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        have h2m' : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [h2m', (even_two_mul (m + 1)).neg_pow, one_pow]
      have h2m : ((2 * m + 1 : ℕ) + 1 : ℝ) = 2 * ((m : ℝ) + 1) := by
        push_cast
        ring
      rw [hpow, h2m, mul_pow, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
      field_simp
      ring
    rw [hev_zero, zero_add, hod_eq]
  linarith

/-- Complex Riemann zeta form of the depth-$1$ alternating Euler evaluation for $s \ge 2$:
$\zeta(\overline{s}) = (2^{1-s} - 1)\,\zeta_{\mathrm{Riemann}}(s)$. -/
theorem eulerSum_neg_eq_riemannZeta {s : ℕ} (hs : 2 ≤ s) :
    (eulerSum [SignedIndex.ofNeg (by omega : 1 ≤ s)] : ℂ) =
      ((2 : ℂ) ^ (1 - (s : ℤ)) - 1) * riemannZeta s := by
  rw [eulerSum_neg_of_two_le hs, Complex.ofReal_mul, multipleZeta_singleton_eq_riemannZeta hs]
  congr 1
  push_cast
  rfl

end DepthOneEvaluations

end MultipleZeta
