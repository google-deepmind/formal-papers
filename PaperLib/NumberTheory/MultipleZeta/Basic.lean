module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Multiple Zeta Values, Bounded Antitone Sums, and Depth-Two Stuffle

This module formalizes multiple zeta values (MZVs), multiple zeta star values (MZSVs), bounded
antitone tail tuples and their nested finite harmonic sums, combinatorial growth and summability
bounds via square-root telescoping, depth-$0$ and depth-$1$ evaluations (including agreement with
`riemannZeta`), and the depth-$2$ harmonic stuffle decomposition, following:
* multiple zeta star values $\zeta^\ast(s_1, \dots, s_r)$ over antitone tuples and multiple zeta
  values $\zeta(s_1, \dots, s_r)$ over strictly antitone tuples;
* depth-$0$ evaluations $\zeta^\ast(\varnothing) = \zeta(\varnothing) = 1$ and depth-$1$
  evaluations $\zeta^\ast(s) = \zeta(s) = \sum_{n=0}^\infty \frac{1}{(n+1)^s}$, positivity for
  $s \ge 2$, and complex agreement $(\zeta(s) : \mathbb{C}) = \zeta_{\mathrm{Riemann}}(s)$;
* bounded antitone tail tuples $\mathcal{B}(r, n)$ (`MultipleZeta.BoundedAntitone`), canonical
  head-tail equivalences, and nested finite harmonic sums $S(n, r)$
  (`MultipleZeta.boundedAntitoneSum`) with direct combinatorial bound
  $S(n, r) \le \frac{2^r}{\sqrt{n + 1}}$ and series decomposition of
  $\zeta^\ast(k + 1, 1, \dots, 1)$;
* depth-$2$ partitioning of antitone pairs into strictly antitone and diagonal pairs, unconditional
  summability of $\zeta^\ast(s_1, s_2)$ for $s_1 \ge 2$ and $s_2 \ge 1$, the harmonic stuffle
  identity $\zeta^\ast(s_1, s_2) = \zeta(s_1, s_2) + \zeta(s_1 + s_2)$, and the strict
  non-equality $\zeta^\ast(s_1, s_2) \ne \zeta(s_1, s_2)$.

## Main declarations

- `MultipleZeta.multipleZetaStar`, `MultipleZeta.multipleZeta`: the multiple zeta star value
  $\zeta^\ast(s_1, \dots, s_r)$ and multiple zeta value $\zeta(s_1, \dots, s_r)$
- `MultipleZeta.multipleZeta_singleton_eq_riemannZeta`,
  `MultipleZeta.multipleZetaStar_singleton_eq_riemannZeta`,
  `MultipleZeta.multipleZeta_singleton_pos`: depth-$1$ agreement with `riemannZeta` and strict
  positivity for $s \ge 2$
- `MultipleZeta.BoundedAntitone`, `MultipleZeta.instNontrivialBoundedAntitone`,
  `MultipleZeta.boundedAntitoneSuccEquiv`, `MultipleZeta.antitoneSuccEquiv`: bounded antitone tail
  tuples and head-tail sigma decompositions
- `MultipleZeta.boundedAntitoneSum`, `MultipleZeta.boundedAntitoneSum_le`,
  `MultipleZeta.summable_boundedAntitoneSum_div_pow`,
  `MultipleZeta.multipleZetaStar_cons_replicate_eq`: nested finite harmonic sums $S(n, r)$,
  combinatorial $2^r / \sqrt{n + 1}$ growth bound, summability, and head-indexed series expansion
  of $\zeta^\ast(k + 1, \{1\}^r)$
- `MultipleZeta.antitoneFinTwoEquiv`, `MultipleZeta.multipleZetaStar_pair`,
  `MultipleZeta.multipleZetaStar_pair_ne_multipleZeta_pair`: depth-$2$ antitone pair decomposition,
  harmonic stuffle relation $\zeta^\ast(s_1, s_2) = \zeta(s_1, s_2) + \zeta(s_1 + s_2)$, and
  strict inequality $\zeta^\ast(s_1, s_2) \ne \zeta(s_1, s_2)$
-/

@[expose] public section

namespace MultipleZeta

/-! ### Multiple Zeta Values and Depth-Zero / Depth-One Evaluations -/

section DepthZeroAndOne

/-- The multiple zeta star value (MZSV)
$\zeta^\ast(s_1, \dots, s_r) = \sum_{n_1 \ge n_2 \ge \cdots \ge n_r \ge 1}
\frac{1}{n_1^{s_1} \cdots n_r^{s_r}},$
parameterized by antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ via $n_i = n(i) + 1$. -/
noncomputable def multipleZetaStar (s : List ℕ) : ℝ :=
  ∑' n : {n : Fin s.length → ℕ // Antitone n},
    ∏ i : Fin s.length, 1 / ((n.val i + 1 : ℝ) ^ s[i])

/-- Explicit series definition of the multiple zeta star value $\zeta^\ast(s_1, \dots, s_r)$ over
antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ via $n_i = n(i) + 1$. -/
theorem multipleZetaStar_def (s : List ℕ) :
    multipleZetaStar s =
      ∑' n : {n : Fin s.length → ℕ // Antitone n},
        ∏ i : Fin s.length, 1 / ((n.val i + 1 : ℝ) ^ s[i]) :=
  rfl

/-- The multiple zeta value (MZV)
$\zeta(s_1, \dots, s_r) = \sum_{n_1 > n_2 > \cdots > n_r \ge 1}
\frac{1}{n_1^{s_1} \cdots n_r^{s_r}},$
parameterized by strictly antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ via
$n_i = n(i) + 1$. -/
noncomputable def multipleZeta (s : List ℕ) : ℝ :=
  ∑' n : {n : Fin s.length → ℕ // StrictAnti n},
    ∏ i : Fin s.length, 1 / ((n.val i + 1 : ℝ) ^ s[i])

/-- Explicit series definition of the multiple zeta value $\zeta(s_1, \dots, s_r)$ over strictly
antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ via $n_i = n(i) + 1$. -/
theorem multipleZeta_def (s : List ℕ) :
    multipleZeta s =
      ∑' n : {n : Fin s.length → ℕ // StrictAnti n},
        ∏ i : Fin s.length, 1 / ((n.val i + 1 : ℝ) ^ s[i]) :=
  rfl

/-- Equivalence between antitone sequences of length $0$ in $\mathbb{N}$ and `Unit`. -/
def antitoneFinZeroEquiv : {n : Fin 0 → ℕ // Antitone n} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

/-- Applying `MultipleZeta.antitoneFinZeroEquiv` to any length-$0$ antitone sequence yields the
unique element of `Unit`. -/
@[simp, grind =]
theorem antitoneFinZeroEquiv_apply (n : {n : Fin 0 → ℕ // Antitone n}) :
    antitoneFinZeroEquiv n = () :=
  rfl

/-- Applying the inverse of `MultipleZeta.antitoneFinZeroEquiv` to `u : Unit` and evaluating at
$i : \mathrm{Fin}\,0$ is `Fin.elim0`. -/
@[simp]
theorem antitoneFinZeroEquiv_symm_apply (u : Unit) (i : Fin 0) :
    (antitoneFinZeroEquiv.symm u).val i = i.elim0 :=
  rfl

/-- Equivalence between strictly antitone sequences of length $0$ in $\mathbb{N}$ and `Unit`. -/
def strictAntiFinZeroEquiv : {n : Fin 0 → ℕ // StrictAnti n} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

/-- Applying `MultipleZeta.strictAntiFinZeroEquiv` to any length-$0$ strictly antitone sequence
yields the unique element of `Unit`. -/
@[simp, grind =]
theorem strictAntiFinZeroEquiv_apply (n : {n : Fin 0 → ℕ // StrictAnti n}) :
    strictAntiFinZeroEquiv n = () :=
  rfl

/-- Applying the inverse of `MultipleZeta.strictAntiFinZeroEquiv` to `u : Unit` and evaluating at
$i : \mathrm{Fin}\,0$ is `Fin.elim0`. -/
@[simp]
theorem strictAntiFinZeroEquiv_symm_apply (u : Unit) (i : Fin 0) :
    (strictAntiFinZeroEquiv.symm u).val i = i.elim0 :=
  rfl

/-- The empty-depth multiple zeta star value is $\zeta^\ast(\varnothing) = 1$. -/
@[simp, grind =]
theorem multipleZetaStar_nil : multipleZetaStar [] = 1 := by
  rw [multipleZetaStar_def]
  dsimp only [List.length_nil]
  rw [← antitoneFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- The empty-depth multiple zeta value is $\zeta(\varnothing) = 1$. -/
@[simp, grind =]
theorem multipleZeta_nil : multipleZeta [] = 1 := by
  rw [multipleZeta_def]
  dsimp only [List.length_nil]
  rw [← strictAntiFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- Equivalence between antitone sequences of length $1$ in $\mathbb{N}$ and $\mathbb{N}$ by
evaluating at $0$. -/
def antitoneFinOneEquiv : {n : Fin 1 → ℕ // Antitone n} ≃ ℕ where
  toFun n := n.val 0
  invFun m := ⟨fun _ ↦ m, antitone_const⟩
  left_inv n := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := rfl

/-- `MultipleZeta.antitoneFinOneEquiv` evaluates a length-$1$ antitone sequence at $0$. -/
@[simp, grind =]
theorem antitoneFinOneEquiv_apply (n : {n : Fin 1 → ℕ // Antitone n}) :
    antitoneFinOneEquiv n = n.val 0 :=
  rfl

/-- The inverse of `MultipleZeta.antitoneFinOneEquiv` at $m$ is the constant length-$1$ sequence
with value $m$. -/
@[simp, grind =]
theorem antitoneFinOneEquiv_symm_apply (m : ℕ) (i : Fin 1) :
    (antitoneFinOneEquiv.symm m).val i = m :=
  rfl

/-- Equivalence between strictly antitone sequences of length $1$ in $\mathbb{N}$ and $\mathbb{N}$
by evaluating at $0$. -/
def strictAntiFinOneEquiv : {n : Fin 1 → ℕ // StrictAnti n} ≃ ℕ where
  toFun n := n.val 0
  invFun m := ⟨fun _ ↦ m, fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne⟩
  left_inv n := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := rfl

/-- `MultipleZeta.strictAntiFinOneEquiv` evaluates a length-$1$ strictly antitone sequence at
$0$. -/
@[simp, grind =]
theorem strictAntiFinOneEquiv_apply (n : {n : Fin 1 → ℕ // StrictAnti n}) :
    strictAntiFinOneEquiv n = n.val 0 :=
  rfl

/-- The inverse of `MultipleZeta.strictAntiFinOneEquiv` at $m$ is the constant length-$1$ sequence
with value $m$. -/
@[simp, grind =]
theorem strictAntiFinOneEquiv_symm_apply (m : ℕ) (i : Fin 1) :
    (strictAntiFinOneEquiv.symm m).val i = m :=
  rfl

/-- In depth $1$, the multiple zeta star value is
$\zeta^\ast(s) = \sum_{n=0}^\infty \frac{1}{(n + 1)^s}$. -/
@[simp, grind =]
theorem multipleZetaStar_singleton (s : ℕ) :
    multipleZetaStar [s] = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s) := by
  rw [multipleZetaStar_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← antitoneFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- In depth $1$, the multiple zeta value is
$\zeta(s) = \sum_{n=0}^\infty \frac{1}{(n + 1)^s}$. -/
@[simp, grind =]
theorem multipleZeta_singleton (s : ℕ) :
    multipleZeta [s] = ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ s) := by
  rw [multipleZeta_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← strictAntiFinOneEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- In depth $1$, the multiple zeta star value and multiple zeta value coincide:
$\zeta^\ast(s) = \zeta(s)$. -/
theorem multipleZetaStar_singleton_eq_multipleZeta_singleton (s : ℕ) :
    multipleZetaStar [s] = multipleZeta [s] := by
  rw [multipleZetaStar_singleton, multipleZeta_singleton]

/-- For an integer $s \ge 2$, the depth-$1$ multiple zeta value $\zeta(s)$ agrees with the
Riemann zeta function `riemannZeta` at $s$. -/
theorem multipleZeta_singleton_eq_riemannZeta {s : ℕ} (hs : 2 ≤ s) :
    (multipleZeta [s] : ℂ) = riemannZeta s := by
  have hs1 : 1 < (s : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < s)
  rw [multipleZeta_singleton, zeta_eq_tsum_one_div_nat_add_one_cpow hs1, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rw [Complex.cpow_natCast]

/-- For an integer $s \ge 2$, the depth-$1$ multiple zeta star value $\zeta^\ast(s)$ agrees with
the Riemann zeta function `riemannZeta` at $s$. -/
theorem multipleZetaStar_singleton_eq_riemannZeta {s : ℕ} (hs : 2 ≤ s) :
    (multipleZetaStar [s] : ℂ) = riemannZeta s := by
  rw [multipleZetaStar_singleton_eq_multipleZeta_singleton,
    multipleZeta_singleton_eq_riemannZeta hs]

/-- For an integer $s \ge 2$, the depth-$1$ multiple zeta value $\zeta(s)$ is strictly positive. -/
theorem multipleZeta_singleton_pos {s : ℕ} (hs : 2 ≤ s) : 0 < multipleZeta [s] := by
  rw [multipleZeta_singleton]
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ s)) := by
    have h := ((Real.summable_nat_pow_inv (p := s)).mpr (by omega)).comp_injective
      (add_left_injective 1)
    simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using h
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (((0 : ℕ) + 1 : ℝ) ^ s)) ?_
  exact hsum.le_tsum 0 fun k _ ↦ by positivity

end DepthZeroAndOne

/-! ### Bounded Antitone Tuples and Nested Finite Harmonic Sums -/

section BoundedAntitoneSums

open Finset

/-- Antitone tuples of length $r$ with entries in $\mathrm{Fin}(n + 1)$, representing
non-increasing tail indices $n_2 \ge \cdots \ge n_{r+1}$ bounded above by $n_1 = n$. -/
abbrev BoundedAntitone (r n : ℕ) : Type :=
  {m : Fin r → Fin (n + 1) // Antitone m}

/-- Nonempty bounded antitone tuple spaces with positive upper bound $n + 1$ contain at least two
distinct elements, witnessed by the constant-$0$ and constant-$1$ tuples. -/
instance instNontrivialBoundedAntitone (r n : ℕ) :
    Nontrivial (BoundedAntitone (r + 1) (n + 1)) := by
  refine ⟨⟨fun _ ↦ ⟨0, Nat.zero_lt_succ (n + 1)⟩, antitone_const⟩,
    ⟨fun _ ↦ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩, antitone_const⟩, ?_⟩
  intro h
  exact Nat.zero_ne_one (congr_arg (fun m ↦ (m.val 0).val) h)

/-- Equivalence between `MultipleZeta.BoundedAntitone` at $(0, n)$ and `Unit`. -/
def boundedAntitoneZeroEquiv (n : ℕ) : BoundedAntitone 0 n ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

/-- Applying `MultipleZeta.boundedAntitoneZeroEquiv` at $n$ to any tuple of length $0$ yields the
unique element of `Unit`. -/
@[simp, grind =]
theorem boundedAntitoneZeroEquiv_apply (n : ℕ) (m : BoundedAntitone 0 n) :
    boundedAntitoneZeroEquiv n m = () :=
  rfl

/-- Applying the inverse of `MultipleZeta.boundedAntitoneZeroEquiv` to `u : Unit` and evaluating at
$i : \mathrm{Fin}\,0$ is `Fin.elim0`. -/
@[simp]
theorem boundedAntitoneZeroEquiv_symm_apply (n : ℕ) (u : Unit) (i : Fin 0) :
    ((boundedAntitoneZeroEquiv n).symm u).val i = i.elim0 :=
  rfl

private lemma antitone_fin_cons {α : Type*} [Preorder α] {r : ℕ} {head : α} {tail : Fin r → α}
    (hhead : ∀ i : Fin r, tail i ≤ head) (htail : Antitone tail) :
    Antitone (Fin.cons head tail) := by
  intro i₁ i₂
  refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
    refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
  · exact le_rfl
  · simp only [Fin.cons_zero, Fin.cons_succ]
    exact hhead i₂'
  · exact (not_le_of_gt (Fin.succ_pos i₁') hi).elim
  · simp only [Fin.cons_succ]
    exact htail (Fin.succ_le_succ_iff.mp hi)

/-- Equivalence splitting a bounded antitone tuple of length $r + 1$ bounded by $n$ into its head
$j \in \mathrm{Fin}(n + 1)$ and a tail of length $r$ bounded by $j$. -/
def boundedAntitoneSuccEquiv (r n : ℕ) :
    BoundedAntitone (r + 1) n ≃ Σ j : Fin (n + 1), BoundedAntitone r j.val where
  toFun m :=
    ⟨m.val 0, ⟨fun i ↦ ⟨(m.val i.succ).val, Nat.lt_succ_of_le (m.property (Fin.zero_le i.succ))⟩,
      fun _ _ hi ↦ m.property (Fin.succ_le_succ_iff.mpr hi)⟩⟩
  invFun p :=
    ⟨Fin.cons p.1 (fun i ↦ ⟨(p.2.val i).val,
        Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (p.2.val i).isLt) p.1.isLt⟩),
      by
        exact antitone_fin_cons (fun i ↦ Nat.le_of_lt_succ (p.2.val i).isLt) fun _ _ hi ↦
          p.2.property hi⟩
  left_inv m := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

/-- The first component of `MultipleZeta.boundedAntitoneSuccEquiv` at $m$ is the head entry
$m_0$. -/
@[simp, grind =]
theorem boundedAntitoneSuccEquiv_apply_fst (r n : ℕ) (m : BoundedAntitone (r + 1) n) :
    (boundedAntitoneSuccEquiv r n m).1 = m.val 0 :=
  rfl

/-- The $i$-th tail entry of `MultipleZeta.boundedAntitoneSuccEquiv` at $m$ has value $m_{i+1}$. -/
@[simp, grind =]
theorem boundedAntitoneSuccEquiv_apply_snd_coe (r n : ℕ) (m : BoundedAntitone (r + 1) n)
    (i : Fin r) :
    (((boundedAntitoneSuccEquiv r n m).2).val i : ℕ) = (m.val i.succ : ℕ) :=
  rfl

/-- Evaluating the inverse of `MultipleZeta.boundedAntitoneSuccEquiv` on $p$ at $0$ gives the head
component $p_1$. -/
@[simp, grind =]
theorem boundedAntitoneSuccEquiv_symm_apply_zero (r n : ℕ)
    (p : Σ j : Fin (n + 1), BoundedAntitone r j.val) :
    ((boundedAntitoneSuccEquiv r n).symm p).val 0 = p.1 :=
  rfl

/-- Evaluating the inverse of `MultipleZeta.boundedAntitoneSuccEquiv` on $p$ at `Fin.succ` of $i$
gives the $i$-th tail entry of $p$. -/
@[simp, grind =]
theorem boundedAntitoneSuccEquiv_symm_apply_succ (r n : ℕ)
    (p : Σ j : Fin (n + 1), BoundedAntitone r j.val) (i : Fin r) :
    (((boundedAntitoneSuccEquiv r n).symm p).val i.succ : ℕ) = (p.2.val i : ℕ) :=
  rfl

/-- Equivalence splitting an antitone sequence of length $r + 1$ in $\mathbb{N}$ into its head
$n \in \mathbb{N}$ and a tail in `MultipleZeta.BoundedAntitone` at $(r, n)$. -/
def antitoneSuccEquiv (r : ℕ) :
    {m : Fin (r + 1) → ℕ // Antitone m} ≃ Σ n : ℕ, BoundedAntitone r n where
  toFun m :=
    ⟨m.val 0, ⟨fun i ↦ ⟨m.val i.succ, Nat.lt_succ_of_le (m.property (Fin.zero_le i.succ))⟩,
      fun _ _ hi ↦ m.property (Fin.succ_le_succ_iff.mpr hi)⟩⟩
  invFun p :=
    ⟨Fin.cons p.1 (fun i ↦ (p.2.val i).val),
      by
        exact antitone_fin_cons (fun i ↦ Nat.le_of_lt_succ (p.2.val i).isLt) fun _ _ hi ↦
          p.2.property hi⟩
  left_inv m := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

/-- The first component of `MultipleZeta.antitoneSuccEquiv` at $m$ is the head entry $m_0$. -/
@[simp, grind =]
theorem antitoneSuccEquiv_apply_fst (r : ℕ) (m : {m : Fin (r + 1) → ℕ // Antitone m}) :
    (antitoneSuccEquiv r m).1 = m.val 0 :=
  rfl

/-- The $i$-th tail entry of `MultipleZeta.antitoneSuccEquiv` at $m$ has value $m_{i+1}$. -/
@[simp, grind =]
theorem antitoneSuccEquiv_apply_snd_coe (r : ℕ) (m : {m : Fin (r + 1) → ℕ // Antitone m})
    (i : Fin r) :
    (((antitoneSuccEquiv r m).2).val i : ℕ) = m.val i.succ :=
  rfl

/-- Evaluating the inverse of `MultipleZeta.antitoneSuccEquiv` on $p$ at $0$ gives the head
component $p_1$. -/
@[simp, grind =]
theorem antitoneSuccEquiv_symm_apply_zero (r : ℕ) (p : Σ n : ℕ, BoundedAntitone r n) :
    ((antitoneSuccEquiv r).symm p).val 0 = p.1 :=
  rfl

/-- Evaluating the inverse of `MultipleZeta.antitoneSuccEquiv` on $p$ at `Fin.succ` of $i$ gives
the $i$-th tail entry of $p$. -/
@[simp, grind =]
theorem antitoneSuccEquiv_symm_apply_succ (r : ℕ) (p : Σ n : ℕ, BoundedAntitone r n) (i : Fin r) :
    ((antitoneSuccEquiv r).symm p).val i.succ = (p.2.val i : ℕ) :=
  rfl

/-- The finite nested harmonic sum
$S(n, r) = \frac{1}{n + 1} \sum_{n \ge m_1 \ge \cdots \ge m_r \ge 0}
\prod_{i=1}^r \frac{1}{m_i + 1}$ over `MultipleZeta.BoundedAntitone` at $(r, n)$. -/
noncomputable def boundedAntitoneSum (n r : ℕ) : ℝ :=
  (1 / (n + 1 : ℝ)) *
    ∑ m : BoundedAntitone r n, ∏ i : Fin r, (1 / ((m.val i : ℕ) + 1 : ℝ))

/-- Explicit finite sum formula for `MultipleZeta.boundedAntitoneSum` at $(n, r)$. -/
theorem boundedAntitoneSum_def (n r : ℕ) :
    boundedAntitoneSum n r =
      (1 / (n + 1 : ℝ)) *
        ∑ m : BoundedAntitone r n, ∏ i : Fin r, (1 / ((m.val i : ℕ) + 1 : ℝ)) :=
  rfl

/-- For every $n, r \in \mathbb{N}$, the nested finite harmonic sum
`MultipleZeta.boundedAntitoneSum` at $(n, r)$ is nonnegative. -/
theorem boundedAntitoneSum_nonneg (n r : ℕ) : 0 ≤ boundedAntitoneSum n r := by
  rw [boundedAntitoneSum_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- At $r = 0$, the bounded antitone harmonic sum is $S(n, 0) = \frac{1}{n + 1}$. -/
@[simp, grind =]
theorem boundedAntitoneSum_zero (n : ℕ) :
    boundedAntitoneSum n 0 = 1 / (n + 1 : ℝ) := by
  rw [boundedAntitoneSum_def, ← (boundedAntitoneZeroEquiv n).symm.sum_comp]
  simp only [univ_unique, PUnit.default_eq_unit, univ_eq_empty, prod_empty, sum_const,
    card_singleton, one_smul, mul_one]

/-- Recursive decomposition of `MultipleZeta.boundedAntitoneSum` along the first tail index:
$S(n, r + 1) = \frac{1}{n + 1} \sum_{j=0}^n S(j, r)$. -/
theorem boundedAntitoneSum_succ (n r : ℕ) :
    boundedAntitoneSum n (r + 1) =
      (1 / (n + 1 : ℝ)) * ∑ j ∈ range (n + 1), boundedAntitoneSum j r := by
  simp only [boundedAntitoneSum_def]
  rw [← (boundedAntitoneSuccEquiv r n).symm.sum_comp, Fintype.sum_sigma]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.prod_univ_succ]
  rfl

private lemma one_div_sqrt_succ_le (j : ℕ) :
    1 / Real.sqrt (j + 1 : ℝ) ≤ 2 * (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt (j + 1 : ℝ) := Real.sqrt_pos.mpr hj1
  have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt (j + 1 : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hdiff : (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)) *
      (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) = 1 := by
    rw [← sq_sub_sq, Real.sq_sqrt hj1.le, Real.sq_sqrt hj0, add_sub_cancel_left]
  rw [div_le_iff₀ hsq_pos]
  nlinarith

private lemma sum_one_div_sqrt_succ_le (n : ℕ) :
    (∑ j ∈ range (n + 1), 1 / Real.sqrt (j + 1 : ℝ)) ≤ 2 * Real.sqrt (n + 1 : ℝ) := by
  calc
    (∑ j ∈ range (n + 1), 1 / Real.sqrt (j + 1 : ℝ)) ≤
        ∑ j ∈ range (n + 1), (2 * Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 * Real.sqrt (j : ℝ)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa only [Nat.cast_add, Nat.cast_one, mul_sub] using one_div_sqrt_succ_le j
    _ = 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((0 : ℕ) : ℝ) :=
      Finset.sum_range_sub (fun j : ℕ ↦ 2 * Real.sqrt (j : ℝ)) (n + 1)
    _ = 2 * Real.sqrt (n + 1 : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero]

/-- Combinatorial growth bound on `MultipleZeta.boundedAntitoneSum`: for all $r, n \in \mathbb{N}$,
$S(n, r) \le \frac{2^r}{\sqrt{n + 1}}$. -/
theorem boundedAntitoneSum_le (r n : ℕ) :
    boundedAntitoneSum n r ≤ 2 ^ r / Real.sqrt (n + 1 : ℝ) := by
  induction r generalizing n with
  | zero =>
    rw [boundedAntitoneSum_zero, pow_zero]
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hsq_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hn1 : (1 : ℝ) ≤ Real.sqrt (n + 1 : ℝ) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmul : Real.sqrt (n + 1 : ℝ) ≤ n + 1 := by
      calc
        Real.sqrt (n + 1 : ℝ) = 1 * Real.sqrt (n + 1 : ℝ) := (one_mul _).symm
        _ ≤ Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) := by gcongr
        _ = n + 1 := Real.mul_self_sqrt hn_pos.le
    exact one_div_le_one_div_of_le hsq_pos hmul
  | succ r ih =>
    rw [boundedAntitoneSum_succ]
    have hsum : (∑ j ∈ range (n + 1), boundedAntitoneSum j r) ≤
        2 ^ (r + 1) * Real.sqrt (n + 1 : ℝ) := by
      calc
        (∑ j ∈ range (n + 1), boundedAntitoneSum j r) ≤
            ∑ j ∈ range (n + 1), 2 ^ r * (1 / Real.sqrt (j + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [one_div]
          simpa only [div_eq_mul_inv] using ih j
        _ = 2 ^ r * ∑ j ∈ range (n + 1), 1 / Real.sqrt (j + 1 : ℝ) := by
          rw [← Finset.mul_sum]
        _ ≤ 2 ^ r * (2 * Real.sqrt (n + 1 : ℝ)) := by
          gcongr
          exact sum_one_div_sqrt_succ_le n
        _ = 2 ^ (r + 1) * Real.sqrt (n + 1 : ℝ) := by ring
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    calc
      1 / (n + 1 : ℝ) * ∑ j ∈ range (n + 1), boundedAntitoneSum j r ≤
          1 / (n + 1 : ℝ) * (2 ^ (r + 1) * Real.sqrt (n + 1 : ℝ)) := by gcongr
      _ = 2 ^ (r + 1) *
          (Real.sqrt (n + 1 : ℝ) / (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ))) := by
        rw [Real.mul_self_sqrt hn_pos.le]
        ring
      _ = 2 ^ (r + 1) / Real.sqrt (n + 1 : ℝ) := by
        have hsq_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        rw [div_mul_cancel_left₀ hsq_ne, div_eq_mul_inv]

/-- For every integer $k \ge 1$ and $r \in \mathbb{N}$, the series
$\sum_{n=0}^\infty \frac{S(n, r)}{(n + 1)^k}$ is summable, where $S(n, r)$ is
`MultipleZeta.boundedAntitoneSum` at $(n, r)$. -/
theorem summable_boundedAntitoneSum_div_pow {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Summable (fun n : ℕ ↦ boundedAntitoneSum n r / ((n + 1 : ℝ) ^ k)) := by
  have hp : Summable (fun n : ℕ ↦ (2 ^ r : ℝ) * ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    refine Summable.mul_left _ ?_
    have h := ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).comp_injective
      (add_left_injective 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (boundedAntitoneSum_nonneg n r) (by positivity))
    (fun n ↦ ?_) hp
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hpow : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ hn1 hk
  have hrpow : Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ) = (n + 1 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn_pos.ne']
    norm_num
  calc
    boundedAntitoneSum n r / ((n + 1 : ℝ) ^ k) ≤
        (2 ^ r / Real.sqrt (n + 1 : ℝ)) / (n + 1 : ℝ) :=
      div_le_div₀ (by positivity) (boundedAntitoneSum_le r n) hn_pos hpow
    _ = (2 ^ r : ℝ) * ((Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ))⁻¹) := by
      rw [div_div, div_eq_mul_inv]
    _ = (2 ^ r : ℝ) * ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow]

private lemma tsum_sigma_of_nonneg {α : Type*} {β : α → Type*} {f : (Σ x, β x) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hβ : ∀ x, Summable (fun y ↦ f ⟨x, y⟩)) :
    (∑' z : Σ x, β x, f z) = ∑' x : α, ∑' y : β x, f ⟨x, y⟩ := by
  by_cases h : Summable f
  · exact h.tsum_sigma' hβ
  · have h' : ¬ Summable (fun x ↦ ∑' y, f ⟨x, y⟩) :=
      fun h₂ ↦ h ((summable_sigma_of_nonneg hf).mpr ⟨hβ, h₂⟩)
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

/-- For $k, r \in \mathbb{N}$, the multiple zeta star value $\zeta^\ast(k + 1, \{1\}^r)$ decomposes
by head index $n$ as $\sum_{n=0}^\infty \frac{S(n, r)}{(n + 1)^k}$, where $S(n, r)$ is
`MultipleZeta.boundedAntitoneSum` at $(n, r)$. -/
theorem multipleZetaStar_cons_replicate_eq (k r : ℕ) :
    multipleZetaStar ((k + 1) :: List.replicate r 1) =
      ∑' n : ℕ, boundedAntitoneSum n r / ((n + 1 : ℝ) ^ k) := by
  let G : ℕ → ℝ := fun m ↦
    ∑' n : {n : Fin (m + 1) → ℕ // Antitone n},
      (1 / ((n.val 0 + 1 : ℝ) ^ (k + 1))) * ∏ i : Fin m, (1 / (n.val i.succ + 1 : ℝ))
  have h1 : multipleZetaStar ((k + 1) :: List.replicate r 1) = G (List.replicate r 1).length := by
    rw [multipleZetaStar_def]
    refine tsum_congr fun n ↦ ?_
    dsimp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.getElem_replicate,
      pow_one]
  rw [h1, List.length_replicate]
  dsimp only [G]
  rw [← (antitoneSuccEquiv r).symm.tsum_eq]
  rw [tsum_sigma_of_nonneg
    (fun z ↦ by positivity)
    (fun n ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, boundedAntitoneSum_def]
  simp only [antitoneSuccEquiv_symm_apply_zero, antitoneSuccEquiv_symm_apply_succ]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pow_succ' (n + 1 : ℝ) k, ← div_div, div_mul_eq_mul_div]

end BoundedAntitoneSums

/-! ### Depth-Two Harmonic Stuffle Decomposition -/

section DepthTwoStuffle

/-- Equivalence partitioning antitone pairs $(n_0, n_1)$ in $\mathbb{N}$ into strictly antitone
pairs $n_0 > n_1$ and diagonal pairs $n_0 = n_1$. -/
def antitoneFinTwoEquiv :
    {n : Fin 2 → ℕ // Antitone n} ≃ {n : Fin 2 → ℕ // StrictAnti n} ⊕ ℕ where
  toFun m :=
    if h : m.val 1 < m.val 0 then
      Sum.inl ⟨m.val, fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (lt_irrefl _ hij).elim
        · exact h
        · exact (not_lt_of_ge (Fin.zero_le 1) hij).elim
        · exact (lt_irrefl _ hij).elim⟩
    else
      Sum.inr (m.val 0)
  invFun x :=
    match x with
    | Sum.inl m => ⟨m.val, m.property.antitone⟩
    | Sum.inr n => ⟨fun _ ↦ n, antitone_const⟩
  left_inv m := by
    have hle : m.val 1 ≤ m.val 0 := m.property (Fin.zero_le 1)
    by_cases h : m.val 1 < m.val 0
    · simp only [h, ↓reduceDIte]
    · have heq : m.val 1 = m.val 0 := le_antisymm hle (not_lt.mp h)
      simp only [h, ↓reduceDIte]
      ext i
      fin_cases i
      · rfl
      · exact heq.symm
  right_inv x := by
    rcases x with m | n
    · have h : m.val 1 < m.val 0 := m.property Fin.zero_lt_one
      simp only [h, ↓reduceDIte]
    · simp only [lt_self_iff_false, ↓reduceDIte]

/-- `MultipleZeta.antitoneFinTwoEquiv` sends an antitone pair $m$ with $m_1 < m_0$ to the
`Sum.inl` branch of strictly antitone pairs. -/
@[simp, grind =]
theorem antitoneFinTwoEquiv_apply_of_lt (m : {n : Fin 2 → ℕ // Antitone n})
    (h : m.val 1 < m.val 0) :
    antitoneFinTwoEquiv m = Sum.inl ⟨m.val, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact h
      · exact (not_lt_of_ge (Fin.zero_le 1) hij).elim
      · exact (lt_irrefl _ hij).elim⟩ := by
  simp only [antitoneFinTwoEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte]

/-- `MultipleZeta.antitoneFinTwoEquiv` sends an antitone pair $m$ with $\neg (m_1 < m_0)$ to
`Sum.inr` of $m_0$. -/
@[simp, grind =]
theorem antitoneFinTwoEquiv_apply_of_not_lt (m : {n : Fin 2 → ℕ // Antitone n})
    (h : ¬ m.val 1 < m.val 0) :
    antitoneFinTwoEquiv m = Sum.inr (m.val 0) := by
  simp only [antitoneFinTwoEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte]

/-- The inverse of `MultipleZeta.antitoneFinTwoEquiv` on `Sum.inl` of $m$ returns the underlying
sequence of $m$. -/
@[simp, grind =]
theorem antitoneFinTwoEquiv_symm_inl_apply (m : {n : Fin 2 → ℕ // StrictAnti n}) (i : Fin 2) :
    (antitoneFinTwoEquiv.symm (Sum.inl m)).val i = m.val i :=
  rfl

/-- The inverse of `MultipleZeta.antitoneFinTwoEquiv` on `Sum.inr` of $n$ returns the constant
pair $(n, n)$. -/
@[simp, grind =]
theorem antitoneFinTwoEquiv_symm_inr_apply (n : ℕ) (i : Fin 2) :
    (antitoneFinTwoEquiv.symm (Sum.inr n)).val i = n :=
  rfl

/-- The series defining the depth-$2$ multiple zeta star value $\zeta^\ast(2, 1)$ is summable. -/
theorem summable_multipleZetaStar_two_one :
    Summable (fun m : {n : Fin 2 → ℕ // Antitone n} ↦
      ∏ i : Fin 2, 1 / ((m.val i + 1 : ℝ) ^ ([2, 1] : List ℕ)[i])) := by
  have heq : (fun m : {n : Fin 2 → ℕ // Antitone n} ↦
      ∏ i : Fin 2, 1 / ((m.val i + 1 : ℝ) ^ ([2, 1] : List ℕ)[i])) =
    (fun m : {n : Fin 2 → ℕ // Antitone n} ↦
      (1 / ((m.val 0 + 1 : ℝ) ^ 2)) * (1 / (m.val 1 + 1 : ℝ))) := by
    ext m
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_one,
      List.getElem_cons_succ, pow_one]
  rw [heq, ← (antitoneSuccEquiv 1).symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun z ↦ by
      dsimp only [Function.comp_apply]
      positivity)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have hsum : (fun x : ℕ ↦ ∑' y : BoundedAntitone 1 x,
      ((fun m : {n : Fin 2 → ℕ // Antitone n} ↦
         (1 / ((m.val 0 + 1 : ℝ) ^ 2)) * (1 / (m.val 1 + 1 : ℝ))) ∘
          (antitoneSuccEquiv 1).symm) ⟨x, y⟩) =
      fun n : ℕ ↦ boundedAntitoneSum n 1 / ((n + 1 : ℝ) ^ 1) := by
    ext n
    rw [tsum_fintype, pow_one, boundedAntitoneSum_def]
    simp only [Function.comp_apply, antitoneSuccEquiv_symm_apply_zero]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Fin.prod_univ_one]
    have h1 : ((antitoneSuccEquiv 1).symm ⟨n, y⟩).val 1 = (y.val 0 : ℕ) :=
      antitoneSuccEquiv_symm_apply_succ 1 ⟨n, y⟩ 0
    rw [h1, sq, ← div_div, div_mul_eq_mul_div]
  rw [hsum]
  exact summable_boundedAntitoneSum_div_pow le_rfl 1

/-- For integers $s_1 \ge 2$ and $s_2 \ge 1$, the series defining the depth-$2$ multiple zeta star
value $\zeta^\ast(s_1, s_2)$ is summable. -/
theorem summable_multipleZetaStar_pair {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    Summable (fun m : {n : Fin 2 → ℕ // Antitone n} ↦
      ∏ i : Fin 2, 1 / ((m.val i + 1 : ℝ) ^ ([s₁, s₂] : List ℕ)[i])) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    summable_multipleZetaStar_two_one
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have h0 : (1 : ℝ) ≤ m.val 0 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m.val 0)]
  have h1 : (1 : ℝ) ≤ m.val 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m.val 1)]
  simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_one,
    List.getElem_cons_succ]
  gcongr

/-- For integers $s_1 \ge 2$ and $s_2 \ge 1$, the depth-$2$ multiple zeta star value satisfies the
harmonic stuffle relation $\zeta^\ast(s_1, s_2) = \zeta(s_1, s_2) + \zeta(s_1 + s_2)$. -/
theorem multipleZetaStar_pair {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    multipleZetaStar [s₁, s₂] =
      multipleZeta [s₁, s₂] + multipleZeta [s₁ + s₂] := by
  let f : {n : Fin 2 → ℕ // Antitone n} → ℝ :=
    fun m ↦ ∏ i : Fin 2, 1 / ((m.val i + 1 : ℝ) ^ ([s₁, s₂] : List ℕ)[i])
  have hsum : Summable (fun c ↦ f (antitoneFinTwoEquiv.symm c)) :=
    antitoneFinTwoEquiv.symm.summable_iff.mpr (summable_multipleZetaStar_pair hs₁ hs₂)
  have hlhs : multipleZetaStar [s₁, s₂] = ∑' m : {n : Fin 2 → ℕ // Antitone n}, f m := rfl
  rw [hlhs, ← antitoneFinTwoEquiv.symm.tsum_eq,
    Summable.tsum_sum (f := fun c ↦ f (antitoneFinTwoEquiv.symm c))
      (hsum.comp_injective Sum.inl_injective) (hsum.comp_injective Sum.inr_injective)]
  congr 1
  rw [multipleZeta_singleton]
  refine tsum_congr fun n ↦ ?_
  dsimp only [f]
  rw [Fin.prod_univ_two]
  simp only [Fin.isValue, antitoneFinTwoEquiv_symm_inr_apply, Fin.getElem_fin, Fin.val_zero,
    List.getElem_cons_zero, one_div, Fin.val_one, List.getElem_cons_succ, pow_add, mul_inv_rev,
    mul_comm]

/-- In depth $2$, for integers $s_1 \ge 2$ and $s_2 \ge 1$, the multiple zeta star value
$\zeta^\ast(s_1, s_2)$ is strictly distinct from the multiple zeta value $\zeta(s_1, s_2)$:
replacing the weak inequality $n_1 \ge n_2$ by strict inequality $n_1 > n_2$ changes the value of
the series. -/
theorem multipleZetaStar_pair_ne_multipleZeta_pair {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    multipleZetaStar [s₁, s₂] ≠ multipleZeta [s₁, s₂] := by
  rw [multipleZetaStar_pair hs₁ hs₂]
  have hpos : 0 < multipleZeta [s₁ + s₂] := multipleZeta_singleton_pos (by omega)
  linarith

end DepthTwoStuffle

end MultipleZeta
