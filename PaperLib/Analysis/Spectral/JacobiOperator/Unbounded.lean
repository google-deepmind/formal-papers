/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries

/-!
# Unbounded Half-Line Jacobi Operators and the Limit-Point Criterion

Theory of unbounded half-line Jacobi operators on $\ell^2(\mathbb{N}; \mathbb{C})$ with arbitrary
real coefficient sequences $a, b : \mathbb{N} \to \mathbb{R}$: the formal half-line difference
expression, discrete Wronskian, Green's summation-by-parts identity, Plücker identity, minimal
(finitely supported) and maximal operators, the fundamental adjoint identity
$J_{\min}^* = J_{\max}$, the deficiency-index essential self-adjointness criterion, the
limit-point essential self-adjointness criterion from a non-$\ell^2$ real formal solution via
discrete Grönwall, unitary transfer to an arbitrary Hilbert basis, and an unbounded
Carleman-failing witness.

## Main declarations

* `halfLineFormalDiff`, `halfLineWronskian`: formal half-line Jacobi difference expression and
  discrete Wronskian, with algebraic and conjugation `@[simp]` lemmas.
* `sum_halfLineFormalDiff_sub`, `halfLineWronskian_plucker`,
  `eq_zero_of_halfLineFormalDiff_eq_smul_of_zero`: Green's identity, the three-solution Plücker
  identity, and vanishing of formal eigensolutions with zero initial value.
* `finiteSupportSubmodule`, `mem_finiteSupportSubmodule_iff`, `dense_finiteSupportSubmodule`,
  `minimalHalfLineJacobi`, `maximalHalfLineJacobi`,
  `minimalHalfLineJacobi_le_maximalHalfLineJacobi`, `isFormalAdjoint_minimalHalfLineJacobi`,
  `adjoint_minimalHalfLineJacobi`: minimal and maximal half-line Jacobi operators and the identity
  $J_{\min}^* = J_{\max}$.
* `isEssentiallySelfAdjoint_of_ker_adjoint_eq_bot`: von Neumann deficiency-index criterion for
  essential self-adjointness of densely defined symmetric operators on a complex Hilbert space.
* `eq_zero_of_maximalHalfLineJacobi_apply_eq_smul`,
  `isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq`,
  `closure_minimalHalfLineJacobi_eq_maximal`,
  `isSelfAdjoint_maximalHalfLineJacobi_of_not_summable_sq`,
  `closure_eq_maximalHalfLineJacobi_of_le_of_isFormalAdjoint`: half-line limit-point criterion
  from a non-$\ell^2$ real formal solution and uniqueness of symmetric extensions.
* `eq_conj_minimalHalfLineJacobi`, `isEssentiallySelfAdjoint_of_hilbertBasis_jacobi`,
  `closure_eq_of_hilbertBasis_jacobi_of_le_of_isFormalAdjoint`: unitary transfer to any complex
  Hilbert space equipped with a `HilbertBasis ℕ ℂ H`.
* `isEssentiallySelfAdjoint_carlemanFailing`, `summable_inv_carlemanFailingA`,
  `not_bddAbove_carlemanFailingA`: concrete unbounded Carleman-failing essential self-adjointness
  witness.

## References

* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, AMS (2000),
  Chapter 2.
* B. Simon, *The Classical Moment Problem as a Self-Adjoint Finite Difference Operator*,
  Adv. Math. 137 (1998), 82–203.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I–II*, Academic Press.
* Hongrui Yuan, *The Casimir on the $K$-fixed tensor square of the minimal representation of
  $G_{2(2)}$*, arXiv:2610.24656 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap

namespace JacobiOperator

private lemma pmap_congr_fun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ.[ℂ] H} (h : T = S) {x : H} (hx : x ∈ T.domain) (hx' : x ∈ S.domain) :
    T ⟨x, hx⟩ = S ⟨x, hx'⟩ := by
  subst h
  rfl

/-! ### Formal Half-Line Jacobi Difference Expression and Wronskian -/

/-- The formal half-line Jacobi difference expression $(\tau_{a,b}^+ f)_n$ on
$\mathbb{C}^{\mathbb{N}}$, with Dirichlet boundary condition at $n = 0$:
$(\tau_{a,b}^+ f)_0 = a_0 f_1 + b_0 f_0$ and
$(\tau_{a,b}^+ f)_{n+1} = a_{n+1} f_{n+2} + b_{n+1} f_{n+1} + a_n f_n$. -/
def halfLineFormalDiff (a b : ℕ → ℝ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a 0 : ℂ) * f 1 + (b 0 : ℂ) * f 0
  | n + 1 => (a (n + 1) : ℂ) * f (n + 2) + (b (n + 1) : ℂ) * f (n + 1) + (a n : ℂ) * f n

@[simp, grind =]
lemma halfLineFormalDiff_zero (a b : ℕ → ℝ) (f : ℕ → ℂ) :
    halfLineFormalDiff a b f 0 = (a 0 : ℂ) * f 1 + (b 0 : ℂ) * f 0 := by rfl

@[simp, grind =]
lemma halfLineFormalDiff_succ (a b : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :
    halfLineFormalDiff a b f (n + 1) =
      (a (n + 1) : ℂ) * f (n + 2) + (b (n + 1) : ℂ) * f (n + 1) + (a n : ℂ) * f n := by rfl

@[simp]
lemma halfLineFormalDiff_zero_fun (a b : ℕ → ℝ) (n : ℕ) :
    halfLineFormalDiff a b 0 n = 0 := by
  cases n <;> simp

@[simp]
lemma halfLineFormalDiff_add (a b : ℕ → ℝ) (f g : ℕ → ℂ) (n : ℕ) :
    halfLineFormalDiff a b (f + g) n =
      halfLineFormalDiff a b f n + halfLineFormalDiff a b g n := by
  cases n <;> simp only [halfLineFormalDiff_zero, halfLineFormalDiff_succ, Pi.add_apply] <;> ring

@[simp]
lemma halfLineFormalDiff_smul (a b : ℕ → ℝ) (c : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    halfLineFormalDiff a b (c • f) n = c * halfLineFormalDiff a b f n := by
  cases n <;> simp only [halfLineFormalDiff_zero, halfLineFormalDiff_succ, Pi.smul_apply,
    smul_eq_mul] <;> ring

@[simp]
lemma halfLineFormalDiff_conj (a b : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :
    halfLineFormalDiff a b (fun k ↦ (starRingEnd ℂ) (f k)) n =
      (starRingEnd ℂ) (halfLineFormalDiff a b f n) := by
  cases n <;> simp [mul_comm]

@[simp]
lemma halfLineFormalDiff_ofReal (a b v : ℕ → ℝ) (n : ℕ) :
    (halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n).im = 0 := by
  cases n <;> simp

/-- The discrete half-line Wronskian $W_a(f, g)_n = a_n (f_n g_{n+1} - f_{n+1} g_n)$. -/
def halfLineWronskian (a : ℕ → ℝ) (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  (a n : ℂ) * (f n * g (n + 1) - f (n + 1) * g n)

/-- Definitional formula for `halfLineWronskian`. -/
lemma halfLineWronskian_def (a : ℕ → ℝ) (f g : ℕ → ℂ) :
    halfLineWronskian a f g = fun n ↦ (a n : ℂ) * (f n * g (n + 1) - f (n + 1) * g n) := by rfl

@[simp, grind =]
lemma halfLineWronskian_apply (a : ℕ → ℝ) (f g : ℕ → ℂ) (n : ℕ) :
    halfLineWronskian a f g n = (a n : ℂ) * (f n * g (n + 1) - f (n + 1) * g n) := by rfl

/-- **Discrete Green's identity** for the half-line Jacobi difference expression:
$\sum_{k=0}^N (f_k (\tau_{a,b}^+ g)_k - (\tau_{a,b}^+ f)_k g_k) = W_a(f, g)_N$. -/
theorem sum_halfLineFormalDiff_sub (a b : ℕ → ℝ) (f g : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        (f k * halfLineFormalDiff a b g k - halfLineFormalDiff a b f k * g k) =
      halfLineWronskian a f g N := by
  induction N with
  | zero =>
    rw [Nat.zero_add, Finset.sum_range_one, halfLineFormalDiff_zero, halfLineFormalDiff_zero,
      halfLineWronskian_apply]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [halfLineFormalDiff_succ, halfLineWronskian_apply]
    ring

/-- **Discrete Plücker identity** for three sequences:
$W_a(u, w)_n v_n + W_a(w, v)_n u_n + W_a(v, u)_n w_n = 0$. -/
theorem halfLineWronskian_plucker (a : ℕ → ℝ) (u w v : ℕ → ℂ) (n : ℕ) :
    halfLineWronskian a u w n * v n + halfLineWronskian a w v n * u n +
      halfLineWronskian a v u n * w n = 0 := by
  simp only [halfLineWronskian_apply]
  ring

/-- A formal eigensolution of $\tau_{a,b}^+ u = z u$ with nonvanishing off-diagonal entries
$a_n \ne 0$ and initial value $u_0 = 0$ vanishes identically. -/
theorem eq_zero_of_halfLineFormalDiff_eq_smul_of_zero {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    {u : ℕ → ℂ} {z : ℂ} (hu : ∀ n, halfLineFormalDiff a b u n = z * u n) (h0 : u 0 = 0) :
    ∀ n, u n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h0
    | 1 =>
      have h := hu 0
      simp only [halfLineFormalDiff_zero, h0, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (ha 0))
    | k + 2 =>
      have h := hu (k + 1)
      have hk0 : u k = 0 := ih k (by omega)
      have hk1 : u (k + 1) = 0 := ih (k + 1) (by omega)
      simp only [halfLineFormalDiff_succ, hk0, hk1, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (ha (k + 1)))

/-! ### Minimal and Maximal Half-Line Jacobi Operators -/

/-- The subspace of finitely supported sequences in $\ell^2(\mathbb{N}; \mathbb{C})$, spanned by
the canonical orthonormal basis vectors $\delta_n$. -/
def finiteSupportSubmodule : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ))

/-- Definitional equality for `finiteSupportSubmodule`. -/
lemma finiteSupportSubmodule_def :
    finiteSupportSubmodule =
      Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by rfl

/-- Every canonical basis vector `lp.single 2 n (1 : ℂ)` lies in `finiteSupportSubmodule`. -/
lemma single_mem_finiteSupportSubmodule (n : ℕ) :
    lp.single 2 n (1 : ℂ) ∈ finiteSupportSubmodule := by
  rw [finiteSupportSubmodule_def]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- A sequence in $\ell^2(\mathbb{N}; \mathbb{C})$ lies in `finiteSupportSubmodule` if and only if
its support is finite. -/
theorem mem_finiteSupportSubmodule_iff (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    f ∈ finiteSupportSubmodule ↔ Set.Finite (Function.support (f : ℕ → ℂ)) := by
  constructor
  · intro hf
    rw [finiteSupportSubmodule_def] at hf
    refine Submodule.span_induction
      (p := fun (x : lp (fun _ : ℕ ↦ ℂ) 2) _ ↦
        Set.Finite (Function.support (x : ℕ → ℂ)))
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, rfl⟩
      refine (Set.finite_singleton n).subset fun k hk ↦ ?_
      by_contra hkn
      exact hk (lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 hkn)
    · exact Set.finite_empty.subset fun k hk ↦ hk (by simp)
    · intro x y _ _ hx hy
      refine (hx.union hy).subset fun k hk ↦ ?_
      by_contra h
      rw [Set.mem_union, not_or] at h
      have hxk : x k = 0 := by simpa [Function.mem_support] using h.1
      have hyk : y k = 0 := by simpa [Function.mem_support] using h.2
      exact hk (by simp [hxk, hyk])
    · intro c x _ hx
      refine hx.subset fun k hk ↦ ?_
      by_contra hxk
      have h0 : x k = 0 := by simpa [Function.mem_support] using hxk
      exact hk (by simp [h0])
  · intro hf
    have hsum : ∑ n ∈ hf.toFinset, (f n) • lp.single 2 n (1 : ℂ) = f := by
      ext k
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ hf.toFinset
      · rw [Finset.sum_eq_single k]
        · simp
        · intro n _ hnk
          rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 (Ne.symm hnk), mul_zero]
        · intro hk'; exact absurd hk hk'
      · have hfk : f k = 0 := by
          simpa [Set.Finite.mem_toFinset, Function.mem_support] using hk
        rw [hfk]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnk : k ≠ n := fun h ↦ hk (h ▸ hn)
        rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 n 1 hnk, mul_zero]
    rw [← hsum]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (single_mem_finiteSupportSubmodule n)

/-- The finitely supported sequences are dense in $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem dense_finiteSupportSubmodule :
    Dense (finiteSupportSubmodule : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  ext n
  have h0 : ⟪lp.single 2 n (1 : ℂ), y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ y).mp hy _ (single_mem_finiteSupportSubmodule n)
  simpa [lp.inner_single_left] using h0

private lemma memℓp_of_finite_support {g : ℕ → ℂ} (hg : Set.Finite (Function.support g)) :
    Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := hg.toFinset) fun n hn ↦ ?_
  have hgn : g n = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using hn
  simp [hgn]

private lemma finite_support_halfLineFormalDiff (a b : ℕ → ℝ) {f : ℕ → ℂ}
    (hf : Set.Finite (Function.support f)) :
    Set.Finite (Function.support (halfLineFormalDiff a b f)) := by
  let s : Finset ℕ := hf.toFinset
  let t : Finset ℕ := s ∪ s.image (· + 1) ∪ s.image (· - 1)
  refine t.finite_toSet.subset fun n hn ↦ ?_
  by_contra hnt
  have hnt' : n ∉ t := fun h ↦ hnt (Finset.mem_coe.mpr h)
  have h1 : n ∉ s := fun h ↦
    hnt' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hfn : f n = 0 := by simpa [s, Set.Finite.mem_toFinset, Function.mem_support] using h1
  have h2 : n + 1 ∉ s := fun h ↦
    hnt' (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n + 1, h, by omega⟩))
  have hfn1 : f (n + 1) = 0 := by
    simpa [s, Set.Finite.mem_toFinset, Function.mem_support] using h2
  cases n with
  | zero =>
    exact hn (by simp [halfLineFormalDiff_zero, hfn, hfn1])
  | succ k =>
    have h3 : k ∉ s := fun h ↦
      hnt' (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, h, rfl⟩)))
    have hfk : f k = 0 := by simpa [s, Set.Finite.mem_toFinset, Function.mem_support] using h3
    exact hn (by simp [halfLineFormalDiff_succ, hfn, hfn1, hfk])

private lemma memℓp_halfLineFormalDiff_of_mem_finiteSupport (a b : ℕ → ℝ)
    {f : lp (fun _ : ℕ ↦ ℂ) 2} (hf : f ∈ finiteSupportSubmodule) :
    Memℓp (halfLineFormalDiff a b (f : ℕ → ℂ)) 2 :=
  memℓp_of_finite_support
    (finite_support_halfLineFormalDiff a b ((mem_finiteSupportSubmodule_iff f).mp hf))

/-- The minimal half-line Jacobi operator $J_{\min}(a, b)$ on $\ell^2(\mathbb{N}; \mathbb{C})$,
defined on finitely supported sequences by the formal difference expression $\tau_{a,b}^+$. -/
def minimalHalfLineJacobi (a b : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := finiteSupportSubmodule
  toFun :=
    { toFun := fun f ↦ ⟨halfLineFormalDiff a b (f : ℕ → ℂ),
        memℓp_halfLineFormalDiff_of_mem_finiteSupport a b f.property⟩
      map_add' := fun f g ↦ by
        ext n
        exact halfLineFormalDiff_add a b (f : ℕ → ℂ) (g : ℕ → ℂ) n
      map_smul' := fun c f ↦ by
        ext n
        exact halfLineFormalDiff_smul a b c (f : ℕ → ℂ) n }

/-- The domain of `minimalHalfLineJacobi a b` is `finiteSupportSubmodule`. -/
@[simp]
lemma minimalHalfLineJacobi_domain (a b : ℕ → ℝ) :
    (minimalHalfLineJacobi a b).domain = finiteSupportSubmodule := by rfl

/-- Coordinatewise action of `minimalHalfLineJacobi a b`. -/
@[simp, grind =]
lemma minimalHalfLineJacobi_apply (a b : ℕ → ℝ)
    (f : (minimalHalfLineJacobi a b).domain) (n : ℕ) :
    minimalHalfLineJacobi a b f n = halfLineFormalDiff a b (f : ℕ → ℂ) n := by rfl

/-- Action of `minimalHalfLineJacobi a b` on the canonical basis vector `lp.single 2 n 1`. -/
lemma minimalHalfLineJacobi_apply_single (a b : ℕ → ℝ) (n : ℕ)
    (hn : lp.single 2 n (1 : ℂ) ∈ (minimalHalfLineJacobi a b).domain :=
      (minimalHalfLineJacobi_domain a b).symm ▸ single_mem_finiteSupportSubmodule n) :
    minimalHalfLineJacobi a b ⟨lp.single 2 n (1 : ℂ), hn⟩ =
      match n with
      | 0 => (a 0 : ℂ) • lp.single 2 1 (1 : ℂ) + (b 0 : ℂ) • lp.single 2 0 (1 : ℂ)
      | k + 1 =>
          (a (k + 1) : ℂ) • lp.single 2 (k + 2) (1 : ℂ) +
            (b (k + 1) : ℂ) • lp.single 2 (k + 1) (1 : ℂ) +
            (a k : ℂ) • lp.single 2 k (1 : ℂ) := by
  cases n <;> ext m <;> cases m <;>
    simp only [minimalHalfLineJacobi_apply, halfLineFormalDiff_zero, halfLineFormalDiff_succ,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply] <;>
    split_ifs <;>
    simp only [mul_one, mul_zero, add_zero, zero_add] <;>
    first | contradiction | omega | congr 2

/-- The maximal half-line Jacobi operator $J_{\max}(a, b)$ on $\ell^2(\mathbb{N}; \mathbb{C})$,
with domain $\{f \in \ell^2(\mathbb{N}; \mathbb{C}) \mid \tau_{a,b}^+ f \in \ell^2\}$. -/
def maximalHalfLineJacobi (a b : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain :=
    { carrier := {f : lp (fun _ : ℕ ↦ ℂ) 2 |
        Memℓp (halfLineFormalDiff a b (f : ℕ → ℂ)) 2}
      zero_mem' := by
        have h : halfLineFormalDiff a b ((0 : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) = 0 := by
          ext n; exact halfLineFormalDiff_zero_fun a b n
        rw [Set.mem_ofPred_eq, h]
        exact zero_memℓp
      add_mem' := fun {f g} hf hg ↦ by
        have h : halfLineFormalDiff a b ((f + g : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) =
            halfLineFormalDiff a b (f : ℕ → ℂ) +
              halfLineFormalDiff a b (g : ℕ → ℂ) := by
          ext n; exact halfLineFormalDiff_add a b (f : ℕ → ℂ) (g : ℕ → ℂ) n
        rw [Set.mem_ofPred_eq, h]
        exact hf.add hg
      smul_mem' := fun c {f} hf ↦ by
        have h : halfLineFormalDiff a b ((c • f : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) =
            c • halfLineFormalDiff a b (f : ℕ → ℂ) := by
          ext n; exact halfLineFormalDiff_smul a b c (f : ℕ → ℂ) n
        rw [Set.mem_ofPred_eq, h]
        exact hf.const_smul c }
  toFun :=
    { toFun := fun f ↦ ⟨halfLineFormalDiff a b (f : ℕ → ℂ), f.property⟩
      map_add' := fun f g ↦ by
        ext n
        exact halfLineFormalDiff_add a b (f : ℕ → ℂ) (g : ℕ → ℂ) n
      map_smul' := fun c f ↦ by
        ext n
        exact halfLineFormalDiff_smul a b c (f : ℕ → ℂ) n }

/-- Membership characterization for the domain of `maximalHalfLineJacobi a b`. -/
@[simp]
lemma mem_maximalHalfLineJacobi_domain_iff (a b : ℕ → ℝ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    f ∈ (maximalHalfLineJacobi a b).domain ↔
      Memℓp (halfLineFormalDiff a b (f : ℕ → ℂ)) 2 := by rfl

/-- Coordinatewise action of `maximalHalfLineJacobi a b`. -/
@[simp, grind =]
lemma maximalHalfLineJacobi_apply (a b : ℕ → ℝ)
    (f : (maximalHalfLineJacobi a b).domain) (n : ℕ) :
    maximalHalfLineJacobi a b f n = halfLineFormalDiff a b (f : ℕ → ℂ) n := by rfl

/-- The minimal half-line Jacobi operator is a restriction of the maximal operator. -/
theorem minimalHalfLineJacobi_le_maximalHalfLineJacobi (a b : ℕ → ℝ) :
    minimalHalfLineJacobi a b ≤ maximalHalfLineJacobi a b :=
  ⟨fun _ hf ↦ memℓp_halfLineFormalDiff_of_mem_finiteSupport a b hf, fun _ _ hxy ↦ by
    ext n
    simp [hxy]⟩

private lemma inner_minimalHalfLineJacobi_single (a b : ℕ → ℝ) (n : ℕ)
    (hn : lp.single 2 n (1 : ℂ) ∈ (minimalHalfLineJacobi a b).domain)
    (g : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪minimalHalfLineJacobi a b ⟨lp.single 2 n (1 : ℂ), hn⟩, g⟫_ℂ =
      halfLineFormalDiff a b (g : ℕ → ℂ) n := by
  rw [minimalHalfLineJacobi_apply_single a b n hn]
  cases n with
  | zero =>
    simp only [inner_add_left, inner_smul_left, lp.inner_single_left, Complex.conj_ofReal,
      RCLike.inner_apply, map_one, mul_one, halfLineFormalDiff_zero]
  | succ k =>
    simp only [inner_add_left, inner_smul_left, lp.inner_single_left, Complex.conj_ofReal,
      RCLike.inner_apply, map_one, mul_one, halfLineFormalDiff_succ]

private lemma isFormalAdjoint_minimal_maximal (a b : ℕ → ℝ) :
    (minimalHalfLineJacobi a b).IsFormalAdjoint (maximalHalfLineJacobi a b) := by
  intro f g
  have hmain : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      (hx : x ∈ (minimalHalfLineJacobi a b).domain) →
      ⟪minimalHalfLineJacobi a b ⟨x, hx⟩, (g : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
        ⟪x, maximalHalfLineJacobi a b g⟫_ℂ := by
    intro x hx
    have hxs : x ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
      rwa [minimalHalfLineJacobi_domain, finiteSupportSubmodule_def] at hx
    have hmem : ∀ y,
        y ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) →
          y ∈ (minimalHalfLineJacobi a b).domain := fun y hy ↦ by
      rwa [minimalHalfLineJacobi_domain, finiteSupportSubmodule_def]
    refine Submodule.span_induction
      (p := fun y hy ↦
        ⟪minimalHalfLineJacobi a b ⟨y, hmem y hy⟩, (g : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
          ⟪y, maximalHalfLineJacobi a b g⟫_ℂ)
      ?_ ?_ ?_ ?_ hxs
    · rintro _ ⟨n, rfl⟩
      rw [inner_minimalHalfLineJacobi_single]
      simp [lp.inner_single_left]
    · change ⟪minimalHalfLineJacobi a b 0, (g : lp _ 2)⟫_ℂ =
        ⟪0, maximalHalfLineJacobi a b g⟫_ℂ
      simp
    · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
      have hadd :
          minimalHalfLineJacobi a b ⟨x₁ + x₂, hmem _ (Submodule.add_mem _ hx₁ hx₂)⟩ =
            minimalHalfLineJacobi a b ⟨x₁, hmem _ hx₁⟩ +
              minimalHalfLineJacobi a b ⟨x₂, hmem _ hx₂⟩ :=
        (minimalHalfLineJacobi a b).map_add ⟨x₁, hmem _ hx₁⟩ ⟨x₂, hmem _ hx₂⟩
      rw [hadd, inner_add_left, inner_add_left, ih₁, ih₂]
    · intro c x₁ hx₁ ih₁
      have hsmul :
          minimalHalfLineJacobi a b ⟨c • x₁, hmem _ (Submodule.smul_mem _ c hx₁)⟩ =
            c • minimalHalfLineJacobi a b ⟨x₁, hmem _ hx₁⟩ :=
        (minimalHalfLineJacobi a b).map_smul c ⟨x₁, hmem _ hx₁⟩
      rw [hsmul, inner_smul_left, inner_smul_left, ih₁]
  exact hmain f f.property

/-- The minimal half-line Jacobi operator is symmetric (formally self-adjoint). -/
theorem isFormalAdjoint_minimalHalfLineJacobi (a b : ℕ → ℝ) :
    (minimalHalfLineJacobi a b).IsFormalAdjoint (minimalHalfLineJacobi a b) :=
  (isFormalAdjoint_minimal_maximal a b).mono le_rfl
    (minimalHalfLineJacobi_le_maximalHalfLineJacobi a b)

/-- **Fundamental adjoint identity.** The Hilbert-space adjoint of `minimalHalfLineJacobi a b`
is `maximalHalfLineJacobi a b`. -/
theorem adjoint_minimalHalfLineJacobi (a b : ℕ → ℝ) :
    (minimalHalfLineJacobi a b)† = maximalHalfLineJacobi a b := by
  have hdense : Dense ((minimalHalfLineJacobi a b).domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    dense_finiteSupportSubmodule
  refine le_antisymm ?_ ((isFormalAdjoint_minimal_maximal a b).le_adjoint hdense)
  have hcoord : ∀ (g : (minimalHalfLineJacobi a b)†.domain) (n : ℕ),
      ((minimalHalfLineJacobi a b)† g) n = halfLineFormalDiff a b (g : ℕ → ℂ) n := by
    intro g n
    have hn : lp.single 2 n (1 : ℂ) ∈ (minimalHalfLineJacobi a b).domain :=
      (minimalHalfLineJacobi_domain a b).symm ▸ single_mem_finiteSupportSubmodule n
    have hadj := LinearPMap.adjoint_isFormalAdjoint hdense g ⟨lp.single 2 n (1 : ℂ), hn⟩
    have h1 : ⟪lp.single 2 n (1 : ℂ), (minimalHalfLineJacobi a b)† g⟫_ℂ =
        ⟪minimalHalfLineJacobi a b ⟨lp.single 2 n (1 : ℂ), hn⟩, (g : lp _ 2)⟫_ℂ := by
      rw [← inner_conj_symm, hadj, inner_conj_symm]
    rw [inner_minimalHalfLineJacobi_single] at h1
    simpa [lp.inner_single_left] using h1
  refine ⟨fun g hg ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [mem_maximalHalfLineJacobi_domain_iff]
    have hfun : halfLineFormalDiff a b (g : ℕ → ℂ) =
        (((minimalHalfLineJacobi a b)† ⟨g, hg⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) := by
      ext n; exact (hcoord ⟨g, hg⟩ n).symm
    rw [hfun]
    exact ((minimalHalfLineJacobi a b)† ⟨g, hg⟩).memℓp
  · ext n
    rw [hcoord x n, maximalHalfLineJacobi_apply, hxy]

/-! ### Deficiency-Index Criterion and Half-Line Limit-Point Theorem -/

/-- **Deficiency-index criterion for essential self-adjointness.** A densely defined symmetric
operator $T$ on a complex Hilbert space is essentially self-adjoint if $\ker(T^* - i I) = \{0\}$
and $\ker(T^* + i I) = \{0\}$. -/
theorem isEssentiallySelfAdjoint_of_ker_adjoint_eq_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hdense : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hpos : ∀ u : T†.domain, T† u = Complex.I • (u : H) → (u : H) = 0)
    (hneg : ∀ u : T†.domain, T† u = (-Complex.I) • (u : H) → (u : H) = 0) :
    T.IsEssentiallySelfAdjoint := by
  have hc : T.IsClosable := hsym.isClosable hdense
  have hAcl : T.closure.IsClosed := hc.closure_isClosed
  have hAsym : T.closure.IsFormalAdjoint T.closure := hsym.closure
  have hAdense : Dense (T.closure.domain : Set H) := LinearPMap.dense_closure_domain hdense
  have hAadj : T.closure† = T† := hc.adjoint_closure hdense
  have hsurj : ∀ (c : ℂ), c.im ≠ 0 →
      (∀ u : T†.domain, T† u = star c • (u : H) → (u : H) = 0) →
      Function.Surjective (fun x : T.closure.domain ↦ c • (x : H) - T.closure x) := by
    intro c hc_im hker φ
    have hclosed : _root_.IsClosed (Set.range fun x : T.closure.domain ↦
        c • (x : H) - T.closure x) :=
      hAsym.isClosed_range_smul_sub hAcl hc_im
    have hdense_ran : DenseRange (fun x : T.closure.domain ↦ c • (x : H) - T.closure x) := by
      rw [DenseRange, ← T.closure.coe_range_smulSub c]
      refine Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (Submodule.topologicalClosure_eq_top_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_))
      have hortho : ∀ x : T.closure.domain,
          ⟪y, c • (x : H) - T.closure x⟫_ℂ = 0 := fun x ↦
        (Submodule.mem_orthogonal' _ y).mp hy _
          (LinearMap.mem_range.mpr ⟨x, T.closure.smulSub_apply c x⟩)
      obtain ⟨hyA, hAy⟩ :=
        (LinearPMap.forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hAdense).mp hortho
      have hyT : y ∈ T†.domain := by rw [← hAadj]; exact hyA
      have hTy : T† ⟨y, hyT⟩ = star c • y := by
        rw [← pmap_congr_fun hAadj hyA hyT, hAy]
        rfl
      exact hker ⟨y, hyT⟩ hTy
    have hrange :
        Set.range (fun x : T.closure.domain ↦ c • (x : H) - T.closure x) = Set.univ := by
      rw [← hclosed.closure_eq, hdense_ran.closure_range]
    rw [← Set.mem_range, hrange]
    exact Set.mem_univ φ
  have hsurj_pos :
      Function.Surjective (fun x : T.closure.domain ↦ Complex.I • (x : H) - T.closure x) :=
    hsurj Complex.I (by simp) (fun u hu ↦ hneg u (by simpa using hu))
  have hsurj_neg :
      Function.Surjective
        (fun y : T.closure.domain ↦ (starRingEnd ℂ) Complex.I • (y : H) - T.closure y) := by
    simpa only [Complex.conj_I] using
      hsurj (-Complex.I) (by simp) (fun u hu ↦ hpos u (by simpa using hu))
  exact ⟨hdense, hc, LinearPMap.isSelfAdjoint_def.mpr
    (hAsym.adjoint_eq_of_smul_sub_surjective hsurj_pos hsurj_neg)⟩

private lemma hasSum_norm_sq_lp (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma sum_norm_sq_le_lp_norm_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) (s : Finset ℕ) :
    ∑ k ∈ s, ‖f k‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sq_lp f)

private lemma one_le_one_sub_mul_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    1 ≤ (1 - t) * Real.exp (2 * t) := by
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  exact h2.trans (mul_le_mul_of_nonneg_left hexp h1)

private lemma norm_wronskian_le_of_eigensolutions {a b : ℕ → ℝ}
    {u : lp (fun _ : ℕ ↦ ℂ) 2} {v : ℕ → ℝ} {lam : ℝ} {z : ℂ} {f : ℕ → ℂ}
    (hf_norm : ∀ k, ‖f k‖ = ‖u k‖)
    (hf : ∀ n, halfLineFormalDiff a b f n = z * f n)
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (n : ℕ) :
    ‖halfLineWronskian a f (fun k ↦ (v k : ℂ)) n‖ ≤
      ‖(lam : ℂ) - z‖ * ‖u‖ * Real.sqrt (∑ k ∈ Finset.range (n + 1), (v k) ^ 2) := by
  have hgreen : halfLineWronskian a f (fun k ↦ (v k : ℂ)) n =
      ((lam : ℂ) - z) * ∑ k ∈ Finset.range (n + 1), f k * (v k : ℂ) := by
    rw [← sum_halfLineFormalDiff_sub a b f (fun k ↦ (v k : ℂ)) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hv k, hf k]
    ring
  rw [hgreen, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖∑ k ∈ Finset.range (n + 1), f k * (v k : ℂ)‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖f k * (v k : ℂ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n + 1), ‖u k‖ * |v k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, hf_norm k, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ k ∈ Finset.range (n + 1), ‖u k‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range (n + 1), |v k| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖u‖ * Real.sqrt (∑ k ∈ Finset.range (n + 1), (v k) ^ 2) := by
        have hsq : ∑ k ∈ Finset.range (n + 1), |v k| ^ 2 =
            ∑ k ∈ Finset.range (n + 1), (v k) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ sq_abs (v k)
        rw [hsq]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        calc Real.sqrt (∑ k ∈ Finset.range (n + 1), ‖u k‖ ^ 2)
            ≤ Real.sqrt (‖u‖ ^ 2) := Real.sqrt_le_sqrt (sum_norm_sq_le_lp_norm_sq u _)
          _ = ‖u‖ := Real.sqrt_sq (norm_nonneg u)

private lemma summable_of_discrete_gronwall {v w : ℕ → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n)
    (hw_sum : Summable w)
    (hv_sq : ∀ n, (v n) ^ 2 ≤ w n * ∑ k ∈ Finset.range (n + 1), (v k) ^ 2) :
    Summable (fun n ↦ (v n) ^ 2) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (v k) ^ 2
  have htend : Filter.Tendsto w Filter.atTop (nhds 0) := by
    have hcof := hw_sum.tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop] at hcof
  have hev : ∀ᶠ n in Filter.atTop, w n ≤ 1 / 2 :=
    (tendsto_order.mp htend).2 (1 / 2) (by norm_num) |>.mono fun _ h ↦ le_of_lt h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hstep : ∀ n ≥ N₀, S (n + 1) ≤ Real.exp (2 * w (n + 1)) * S n := by
    intro n hn
    have hSn1 : S (n + 1) = S n + (v (n + 1)) ^ 2 := Finset.sum_range_succ _ _
    have hsub : (1 - w (n + 1)) * S (n + 1) ≤ S n := by linarith [hv_sq (n + 1)]
    have hS1_nonneg : 0 ≤ S (n + 1) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp := one_le_one_sub_mul_exp_two_mul (hw_nonneg (n + 1)) (hN₀ (n + 1) (by omega))
    calc S (n + 1) = 1 * S (n + 1) := (one_mul _).symm
      _ ≤ ((1 - w (n + 1)) * Real.exp (2 * w (n + 1))) * S (n + 1) :=
          mul_le_mul_of_nonneg_right hexp hS1_nonneg
      _ = Real.exp (2 * w (n + 1)) * ((1 - w (n + 1)) * S (n + 1)) := by ring
      _ ≤ Real.exp (2 * w (n + 1)) * S n :=
          mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
  have hind : ∀ k : ℕ, S (N₀ + k) ≤
      Real.exp (∑ j ∈ Finset.range k, 2 * w (N₀ + j + 1)) * S N₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep (N₀ + k) (by omega)
      have h2 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (2 * w (N₀ + k + 1))).le
      calc S (N₀ + (k + 1)) = S ((N₀ + k) + 1) := by rw [Nat.add_assoc]
        _ ≤ Real.exp (2 * w (N₀ + k + 1)) * S (N₀ + k) := h1
        _ ≤ Real.exp (2 * w (N₀ + k + 1)) *
            (Real.exp (∑ j ∈ Finset.range k, 2 * w (N₀ + j + 1)) * S N₀) := h2
        _ = Real.exp (∑ j ∈ Finset.range (k + 1), 2 * w (N₀ + j + 1)) * S N₀ := by
            rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_comm]
  let M : ℝ := Real.exp (2 * ∑' m, w m) * S N₀
  refine summable_of_sum_range_le (c := M) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hle0 : ∑ k ∈ Finset.range N, (v k) ^ 2 ≤ S (N₀ + N) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ sq_nonneg _
  have hsum_le : ∑ j ∈ Finset.range N, 2 * w (N₀ + j + 1) ≤ 2 * ∑' m, w m := by
    have hinj : Set.InjOn (fun j : ℕ ↦ N₀ + j + 1) (Finset.range N : Set ℕ) :=
      fun _ _ _ _ h ↦ by dsimp only at h; omega
    rw [← Finset.mul_sum, ← Finset.sum_image (f := w) hinj]
    exact mul_le_mul_of_nonneg_left (hw_sum.sum_le_tsum _ fun _ _ ↦ hw_nonneg _) (by positivity)
  have hSN0_nonneg : 0 ≤ S N₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact hle0.trans ((hind N).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le) hSN0_nonneg))

/-- **Half-line limit-point vanishing of nonreal eigensolutions.** If $a_n > 0$ and there exists a
real formal eigensolution $v : \mathbb{N} \to \mathbb{R}$ of $\tau_{a,b}^+ v = \lambda v$ with
$v \notin \ell^2(\mathbb{N})$, then $J_{\max}(a, b)$ has no nonzero eigenvector for any nonreal
eigenvalue $z \in \mathbb{C} \setminus \mathbb{R}$. -/
theorem eq_zero_of_maximalHalfLineJacobi_apply_eq_smul {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {lam : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (hnot : ¬ Summable (fun n ↦ (v n) ^ 2)) {z : ℂ} (hz : z.im ≠ 0)
    (u : (maximalHalfLineJacobi a b).domain)
    (hu : maximalHalfLineJacobi a b u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2)) :
    (u : lp (fun _ : ℕ ↦ ℂ) 2) = 0 := by
  by_contra hu_ne
  let uf : ℕ → ℂ := fun n ↦ (u : lp (fun _ : ℕ ↦ ℂ) 2) n
  let wf : ℕ → ℂ := fun n ↦ star (uf n)
  let vf : ℕ → ℂ := fun n ↦ (v n : ℂ)
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (v k) ^ 2
  have huf : ∀ n, halfLineFormalDiff a b uf n = z * uf n := fun n ↦ by
    have h := congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hu
    simpa [uf] using h
  have hwf : ∀ n, halfLineFormalDiff a b wf n = star z * wf n := fun n ↦ by
    dsimp only [wf]
    simpa [RCLike.star_def] using (halfLineFormalDiff_conj a b uf n).trans (by rw [huf n, map_mul])
  have hu0_ne : uf 0 ≠ 0 := by
    intro h0
    apply hu_ne
    ext n
    exact eq_zero_of_halfLineFormalDiff_eq_smul_of_zero (fun k ↦ (ha k).ne') huf h0 n
  have hden_pos : 0 < |z.im| * ‖uf 0‖ ^ 2 :=
    mul_pos (abs_pos.mpr hz) (sq_pos_of_pos (norm_pos_iff.mpr hu0_ne))
  have hW_uw : ∀ n, 2 * |z.im| * ‖uf 0‖ ^ 2 ≤ ‖halfLineWronskian a uf wf n‖ := by
    intro n
    have hgreen : halfLineWronskian a uf wf n =
        (star z - z) * ((∑ k ∈ Finset.range (n + 1), ‖uf k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← sum_halfLineFormalDiff_sub a b uf wf n, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hwf k, huf k]
      have hmul : uf k * wf k = ((‖uf k‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [wf]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc uf k * (star z * wf k) - z * uf k * wf k
          = (star z - z) * (uf k * wf k) := by ring
        _ = (star z - z) * ((‖uf k‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
    have hnorm_sub : ‖star z - z‖ = 2 * |z.im| := by
      have hsub : star z - z = ((-2 * z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h0_le : ‖uf 0‖ ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), ‖uf k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖uf k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos n))
    rw [hgreen, norm_mul, hnorm_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖uf k‖)]
    exact mul_le_mul_of_nonneg_left h0_le (by positivity)
  have hW_uv : ∀ n, ‖halfLineWronskian a uf vf n‖ ≤
      ‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ * Real.sqrt (S n) := fun n ↦
    norm_wronskian_le_of_eigensolutions (fun _ ↦ rfl) huf hv n
  have hW_wv : ∀ n, ‖halfLineWronskian a wf vf n‖ ≤
      ‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ * Real.sqrt (S n) := by
    intro n
    have hconj : ‖(lam : ℂ) - star z‖ = ‖(lam : ℂ) - z‖ := by
      rw [show (lam : ℂ) - star z = star ((lam : ℂ) - z) by simp, norm_star]
    simpa only [hconj] using
      norm_wronskian_le_of_eigensolutions (fun k ↦ norm_star (uf k)) hwf hv n
  let C : ℝ :=
    ‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ / (|z.im| * ‖uf 0‖ ^ 2)
  have hv_sq : ∀ n, (v n) ^ 2 ≤ (C ^ 2 * ‖uf n‖ ^ 2) * S n := by
    intro n
    have hpl : halfLineWronskian a uf wf n * vf n =
        -(halfLineWronskian a wf vf n * uf n + halfLineWronskian a vf uf n * wf n) := by
      linear_combination halfLineWronskian_plucker a uf wf vf n
    have hvu : halfLineWronskian a vf uf n = -halfLineWronskian a uf vf n := by
      simp only [halfLineWronskian_apply]; ring
    have hbound1 : 2 * (|z.im| * ‖uf 0‖ ^ 2) * |v n| ≤
        2 * (‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ * Real.sqrt (S n)) *
          ‖uf n‖ := by
      calc 2 * (|z.im| * ‖uf 0‖ ^ 2) * |v n|
          = (2 * |z.im| * ‖uf 0‖ ^ 2) * |v n| := by ring
        _ ≤ ‖halfLineWronskian a uf wf n‖ * |v n| :=
            mul_le_mul_of_nonneg_right (hW_uw n) (abs_nonneg _)
        _ = ‖halfLineWronskian a uf wf n * vf n‖ := by
            rw [norm_mul]; simp [vf, Complex.norm_real]
        _ = ‖halfLineWronskian a wf vf n * uf n + halfLineWronskian a vf uf n * wf n‖ := by
            rw [hpl, norm_neg]
        _ ≤ ‖halfLineWronskian a wf vf n * uf n‖ + ‖halfLineWronskian a vf uf n * wf n‖ :=
            norm_add_le _ _
        _ = ‖halfLineWronskian a wf vf n‖ * ‖uf n‖ +
              ‖halfLineWronskian a uf vf n‖ * ‖uf n‖ := by
            rw [norm_mul, norm_mul, hvu, norm_neg,
              show ‖wf n‖ = ‖uf n‖ from norm_star (uf n)]
        _ ≤ (‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ * Real.sqrt (S n)) *
                ‖uf n‖ +
              (‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ * Real.sqrt (S n)) *
                ‖uf n‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hW_wv n) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hW_uv n) (norm_nonneg _))
        _ = 2 * (‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ * Real.sqrt (S n)) *
              ‖uf n‖ := by
            ring
    have habs : |v n| ≤ C * ‖uf n‖ * Real.sqrt (S n) := by
      have h2 := (le_div_iff₀' hden_pos).mpr (by linarith :
        (|z.im| * ‖uf 0‖ ^ 2) * |v n| ≤
          (‖(lam : ℂ) - z‖ * ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖ * Real.sqrt (S n)) *
            ‖uf n‖)
      calc |v n| ≤ _ := h2
        _ = C * ‖uf n‖ * Real.sqrt (S n) := by dsimp only [C]; ring
    calc (v n) ^ 2 = |v n| ^ 2 := (sq_abs (v n)).symm
      _ ≤ (C * ‖uf n‖ * Real.sqrt (S n)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (C ^ 2 * ‖uf n‖ ^ 2) * (Real.sqrt (S n)) ^ 2 := by ring
      _ = (C ^ 2 * ‖uf n‖ ^ 2) * S n := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hnot (summable_of_discrete_gronwall (fun _ ↦ by positivity)
    ((hasSum_norm_sq_lp (u : lp (fun _ : ℕ ↦ ℂ) 2)).summable.mul_left (C ^ 2)) hv_sq)

/-- **Half-line limit-point essential self-adjointness criterion.** If $a_n > 0$ and there exists
a real formal eigensolution $v : \mathbb{N} \to \mathbb{R}$ of $\tau_{a,b}^+ v = \lambda v$ with
$v \notin \ell^2(\mathbb{N})$, then `minimalHalfLineJacobi a b` is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) {lam : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (hnot : ¬ Summable (fun n ↦ (v n) ^ 2)) :
    (minimalHalfLineJacobi a b).IsEssentiallySelfAdjoint := by
  have hadj := adjoint_minimalHalfLineJacobi a b
  refine isEssentiallySelfAdjoint_of_ker_adjoint_eq_bot dense_finiteSupportSubmodule
    (isFormalAdjoint_minimalHalfLineJacobi a b) ?_ ?_
  · intro u hu
    have hu' : u.val ∈ (maximalHalfLineJacobi a b).domain := by
      rw [← hadj]; exact u.property
    have happly : maximalHalfLineJacobi a b ⟨u.val, hu'⟩ = Complex.I • u.val := by
      rw [← pmap_congr_fun hadj u.property hu', hu]
    exact eq_zero_of_maximalHalfLineJacobi_apply_eq_smul ha hv hnot (by simp) ⟨u.val, hu'⟩ happly
  · intro u hu
    have hu' : u.val ∈ (maximalHalfLineJacobi a b).domain := by
      rw [← hadj]; exact u.property
    have happly : maximalHalfLineJacobi a b ⟨u.val, hu'⟩ = (-Complex.I) • u.val := by
      rw [← pmap_congr_fun hadj u.property hu', hu]
    exact eq_zero_of_maximalHalfLineJacobi_apply_eq_smul ha hv hnot (by simp) ⟨u.val, hu'⟩ happly

/-- Under the limit-point criterion, the closure of `minimalHalfLineJacobi a b` equals
`maximalHalfLineJacobi a b`. -/
theorem closure_minimalHalfLineJacobi_eq_maximal {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {lam : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (hnot : ¬ Summable (fun n ↦ (v n) ^ 2)) :
    (minimalHalfLineJacobi a b).closure = maximalHalfLineJacobi a b :=
  (isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq ha hv hnot).closure_eq_adjoint
    |>.trans (adjoint_minimalHalfLineJacobi a b)

/-- Under the limit-point criterion, `maximalHalfLineJacobi a b` is self-adjoint. -/
theorem isSelfAdjoint_maximalHalfLineJacobi_of_not_summable_sq {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) {lam : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (hnot : ¬ Summable (fun n ↦ (v n) ^ 2)) :
    IsSelfAdjoint (maximalHalfLineJacobi a b) := by
  rw [← adjoint_minimalHalfLineJacobi a b]
  exact (isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq ha hv
    hnot).isSelfAdjoint_adjoint

/-- Under the limit-point criterion, any symmetric extension $S \ge J_{\min}(a, b)$ has closure
equal to $J_{\max}(a, b)$. -/
theorem closure_eq_maximalHalfLineJacobi_of_le_of_isFormalAdjoint {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) {lam : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (hnot : ¬ Summable (fun n ↦ (v n) ^ 2))
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (hle : minimalHalfLineJacobi a b ≤ S) (hS : S.IsFormalAdjoint S) :
    S.closure = maximalHalfLineJacobi a b :=
  ((isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq ha hv
    hnot).closure_eq_of_le_of_isFormalAdjoint hle hS).trans
    (closure_minimalHalfLineJacobi_eq_maximal ha hv hnot)

/-! ### Unitary Transfer to an Arbitrary Hilbert Basis -/

/-- A partial linear operator $T$ defined on
$\mathrm{span}_{\mathbb{C}}\{\Phi_n\}_{n \in \mathbb{N}}$ for a `HilbertBasis ℕ ℂ H` that
satisfies the half-line Jacobi three-term recurrence on $\Phi_n$ equals the unitary conjugate of
`minimalHalfLineJacobi a b` by `Φ.repr.symm`. -/
theorem eq_conj_minimalHalfLineJacobi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Φ : HilbertBasis ℕ ℂ H) {a b : ℕ → ℝ}
    {T : H →ₗ.[ℂ] H} (hdom : T.domain = Submodule.span ℂ (Set.range Φ))
    (h0 : T ⟨Φ 0, hdom ▸ Submodule.subset_span ⟨0, rfl⟩⟩ =
      (a 0 : ℂ) • Φ 1 + (b 0 : ℂ) • Φ 0)
    (hsucc : ∀ n, T ⟨Φ (n + 1), hdom ▸ Submodule.subset_span ⟨n + 1, rfl⟩⟩ =
      (a (n + 1) : ℂ) • Φ (n + 2) + (b (n + 1) : ℂ) • Φ (n + 1) + (a n : ℂ) • Φ n) :
    T = (minimalHalfLineJacobi a b).conj
      ((Φ.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] H) : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗ[ℂ] H) := by
  let e : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗ[ℂ] H :=
    ((Φ.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] H) : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗ[ℂ] H)
  let U := (minimalHalfLineJacobi a b).conj e
  have hrepr_symm : ∀ n : ℕ, Φ.repr.symm (lp.single 2 n (1 : ℂ)) = Φ n := fun n ↦ by
    rw [← Φ.repr_self n, Φ.repr.symm_apply_apply]
  have he_symm : ∀ x : H, e.symm x = Φ.repr x := fun _ ↦ rfl
  have hdom_eq : T.domain = U.domain := by
    rw [hdom]
    ext x
    rw [LinearPMap.mem_conj_domain_iff, he_symm, minimalHalfLineJacobi_domain]
    have hmap : finiteSupportSubmodule.map Φ.repr.symm.toLinearMap =
        Submodule.span ℂ (Set.range Φ) := by
      rw [finiteSupportSubmodule_def, Submodule.map_span]
      congr 1; ext y
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun n ↦ ?_
      change Φ.repr.symm (lp.single 2 n (1 : ℂ)) = y ↔ Φ n = y
      rw [hrepr_symm n]
    rw [← hmap]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
      fun hx ↦ ⟨Φ.repr x, hx, Φ.repr.symm_apply_apply x⟩⟩
  refine LinearPMap.ext hdom_eq fun x hx _ ↦ ?_
  have hmain : ∀ y : H, (hy : y ∈ T.domain) → T ⟨y, hy⟩ = U ⟨y, hdom_eq ▸ hy⟩ := by
    intro y hy
    refine Submodule.span_induction
      (p := fun w hw ↦ T ⟨w, hdom.symm ▸ hw⟩ = U ⟨w, hdom_eq ▸ (hdom.symm ▸ hw)⟩)
      ?_ ?_ ?_ ?_ (hdom ▸ hy)
    · rintro _ ⟨n, rfl⟩
      rw [LinearPMap.conj_apply]
      have hn : lp.single 2 n (1 : ℂ) ∈ (minimalHalfLineJacobi a b).domain :=
        (minimalHalfLineJacobi_domain a b).symm ▸ single_mem_finiteSupportSubmodule n
      have harg : (⟨Φ.repr (Φ n), by rw [Φ.repr_self]; exact hn⟩ :
          (minimalHalfLineJacobi a b).domain) = ⟨lp.single 2 n (1 : ℂ), hn⟩ :=
        Subtype.ext (Φ.repr_self n)
      change T ⟨Φ n, _⟩ = Φ.repr.symm (minimalHalfLineJacobi a b ⟨Φ.repr (Φ n), _⟩)
      rw [harg, minimalHalfLineJacobi_apply_single a b n hn]
      cases n with
      | zero => rw [h0]; simp only [map_add, map_smul, hrepr_symm]
      | succ k => rw [hsucc k]; simp only [map_add, map_smul, hrepr_symm]
    · change T 0 = U 0; simp
    · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂
      have hL := T.map_add ⟨u₁, hdom.symm ▸ hu₁⟩ ⟨u₂, hdom.symm ▸ hu₂⟩
      have hR :=
        U.map_add ⟨u₁, hdom_eq ▸ (hdom.symm ▸ hu₁)⟩
          ⟨u₂, hdom_eq ▸ (hdom.symm ▸ hu₂)⟩
      exact hL.trans (by rw [ih₁, ih₂, ← hR]; rfl)
    · intro c u₁ hu₁ ih₁
      have hL := T.map_smul c ⟨u₁, hdom.symm ▸ hu₁⟩
      have hR := U.map_smul c ⟨u₁, hdom_eq ▸ (hdom.symm ▸ hu₁)⟩
      exact hL.trans (by rw [ih₁, ← hR]; rfl)
  exact hmain x hx

/-- Unitary transfer of the limit-point essential self-adjointness criterion to an operator acting
as a half-line Jacobi matrix on the linear span of a `HilbertBasis ℕ ℂ H`. -/
theorem isEssentiallySelfAdjoint_of_hilbertBasis_jacobi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : HilbertBasis ℕ ℂ H) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) {lam : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (hnot : ¬ Summable (fun n ↦ (v n) ^ 2)) {T : H →ₗ.[ℂ] H}
    (hdom : T.domain = Submodule.span ℂ (Set.range Φ))
    (h0 : T ⟨Φ 0, hdom ▸ Submodule.subset_span ⟨0, rfl⟩⟩ =
      (a 0 : ℂ) • Φ 1 + (b 0 : ℂ) • Φ 0)
    (hsucc : ∀ n, T ⟨Φ (n + 1), hdom ▸ Submodule.subset_span ⟨n + 1, rfl⟩⟩ =
      (a (n + 1) : ℂ) • Φ (n + 2) + (b (n + 1) : ℂ) • Φ (n + 1) + (a n : ℂ) • Φ n) :
    T.IsEssentiallySelfAdjoint := by
  rw [eq_conj_minimalHalfLineJacobi Φ hdom h0 hsucc, LinearPMap.isEssentiallySelfAdjoint_conj_iff]
  exact isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq ha hv hnot

/-- Any symmetric extension $S \ge T$ of a half-line Jacobi operator on a `HilbertBasis ℕ ℂ H`
satisfying the limit-point criterion has closure equal to $T$'s closure (hence
$\mathrm{span}\,\Phi$ is a core for $\overline{S}$). -/
theorem closure_eq_of_hilbertBasis_jacobi_of_le_of_isFormalAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : HilbertBasis ℕ ℂ H)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {lam : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, halfLineFormalDiff a b (fun k ↦ (v k : ℂ)) n = (lam : ℂ) * (v n : ℂ))
    (hnot : ¬ Summable (fun n ↦ (v n) ^ 2)) {T S : H →ₗ.[ℂ] H}
    (hdom : T.domain = Submodule.span ℂ (Set.range Φ))
    (h0 : T ⟨Φ 0, hdom ▸ Submodule.subset_span ⟨0, rfl⟩⟩ =
      (a 0 : ℂ) • Φ 1 + (b 0 : ℂ) • Φ 0)
    (hsucc : ∀ n, T ⟨Φ (n + 1), hdom ▸ Submodule.subset_span ⟨n + 1, rfl⟩⟩ =
      (a (n + 1) : ℂ) • Φ (n + 2) + (b (n + 1) : ℂ) • Φ (n + 1) + (a n : ℂ) • Φ n)
    (hTS : T ≤ S) (hS : S.IsFormalAdjoint S) :
    S.closure = T.closure :=
  (isEssentiallySelfAdjoint_of_hilbertBasis_jacobi Φ ha hv hnot hdom h0
    hsucc).closure_eq_of_le_of_isFormalAdjoint hTS hS

/-! ### Non-Vacuity Witnesses: Unbounded Carleman-Failing Jacobi Operator -/

/-- Off-diagonal sequence $a_n = (n + 1)^2$ for an unbounded half-line Jacobi operator failing
Carleman's divergence condition $\sum a_n^{-1} = \infty$. -/
def carlemanFailingA (n : ℕ) : ℝ := ((n + 1 : ℝ) ^ 2)

@[simp, grind =]
lemma carlemanFailingA_apply (n : ℕ) : carlemanFailingA n = ((n + 1 : ℝ) ^ 2) := by rfl

/-- Diagonal sequence $b_0 = -1$, $b_{n+1} = -((n + 2)^2 + (n + 1)^2)$ paired with
`carlemanFailingA` so that the constant sequence $v_n \equiv 1$ solves $\tau_{a,b}^+ v = 0$. -/
def carlemanFailingB : ℕ → ℝ
  | 0 => -1
  | n + 1 => -(((n + 2 : ℝ) ^ 2) + ((n + 1 : ℝ) ^ 2))

@[simp, grind =]
lemma carlemanFailingB_zero : carlemanFailingB 0 = -1 := by rfl

@[simp, grind =]
lemma carlemanFailingB_succ (n : ℕ) :
    carlemanFailingB (n + 1) = -(((n + 2 : ℝ) ^ 2) + ((n + 1 : ℝ) ^ 2)) := by rfl

/-- Strict positivity of the off-diagonal weights `carlemanFailingA`. -/
lemma carlemanFailingA_pos (n : ℕ) : 0 < carlemanFailingA n := by
  rw [carlemanFailingA_apply]
  positivity

/-- The off-diagonal weights `carlemanFailingA` are unbounded. -/
theorem not_bddAbove_carlemanFailingA : ¬ BddAbove (Set.range carlemanFailingA) := by
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hle : carlemanFailingA N ≤ M := hM ⟨N, rfl⟩
  rw [carlemanFailingA_apply] at hle
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

/-- Carleman's condition fails for `carlemanFailingA`: $\sum_{n=0}^\infty a_n^{-1} < \infty$. -/
theorem summable_inv_carlemanFailingA : Summable (fun n ↦ (carlemanFailingA n)⁻¹) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  refine (h.comp_injective Nat.succ_injective).congr fun n ↦ ?_
  simp

/-- The constant sequence $v_n = 1$ solves $\tau_{a,b}^+ v = 0$ for the Carleman-failing
coefficients `(carlemanFailingA, carlemanFailingB)`. -/
lemma halfLineFormalDiff_carlemanFailing_one (n : ℕ) :
    halfLineFormalDiff carlemanFailingA carlemanFailingB (fun _ ↦ ((1 : ℝ) : ℂ)) n =
      ((0 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [halfLineFormalDiff_succ, carlemanFailingA_apply, carlemanFailingB_succ,
      Complex.ofReal_one, Complex.ofReal_zero, mul_one]
    push_cast
    ring

/-- The minimal half-line Jacobi operator with Carleman-failing weights `(carlemanFailingA,
carlemanFailingB)` is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_carlemanFailing :
    (minimalHalfLineJacobi carlemanFailingA carlemanFailingB).IsEssentiallySelfAdjoint := by
  refine isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_not_summable_sq
    carlemanFailingA_pos halfLineFormalDiff_carlemanFailing_one ?_
  intro hsum
  have ht : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    have hcof := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hcof
    simpa only [one_pow] using hcof
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The maximal half-line Jacobi operator with Carleman-failing weights `(carlemanFailingA,
carlemanFailingB)` is self-adjoint. -/
theorem isSelfAdjoint_maximal_carlemanFailing :
    IsSelfAdjoint (maximalHalfLineJacobi carlemanFailingA carlemanFailingB) := by
  rw [← adjoint_minimalHalfLineJacobi]
  exact isEssentiallySelfAdjoint_carlemanFailing.isSelfAdjoint_adjoint

end JacobiOperator

end
