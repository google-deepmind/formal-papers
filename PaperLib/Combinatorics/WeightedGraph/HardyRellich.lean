/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Weighted Hardy–Rellich Equalities and $\ell^p$-Hardy Inequalities

This module develops the discrete weighted calculus, first- and second-order weighted
Hardy–Rellich equalities, iterated higher-order weighted Hardy–Rellich equalities, and the
discrete $\ell^p$-Picone and weighted $\ell^p$-Hardy inequalities on locally finite weighted
graphs $(X, b)$.

## Main declarations

- **Locally finite weights and discrete calculus**: `WeightedGraph.IsLocallyFiniteWeight`,
  `WeightedGraph.IsLocallyFiniteWeight.inFormalDomain`,
  `WeightedGraph.formalLaplacianFinsupp`, `WeightedGraph.gradInner`,
  `WeightedGraph.gradNormSq`, `WeightedGraph.edgeDiv`, `WeightedGraph.weightedLapOp`,
  `WeightedGraph.weightedHardyRem`, `WeightedGraph.lapQuotient`.
- **Elementary identities**: `WeightedGraph.formalLaplacian_mul`,
  `WeightedGraph.tsum_mul_formalLaplacian_sq`, `WeightedGraph.tsum_mul_formalLaplacian_sq_eq`,
  `WeightedGraph.tsum_edgeDiv_mul_eq_neg`, `WeightedGraph.weightedLapOp_eq_neg_edgeDiv`.
- **First- and second-order weighted Hardy–Rellich equalities**:
  `WeightedGraph.weighted_hardy_eq`, `WeightedGraph.weighted_hardy_le`,
  `WeightedGraph.weighted_rellich_second_order_eq`.
- **Iterated higher-order weighted Hardy–Rellich equalities**:
  `WeightedGraph.formalLaplacianPow`, `WeightedGraph.formalLaplacianPowFinsupp`,
  `WeightedGraph.weighted_hardy_rellich_even_eq`,
  `WeightedGraph.weighted_hardy_rellich_odd_eq`,
  `WeightedGraph.hardy_rellich_unweighted_even_le`,
  `WeightedGraph.hardy_rellich_unweighted_odd_le`.
- **Discrete Picone and weighted $\ell^p$-Hardy inequalities**: `WeightedGraph.signedPow`,
  `WeightedGraph.gradNormLp`, `WeightedGraph.edgeGradSignedPow`,
  `WeightedGraph.picone_inequality`, `WeightedGraph.weighted_lp_hardy_le`.
- **Concrete witnesses**: `WeightedGraph.exists_weighted_hardy_rellich_fin2`,
  `WeightedGraph.exists_weighted_lp_hardy_fin2`.

## References

- X. Huang and D. Ye, *One dimensional sharp discrete Hardy-Rellich inequalities*,
  arXiv:2212.12680, 2022.
- M. Keller, Y. Pinchover, and F. Pogorzelski, *Optimal Hardy inequalities for Schrödinger
  operators on graphs*, Comm. Math. Phys. 358 (2018), 767–790.
-/

@[expose] public section

namespace WeightedGraph

/-! ### Locally Finite Weights and Discrete Calculus -/

section DiscreteCalculus

variable {X : Type*} {b : X → X → ℝ}

/-- A graph weight $b : X \to X \to \mathbb{R}$ is locally finite if every vertex $x \in X$ has
only finitely many neighbors $y$ with $b(x, y) \ne 0$. -/
def IsLocallyFiniteWeight (b : X → X → ℝ) : Prop := ∀ x, {y | b x y ≠ 0}.Finite

lemma isLocallyFiniteWeight_def (b : X → X → ℝ) :
    IsLocallyFiniteWeight b = ∀ x, {y | b x y ≠ 0}.Finite := rfl

@[simp, grind =] lemma isLocallyFiniteWeight_iff (b : X → X → ℝ) :
    IsLocallyFiniteWeight b ↔ ∀ x, {y | b x y ≠ 0}.Finite := Iff.rfl

lemma IsLocallyFiniteWeight.finite (hfin : IsLocallyFiniteWeight b) (x : X) :
    {y | b x y ≠ 0}.Finite := hfin x

/-- On a locally finite graph weight, every function $f : X \to \mathbb{R}$ lies in the formal
domain $F(X)$. -/
theorem IsLocallyFiniteWeight.inFormalDomain (hfin : IsLocallyFiniteWeight b) (f : X → ℝ) :
    InFormalDomain b f := inFormalDomain_of_locallyFinite hfin f

private lemma summable_edge_of_locallyFinite (hfin : IsLocallyFiniteWeight b)
    (G : X → X → ℝ) (x : X) : Summable (fun y ↦ b x y * G x y) := by
  refine summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ ?_
  have h0 : b x y = 0 := by by_contra hne; exact hy ((hfin x).mem_toFinset.mpr hne)
  rw [h0, zero_mul]

private lemma summable_finsupp_sq_mul (u : X →₀ ℝ) (g : X → ℝ) :
    Summable (fun x ↦ g x * (u x) ^ 2) :=
  summable_of_ne_finset_zero (s := u.support) fun x hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, sq, mul_zero, mul_zero]

private lemma summable_prod_of_finsupp_edge (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (u : X →₀ ℝ) (G : X → X → ℝ)
    (hb0 : ∀ x y, b x y = 0 → G x y = 0)
    (hu0 : ∀ x y, u x = 0 → u y = 0 → G x y = 0) :
    Summable (fun p : X × X ↦ G p.1 p.2) := by
  classical
  let S : Finset (X × X) :=
    (u.support.biUnion fun x ↦ (hfin x).toFinset.image (x, ·)) ∪
      (u.support.biUnion fun y ↦ (hfin y).toFinset.image (·, y))
  refine summable_of_ne_finset_zero (s := S) fun p hp ↦ ?_
  by_contra hne
  have hbp : b p.1 p.2 ≠ 0 := fun h ↦ hne (hb0 p.1 p.2 h)
  have hu : u p.1 ≠ 0 ∨ u p.2 ≠ 0 := by
    by_contra hboth; push Not at hboth; exact hne (hu0 p.1 p.2 hboth.1 hboth.2)
  rcases hu with h1 | h2
  · exact hp (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1,
      Finsupp.mem_support_iff.mpr h1, Finset.mem_image.mpr ⟨p.2,
      (hfin p.1).mem_toFinset.mpr hbp, rfl⟩⟩))
  · exact hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2,
      Finsupp.mem_support_iff.mpr h2, Finset.mem_image.mpr ⟨p.1,
      (hfin p.2).mem_toFinset.mpr (show b p.2 p.1 ≠ 0 by rw [hb.symm]; exact hbp), rfl⟩⟩))

private lemma tsum_prod_swap_eq (f : X × X → ℝ) :
    (∑' p : X × X, f p) = ∑' p : X × X, f (p.2, p.1) :=
  (Equiv.prodComm X X).tsum_eq f |>.symm

/-- Support inclusion for the formal Laplacian of a finitely supported function on a locally
finite weighted graph. -/
lemma formalLaplacian_mem_support [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (u : X →₀ ℝ) :
    ∀ x, formalLaplacian b u x ≠ 0 →
      x ∈ u.support ∪ u.support.biUnion fun y ↦ (hfin y).toFinset := by
  intro x hx
  by_contra hxmem
  apply hx
  rw [formalLaplacian_def]
  have hux : u x = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ hxmem (Finset.mem_union_left _ h)
  have hzero : ∀ y, b x y * (u x - u y) = 0 := fun y ↦ by
    by_cases huy : u y = 0
    · rw [hux, huy, sub_self, mul_zero]
    · have hbyx : b y x = 0 := by
        by_contra hne
        exact hxmem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,
          Finsupp.mem_support_iff.mpr huy, (hfin y).mem_toFinset.mpr hne⟩))
      rw [hb.symm x y, hbyx, zero_mul]
  simp [hzero]

/-- The formal Laplacian $(L_b u)(x)$ of a finitely supported function $u \in C_c(X)$ on a
locally finite weighted graph, bundled as a finitely supported function. -/
noncomputable def formalLaplacianFinsupp (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (u : X →₀ ℝ) : X →₀ ℝ := by
  classical
  exact Finsupp.onFinset (u.support ∪ u.support.biUnion fun y ↦ (hfin y).toFinset)
    (fun x ↦ formalLaplacian b u x) (formalLaplacian_mem_support hb hfin u)

lemma formalLaplacianFinsupp_def (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (u : X →₀ ℝ) :
    formalLaplacianFinsupp b hb hfin u = by
      classical
      exact Finsupp.onFinset (u.support ∪ u.support.biUnion fun y ↦ (hfin y).toFinset)
        (fun x ↦ formalLaplacian b u x) (formalLaplacian_mem_support hb hfin u) :=
  rfl

@[simp, grind =] lemma formalLaplacianFinsupp_apply (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (u : X →₀ ℝ) (x : X) :
    formalLaplacianFinsupp b hb hfin u x = formalLaplacian b u x :=
  rfl

@[simp] lemma formalLaplacianFinsupp_zero (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) :
    formalLaplacianFinsupp b hb hfin 0 = 0 := by ext x; simp

lemma formalLaplacianFinsupp_add (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (u v : X →₀ ℝ) :
    formalLaplacianFinsupp b hb hfin (u + v) =
      formalLaplacianFinsupp b hb hfin u + formalLaplacianFinsupp b hb hfin v := by
  ext x; simp only [formalLaplacianFinsupp_apply, FunLike.coe_add, Pi.add_apply]
  exact formalLaplacian_add hb (inFormalDomain_finsupp b u) (inFormalDomain_finsupp b v) x

lemma formalLaplacianFinsupp_smul (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (c : ℝ) (u : X →₀ ℝ) :
    formalLaplacianFinsupp b hb hfin (c • u) = c • formalLaplacianFinsupp b hb hfin u := by
  ext x; simp only [formalLaplacianFinsupp_apply, FunLike.coe_smul, Pi.smul_apply]
  exact formalLaplacian_smul b c u x

/-- The pointwise discrete gradient inner product
$\langle \nabla f, \nabla g \rangle_x =
\frac{1}{2} \sum_{y \in X} b(x, y)(f(x) - f(y))(g(x) - g(y))$. -/
noncomputable def gradInner (b : X → X → ℝ) (f g : X → ℝ) (x : X) : ℝ :=
  (1 / 2) * ∑' y, b x y * (f x - f y) * (g x - g y)

lemma gradInner_def (b : X → X → ℝ) (f g : X → ℝ) (x : X) :
    gradInner b f g x = (1 / 2) * ∑' y, b x y * (f x - f y) * (g x - g y) := rfl

lemma gradInner_comm (b : X → X → ℝ) (f g : X → ℝ) (x : X) :
    gradInner b f g x = gradInner b g f x := by
  rw [gradInner_def, gradInner_def]; exact congrArg _ (tsum_congr fun _ ↦ by ring)

@[simp] lemma gradInner_zero_left (b : X → X → ℝ) (g : X → ℝ) (x : X) :
    gradInner b 0 g x = 0 := by simp [gradInner_def]

@[simp] lemma gradInner_zero_right (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    gradInner b f 0 x = 0 := by simp [gradInner_def]

@[simp] lemma gradInner_const_left (b : X → X → ℝ) (c : ℝ) (g : X → ℝ) (x : X) :
    gradInner b (fun _ ↦ c) g x = 0 := by simp [gradInner_def]

@[simp] lemma gradInner_const_right (b : X → X → ℝ) (f : X → ℝ) (c : ℝ) (x : X) :
    gradInner b f (fun _ ↦ c) x = 0 := by simp [gradInner_def]

/-- The pointwise discrete squared gradient norm
$|\nabla f|^2(x) = \langle \nabla f, \nabla f \rangle_x$. -/
noncomputable def gradNormSq (b : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := gradInner b f f x

lemma gradNormSq_def (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    gradNormSq b f x = gradInner b f f x := rfl

lemma gradNormSq_eq (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    gradNormSq b f x = (1 / 2) * ∑' y, b x y * (f x - f y) ^ 2 := by
  rw [gradNormSq_def, gradInner_def]; exact congrArg _ (tsum_congr fun _ ↦ by ring)

lemma gradNormSq_nonneg (hb : IsGraphWeight b) (f : X → ℝ) (x : X) :
    0 ≤ gradNormSq b f x := by
  rw [gradNormSq_eq]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))

@[simp] lemma gradNormSq_zero (b : X → X → ℝ) (x : X) :
    gradNormSq b 0 x = 0 := by simp [gradNormSq_def]

@[simp] lemma gradNormSq_const (b : X → X → ℝ) (c : ℝ) (x : X) :
    gradNormSq b (fun _ ↦ c) x = 0 := by simp [gradNormSq_def]

/-- The discrete divergence of an edge function $F : X \times X \to \mathbb{R}$ at $x \in X$:
$\mathrm{div}\, F(x) = \frac{1}{2} \sum_{y \in X} b(x, y)(F(y, x) - F(x, y))$. -/
noncomputable def edgeDiv (b : X → X → ℝ) (F : X → X → ℝ) (x : X) : ℝ :=
  (1 / 2) * ∑' y, b x y * (F y x - F x y)

lemma edgeDiv_def (b : X → X → ℝ) (F : X → X → ℝ) (x : X) :
    edgeDiv b F x = (1 / 2) * ∑' y, b x y * (F y x - F x y) := rfl

@[simp] lemma edgeDiv_zero (b : X → X → ℝ) (x : X) : edgeDiv b 0 x = 0 := by simp [edgeDiv_def]

/-- The weighted Laplacian operator
$\mathscr{T}(V, f)(x) = V(x) (L_b f)(x) - \langle \nabla f, \nabla V \rangle_x$. -/
noncomputable def weightedLapOp (b : X → X → ℝ) (V f : X → ℝ) (x : X) : ℝ :=
  V x * formalLaplacian b f x - gradInner b f V x

lemma weightedLapOp_def (b : X → X → ℝ) (V f : X → ℝ) (x : X) :
    weightedLapOp b V f x = V x * formalLaplacian b f x - gradInner b f V x := rfl

@[simp] lemma weightedLapOp_one (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    weightedLapOp b (fun _ ↦ 1) f x = formalLaplacian b f x := by simp [weightedLapOp_def]

/-- The nonnegative weighted Hardy remainder
$\mathscr{R}(V, f, u) = \frac{1}{2} \sum_{x, y} b(x, y) V(x)
\bigl(\sqrt{f(x)/f(y)}\, u(y) - \sqrt{f(y)/f(x)}\, u(x)\bigr)^2$. -/
noncomputable def weightedHardyRem (b : X → X → ℝ) (V f : X → ℝ) (u : X →₀ ℝ) : ℝ :=
  (1 / 2) * ∑' p : X × X,
    b p.1 p.2 * V p.1 * (Real.sqrt (f p.1 / f p.2) * u p.2 - Real.sqrt (f p.2 / f p.1) * u p.1) ^ 2

lemma weightedHardyRem_def (b : X → X → ℝ) (V f : X → ℝ) (u : X →₀ ℝ) :
    weightedHardyRem b V f u =
      (1 / 2) * ∑' p : X × X,
        b p.1 p.2 * V p.1 *
          (Real.sqrt (f p.1 / f p.2) * u p.2 - Real.sqrt (f p.2 / f p.1) * u p.1) ^ 2 :=
  rfl

lemma weightedHardyRem_nonneg (hb : IsGraphWeight b) (V f : X → ℝ) (hV : ∀ x, 0 ≤ V x)
    (u : X →₀ ℝ) : 0 ≤ weightedHardyRem b V f u := by
  rw [weightedHardyRem_def]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun p ↦
    mul_nonneg (mul_nonneg (hb.nonneg p.1 p.2) (hV p.1)) (sq_nonneg _))

/-- The Laplacian quotient $L(f)(x) = (L_b f)(x) / f(x)$. -/
noncomputable def lapQuotient (b : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  formalLaplacian b f x / f x

lemma lapQuotient_def (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    lapQuotient b f x = formalLaplacian b f x / f x :=
  rfl

end DiscreteCalculus

/-! ### Elementary Discrete Identities -/

section ElementaryIdentities

variable {X : Type*} {b : X → X → ℝ}

/-- Discrete Leibniz rule for the formal Laplacian:
$L_b(fg)(x) = f(x) (L_b g)(x) + g(x) (L_b f)(x) - 2 \langle \nabla f, \nabla g \rangle_x$. -/
theorem formalLaplacian_mul (hfin : IsLocallyFiniteWeight b)
    (f g : X → ℝ) (x : X) :
    formalLaplacian b (fun y ↦ f y * g y) x =
      f x * formalLaplacian b g x + g x * formalLaplacian b f x - 2 * gradInner b f g x := by
  have hs1 : Summable (fun y ↦ f x * (b x y * (g x - g y))) :=
    (summable_edge_of_locallyFinite hfin (fun z y ↦ g z - g y) x).mul_left (f x)
  have hs2 : Summable (fun y ↦ g x * (b x y * (f x - f y))) :=
    (summable_edge_of_locallyFinite hfin (fun z y ↦ f z - f y) x).mul_left (g x)
  have hs3 : Summable (fun y ↦ b x y * (f x - f y) * (g x - g y)) :=
    (summable_edge_of_locallyFinite hfin (fun z y ↦ (f z - f y) * (g z - g y)) x).congr
      fun _ ↦ by ring
  rw [formalLaplacian_def, formalLaplacian_def, formalLaplacian_def, gradInner_def]
  rw [← tsum_mul_left, ← tsum_mul_left,
    show 2 * ((1 / 2) * ∑' y, b x y * (f x - f y) * (g x - g y)) =
      ∑' y, b x y * (f x - f y) * (g x - g y) by ring]
  rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3]
  exact tsum_congr fun _ ↦ by ring

/-- Symmetry of the formal Laplacian pairing against $u^2$ for $u \in C_c(X)$:
$\sum_x (L_b h)(x) u(x)^2 = \sum_x h(x) (L_b(u^2))(x)$. -/
theorem tsum_mul_formalLaplacian_sq (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (h : X → ℝ) (u : X →₀ ℝ) :
    (∑' x, formalLaplacian b h x * (u x) ^ 2) =
      ∑' x, h x * formalLaplacian b (fun y ↦ (u y) ^ 2) x := by
  let uSq : X →₀ ℝ := u.mapRange (fun t ↦ t ^ 2) (by norm_num)
  have hgreen := green_formula (q := 0) hb (hfin.inFormalDomain h) uSq
  simp only [formalSchrodinger_zero_pot, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero] at hgreen
  have hL : (∑' x, formalLaplacian b h x * (u x) ^ 2) =
      (1 / 2) * ∑' p : X × X, b p.1 p.2 * (h p.1 - h p.2) * (uSq p.1 - uSq p.2) := by
    rw [tsum_eq_sum (s := uSq.support) fun x hx ↦ by
        rw [show (u x) ^ 2 = uSq x from rfl, Finsupp.notMem_support_iff.mp hx, mul_zero]]
    simpa [uSq, mul_comm] using hgreen
  have hs1 : Summable (fun p : X × X ↦ b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.1) :=
    summable_prod_of_finsupp_edge hb hfin uSq (fun x y ↦ b x y * (uSq x - uSq y) * h x)
      (fun x y h0 ↦ by rw [h0, zero_mul, zero_mul])
      (fun x y hx hy ↦ by rw [hx, hy, sub_self, mul_zero, zero_mul])
  have hs2 : Summable (fun p : X × X ↦ b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.2) :=
    (hs1.comp_injective (Equiv.prodComm X X).injective).neg.congr fun p ↦ by
      change -(b p.2 p.1 * (uSq p.2 - uSq p.1) * h p.2) = _
      rw [hb.symm p.2 p.1]; ring
  have hswap : (∑' p : X × X, b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.2) =
      -(∑' p : X × X, b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.1) := by
    rw [tsum_prod_swap_eq, ← tsum_neg]
    exact tsum_congr fun p ↦ by rw [hb.symm p.2 p.1]; ring
  have h1 : (∑' x, h x * formalLaplacian b (fun y ↦ (u y) ^ 2) x) =
      ∑' p : X × X, b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.1 := by
    rw [hs1.tsum_prod]
    refine tsum_congr fun x ↦ ?_
    rw [formalLaplacian_def, ← tsum_mul_left]
    exact tsum_congr fun y ↦ by dsimp [uSq]; ring
  have h2 : (∑' p : X × X, b p.1 p.2 * (h p.1 - h p.2) * (uSq p.1 - uSq p.2)) =
      2 * ∑' p : X × X, b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.1 := by
    rw [show (∑' p : X × X, b p.1 p.2 * (h p.1 - h p.2) * (uSq p.1 - uSq p.2)) =
        (∑' p : X × X, b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.1) -
          ∑' p : X × X, b p.1 p.2 * (uSq p.1 - uSq p.2) * h p.2 from by
      rw [← hs1.tsum_sub hs2]; exact tsum_congr fun _ ↦ by ring, hswap]
    ring
  rw [hL, h1, h2]; ring

/-- Expanded pairing identity against $u^2$ for $u \in C_c(X)$:
$\sum_x (L_b h)(x) u(x)^2 = 2 \sum_x h(x) (u(x) (L_b u)(x) - |\nabla u|^2(x))$. -/
theorem tsum_mul_formalLaplacian_sq_eq (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (h : X → ℝ) (u : X →₀ ℝ) :
    (∑' x, formalLaplacian b h x * (u x) ^ 2) =
      2 * ∑' x, h x * (u x * formalLaplacian b u x - gradNormSq b u x) := by
  rw [tsum_mul_formalLaplacian_sq hb hfin h u, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  have hmul := formalLaplacian_mul hfin u u x
  rw [show (fun y ↦ u y * u y) = fun y ↦ (u y) ^ 2 from funext fun y ↦ (sq (u y)).symm] at hmul
  rw [hmul, gradNormSq_def]; ring

/-- Discrete integration by parts for the edge divergence operator:
$-\sum_x (\mathrm{div}\, F)(x) h(x) = \frac{1}{2} \sum_{x, y} b(x, y) F(x, y) (h(x) - h(y))$. -/
theorem tsum_edgeDiv_mul_eq_neg (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (F : X → X → ℝ) (h : X →₀ ℝ) :
    -(∑' x, edgeDiv b F x * h x) =
      (1 / 2) * ∑' p : X × X, b p.1 p.2 * F p.1 p.2 * (h p.1 - h p.2) := by
  have hs1 : Summable (fun p : X × X ↦ b p.1 p.2 * F p.2 p.1 * h p.1) :=
    summable_prod_of_finsupp_edge hb hfin h (fun x y ↦ b x y * F y x * h x)
      (fun x y h0 ↦ by rw [h0, zero_mul, zero_mul]) (fun x y hx _ ↦ by rw [hx, mul_zero])
  have hs2 : Summable (fun p : X × X ↦ b p.1 p.2 * F p.1 p.2 * h p.1) :=
    summable_prod_of_finsupp_edge hb hfin h (fun x y ↦ b x y * F x y * h x)
      (fun x y h0 ↦ by rw [h0, zero_mul, zero_mul]) (fun x y hx _ ↦ by rw [hx, mul_zero])
  have hs3 : Summable (fun p : X × X ↦ b p.1 p.2 * F p.1 p.2 * h p.2) :=
    (hs1.comp_injective (Equiv.prodComm X X).injective).congr fun p ↦ by
      change b p.2 p.1 * F p.1 p.2 * h p.2 = _; rw [hb.symm p.2 p.1]
  have hL : (∑' x, edgeDiv b F x * h x) =
      (1 / 2) * ∑' p : X × X, (b p.1 p.2 * F p.2 p.1 * h p.1 - b p.1 p.2 * F p.1 p.2 * h p.1) := by
    rw [(hs1.sub hs2).tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [edgeDiv_def, mul_assoc, ← tsum_mul_right]
    exact congrArg _ (tsum_congr fun y ↦ by ring)
  have hswap : (∑' p : X × X, b p.1 p.2 * F p.2 p.1 * h p.1) =
      ∑' p : X × X, b p.1 p.2 * F p.1 p.2 * h p.2 := by
    rw [tsum_prod_swap_eq]; exact tsum_congr fun p ↦ by rw [hb.symm p.2 p.1]
  rw [hL, hs1.tsum_sub hs2, hswap, ← hs3.tsum_sub hs2, ← mul_neg, ← tsum_neg]
  exact congrArg _ (tsum_congr fun _ ↦ by ring)

private lemma weightedLapOp_eq_half_sum (hfin : IsLocallyFiniteWeight b)
    (V f : X → ℝ) (x : X) :
    weightedLapOp b V f x = (1 / 2) * ∑' y, b x y * (V x + V y) * (f x - f y) := by
  have hs1 : Summable (fun y ↦ V x * (b x y * (f x - f y))) :=
    (summable_edge_of_locallyFinite hfin (fun z y ↦ f z - f y) x).mul_left (V x)
  have hs2 : Summable (fun y ↦ (1 / 2) * (b x y * (f x - f y) * (V x - V y))) :=
    ((summable_edge_of_locallyFinite hfin (fun z y ↦ (f z - f y) * (V z - V y)) x).congr
      fun _ ↦ by ring).mul_left (1 / 2)
  rw [weightedLapOp_def, formalLaplacian_def, gradInner_def, ← tsum_mul_left, ← tsum_mul_left,
    ← hs1.tsum_sub hs2, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- **Divergence representation of $\mathscr{T}$**: for any weight $V$ and function $f$,
$\mathscr{T}(V, f)(x) = -\mathrm{div}(V \nabla f)(x)$. -/
theorem weightedLapOp_eq_neg_edgeDiv (hfin : IsLocallyFiniteWeight b)
    (V f : X → ℝ) (x : X) :
    weightedLapOp b V f x = -edgeDiv b (fun y z ↦ V y * (f y - f z)) x := by
  rw [weightedLapOp_eq_half_sum hfin, edgeDiv_def, ← mul_neg, ← tsum_neg]
  exact congrArg _ (tsum_congr fun _ ↦ by ring)

end ElementaryIdentities

/-! ### First-Order and Second-Order Weighted Hardy–Rellich Equalities -/

section FirstAndSecondOrder

variable {X : Type*} {b : X → X → ℝ}

/-- **First-order weighted Hardy equality**: for any $V : X \to \mathbb{R}$, strictly positive
$f : X \to (0, \infty)$, and $u \in C_c(X)$,
$\sum_x V(x) |\nabla u|^2(x) - \sum_x \frac{\mathscr{T}(V, f)(x)}{f(x)} u(x)^2 =
\mathscr{R}(V, f, u)$. -/
theorem weighted_hardy_eq (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (V f : X → ℝ) (hf : ∀ x, 0 < f x) (u : X →₀ ℝ) :
    (∑' x, V x * gradNormSq b u x) - (∑' x, (weightedLapOp b V f x / f x) * (u x) ^ 2) =
      weightedHardyRem b V f u := by
  have hs_grad : Summable (fun p : X × X ↦ b p.1 p.2 * V p.1 * (u p.1 - u p.2) ^ 2) :=
    summable_prod_of_finsupp_edge hb hfin u (fun x y ↦ b x y * V x * (u x - u y) ^ 2)
      (fun x y h ↦ by rw [h, zero_mul, zero_mul])
      (fun x y hx hy ↦ by rw [hx, hy, sub_self]; ring)
  have hs_right : Summable
      (fun p : X × X ↦ b p.1 p.2 * V p.1 * ((f p.1 - f p.2) / f p.2) * (u p.2) ^ 2) :=
    summable_prod_of_finsupp_edge hb hfin u
      (fun x y ↦ b x y * V x * ((f x - f y) / f y) * (u y) ^ 2)
      (fun x y h ↦ by rw [h, zero_mul, zero_mul, zero_mul])
      (fun x y _ hy ↦ by rw [hy]; ring)
  have hs_left : Summable
      (fun p : X × X ↦ b p.1 p.2 * V p.1 * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2) :=
    summable_prod_of_finsupp_edge hb hfin u
      (fun x y ↦ b x y * V x * ((f x - f y) / f x) * (u x) ^ 2)
      (fun x y h ↦ by rw [h, zero_mul, zero_mul, zero_mul])
      (fun x y hx _ ↦ by rw [hx]; ring)
  have hs_swap : Summable
      (fun p : X × X ↦ b p.1 p.2 * V p.2 * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2) :=
    summable_prod_of_finsupp_edge hb hfin u
      (fun x y ↦ b x y * V y * ((f x - f y) / f x) * (u x) ^ 2)
      (fun x y h ↦ by rw [h, zero_mul, zero_mul, zero_mul])
      (fun x y hx _ ↦ by rw [hx]; ring)
  have hs_T : Summable
      (fun p : X × X ↦ b p.1 p.2 * (V p.1 + V p.2) * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2) :=
    summable_prod_of_finsupp_edge hb hfin u
      (fun x y ↦ b x y * (V x + V y) * ((f x - f y) / f x) * (u x) ^ 2)
      (fun x y h ↦ by rw [h, zero_mul, zero_mul, zero_mul])
      (fun x y hx _ ↦ by rw [hx]; ring)
  have hterm : ∀ p : X × X,
      b p.1 p.2 * V p.1 *
          (Real.sqrt (f p.1 / f p.2) * u p.2 - Real.sqrt (f p.2 / f p.1) * u p.1) ^ 2 =
        b p.1 p.2 * V p.1 * (u p.1 - u p.2) ^ 2 +
          b p.1 p.2 * V p.1 * ((f p.1 - f p.2) / f p.2) * (u p.2) ^ 2 -
          b p.1 p.2 * V p.1 * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2 := fun p ↦ by
    have h1 := hf p.1; have h2 := hf p.2
    have hsq1 := Real.sq_sqrt (div_pos h1 h2).le
    have hsq2 := Real.sq_sqrt (div_pos h2 h1).le
    have hprod : Real.sqrt (f p.1 / f p.2) * Real.sqrt (f p.2 / f p.1) = 1 := by
      rw [← Real.sqrt_mul (div_pos h1 h2).le, div_mul_div_cancel₀ h2.ne', div_self h1.ne',
        Real.sqrt_one]
    have hid : (Real.sqrt (f p.1 / f p.2) * u p.2 - Real.sqrt (f p.2 / f p.1) * u p.1) ^ 2 =
        (u p.1 - u p.2) ^ 2 + ((f p.1 - f p.2) / f p.2) * (u p.2) ^ 2 -
          ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2 := by
      have hexp : (Real.sqrt (f p.1 / f p.2) * u p.2 - Real.sqrt (f p.2 / f p.1) * u p.1) ^ 2 =
          (Real.sqrt (f p.1 / f p.2)) ^ 2 * (u p.2) ^ 2 -
            2 * (Real.sqrt (f p.1 / f p.2) * Real.sqrt (f p.2 / f p.1)) * (u p.1 * u p.2) +
            (Real.sqrt (f p.2 / f p.1)) ^ 2 * (u p.1) ^ 2 := by ring
      rw [hexp, hsq1, hsq2, hprod]; field_simp; ring
    rw [hid]; ring
  have hswap_eq : (∑' p : X × X, b p.1 p.2 * V p.1 * ((f p.1 - f p.2) / f p.2) * (u p.2) ^ 2) =
      -(∑' p : X × X, b p.1 p.2 * V p.2 * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2) := by
    rw [tsum_prod_swap_eq, ← tsum_neg]
    exact tsum_congr fun p ↦ by rw [hb.symm p.2 p.1]; ring
  rw [weightedHardyRem_def, tsum_congr hterm, (hs_grad.add hs_right).tsum_sub hs_left,
    hs_grad.tsum_add hs_right, hswap_eq,
    show (∑' x, V x * gradNormSq b u x) =
        (1 / 2) * ∑' p : X × X, b p.1 p.2 * V p.1 * (u p.1 - u p.2) ^ 2 by
      rw [hs_grad.tsum_prod, ← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      rw [gradNormSq_eq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun y ↦ by ring,
    show (∑' x, (weightedLapOp b V f x / f x) * (u x) ^ 2) =
        (1 / 2) * ∑' p : X × X,
          b p.1 p.2 * (V p.1 + V p.2) * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2 by
      rw [hs_T.tsum_prod, ← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      rw [weightedLapOp_eq_half_sum hfin, div_eq_mul_inv _ (f x), mul_assoc (1 / 2),
        ← tsum_mul_right, mul_assoc (1 / 2), ← tsum_mul_right]
      exact congrArg _ (tsum_congr fun y ↦ by rw [div_eq_mul_inv]; ring),
    show (∑' p : X × X, b p.1 p.2 * (V p.1 + V p.2) * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2) =
        (∑' p : X × X, b p.1 p.2 * V p.1 * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2) +
          ∑' p : X × X, b p.1 p.2 * V p.2 * ((f p.1 - f p.2) / f p.1) * (u p.1) ^ 2 by
      rw [← hs_left.tsum_add hs_swap]; exact tsum_congr fun _ ↦ by ring]
  ring

/-- **First-order weighted Hardy inequality**: if $V \ge 0$ and $f > 0$, then for every
$u \in C_c(X)$,
$\sum_x \frac{-\mathrm{div}(V \nabla f)(x)}{f(x)} u(x)^2 \le \sum_x V(x) |\nabla u|^2(x)$. -/
theorem weighted_hardy_le (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (V f : X → ℝ) (hV : ∀ x, 0 ≤ V x) (hf : ∀ x, 0 < f x) (u : X →₀ ℝ) :
    (∑' x, (-edgeDiv b (fun y z ↦ V y * (f y - f z)) x / f x) * (u x) ^ 2) ≤
      ∑' x, V x * gradNormSq b u x := by
  rw [tsum_congr fun x ↦ by rw [← weightedLapOp_eq_neg_edgeDiv hfin]]
  linarith [weighted_hardy_eq hb hfin V f hf u, weightedHardyRem_nonneg hb V f hV u]

/-- **Second-order weighted Hardy–Rellich equality**: for any $V : X \to \mathbb{R}$, strictly
positive $f : X \to (0, \infty)$, and $u \in C_c(X)$,
$\sum_x V(x) (L_b u)(x)^2 = \sum_x \frac{L_b(V L_b f)(x)}{f(x)} u(x)^2 +
2 \mathscr{R}(V L(f), f, u) + \sum_x V(x) ((L_b u)(x) - L(f)(x) u(x))^2$. -/
theorem weighted_rellich_second_order_eq (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (V f : X → ℝ) (hf : ∀ x, 0 < f x) (u : X →₀ ℝ) :
    (∑' x, V x * (formalLaplacian b u x) ^ 2) =
      (∑' x, (formalLaplacian b (fun y ↦ V y * formalLaplacian b f y) x / f x) * (u x) ^ 2) +
        2 * weightedHardyRem b (fun y ↦ V y * lapQuotient b f y) f u +
          ∑' x, V x * (formalLaplacian b u x - lapQuotient b f x * u x) ^ 2 := by
  let h0 : X → ℝ := lapQuotient b f
  let W : X → ℝ := fun y ↦ V y * h0 y
  have hs_Lu2 : Summable (fun x ↦ V x * (formalLaplacian b u x) ^ 2) :=
    summable_of_ne_finset_zero (s := (formalLaplacianFinsupp b hb hfin u).support) fun x hx ↦ by
      have h0x : formalLaplacian b u x = 0 := by
        simpa [formalLaplacianFinsupp_apply] using Finsupp.notMem_support_iff.mp hx
      rw [h0x, sq, mul_zero, mul_zero]
  have hs_cross : Summable (fun x ↦ W x * (u x * formalLaplacian b u x)) :=
    summable_of_ne_finset_zero (s := u.support) fun x hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul, mul_zero]
  have hs_u2 := summable_finsupp_sq_mul u (fun x ↦ V x * (h0 x) ^ 2)
  have hs_Wlap := summable_finsupp_sq_mul u (formalLaplacian b W)
  have hs_T := summable_finsupp_sq_mul u (fun x ↦ weightedLapOp b W f x / f x)
  have hs_Wgrad : Summable (fun x ↦ W x * gradNormSq b u x) := by
    classical
    refine summable_of_ne_finset_zero
      (s := u.support ∪ u.support.biUnion fun y ↦ (hfin y).toFinset) fun x hx ↦ ?_
    have hux : u x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hx (Finset.mem_union_left _ h)
    have hz : ∀ y, b x y * (u x - u y) ^ 2 = 0 := fun y ↦ by
      by_cases huy : u y = 0
      · rw [hux, huy, sub_self]; ring
      · have hbyx : b y x = 0 := by
          by_contra hne
          exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,
            Finsupp.mem_support_iff.mpr huy, (hfin y).mem_toFinset.mpr hne⟩))
        rw [hb.symm x y, hbyx, zero_mul]
    simp [gradNormSq_eq, hz]
  have hdiff_sq : (∑' x, V x * (formalLaplacian b u x - h0 x * u x) ^ 2) =
      (∑' x, V x * (formalLaplacian b u x) ^ 2) -
        2 * (∑' x, W x * (u x * formalLaplacian b u x)) + ∑' x, V x * (h0 x) ^ 2 * (u x) ^ 2 := by
    rw [← tsum_mul_left, ← hs_Lu2.tsum_sub (hs_cross.mul_left 2),
      ← (hs_Lu2.sub (hs_cross.mul_left 2)).tsum_add hs_u2]
    exact tsum_congr fun x ↦ by dsimp [W]; ring
  have hpair := tsum_mul_formalLaplacian_sq_eq hb hfin W u
  have hsplit : (∑' x, W x * (u x * formalLaplacian b u x - gradNormSq b u x)) =
      (∑' x, W x * (u x * formalLaplacian b u x)) - ∑' x, W x * gradNormSq b u x := by
    rw [← hs_cross.tsum_sub hs_Wgrad]; exact tsum_congr fun _ ↦ by ring
  have hhardy := weighted_hardy_eq hb hfin W f hf u
  have hleib : ∀ x,
      2 * (weightedLapOp b W f x / f x) + formalLaplacian b W x - V x * (h0 x) ^ 2 =
        formalLaplacian b (fun y ↦ V y * formalLaplacian b f y) x / f x := fun x ↦ by
    have hfx := (hf x).ne'
    have hL := formalLaplacian_mul hfin W f x
    rw [show (fun y ↦ W y * f y) = fun y ↦ V y * formalLaplacian b f y from funext fun y ↦ by
      dsimp [W, h0, lapQuotient]
      rw [mul_assoc, div_mul_cancel₀ _ (hf y).ne'], gradInner_comm] at hL
    have hT := weightedLapOp_def b W f x
    have hWh0 : W x * formalLaplacian b f x = V x * (h0 x) ^ 2 * f x := by
      dsimp [W, h0, lapQuotient]; field_simp [hfx]
    field_simp [hfx]; linarith
  have hL_coeff : (∑' x, (formalLaplacian b (fun y ↦ V y * formalLaplacian b f y) x / f x) *
        (u x) ^ 2) =
      2 * (∑' x, (weightedLapOp b W f x / f x) * (u x) ^ 2) +
        (∑' x, formalLaplacian b W x * (u x) ^ 2) - ∑' x, V x * (h0 x) ^ 2 * (u x) ^ 2 := by
    rw [tsum_congr fun x ↦ by rw [← hleib x], ← tsum_mul_left,
      ← (hs_T.mul_left 2).tsum_add hs_Wlap, ← ((hs_T.mul_left 2).add hs_Wlap).tsum_sub hs_u2]
    exact tsum_congr fun _ ↦ by ring
  linarith

end FirstAndSecondOrder

/-! ### Iterated Laplacians and Higher-Order Hardy–Rellich Equalities -/

section HigherOrder

variable {X : Type*} {b : X → X → ℝ}

/-- The $k$-th iterate of the formal Laplacian $L_b^k f$. -/
noncomputable def formalLaplacianPow (b : X → X → ℝ) (k : ℕ) (f : X → ℝ) : X → ℝ :=
  (formalLaplacian b)^[k] f

lemma formalLaplacianPow_def (b : X → X → ℝ) (k : ℕ) (f : X → ℝ) :
    formalLaplacianPow b k f = (formalLaplacian b)^[k] f := rfl

@[simp] lemma formalLaplacianPow_zero (b : X → X → ℝ) (f : X → ℝ) :
    formalLaplacianPow b 0 f = f := rfl

@[simp] lemma formalLaplacianPow_succ (b : X → X → ℝ) (k : ℕ) (f : X → ℝ) :
    formalLaplacianPow b (k + 1) f = formalLaplacian b (formalLaplacianPow b k f) :=
  Function.iterate_succ_apply' (formalLaplacian b) k f

lemma formalLaplacianPow_succ' (b : X → X → ℝ) (k : ℕ) (f : X → ℝ) :
    formalLaplacianPow b (k + 1) f = formalLaplacianPow b k (formalLaplacian b f) :=
  Function.iterate_succ_apply (formalLaplacian b) k f

lemma formalLaplacianPow_add (b : X → X → ℝ) (j k : ℕ) (f : X → ℝ) :
    formalLaplacianPow b (j + k) f = formalLaplacianPow b j (formalLaplacianPow b k f) :=
  Function.iterate_add_apply (formalLaplacian b) j k f

/-- The $k$-th iterate of `formalLaplacianFinsupp` on $C_c(X)$. -/
noncomputable def formalLaplacianPowFinsupp (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (k : ℕ) (u : X →₀ ℝ) : X →₀ ℝ :=
  (formalLaplacianFinsupp b hb hfin)^[k] u

lemma formalLaplacianPowFinsupp_def (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (k : ℕ) (u : X →₀ ℝ) :
    formalLaplacianPowFinsupp b hb hfin k u = (formalLaplacianFinsupp b hb hfin)^[k] u := rfl

@[simp] lemma formalLaplacianPowFinsupp_zero (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (u : X →₀ ℝ) :
    formalLaplacianPowFinsupp b hb hfin 0 u = u := rfl

@[simp] lemma formalLaplacianPowFinsupp_succ (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (k : ℕ) (u : X →₀ ℝ) :
    formalLaplacianPowFinsupp b hb hfin (k + 1) u =
      formalLaplacianFinsupp b hb hfin (formalLaplacianPowFinsupp b hb hfin k u) :=
  Function.iterate_succ_apply' (formalLaplacianFinsupp b hb hfin) k u

@[simp, grind =] lemma formalLaplacianPowFinsupp_apply (b : X → X → ℝ) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (k : ℕ) (u : X →₀ ℝ) (x : X) :
    formalLaplacianPowFinsupp b hb hfin k u x = formalLaplacianPow b k u x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [formalLaplacianPowFinsupp_succ, formalLaplacianFinsupp_apply, formalLaplacianPow_succ]
    congr 1
    exact funext ih

/-- **Higher-order weighted Hardy–Rellich equality (even order $2m$)**: for $m \ge 1$,
weights $V, f$ with $L_b^k f > 0$ ($0 \le k \le m$), and $u \in C_c(X)$,
$\sum_x V(x)(L_b^m u)(x)^2 - \sum_x \frac{L_b^m(V L_b^m f)(x)}{f(x)} u(x)^2$ decomposes into the
exact sum of squared defect terms and weighted Hardy remainders. -/
theorem weighted_hardy_rellich_even_eq (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    {m : ℕ} (hm : 1 ≤ m) (V f : X → ℝ) (hf : ∀ k ≤ m, ∀ x, 0 < formalLaplacianPow b k f x)
    (u : X →₀ ℝ) :
    (∑' x, V x * (formalLaplacianPow b m u x) ^ 2) -
        (∑' x, (formalLaplacianPow b m (fun y ↦ V y * formalLaplacianPow b m f y) x / f x) *
          (u x) ^ 2) =
      (∑ k ∈ Finset.range m,
        ∑' x, (formalLaplacianPow b (m - 1 - k) (fun y ↦ V y * formalLaplacianPow b m f y) x /
            formalLaplacianPow b (k + 1) f x) *
          (formalLaplacianPow b (k + 1) u x -
            lapQuotient b (formalLaplacianPow b k f) x * formalLaplacianPow b k u x) ^ 2) +
        2 * ∑ k ∈ Finset.range m,
          weightedHardyRem b
            (fun y ↦ formalLaplacianPow b (m - 1 - k)
              (fun z ↦ V z * formalLaplacianPow b m f z) y / formalLaplacianPow b k f y)
            (formalLaplacianPow b k f) (formalLaplacianPowFinsupp b hb hfin k u) := by
  induction m generalizing V with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.sub_self,
        formalLaplacianPow_zero, zero_add, formalLaplacianPow_succ, formalLaplacianPowFinsupp_zero]
      have hsec := weighted_rellich_second_order_eq hb hfin V f (hf 0 (by omega)) u
      have h1 : (∑' x, (V x * formalLaplacian b f x / formalLaplacian b f x) *
          (formalLaplacian b u x - lapQuotient b f x * u x) ^ 2) =
          ∑' x, V x * (formalLaplacian b u x - lapQuotient b f x * u x) ^ 2 :=
        tsum_congr fun x ↦ by
          rw [mul_div_cancel_right₀ _ (by simpa using (hf 1 (by omega) x).ne')]
      have h2 : weightedHardyRem b (fun y ↦ V y * formalLaplacian b f y / f y) f u =
          weightedHardyRem b (fun y ↦ V y * lapQuotient b f y) f u := by
        congr 1; funext y; rw [lapQuotient_def, mul_div_assoc]
      rw [h1, h2]; linarith
    · have hsec := weighted_rellich_second_order_eq hb hfin V (formalLaplacianPow b j f)
        (hf j (by omega)) (formalLaplacianPowFinsupp b hb hfin j u)
      have hcoe : (formalLaplacianPowFinsupp b hb hfin j u : X → ℝ) = formalLaplacianPow b j u :=
        funext (formalLaplacianPowFinsupp_apply b hb hfin j u)
      simp_rw [hcoe, ← formalLaplacianPow_succ] at hsec
      let W : X → ℝ := fun y ↦
        formalLaplacian b (fun z ↦ V z * formalLaplacianPow b (j + 1) f z) y /
          formalLaplacianPow b j f y
      have hW_pow : ∀ r, formalLaplacianPow b r (fun y ↦ W y * formalLaplacianPow b j f y) =
          formalLaplacianPow b (r + 1) (fun y ↦ V y * formalLaplacianPow b (j + 1) f y) := by
        intro r
        rw [show (fun y ↦ W y * formalLaplacianPow b j f y) =
            fun y ↦ formalLaplacian b (fun z ↦ V z * formalLaplacianPow b (j + 1) f z) y from
            funext fun y ↦ div_mul_cancel₀ _ (hf j (by omega) y).ne']
        exact (formalLaplacianPow_succ' b r _).symm
      have hIH := ih hj W (fun k hk x ↦ hf k (by omega) x)
      rw [hW_pow j] at hIH
      have hsum1 : (∑ k ∈ Finset.range (j + 1),
          ∑' x, (formalLaplacianPow b (j + 1 - 1 - k)
              (fun y ↦ V y * formalLaplacianPow b (j + 1) f y) x /
              formalLaplacianPow b (k + 1) f x) *
            (formalLaplacianPow b (k + 1) u x -
              lapQuotient b (formalLaplacianPow b k f) x * formalLaplacianPow b k u x) ^ 2) =
          (∑ k ∈ Finset.range j,
            ∑' x, (formalLaplacianPow b (j - 1 - k) (fun y ↦ W y * formalLaplacianPow b j f y) x /
                formalLaplacianPow b (k + 1) f x) *
              (formalLaplacianPow b (k + 1) u x -
                lapQuotient b (formalLaplacianPow b k f) x * formalLaplacianPow b k u x) ^ 2) +
            ∑' x, V x * (formalLaplacianPow b (j + 1) u x -
              lapQuotient b (formalLaplacianPow b j f) x * formalLaplacianPow b j u x) ^ 2 := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < j := Finset.mem_range.mp hk
          rw [hW_pow (j - 1 - k), show j - 1 - k + 1 = j + 1 - 1 - k by omega]
        · simp only [Nat.add_sub_cancel, Nat.sub_self, formalLaplacianPow_zero]
          exact tsum_congr fun x ↦ by
            rw [mul_div_cancel_right₀ _ (hf (j + 1) (by omega) x).ne']
      have hsum2 : (∑ k ∈ Finset.range (j + 1),
          weightedHardyRem b
            (fun y ↦ formalLaplacianPow b (j + 1 - 1 - k)
              (fun z ↦ V z * formalLaplacianPow b (j + 1) f z) y / formalLaplacianPow b k f y)
            (formalLaplacianPow b k f) (formalLaplacianPowFinsupp b hb hfin k u)) =
          (∑ k ∈ Finset.range j,
            weightedHardyRem b
              (fun y ↦ formalLaplacianPow b (j - 1 - k)
                (fun z ↦ W z * formalLaplacianPow b j f z) y / formalLaplacianPow b k f y)
              (formalLaplacianPow b k f) (formalLaplacianPowFinsupp b hb hfin k u)) +
            weightedHardyRem b (fun y ↦ V y * lapQuotient b (formalLaplacianPow b j f) y)
              (formalLaplacianPow b j f) (formalLaplacianPowFinsupp b hb hfin j u) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < j := Finset.mem_range.mp hk
          rw [hW_pow (j - 1 - k), show j - 1 - k + 1 = j + 1 - 1 - k by omega]
        · simp only [Nat.add_sub_cancel, Nat.sub_self, formalLaplacianPow_zero]
          congr 1; funext y; rw [lapQuotient_def, formalLaplacianPow_succ, mul_div_assoc]
      have hj_eq : (∑' x, W x * (formalLaplacianPow b j u x) ^ 2) =
          ∑' x, (formalLaplacian b (fun y ↦ V y * formalLaplacianPow b (j + 1) f y) x /
            formalLaplacianPow b j f x) * (formalLaplacianPow b j u x) ^ 2 := rfl
      rw [hsum1, hsum2]; linarith

/-- **Higher-order weighted Hardy–Rellich equality (odd order $2m + 1$)**: for $m \in \mathbb{N}$,
weights $V, f$ with $L_b^k f > 0$ ($0 \le k \le m$), and $u \in C_c(X)$,
$\sum_x V(x)|\nabla(L_b^m u)|^2(x) - \sum_x \frac{L_b^m \mathscr{T}(V, L_b^m f)(x)}{f(x)} u(x)^2$
decomposes into the exact sum of squared defect terms and weighted Hardy remainders. -/
theorem weighted_hardy_rellich_odd_eq (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (m : ℕ) (V f : X → ℝ) (hf : ∀ k ≤ m, ∀ x, 0 < formalLaplacianPow b k f x)
    (u : X →₀ ℝ) :
    (∑' x, V x * gradNormSq b (formalLaplacianPow b m u) x) -
        (∑' x, (formalLaplacianPow b m (weightedLapOp b V (formalLaplacianPow b m f)) x / f x) *
          (u x) ^ 2) =
      (∑ k ∈ Finset.range m,
        ∑' x, (formalLaplacianPow b (m - 1 - k)
            (weightedLapOp b V (formalLaplacianPow b m f)) x /
            formalLaplacianPow b (k + 1) f x) *
          (formalLaplacianPow b (k + 1) u x -
            lapQuotient b (formalLaplacianPow b k f) x * formalLaplacianPow b k u x) ^ 2) +
        2 * (∑ k ∈ Finset.range m,
          weightedHardyRem b
            (fun y ↦ formalLaplacianPow b (m - 1 - k)
              (weightedLapOp b V (formalLaplacianPow b m f)) y / formalLaplacianPow b k f y)
            (formalLaplacianPow b k f) (formalLaplacianPowFinsupp b hb hfin k u)) +
        weightedHardyRem b V (formalLaplacianPow b m f)
          (formalLaplacianPowFinsupp b hb hfin m u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [formalLaplacianPow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      zero_add, formalLaplacianPowFinsupp_zero]
    exact weighted_hardy_eq hb hfin V f (hf 0 (by omega)) u
  · have h1 := weighted_hardy_eq hb hfin V (formalLaplacianPow b m f) (hf m (by omega))
      (formalLaplacianPowFinsupp b hb hfin m u)
    rw [funext (formalLaplacianPowFinsupp_apply b hb hfin m u)] at h1
    let W : X → ℝ := fun y ↦
      weightedLapOp b V (formalLaplacianPow b m f) y / formalLaplacianPow b m f y
    have heven := weighted_hardy_rellich_even_eq hb hfin hm W f hf u
    rw [show (fun y ↦ W y * formalLaplacianPow b m f y) =
        weightedLapOp b V (formalLaplacianPow b m f) from
      funext fun y ↦ div_mul_cancel₀ _ (hf m (by omega) y).ne'] at heven
    have hW_eq : (∑' x, W x * (formalLaplacianPow b m u x) ^ 2) =
        ∑' x, (weightedLapOp b V (formalLaplacianPow b m f) x / formalLaplacianPow b m f x) *
          (formalLaplacianPow b m u x) ^ 2 := rfl
    linarith

/-- **Unweighted higher-order Hardy–Rellich inequality (even order $2m$)**: if
$L_b^k f > 0$ for $0 \le k \le m$ and $L_b^i f \ge 0$ for $m < i < 2m$, then for all
$u \in C_c(X)$,
$\sum_x \frac{L_b^{2m} f(x)}{f(x)} u(x)^2 \le \sum_x (L_b^m u)(x)^2$. -/
theorem hardy_rellich_unweighted_even_le (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (m : ℕ) (f : X → ℝ) (hf_pos : ∀ k ≤ m, ∀ x, 0 < formalLaplacianPow b k f x)
    (hf_nonneg : ∀ i, m < i → i < 2 * m → ∀ x, 0 ≤ formalLaplacianPow b i f x)
    (u : X →₀ ℝ) :
    (∑' x, (formalLaplacianPow b (2 * m) f x / f x) * (u x) ^ 2) ≤
      ∑' x, (formalLaplacianPow b m u x) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, formalLaplacianPow_zero]
    exact le_of_eq (tsum_congr fun x ↦ by
      rw [div_self (by simpa using (hf_pos 0 (le_refl 0) x).ne'), one_mul])
  have heven := weighted_hardy_rellich_even_eq hb hfin hm (fun _ ↦ 1) f hf_pos u
  have hpow_add : ∀ r, formalLaplacianPow b r (fun y ↦ (1 : ℝ) * formalLaplacianPow b m f y) =
      formalLaplacianPow b (r + m) f := fun r ↦ by
    rw [show (fun y ↦ (1 : ℝ) * formalLaplacianPow b m f y) = formalLaplacianPow b m f from
      funext fun _ ↦ one_mul _, ← formalLaplacianPow_add]
  have hmid : ∀ i, m ≤ i → i < 2 * m → ∀ x, 0 ≤ formalLaplacianPow b i f x := fun i hi1 hi2 x ↦
    (eq_or_lt_of_le hi1).elim (fun h ↦ h ▸ (hf_pos _ (le_refl _) x).le)
      (fun h ↦ hf_nonneg i h hi2 x)
  rw [tsum_congr fun _ ↦ one_mul _, hpow_add m, show m + m = 2 * m by omega] at heven
  rw [← sub_nonneg, heven]
  refine add_nonneg (Finset.sum_nonneg fun k hk ↦ tsum_nonneg fun x ↦ ?_)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ weightedHardyRem_nonneg hb _ _
      (fun y ↦ ?_) _))
  · have hk_lt : k < m := Finset.mem_range.mp hk
    rw [hpow_add (m - 1 - k)]
    exact mul_nonneg (div_nonneg (hmid _ (by omega) (by omega) x)
      (hf_pos (k + 1) (by omega) x).le) (sq_nonneg _)
  · have hk_lt : k < m := Finset.mem_range.mp hk
    rw [hpow_add (m - 1 - k)]
    exact div_nonneg (hmid _ (by omega) (by omega) y) (hf_pos k (by omega) y).le

/-- **Unweighted higher-order Hardy–Rellich inequality (odd order $2m + 1$)**: if
$L_b^k f > 0$ for $0 \le k \le m$ and $L_b^i f \ge 0$ for $m < i \le 2m$, then for all
$u \in C_c(X)$,
$\sum_x \frac{L_b^{2m + 1} f(x)}{f(x)} u(x)^2 \le \sum_x |\nabla(L_b^m u)|^2(x)$. -/
theorem hardy_rellich_unweighted_odd_le (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (m : ℕ) (f : X → ℝ) (hf_pos : ∀ k ≤ m, ∀ x, 0 < formalLaplacianPow b k f x)
    (hf_nonneg : ∀ i, m < i → i ≤ 2 * m → ∀ x, 0 ≤ formalLaplacianPow b i f x)
    (u : X →₀ ℝ) :
    (∑' x, (formalLaplacianPow b (2 * m + 1) f x / f x) * (u x) ^ 2) ≤
      ∑' x, gradNormSq b (formalLaplacianPow b m u) x := by
  have hodd := weighted_hardy_rellich_odd_eq hb hfin m (fun _ ↦ 1) f hf_pos u
  have hpow_T :
      ∀ r, formalLaplacianPow b r (weightedLapOp b (fun _ ↦ 1) (formalLaplacianPow b m f)) =
        formalLaplacianPow b (r + (m + 1)) f := fun r ↦ by
    rw [show weightedLapOp b (fun _ ↦ 1) (formalLaplacianPow b m f) =
        formalLaplacianPow b (m + 1) f from
      funext fun x ↦ by rw [weightedLapOp_one, formalLaplacianPow_succ], ← formalLaplacianPow_add]
  rw [tsum_congr fun _ ↦ one_mul _, hpow_T m, show m + (m + 1) = 2 * m + 1 by omega] at hodd
  rw [← sub_nonneg, hodd]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun k hk ↦ tsum_nonneg fun x ↦ ?_)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ weightedHardyRem_nonneg hb _ _
      (fun y ↦ ?_) _)))
    (weightedHardyRem_nonneg hb _ _ (fun _ ↦ zero_le_one) _)
  · have hk_lt : k < m := Finset.mem_range.mp hk
    rw [hpow_T (m - 1 - k)]
    exact mul_nonneg (div_nonneg (hf_nonneg _ (by omega) (by omega) x)
      (hf_pos (k + 1) (by omega) x).le) (sq_nonneg _)
  · have hk_lt : k < m := Finset.mem_range.mp hk
    rw [hpow_T (m - 1 - k)]
    exact div_nonneg (hf_nonneg _ (by omega) (by omega) y) (hf_pos k (by omega) y).le

end HigherOrder

/-! ### Discrete Picone Inequality and Weighted $\ell^p$-Hardy Inequality -/

section LpHardy

variable {X : Type*} {b : X → X → ℝ}

/-- The signed power $t^{\langle \beta \rangle} = |t|^{\beta - 1} t$. -/
noncomputable def signedPow (β t : ℝ) : ℝ := |t| ^ (β - 1) * t

lemma signedPow_def (β t : ℝ) : signedPow β t = |t| ^ (β - 1) * t := rfl

@[simp] lemma signedPow_zero (β : ℝ) : signedPow β 0 = 0 := by simp [signedPow_def]

lemma signedPow_neg (β t : ℝ) : signedPow β (-t) = -signedPow β t := by
  simp [signedPow_def, abs_neg, mul_neg]

lemma signedPow_of_nonneg {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) : signedPow β t = t ^ β := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [signedPow_zero, Real.zero_rpow hβ.ne']
  · rw [signedPow_def, abs_of_pos hpos, ← Real.rpow_add_one hpos.ne', sub_add_cancel]

/-- The pointwise discrete $\ell^p$-gradient norm
$|\nabla u|_p^p(x) = \frac{1}{2} \sum_{y \in X} b(x, y)^{p - 1} |u(x) - u(y)|^p$. -/
noncomputable def gradNormLp (b : X → X → ℝ) (p : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  (1 / 2) * ∑' y, (b x y) ^ (p - 1) * |u x - u y| ^ p

lemma gradNormLp_def (b : X → X → ℝ) (p : ℝ) (u : X → ℝ) (x : X) :
    gradNormLp b p u x = (1 / 2) * ∑' y, (b x y) ^ (p - 1) * |u x - u y| ^ p := rfl

lemma gradNormLp_nonneg (hb : IsGraphWeight b) (p : ℝ) (u : X → ℝ) (x : X) :
    0 ≤ gradNormLp b p u x := by
  rw [gradNormLp_def]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun y ↦
    mul_nonneg (Real.rpow_nonneg (hb.nonneg x y) _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- The $b$-weighted $(p - 1)$-gradient edge form
$(\nabla f)_b^{p - 1}(x, y) = b(x, y)^{p - 2} (f(x) - f(y))^{\langle p - 1 \rangle}
\mathbf{1}_{b(x, y) > 0}$. -/
noncomputable def edgeGradSignedPow (b : X → X → ℝ) (p : ℝ) (f : X → ℝ) (x y : X) : ℝ :=
  if 0 < b x y then (b x y) ^ (p - 2) * signedPow (p - 1) (f x - f y) else 0

lemma edgeGradSignedPow_def (b : X → X → ℝ) (p : ℝ) (f : X → ℝ) (x y : X) :
    edgeGradSignedPow b p f x y =
      if 0 < b x y then (b x y) ^ (p - 2) * signedPow (p - 1) (f x - f y) else 0 := rfl

lemma edgeGradSignedPow_symm (hb : IsGraphWeight b) (p : ℝ) (f : X → ℝ) (x y : X) :
    edgeGradSignedPow b p f y x = -edgeGradSignedPow b p f x y := by
  rw [edgeGradSignedPow_def, edgeGradSignedPow_def, hb.symm y x]
  split_ifs
  · rw [show f y - f x = -(f x - f y) by ring, signedPow_neg, mul_neg]
  · simp

lemma mul_edgeGradSignedPow_eq (hb : IsGraphWeight b) {p : ℝ} (hp : 1 < p) (f : X → ℝ)
    (x y : X) :
    b x y * edgeGradSignedPow b p f x y = (b x y) ^ (p - 1) * signedPow (p - 1) (f x - f y) := by
  rw [edgeGradSignedPow_def]
  split_ifs with hpos
  · rw [← mul_assoc]
    congr 1
    calc b x y * (b x y) ^ (p - 2)
        = (b x y) ^ (1 : ℝ) * (b x y) ^ (p - 2) := by rw [Real.rpow_one]
      _ = (b x y) ^ ((1 : ℝ) + (p - 2)) := (Real.rpow_add hpos _ _).symm
      _ = (b x y) ^ (p - 1) := by ring_nf
  · have hb0 : b x y = 0 := le_antisymm (not_lt.mp hpos) (hb.nonneg x y)
    rw [hb0, zero_mul, Real.zero_rpow (by linarith), zero_mul]

private lemma picone_inequality_nonneg {p : ℝ} (hp : 1 < p) {a b fx fy : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfx : 0 < fx) (hfy : 0 < fy) (hfyx : fy ≤ fx) :
    (a ^ p / fx ^ (p - 1) - b ^ p / fy ^ (p - 1)) * signedPow (p - 1) (fx - fy) ≤
      |a - b| ^ p := by
  rcases eq_or_lt_of_le hfyx with rfl | hlt
  · simp only [sub_self, signedPow_zero, mul_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
  have hdiff : 0 < fx - fy := sub_pos.mpr hlt
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [signedPow_of_nonneg hp1 hdiff.le]
  rcases lt_or_ge a b with hab | hba
  · have hdiv : a ^ p / fx ^ (p - 1) ≤ b ^ p / fy ^ (p - 1) :=
      div_le_div₀ (Real.rpow_nonneg hb p) (Real.rpow_le_rpow ha hab.le (by linarith))
        (Real.rpow_pos_of_pos hfy _) (Real.rpow_le_rpow hfy.le hfyx hp1.le)
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdiv)
      (Real.rpow_nonneg hdiff.le (p - 1))).trans (Real.rpow_nonneg (abs_nonneg _) p)
  have hconv := (convexOn_rpow (by linarith : 1 ≤ p)).2 (div_nonneg (sub_nonneg.mpr hba) hdiff.le)
    (div_nonneg hb hfy.le) (div_nonneg hdiff.le hfx.le) (div_nonneg hfy.le hfx.le)
    (by field_simp [hfx.ne']; ring)
  simp only [smul_eq_mul] at hconv
  rw [show ((fx - fy) / fx) * ((a - b) / (fx - fy)) + (fy / fx) * (b / fy) = a / fx by
      field_simp [hfx.ne', hfy.ne', hdiff.ne']; ring,
    Real.div_rpow ha hfx.le, Real.div_rpow (sub_nonneg.mpr hba) hdiff.le,
    Real.div_rpow hb hfy.le] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_pos_of_pos hfx p).le
  have hsplit : ∀ {z : ℝ}, 0 < z → z ^ p = z ^ (p - 1) * z := fun hz ↦ by
    rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
  have hfxp : fx ^ p ≠ 0 := (Real.rpow_pos_of_pos hfx p).ne'
  have hdiff1 : (fx - fy) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hdiff (p - 1)).ne'
  have hfy1 : fy ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hfy (p - 1)).ne'
  have hfx1 : fx ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hfx (p - 1)).ne'
  rw [mul_div_cancel₀ _ hfxp, mul_add,
    show fx ^ p * ((fx - fy) / fx * ((a - b) ^ p / (fx - fy) ^ p)) =
      fx ^ (p - 1) * ((a - b) ^ p / (fx - fy) ^ (p - 1)) by
      rw [hsplit hfx, hsplit hdiff]; field_simp [hfx.ne', hdiff.ne', hdiff1],
    show fx ^ p * (fy / fx * (b ^ p / fy ^ p)) = fx ^ (p - 1) * (b ^ p / fy ^ (p - 1)) by
      rw [hsplit hfx, hsplit hfy]; field_simp [hfx.ne', hfy.ne', hfy1],
    ← mul_add] at hmul
  have hdiv := div_le_div_of_nonneg_right hmul (Real.rpow_pos_of_pos hfx (p - 1)).le
  rw [mul_div_cancel_left₀ _ hfx1] at hdiv
  have hfin := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hdiv)
    (Real.rpow_pos_of_pos hdiff (p - 1)).le
  rwa [div_mul_cancel₀ _ hdiff1, ← abs_of_nonneg (sub_nonneg.mpr hba)] at hfin

/-- **Discrete $\ell^p$-Picone inequality**: for $p > 1$, $u_x, u_y \in \mathbb{R}$, and
$f_x, f_y > 0$,
$\left(\frac{|u_x|^p}{f_x^{p-1}} - \frac{|u_y|^p}{f_y^{p-1}}\right)(f_x - f_y)^{\langle p-1 \rangle}
\le |u_x - u_y|^p$. -/
theorem picone_inequality {p : ℝ} (hp : 1 < p) (u_x u_y f_x f_y : ℝ)
    (hfx : 0 < f_x) (hfy : 0 < f_y) :
    (|u_x| ^ p / f_x ^ (p - 1) - |u_y| ^ p / f_y ^ (p - 1)) * signedPow (p - 1) (f_x - f_y) ≤
      |u_x - u_y| ^ p := by
  refine le_trans ?_ (Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le u_x u_y) (by linarith))
  rcases le_total f_y f_x with hfyx | hfxy
  · exact picone_inequality_nonneg hp (abs_nonneg u_x) (abs_nonneg u_y) hfx hfy hfyx
  · rw [show (|u_x| ^ p / f_x ^ (p - 1) - |u_y| ^ p / f_y ^ (p - 1)) *
        signedPow (p - 1) (f_x - f_y) =
      (|u_y| ^ p / f_y ^ (p - 1) - |u_x| ^ p / f_x ^ (p - 1)) * signedPow (p - 1) (f_y - f_x) by
        rw [show f_x - f_y = -(f_y - f_x) by ring, signedPow_neg]; ring, abs_sub_comm]
    exact picone_inequality_nonneg hp (abs_nonneg u_y) (abs_nonneg u_x) hfy hfx hfxy

/-- **Weighted discrete $\ell^p$-Hardy inequality**: for $p > 1$, a nonnegative weight
$V \ge 0$, a strictly positive function $f > 0$, and $u \in C_c(X)$,
$\sum_x \frac{-\mathrm{div}(V (\nabla f)_b^{p - 1})(x)}{f(x)^{p - 1}} |u(x)|^p \le
\sum_x V(x) |\nabla u|_p^p(x)$. -/
theorem weighted_lp_hardy_le {p : ℝ} (hp : 1 < p) (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (V f : X → ℝ) (hV : ∀ x, 0 ≤ V x) (hf : ∀ x, 0 < f x)
    (u : X →₀ ℝ) :
    (∑' x, (-edgeDiv b (fun y z ↦ V y * edgeGradSignedPow b p f y z) x / f x ^ (p - 1)) *
        |u x| ^ p) ≤
      ∑' x, V x * gradNormLp b p u x := by
  have hp0 : p ≠ 0 := by linarith
  let h : X →₀ ℝ := Finsupp.onFinset u.support (fun x ↦ |u x| ^ p / f x ^ (p - 1))
    fun x hx ↦ Finsupp.mem_support_iff.mpr fun h0 ↦
      hx (by rw [h0, abs_zero, Real.zero_rpow hp0, zero_div])
  let F : X → X → ℝ := fun y z ↦ V y * edgeGradSignedPow b p f y z
  rw [show (∑' x, (-edgeDiv b F x / f x ^ (p - 1)) * |u x| ^ p) = -(∑' x, edgeDiv b F x * h x) by
      rw [← tsum_neg]; exact tsum_congr fun x ↦ by dsimp [h]; ring,
    tsum_edgeDiv_mul_eq_neg hb hfin F h]
  have hs_right : Summable (fun q : X × X ↦ V q.1 * (b q.1 q.2) ^ (p - 1) * |u q.1 - u q.2| ^ p) :=
    summable_prod_of_finsupp_edge hb hfin u (fun x y ↦ V x * (b x y) ^ (p - 1) * |u x - u y| ^ p)
      (fun x y hx ↦ by rw [hx, Real.zero_rpow (by linarith), mul_zero, zero_mul])
      (fun x y hx hy ↦ by rw [hx, hy, sub_self, abs_zero, Real.zero_rpow hp0, mul_zero])
  have hs_left : Summable (fun q : X × X ↦ b q.1 q.2 * F q.1 q.2 * (h q.1 - h q.2)) :=
    summable_prod_of_finsupp_edge hb hfin h (fun x y ↦ b x y * F x y * (h x - h y))
      (fun x y hx ↦ by rw [hx, zero_mul, zero_mul])
      (fun x y hx hy ↦ by rw [hx, hy, sub_self, mul_zero])
  rw [show (∑' x, V x * gradNormLp b p u x) =
      (1 / 2) * ∑' q : X × X, V q.1 * (b q.1 q.2) ^ (p - 1) * |u q.1 - u q.2| ^ p by
    rw [hs_right.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [gradNormLp_def, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun y ↦ by ring]
  refine mul_le_mul_of_nonneg_left (hs_left.tsum_le_tsum (fun q ↦ ?_) hs_right) (by norm_num)
  rw [show b q.1 q.2 * F q.1 q.2 * (h q.1 - h q.2) =
      V q.1 * (b q.1 q.2) ^ (p - 1) *
        ((|u q.1| ^ p / f q.1 ^ (p - 1) - |u q.2| ^ p / f q.2 ^ (p - 1)) *
          signedPow (p - 1) (f q.1 - f q.2)) by
    dsimp [F, h]; rw [← mul_assoc, mul_comm (b q.1 q.2) (V q.1), mul_assoc (V q.1),
      mul_edgeGradSignedPow_eq hb hp f q.1 q.2]; ring]
  exact mul_le_mul_of_nonneg_left
    (picone_inequality hp (u q.1) (u q.2) (f q.1) (f q.2) (hf q.1) (hf q.2))
    (mul_nonneg (hV q.1) (Real.rpow_nonneg (hb.nonneg q.1 q.2) _))

end LpHardy

/-! ### Nontrivial Concrete Witnesses on `Fin 2` -/

section Witnesses

private def fin2GraphWeight (w : ℝ) : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then w else 0

private lemma isGraphWeight_fin2 {w : ℝ} (hw : 0 ≤ w) : IsGraphWeight (fin2GraphWeight w) :=
  ⟨fun i j ↦ by dsimp [fin2GraphWeight]; split_ifs <;> linarith,
   fun i j ↦ by dsimp [fin2GraphWeight]; simp only [ne_comm],
   fun i ↦ by dsimp [fin2GraphWeight]; simp, fun _ ↦ (hasSum_fintype _).summable⟩

private lemma isLocallyFiniteWeight_fin2 (w : ℝ) :
    IsLocallyFiniteWeight (fin2GraphWeight w) := fun _ ↦ Set.toFinite _

/-- Nontrivial witness on `Fin 2` verifying `weighted_hardy_eq` and
`weighted_rellich_second_order_eq` with nonconstant weights $V, f, u$ and strictly positive
weighted Hardy remainder. -/
theorem exists_weighted_hardy_rellich_fin2 :
    ∃ (b : Fin 2 → Fin 2 → ℝ) (V f : Fin 2 → ℝ) (u : Fin 2 →₀ ℝ),
      IsGraphWeight b ∧ IsLocallyFiniteWeight b ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, 0 < f x) ∧
        0 < weightedHardyRem b V f u ∧
        (∑' x, V x * gradNormSq b u x) - (∑' x, (weightedLapOp b V f x / f x) * (u x) ^ 2) =
          weightedHardyRem b V f u ∧
        (∑' x, V x * (formalLaplacian b u x) ^ 2) =
          (∑' x, (formalLaplacian b (fun y ↦ V y * formalLaplacian b f y) x / f x) * (u x) ^ 2) +
            2 * weightedHardyRem b (fun y ↦ V y * lapQuotient b f y) f u +
              ∑' x, V x * (formalLaplacian b u x - lapQuotient b f x * u x) ^ 2 := by
  let b := fin2GraphWeight 2
  let V : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let u : Fin 2 →₀ ℝ := Finsupp.single 0 1 + Finsupp.single 1 4
  have hb := isGraphWeight_fin2 (w := 2) (by norm_num)
  have hfin := isLocallyFiniteWeight_fin2 2
  have hV : ∀ x, 0 ≤ V x := fun i ↦ by fin_cases i <;> dsimp [V] <;> norm_num
  have hf : ∀ x, 0 < f x := fun i ↦ by fin_cases i <;> dsimp [f] <;> norm_num
  have hrem_pos : 0 < weightedHardyRem b V f u := by
    rw [weightedHardyRem_def, tsum_fintype, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [b, fin2GraphWeight, V, f, u]; norm_num
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : 0 < ((Real.sqrt 2)⁻¹ * 4 - Real.sqrt 2) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by
      nlinarith [h0, mul_inv_cancel₀ hsqrt2.ne', hsq]
    nlinarith [sq_nonneg (Real.sqrt 2 - (Real.sqrt 2)⁻¹ * 4)]
  exact ⟨b, V, f, u, hb, hfin, hV, hf, hrem_pos,
    weighted_hardy_eq hb hfin V f hf u, weighted_rellich_second_order_eq hb hfin V f hf u⟩

/-- Nontrivial witness on `Fin 2` at $p = 3$ verifying `weighted_lp_hardy_le` with strictly
positive left-hand and right-hand sides. -/
theorem exists_weighted_lp_hardy_fin2 :
    ∃ (b : Fin 2 → Fin 2 → ℝ) (V f : Fin 2 → ℝ) (u : Fin 2 →₀ ℝ),
      IsGraphWeight b ∧ IsLocallyFiniteWeight b ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, 0 < f x) ∧
        0 < (∑' x, (-edgeDiv b (fun y z ↦ V y * edgeGradSignedPow b 3 f y z) x /
          f x ^ (3 - 1 : ℝ)) * |u x| ^ (3 : ℝ)) ∧
        (∑' x, (-edgeDiv b (fun y z ↦ V y * edgeGradSignedPow b 3 f y z) x / f x ^ (3 - 1 : ℝ)) *
          |u x| ^ (3 : ℝ)) ≤ ∑' x, V x * gradNormLp b 3 u x := by
  let b := fin2GraphWeight 1
  let V : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  let u : Fin 2 →₀ ℝ := Finsupp.single 1 4
  have hb := isGraphWeight_fin2 (w := 1) (by norm_num)
  have hfin := isLocallyFiniteWeight_fin2 1
  have hV : ∀ x, 0 ≤ V x := fun _ ↦ by dsimp [V]; norm_num
  have hf : ∀ x, 0 < f x := fun i ↦ by fin_cases i <;> dsimp [f] <;> norm_num
  have hpos : 0 < (∑' x, (-edgeDiv b (fun y z ↦ V y * edgeGradSignedPow b 3 f y z) x /
      f x ^ (3 - 1 : ℝ)) * |u x| ^ (3 : ℝ)) := by
    rw [tsum_fintype, Fin.sum_univ_two]; dsimp [u]
    simp_rw [edgeDiv_def, tsum_fintype, Fin.sum_univ_two]
    dsimp [b, fin2GraphWeight, V, f, edgeGradSignedPow, signedPow]; norm_num
  exact ⟨b, V, f, u, hb, hfin, hV, hf, hpos,
    weighted_lp_hardy_le (by norm_num) hb hfin V f hV hf u⟩

end Witnesses

end WeightedGraph
