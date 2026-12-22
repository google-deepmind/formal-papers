/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Vertex-Weighted $\ell^p(X, \mu)$ Spaces and Bounded Formal Schrödinger Operators

This module develops the real vertex-weighted Banach spaces $\ell^p(X, \mu)$ (`WeightedLp μ hμ p`)
for any vertex type $X$, strictly positive vertex measure $\mu : X \to (0, \infty)$, and exponent
$p \in [0, \infty]$, together with finitely supported approximations, closed convex sign cones,
lattice truncations, continuous embeddings under positive measure lower bounds, the
measure-normalized formal Laplacian and Schrödinger operators, and the sharp
Haeseler–Keller–Lenz–Wojciechowski boundedness characterization on $\ell^1(X, \mu)$.

An element $u \in \ell^p(X, \mu)$ is represented via its canonical scaling image
$v(x) = \mu(x)^{p^{-1}} u(x)$ in $\ell^p(X; \mathbb{R})$. Because `(⊤ : ℝ≥0∞).toReal = 0` and
`(μ x) ^ 0 = 1`, the single scaling factor `(μ x) ^ p.toReal⁻¹` uniformly handles all finite
exponents $0 < p < \infty$ and the supremum exponent $p = \infty$ without case splits.

## Main declarations

- **Membership predicate and Banach space $\ell^p(X, \mu)$**:
  `WeightedGraph.MemWeightedLp`, `WeightedGraph.memWeightedLp_gen_iff`,
  `WeightedGraph.memWeightedLp_one_iff`, `WeightedGraph.memWeightedLp_top_iff`,
  `WeightedGraph.WeightedLp`, `WeightedGraph.WeightedLp.toLpLinearIsometryEquiv`,
  `WeightedGraph.WeightedLp.evalCLM`, `WeightedGraph.WeightedLp.coe_memWeightedLp`,
  `WeightedGraph.WeightedLp.ofMem`.
- **Explicit norms, pointwise bounds, and $\ell^2(X, \mu)$ inner product**:
  `WeightedGraph.WeightedLp.summable_abs_rpow_mul`,
  `WeightedGraph.WeightedLp.hasSum_abs_rpow_mul`,
  `WeightedGraph.WeightedLp.norm_eq_tsum_rpow`,
  `WeightedGraph.WeightedLp.abs_apply_le_norm_div`,
  `WeightedGraph.WeightedLp.summable_abs_mul`, `WeightedGraph.WeightedLp.summable_mul`,
  `WeightedGraph.WeightedLp.norm_one_eq_tsum`,
  `WeightedGraph.WeightedLp.abs_apply_mul_le_norm`,
  `WeightedGraph.WeightedLp.abs_apply_le_norm_top`,
  `WeightedGraph.WeightedLp.norm_top_le_iff`, `WeightedGraph.WeightedLp.norm_top_eq_ciSup`,
  `WeightedGraph.WeightedLp.summable_mul_mul_two`,
  `WeightedGraph.WeightedLp.inner_two_eq_tsum`,
  `WeightedGraph.WeightedLp.norm_two_sq_eq_tsum`.
- **Finitely supported functions, cones, lattice truncations, and embeddings**:
  `WeightedGraph.WeightedLp.ofFinsupp`, `WeightedGraph.WeightedLp.single`,
  `WeightedGraph.WeightedLp.hasSum_single`, `WeightedGraph.WeightedLp.denseRange_ofFinsupp`,
  `WeightedGraph.WeightedLp.norm_two_sq_ofFinsupp`,
  `WeightedGraph.WeightedLp.inner_two_ofFinsupp_left`,
  `WeightedGraph.WeightedLp.inner_two_ofFinsupp_right`,
  `WeightedGraph.WeightedLp.nonnegCone`, `WeightedGraph.WeightedLp.nonposCone`,
  `WeightedGraph.WeightedLp.convex_nonnegCone`, `WeightedGraph.WeightedLp.convex_nonposCone`,
  `WeightedGraph.WeightedLp.isClosed_nonnegCone`, `WeightedGraph.WeightedLp.isClosed_nonposCone`,
  `WeightedGraph.WeightedLp.closure_image_nonneg_ofFinsupp`,
  `WeightedGraph.WeightedLp.posPart`, `WeightedGraph.WeightedLp.negPart`,
  `WeightedGraph.WeightedLp.abs`, `WeightedGraph.WeightedLp.norm_abs_sub_le`,
  `WeightedGraph.WeightedLp.continuous_abs`, `WeightedGraph.WeightedLp.ofOneOfLowerBoundCLM`,
  `WeightedGraph.WeightedLp.toTopOfLowerBound`.
- **Measure-normalized formal Schrödinger operator and $\ell^1(X, \mu)$ boundedness**:
  `WeightedGraph.weightedLaplacian`, `WeightedGraph.weightedSchrodinger`,
  `WeightedGraph.green_formula_weighted`, `WeightedGraph.green_formula_weighted_finsupp`,
  `WeightedGraph.inFormalDomain_of_memWeightedLp_one`,
  `WeightedGraph.memWeightedLp_one_weightedSchrodinger`,
  `WeightedGraph.boundedSchrodingerCLM`,
  `WeightedGraph.weightedDegree_add_div_le_of_finsupp_bound`,
  `WeightedGraph.bddAbove_weightedDegree_add_div_iff_exists_bound`,
  `WeightedGraph.bddAbove_weightedDegree_add_div_iff_exists_clm`.
- **Nontrivial positive and negative witnesses on $\mathbb{N}$**:
  `WeightedGraph.exists_memWeightedLp_one_not_top_nat`,
  `WeightedGraph.exists_memWeightedLp_top_not_one_nat`,
  `WeightedGraph.exists_bddAbove_weightedDegree_div_nat`,
  `WeightedGraph.exists_not_bddAbove_weightedDegree_div_nat`.

## References

- S. Haeseler and M. Keller, *Generalized solutions and spectrum for Dirichlet forms on graphs*,
  in *Random Walks, Boundaries and Spectra*, Progr. Probab. 64, Birkhäuser, 2011, 181–199.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
* Davide Bianchi, Alberto G. Setti, Radosław K. Wojciechowski, *The generalized porous medium
  equation on graphs: existence and uniqueness of solutions with ℓ^1 data*, arXiv:2112.01733
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal InnerProductSpace Topology

namespace WeightedGraph

/-! ### Internal Scaling Helpers -/

section Helpers

variable {X : Type*} {μ : X → ℝ}

private lemma norm_scale_rpow_eq {x : X} (hμx : 0 < μ x) {p : ℝ≥0∞} (hp : 0 < p.toReal) (t : ℝ) :
    ‖(μ x) ^ p.toReal⁻¹ * t‖ ^ p.toReal = |t| ^ p.toReal * μ x := by
  have hw : 0 < (μ x) ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hμx _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw, Real.mul_rpow hw.le (abs_nonneg t),
    ← Real.rpow_mul hμx.le, inv_mul_cancel₀ hp.ne', Real.rpow_one, mul_comm]

private lemma scale_le_of_lower_bound {c : ℝ} (hc : 0 < c) {x : X} (hμx : 0 < μ x)
    (hcx : c ≤ μ x) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    (μ x) ^ p.toReal⁻¹ ≤ c ^ (p.toReal⁻¹ - 1) * μ x := by
  have hinv_le : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp hp1)
  have hsub : 0 ≤ 1 - p.toReal⁻¹ := sub_nonneg.mpr hinv_le
  have hpow : c ^ (1 - p.toReal⁻¹) ≤ (μ x) ^ (1 - p.toReal⁻¹) :=
    Real.rpow_le_rpow hc.le hcx hsub
  have hc_mul : c ^ (p.toReal⁻¹ - 1) * c ^ (1 - p.toReal⁻¹) = 1 := by
    rw [← Real.rpow_add hc, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  have hμ_mul : (μ x) ^ p.toReal⁻¹ * (μ x) ^ (1 - p.toReal⁻¹) = μ x := by
    rw [← Real.rpow_add hμx, add_sub_cancel, Real.rpow_one]
  calc (μ x) ^ p.toReal⁻¹
      = (μ x) ^ p.toReal⁻¹ * (c ^ (p.toReal⁻¹ - 1) * c ^ (1 - p.toReal⁻¹)) := by
        rw [hc_mul, mul_one]
    _ = (μ x) ^ p.toReal⁻¹ * c ^ (p.toReal⁻¹ - 1) * c ^ (1 - p.toReal⁻¹) := by ring
    _ ≤ (μ x) ^ p.toReal⁻¹ * c ^ (p.toReal⁻¹ - 1) * (μ x) ^ (1 - p.toReal⁻¹) :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (Real.rpow_nonneg hμx.le _) (Real.rpow_nonneg hc.le _))
    _ = c ^ (p.toReal⁻¹ - 1) * ((μ x) ^ p.toReal⁻¹ * (μ x) ^ (1 - p.toReal⁻¹)) := by ring
    _ = c ^ (p.toReal⁻¹ - 1) * μ x := by rw [hμ_mul]

end Helpers

/-! ### Membership Predicate `MemWeightedLp` -/

section MemWeightedLp

variable {X : Type*} {μ : X → ℝ} {p : ℝ≥0∞}

/-- A function $u : X \to \mathbb{R}$ belongs to the vertex-weighted space $\ell^p(X, \mu)$ if its
rescaled image $x \mapsto \mu(x)^{p^{-1}} u(x)$ belongs to $\ell^p(X; \mathbb{R})$ (with
$\mu(x)^0 = 1$ at $p = \infty$). -/
@[expose] def MemWeightedLp (μ : X → ℝ) (p : ℝ≥0∞) (u : X → ℝ) : Prop :=
  Memℓp (fun x ↦ (μ x) ^ p.toReal⁻¹ * u x) p

lemma memWeightedLp_def (μ : X → ℝ) (p : ℝ≥0∞) (u : X → ℝ) :
    MemWeightedLp μ p u = Memℓp (fun x ↦ (μ x) ^ p.toReal⁻¹ * u x) p := rfl

@[simp, grind =]
lemma memWeightedLp_iff (μ : X → ℝ) (p : ℝ≥0∞) (u : X → ℝ) :
    MemWeightedLp μ p u ↔ Memℓp (fun x ↦ (μ x) ^ p.toReal⁻¹ * u x) p := Iff.rfl

/-- For $0 < p < \infty$ and $\mu > 0$, membership in $\ell^p(X, \mu)$ is equivalent to
summability of $x \mapsto |u(x)|^p \mu(x)$. -/
theorem memWeightedLp_gen_iff (hμ : ∀ x, 0 < μ x) (hp : 0 < p.toReal) (u : X → ℝ) :
    MemWeightedLp μ p u ↔ Summable (fun x ↦ |u x| ^ p.toReal * μ x) := by
  rw [memWeightedLp_iff, memℓp_gen_iff hp]
  exact summable_congr fun x ↦ norm_scale_rpow_eq (hμ x) hp (u x)

/-- For $\mu > 0$, membership in $\ell^1(X, \mu)$ is equivalent to summability of
$x \mapsto |u(x)| \mu(x)$. -/
theorem memWeightedLp_one_iff (hμ : ∀ x, 0 < μ x) (u : X → ℝ) :
    MemWeightedLp μ 1 u ↔ Summable (fun x ↦ |u x| * μ x) := by
  simpa using memWeightedLp_gen_iff (p := 1) hμ (by simp) u

/-- Membership in $\ell^\infty(X, \mu)$ is equivalent to uniform boundedness of $|u(x)|$,
independently of the vertex measure $\mu$. -/
theorem memWeightedLp_top_iff (μ : X → ℝ) (u : X → ℝ) :
    MemWeightedLp μ ⊤ u ↔ BddAbove (Set.range fun x ↦ |u x|) := by
  simp [memWeightedLp_iff, memℓp_infty_iff, Real.norm_eq_abs]

lemma memWeightedLp_zero (μ : X → ℝ) (p : ℝ≥0∞) : MemWeightedLp μ p 0 := by
  rw [memWeightedLp_iff]
  exact Memℓp.mono' (g := (0 : X → ℝ)) zero_memℓp fun x ↦ by simp

/-- Domination closure for `MemWeightedLp`: if $|u(x)| \le |v(x)|$ pointwise and
$v \in \ell^p(X, \mu)$, then $u \in \ell^p(X, \mu)$. -/
theorem MemWeightedLp.mono {u v : X → ℝ} (hv : MemWeightedLp μ p v)
    (huv : ∀ x, |u x| ≤ |v x|) : MemWeightedLp μ p u := by
  refine Memℓp.mono' hv fun x ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (huv x) (abs_nonneg _)

theorem MemWeightedLp.add {u v : X → ℝ} (hu : MemWeightedLp μ p u) (hv : MemWeightedLp μ p v) :
    MemWeightedLp μ p (u + v) := by
  have h := Memℓp.add hu hv
  refine Memℓp.mono' h fun x ↦ le_of_eq ?_
  simp only [Pi.add_apply, mul_add]

theorem MemWeightedLp.neg {u : X → ℝ} (hu : MemWeightedLp μ p u) : MemWeightedLp μ p (-u) :=
  hu.mono fun x ↦ by simp

theorem MemWeightedLp.sub {u v : X → ℝ} (hu : MemWeightedLp μ p u) (hv : MemWeightedLp μ p v) :
    MemWeightedLp μ p (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem MemWeightedLp.const_smul (c : ℝ) {u : X → ℝ} (hu : MemWeightedLp μ p u) :
    MemWeightedLp μ p (c • u) := by
  have h := Memℓp.const_smul (f := fun x ↦ (μ x) ^ p.toReal⁻¹ * u x) hu c
  refine Memℓp.mono' h fun x ↦ le_of_eq ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [show (μ x) ^ p.toReal⁻¹ * (c * u x) = c * ((μ x) ^ p.toReal⁻¹ * u x) by ring]

theorem MemWeightedLp.abs {u : X → ℝ} (hu : MemWeightedLp μ p u) :
    MemWeightedLp μ p (fun x ↦ |u x|) :=
  hu.mono fun x ↦ by rw [abs_abs]

/-- Every finitely supported function $\varphi \in C_c(X)$ belongs to $\ell^p(X, \mu)$ for all
$p \in [0, \infty]$. -/
theorem memWeightedLp_finsupp (μ : X → ℝ) (p : ℝ≥0∞) (φ : X →₀ ℝ) :
    MemWeightedLp μ p φ := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  refine φ.support.finite_toSet.subset fun x hx ↦ ?_
  exact Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by rw [h0, mul_zero])

/-- Under a positive lower bound $\mu(x) \ge c > 0$, every $u \in \ell^1(X, \mu)$ belongs to
$\ell^p(X, \mu)$ for all $1 \le p \le \infty$. -/
theorem memWeightedLp_of_memWeightedLp_one_of_le (hμ : ∀ x, 0 < μ x) {c : ℝ} (hc : 0 < c)
    (hμ_ge : ∀ x, c ≤ μ x) (hp1 : 1 ≤ p) {u : X → ℝ} (hu : MemWeightedLp μ 1 u) :
    MemWeightedLp μ p u := by
  have hp : Memℓp (fun x ↦ c ^ (p.toReal⁻¹ - 1) • ((μ x) ^ (1 : ℝ≥0∞).toReal⁻¹ * u x)) p :=
    (hu.of_exponent_ge hp1).const_smul (c ^ (p.toReal⁻¹ - 1))
  refine Memℓp.mono' hp fun x ↦ ?_
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hμ x) _), abs_of_pos (Real.rpow_pos_of_pos hc _),
    abs_of_pos (hμ x)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scale_le_of_lower_bound hc (hμ x) (hμ_ge x) hp1)
    (abs_nonneg (u x))

end MemWeightedLp

/-! ### Vertex-Weighted Banach Space `WeightedLp` -/

/-- The real vertex-weighted space $\ell^p(X, \mu)$ associated with a strictly positive vertex
measure $\mu : X \to (0, \infty)$ and exponent $p \in [0, \infty]$, represented via its canonical
rescaling $v(x) = \mu(x)^{p^{-1}} u(x)$ in $\ell^p(X; \mathbb{R})$. -/
structure WeightedLp {X : Type*} (μ : X → ℝ) (hμ : ∀ x : X, 0 < μ x) (p : ℝ≥0∞) where
  /-- The underlying $\ell^p(X; \mathbb{R})$ vector $x \mapsto \mu(x)^{p^{-1}} u(x)$. -/
  toLp : lp (fun _ : X ↦ ℝ) p

namespace WeightedLp

section Basic

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x} {p : ℝ≥0∞}

/-- Coercion of `WeightedLp μ hμ p` to functions $X \to \mathbb{R}$ via
$u(x) = u.\mathrm{toLp}(x) / \mu(x)^{p^{-1}}$. -/
noncomputable instance instFunLike : FunLike (WeightedLp μ hμ p) X ℝ where
  coe u x := u.toLp x / (μ x) ^ p.toReal⁻¹
  coe_injective u v h := by
    cases u; cases v; congr 1; ext x
    exact (div_left_inj₀ (Real.rpow_pos_of_pos (hμ x) _).ne').mp (congrFun h x)

@[simp, grind =] lemma coe_mk (v : lp (fun _ : X ↦ ℝ) p) (x : X) :
    (⟨v⟩ : WeightedLp μ hμ p) x = v x / (μ x) ^ p.toReal⁻¹ := rfl

/-- Pointwise relation $u.\mathrm{toLp}(x) = \mu(x)^{p^{-1}} u(x)$. -/
lemma toLp_apply (u : WeightedLp μ hμ p) (x : X) :
    u.toLp x = (μ x) ^ p.toReal⁻¹ * u x :=
  (mul_div_cancel₀ (u.toLp x) (Real.rpow_pos_of_pos (hμ x) _).ne').symm

lemma toLp_apply_one (u : WeightedLp μ hμ 1) (x : X) : u.toLp x = μ x * u x := by
  simpa using u.toLp_apply x

lemma toLp_apply_two (u : WeightedLp μ hμ 2) (x : X) : u.toLp x = Real.sqrt (μ x) * u x := by
  rw [u.toLp_apply, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]

lemma toLp_apply_top (u : WeightedLp μ hμ ⊤) (x : X) : u.toLp x = u x := by
  simpa using u.toLp_apply x

/-- Two elements of `WeightedLp μ hμ p` are equal if they agree at every vertex. -/
@[ext] theorem ext {u v : WeightedLp μ hμ p} (h : ∀ x : X, u x = v x) : u = v := DFunLike.ext u v h

lemma toLp_injective :
    Function.Injective (WeightedLp.toLp (μ := μ) (hμ := hμ) (p := p)) := fun u v h ↦ by
  cases u; cases v; exact congrArg WeightedLp.mk h

/-- Additive abelian group structure on `WeightedLp μ hμ p` for all $p \in [0, \infty]$. -/
noncomputable instance instAddCommGroup : AddCommGroup (WeightedLp μ hμ p) where
  zero := ⟨0⟩
  add u v := ⟨u.toLp + v.toLp⟩
  neg u := ⟨-u.toLp⟩
  sub u v := ⟨u.toLp - v.toLp⟩
  nsmul n u := ⟨n • u.toLp⟩
  zsmul n u := ⟨n • u.toLp⟩
  add_assoc u v w := toLp_injective (add_assoc u.toLp v.toLp w.toLp)
  zero_add u := toLp_injective (zero_add u.toLp)
  add_zero u := toLp_injective (add_zero u.toLp)
  nsmul_zero u := toLp_injective (zero_nsmul u.toLp)
  nsmul_succ n u := toLp_injective (succ_nsmul u.toLp n)
  zsmul_zero' u := toLp_injective (zero_zsmul u.toLp)
  zsmul_succ' n u := toLp_injective (by
    change (((n + 1 : ℕ) : ℤ) • u.toLp) = (n : ℤ) • u.toLp + u.toLp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n u := toLp_injective (by
    change Int.negSucc n • u.toLp = -(((n + 1 : ℕ) : ℤ) • u.toLp)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel u := toLp_injective (neg_add_cancel u.toLp)
  add_comm u v := toLp_injective (add_comm u.toLp v.toLp)
  sub_eq_add_neg u v := toLp_injective (sub_eq_add_neg u.toLp v.toLp)

/-- Real vector space structure on `WeightedLp μ hμ p` for all $p \in [0, \infty]$. -/
noncomputable instance instModule : Module ℝ (WeightedLp μ hμ p) where
  smul c u := ⟨c • u.toLp⟩
  one_smul u := toLp_injective (one_smul ℝ u.toLp)
  mul_smul a b u := toLp_injective (mul_smul a b u.toLp)
  smul_zero a := toLp_injective (smul_zero a)
  smul_add a u v := toLp_injective (smul_add a u.toLp v.toLp)
  add_smul a b u := toLp_injective (add_smul a b u.toLp)
  zero_smul u := toLp_injective (zero_smul ℝ u.toLp)

/-- Norm on `WeightedLp μ hμ p` induced by `lp (fun _ : X ↦ ℝ) p`. -/
noncomputable instance instNorm : Norm (WeightedLp μ hμ p) where
  norm u := ‖u.toLp‖

lemma norm_def (u : WeightedLp μ hμ p) : ‖u‖ = ‖u.toLp‖ := rfl

@[simp] lemma toLp_zero : (0 : WeightedLp μ hμ p).toLp = 0 := rfl
@[simp] lemma toLp_add (u v : WeightedLp μ hμ p) : (u + v).toLp = u.toLp + v.toLp := rfl
@[simp] lemma toLp_neg (u : WeightedLp μ hμ p) : (-u).toLp = -u.toLp := rfl
@[simp] lemma toLp_sub (u v : WeightedLp μ hμ p) : (u - v).toLp = u.toLp - v.toLp := rfl
@[simp] lemma toLp_smul (c : ℝ) (u : WeightedLp μ hμ p) : (c • u).toLp = c • u.toLp := rfl

@[simp, grind =] lemma zero_apply (x : X) : (0 : WeightedLp μ hμ p) x = 0 := by
  change (0 : lp (fun _ : X ↦ ℝ) p) x / _ = 0; simp

@[simp, grind =] lemma add_apply (u v : WeightedLp μ hμ p) (x : X) : (u + v) x = u x + v x := by
  change (u.toLp + v.toLp) x / _ = _; rw [FunLike.coe_add, Pi.add_apply, add_div]; rfl

@[simp, grind =] lemma neg_apply (u : WeightedLp μ hμ p) (x : X) : (-u) x = -u x := by
  change (-u.toLp) x / _ = _; rw [FunLike.coe_neg, Pi.neg_apply, neg_div]; rfl

@[simp, grind =] lemma sub_apply (u v : WeightedLp μ hμ p) (x : X) : (u - v) x = u x - v x := by
  change (u.toLp - v.toLp) x / _ = _; rw [FunLike.coe_sub, Pi.sub_apply, sub_div]; rfl

@[simp, grind =] lemma smul_apply (c : ℝ) (u : WeightedLp μ hμ p) (x : X) :
    (c • u) x = c * u x := by
  change (c • u.toLp) x / _ = _
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]; rfl

@[simp] lemma coeFn_add (u v : WeightedLp μ hμ p) : ⇑(u + v) = ⇑u + ⇑v := funext (add_apply u v)
@[simp] lemma coeFn_neg (u : WeightedLp μ hμ p) : ⇑(-u) = -⇑u := funext (neg_apply u)
@[simp] lemma coeFn_sub (u v : WeightedLp μ hμ p) : ⇑(u - v) = ⇑u - ⇑v := funext (sub_apply u v)
@[simp] lemma coeFn_smul (c : ℝ) (u : WeightedLp μ hμ p) : ⇑(c • u) = c • ⇑u :=
  funext (smul_apply c u)

@[simp, grind =] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → WeightedLp μ hμ p) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Every element of `WeightedLp μ hμ p` satisfies `MemWeightedLp μ p`. -/
theorem coe_memWeightedLp (u : WeightedLp μ hμ p) : MemWeightedLp μ p u := by
  rw [memWeightedLp_iff]
  have heq : (fun x ↦ (μ x) ^ p.toReal⁻¹ * u x) = u.toLp := funext fun x ↦ (u.toLp_apply x).symm
  rw [heq]
  exact lp.memℓp u.toLp

/-- Construct an element of `WeightedLp μ hμ p` from $u : X \to \mathbb{R}$ satisfying
`MemWeightedLp μ p u`. -/
@[expose] noncomputable def ofMem (hμ : ∀ x, 0 < μ x) (u : X → ℝ) (hu : MemWeightedLp μ p u) :
    WeightedLp μ hμ p :=
  ⟨⟨fun x ↦ (μ x) ^ p.toReal⁻¹ * u x, hu⟩⟩

lemma ofMem_def (hμ : ∀ x, 0 < μ x) (u : X → ℝ) (hu : MemWeightedLp μ p u) :
    ofMem hμ u hu = ⟨⟨fun x ↦ (μ x) ^ p.toReal⁻¹ * u x, hu⟩⟩ := rfl

@[simp, grind =] lemma coe_ofMem (hμ : ∀ x, 0 < μ x) (u : X → ℝ) (hu : MemWeightedLp μ p u)
    (x : X) : ofMem hμ u hu x = u x :=
  mul_div_cancel_left₀ (u x) (Real.rpow_pos_of_pos (hμ x) _).ne'

lemma coeFn_ofMem (hμ : ∀ x, 0 < μ x) (u : X → ℝ) (hu : MemWeightedLp μ p u) :
    ⇑(ofMem hμ u hu) = u := funext (coe_ofMem hμ u hu)

@[simp] lemma ofMem_coe (u : WeightedLp μ hμ p) (hu : MemWeightedLp μ p u) : ofMem hμ u hu = u := by
  ext x; exact coe_ofMem hμ u hu x

end Basic

/-! ### Banach Space Structure and Isometric Equivalence for $1 \le p \le \infty$ -/

section NormedSpace

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `NormedAddCommGroup` structure on `WeightedLp μ hμ p` for $1 \le p \le \infty$, extending
`instAddCommGroup` and `instNorm` definitionally without diamonds. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedLp μ hμ p) where
  toAddCommGroup := instAddCommGroup
  norm := Norm.norm
  dist u v := dist u.toLp v.toLp
  edist u v := edist u.toLp v.toLp
  dist_self u := dist_self u.toLp
  dist_comm u v := dist_comm u.toLp v.toLp
  dist_triangle u v w := dist_triangle u.toLp v.toLp w.toLp
  edist_dist u v := edist_dist u.toLp v.toLp
  dist_eq u v := by
    change dist u.toLp v.toLp = ‖-u.toLp + v.toLp‖
    rw [dist_eq_norm', neg_add_eq_sub]
  eq_of_dist_eq_zero h := toLp_injective (eq_of_dist_eq_zero h)

/-- `NormedSpace ℝ` structure on `WeightedLp μ hμ p` for $1 \le p \le \infty$, extending
`instModule` definitionally without diamonds. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (WeightedLp μ hμ p) where
  toModule := instModule
  norm_smul_le c u := norm_smul_le c u.toLp

end NormedSpace

section ToLpEquiv

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x} {p : ℝ≥0∞}

/-- Canonical linear isometric equivalence
$\ell^p(X, \mu) \simeq_{\mathrm{li}} \ell^p(X; \mathbb{R})$ sending $u \mapsto u.\mathrm{toLp}$
(`x ↦ μ(x)^{p⁻¹} u(x)`). -/
@[expose] noncomputable def toLpLinearIsometryEquiv (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : WeightedLp μ hμ p ≃ₗᵢ[ℝ] lp (fun _ : X ↦ ℝ) p where
  toFun := WeightedLp.toLp
  invFun := WeightedLp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =] lemma toLpLinearIsometryEquiv_apply (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : WeightedLp μ hμ p) : toLpLinearIsometryEquiv μ hμ p u = u.toLp := rfl

@[simp, grind =] lemma toLpLinearIsometryEquiv_symm_apply (μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : lp (fun _ : X ↦ ℝ) p) :
    (toLpLinearIsometryEquiv μ hμ p).symm v = ⟨v⟩ := rfl

/-- Completeness of `WeightedLp μ hμ p` for $1 \le p \le \infty$, transferred across
`toLpLinearIsometryEquiv` from `lp (fun _ : X ↦ ℝ) p`. -/
@[expose] noncomputable instance instCompleteSpace [Fact (1 ≤ p)] :
    CompleteSpace (WeightedLp μ hμ p) :=
  (toLpLinearIsometryEquiv μ hμ p).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Bundled continuous coordinate evaluation $u \mapsto u(x)$ on `WeightedLp μ hμ p`. -/
@[expose] noncomputable def evalCLM (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : X) : WeightedLp μ hμ p →L[ℝ] ℝ :=
  ((μ x) ^ p.toReal⁻¹)⁻¹ •
    ((lp.evalCLM ℝ (fun _ : X ↦ ℝ) p x).comp
      (toLpLinearIsometryEquiv μ hμ p).toLinearIsometry.toContinuousLinearMap)

lemma evalCLM_def (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : X) :
    evalCLM μ hμ p x =
      ((μ x) ^ p.toReal⁻¹)⁻¹ •
        ((lp.evalCLM ℝ (fun _ : X ↦ ℝ) p x).comp
          (toLpLinearIsometryEquiv μ hμ p).toLinearIsometry.toContinuousLinearMap) := rfl

@[simp, grind =] lemma evalCLM_apply [Fact (1 ≤ p)] (x : X) (u : WeightedLp μ hμ p) :
    evalCLM μ hμ p x u = u x := by
  change ((μ x) ^ p.toReal⁻¹)⁻¹ * u.toLp x = u x
  exact inv_mul_eq_div ((μ x) ^ p.toReal⁻¹) (u.toLp x)

/-- Coordinate evaluation $u \mapsto u(x)$ is continuous on `WeightedLp μ hμ p` for $1 \le p$. -/
theorem continuous_apply [Fact (1 ≤ p)] (x : X) :
    Continuous (fun u : WeightedLp μ hμ p ↦ u x) := by
  have heq : (fun u : WeightedLp μ hμ p ↦ u x) = evalCLM μ hμ p x :=
    funext fun u ↦ (evalCLM_apply x u).symm
  rw [heq]
  exact (evalCLM μ hμ p x).continuous

end ToLpEquiv

section NormedSpace

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Explicit Norm Formulas and Pointwise Bounds -/

/-- For $1 \le p < \infty$, $x \mapsto |u(x)|^p \mu(x)$ is summable for every
$u \in \ell^p(X, \mu)$. -/
theorem summable_abs_rpow_mul (u : WeightedLp μ hμ p) (hp : p ≠ ⊤) :
    Summable (fun x ↦ |u x| ^ p.toReal * μ x) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  exact (memWeightedLp_gen_iff hμ hpos u).mp u.coe_memWeightedLp

/-- For $1 \le p < \infty$, $\sum_{x \in X} |u(x)|^p \mu(x) = \|u\|_{\ell^p(X, \mu)}^p$. -/
theorem hasSum_abs_rpow_mul (u : WeightedLp μ hμ p) (hp : p ≠ ⊤) :
    HasSum (fun x ↦ |u x| ^ p.toReal * μ x) (‖u‖ ^ p.toReal) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  refine (lp.hasSum_norm hpos u.toLp).congr_fun fun x ↦ ?_
  rw [u.toLp_apply x, norm_scale_rpow_eq (hμ x) hpos (u x)]

/-- Explicit series formula for the $\ell^p(X, \mu)$ norm when $1 \le p < \infty$:
$\|u\|_{\ell^p(X, \mu)} = (\sum_{x \in X} |u(x)|^p \mu(x))^{1/p}$. -/
theorem norm_eq_tsum_rpow (u : WeightedLp μ hμ p) (hp : p ≠ ⊤) :
    ‖u‖ = (∑' x, |u x| ^ p.toReal * μ x) ^ (1 / p.toReal) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [norm_def, lp.norm_eq_tsum_rpow hpos u.toLp]
  congr 1
  exact tsum_congr fun x ↦ by rw [u.toLp_apply x, norm_scale_rpow_eq (hμ x) hpos (u x)]

/-- Pointwise evaluation bound $|u(x)| \le \|u\|_{\ell^p(X, \mu)} / \mu(x)^{1/p}$ for all
$1 \le p \le \infty$ (with $\mu(x)^{1/\infty} = \mu(x)^0 = 1$ at $p = \infty$). -/
theorem abs_apply_le_norm_div (u : WeightedLp μ hμ p) (x : X) :
    |u x| ≤ ‖u‖ / (μ x) ^ (1 / p.toReal) := by
  have hw : 0 < (μ x) ^ (1 / p.toReal) := Real.rpow_pos_of_pos (hμ x) _
  rw [le_div_iff₀' hw, one_div]
  have hle := lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' u.toLp x
  rwa [u.toLp_apply x, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hμ x) _), ← norm_def] at hle

end NormedSpace

/-! ### Specializations at $p = 1$, $p = \infty$, and $p = 2$ -/

section POne

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x}

/-- For $u \in \ell^1(X, \mu)$, $x \mapsto |u(x)| \mu(x)$ is summable. -/
theorem summable_abs_mul (u : WeightedLp μ hμ 1) : Summable (fun x ↦ |u x| * μ x) := by
  simpa using u.summable_abs_rpow_mul ENNReal.one_ne_top

/-- For $u \in \ell^1(X, \mu)$, $x \mapsto u(x) \mu(x)$ is summable. -/
theorem summable_mul (u : WeightedLp μ hμ 1) : Summable (fun x ↦ u x * μ x) :=
  Summable.of_abs (u.summable_abs_mul.congr fun x ↦ by rw [abs_mul, abs_of_pos (hμ x)])

/-- For $u \in \ell^1(X, \mu)$, $\sum_{x \in X} |u(x)| \mu(x)$ converges to
$\|u\|_{\ell^1(X, \mu)}$. -/
theorem hasSum_abs_mul (u : WeightedLp μ hμ 1) : HasSum (fun x ↦ |u x| * μ x) ‖u‖ := by
  simpa using u.hasSum_abs_rpow_mul ENNReal.one_ne_top

/-- Explicit series formula $\|u\|_{\ell^1(X, \mu)} = \sum_{x \in X} |u(x)| \mu(x)$. -/
theorem norm_one_eq_tsum (u : WeightedLp μ hμ 1) : ‖u‖ = ∑' x, |u x| * μ x :=
  u.hasSum_abs_mul.tsum_eq.symm

/-- Pointwise bound $|u(x)| \mu(x) \le \|u\|_{\ell^1(X, \mu)}$ for $u \in \ell^1(X, \mu)$. -/
theorem abs_apply_mul_le_norm (u : WeightedLp μ hμ 1) (x : X) : |u x| * μ x ≤ ‖u‖ := by
  have h := u.abs_apply_le_norm_div x
  simpa [le_div_iff₀ (hμ x)] using h

end POne

section PTop

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x}

/-- Pointwise bound $|u(x)| \le \|u\|_{\ell^\infty(X, \mu)}$ for $u \in \ell^\infty(X, \mu)$. -/
theorem abs_apply_le_norm_top (u : WeightedLp μ hμ ⊤) (x : X) : |u x| ≤ ‖u‖ := by
  simpa using u.abs_apply_le_norm_div x

/-- For $C \ge 0$, $\|u\|_{\ell^\infty(X, \mu)} \le C$ if and only if $|u(x)| \le C$ for all $x$. -/
theorem norm_top_le_iff {u : WeightedLp μ hμ ⊤} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ x, |u x| ≤ C := by
  refine ⟨fun h x ↦ (u.abs_apply_le_norm_top x).trans h, fun h ↦ ?_⟩
  rw [norm_def]
  exact lp.norm_le_of_forall_le hC fun x ↦ by rw [u.toLp_apply_top, Real.norm_eq_abs]; exact h x

/-- On a nonempty vertex set $X$, $\|u\|_{\ell^\infty(X, \mu)}$ is the least upper bound of
$\{|u(x)| : x \in X\}$. -/
theorem isLUB_norm_top [Nonempty X] (u : WeightedLp μ hμ ⊤) :
    IsLUB (Set.range fun x ↦ |u x|) ‖u‖ := by
  have h := lp.isLUB_norm u.toLp
  simpa only [u.toLp_apply_top, Real.norm_eq_abs, ← norm_def] using h

/-- Supremum formula $\|u\|_{\ell^\infty(X, \mu)} = \sup_{x \in X} |u(x)|$. -/
theorem norm_top_eq_ciSup (u : WeightedLp μ hμ ⊤) : ‖u‖ = ⨆ x, |u x| := by
  rw [norm_def, lp.norm_eq_ciSup]
  exact iSup_congr fun x ↦ by rw [u.toLp_apply_top, Real.norm_eq_abs]

end PTop

section PTwo

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x}

/-- Real inner product on $\ell^2(X, \mu)$ transferred from $\ell^2(X; \mathbb{R})$ via `toLp`. -/
noncomputable instance instInner : Inner ℝ (WeightedLp μ hμ 2) where
  inner u v := ⟪u.toLp, v.toLp⟫_ℝ

lemma inner_def (u v : WeightedLp μ hμ 2) : ⟪u, v⟫_ℝ = ⟪u.toLp, v.toLp⟫_ℝ := rfl

/-- Hilbert space structure on $\ell^2(X, \mu)$, extending `instNormedSpace` and `instInner`
definitionally without diamonds. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (WeightedLp μ hμ 2) where
  toNormedSpace := instNormedSpace
  toInner := instInner
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℝ) u.toLp
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℝ) u.toLp v.toLp
  add_left u₁ u₂ v := inner_add_left u₁.toLp u₂.toLp v.toLp
  smul_left u v c := inner_smul_left u.toLp v.toLp c

private lemma inner_toLp_apply_eq (u v : WeightedLp μ hμ 2) (x : X) :
    ⟪u.toLp x, v.toLp x⟫_ℝ = u x * v x * μ x := by
  rw [RCLike.inner_apply, conj_trivial, u.toLp_apply_two x, v.toLp_apply_two x]
  calc (Real.sqrt (μ x) * v x) * (Real.sqrt (μ x) * u x)
      = u x * v x * (Real.sqrt (μ x) * Real.sqrt (μ x)) := by ring
    _ = u x * v x * μ x := by rw [Real.mul_self_sqrt (hμ x).le]

/-- For $u, v \in \ell^2(X, \mu)$, $x \mapsto u(x) v(x) \mu(x)$ is summable. -/
theorem summable_mul_mul_two (u v : WeightedLp μ hμ 2) :
    Summable (fun x ↦ u x * v x * μ x) :=
  (lp.summable_inner (𝕜 := ℝ) u.toLp v.toLp).congr (inner_toLp_apply_eq u v)

/-- Explicit series formula
$\langle u, v \rangle_{\ell^2(X, \mu)} = \sum_{x \in X} u(x) v(x) \mu(x)$. -/
theorem inner_two_eq_tsum (u v : WeightedLp μ hμ 2) :
    ⟪u, v⟫_ℝ = ∑' x, u x * v x * μ x := by
  rw [inner_def, lp.inner_eq_tsum]
  exact tsum_congr (inner_toLp_apply_eq u v)

/-- Squared norm formula $\|u\|_{\ell^2(X, \mu)}^2 = \sum_{x \in X} u(x)^2 \mu(x)$. -/
theorem norm_two_sq_eq_tsum (u : WeightedLp μ hμ 2) :
    ‖u‖ ^ 2 = ∑' x, (u x) ^ 2 * μ x := by
  rw [← real_inner_self_eq_norm_sq, inner_two_eq_tsum]
  exact tsum_congr fun _ ↦ by ring

end PTwo

/-! ### Finitely Supported Functions, Cones, Lattice Truncations, and Measure Embeddings -/

section FinsuppConesEmbeddings

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x} {p : ℝ≥0∞}

/-- Canonical linear embedding of finitely supported functions $C_c(X) = (X \to_0 \mathbb{R})$
into `WeightedLp μ hμ p` for any $p \in [0, \infty]$. -/
@[expose] noncomputable def ofFinsupp (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) :
    (X →₀ ℝ) →ₗ[ℝ] WeightedLp μ hμ p where
  toFun φ := ofMem hμ φ (memWeightedLp_finsupp μ p φ)
  map_add' φ ψ := by ext x; simp
  map_smul' c φ := by ext x; simp

lemma ofFinsupp_def (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) (φ : X →₀ ℝ) :
    ofFinsupp μ hμ p φ = ofMem hμ φ (memWeightedLp_finsupp μ p φ) := rfl

@[simp, grind =]
lemma coe_ofFinsupp (φ : X →₀ ℝ) (x : X) : ofFinsupp μ hμ p φ x = φ x :=
  coe_ofMem hμ φ (memWeightedLp_finsupp μ p φ) x

lemma coeFn_ofFinsupp (φ : X →₀ ℝ) : ⇑(ofFinsupp μ hμ p φ) = φ :=
  funext (coe_ofFinsupp φ)

/-- The canonical embedding `ofFinsupp` is injective. -/
theorem ofFinsupp_injective : Function.Injective (ofFinsupp μ hμ p) := fun φ ψ h ↦
  Finsupp.ext fun x ↦ by simpa using DFunLike.congr_fun h x

/-- Single-vertex Dirac indicator $c \mathbf{1}_{\{x\}}$ in `WeightedLp μ hμ p`. -/
@[expose] noncomputable def single (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) (x : X) (c : ℝ) :
    WeightedLp μ hμ p :=
  ofFinsupp μ hμ p (Finsupp.single x c)

lemma single_def (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) (x : X) (c : ℝ) :
    single μ hμ p x c = ofFinsupp μ hμ p (Finsupp.single x c) := rfl

@[simp, grind =]
lemma single_apply_self (x : X) (c : ℝ) : single μ hμ p x c x = c := by
  simp [single_def]

lemma single_apply_of_ne {x y : X} (c : ℝ) (hyx : y ≠ x) : single μ hμ p x c y = 0 := by
  rw [single_def, coe_ofFinsupp, Finsupp.single_eq_of_ne hyx]

lemma single_apply [DecidableEq X] (x : X) (c : ℝ) (y : X) :
    single μ hμ p x c y = if y = x then c else 0 := by
  split_ifs with h
  · subst h; exact single_apply_self y c
  · exact single_apply_of_ne c h

lemma toLp_single [DecidableEq X] (x : X) (c : ℝ) :
    (single μ hμ p x c).toLp = lp.single p x ((μ x) ^ p.toReal⁻¹ * c) := by
  ext y
  rw [toLp_apply, single_apply, lp.single_apply]
  split_ifs with h
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, mul_zero]

@[simp]
lemma norm_single (hp : 0 < p) (x : X) (c : ℝ) :
    ‖single μ hμ p x c‖ = |c| * (μ x) ^ p.toReal⁻¹ := by
  classical
  rw [norm_def, toLp_single, lp.norm_single hp, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hμ x) _), mul_comm]

/-- For $1 \le p < \infty$, every $u \in \ell^p(X, \mu)$ is the unconditional norm sum of its
single-vertex components `single μ hμ p x (u x)`. -/
theorem hasSum_single [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : WeightedLp μ hμ p) :
    HasSum (fun x ↦ single μ hμ p x (u x)) u := by
  classical
  have h := (lp.hasSum_single hp u.toLp).map (toLpLinearIsometryEquiv μ hμ p).symm.toAddMonoidHom
    (toLpLinearIsometryEquiv μ hμ p).symm.continuous
  refine h.congr_fun fun x ↦ ?_
  apply toLp_injective
  change (single μ hμ p x (u x)).toLp = ((toLpLinearIsometryEquiv μ hμ p).symm
    (lp.single p x (u.toLp x))).toLp
  rw [toLp_single, toLpLinearIsometryEquiv_symm_apply, u.toLp_apply x]

/-- For $1 \le p < \infty$, finitely supported functions $C_c(X)$ are norm-dense in
$\ell^p(X, \mu)$. -/
theorem denseRange_ofFinsupp [Fact (1 ≤ p)] (hp : p ≠ ⊤) : DenseRange (ofFinsupp μ hμ p) := by
  intro u
  refine mem_closure_of_tendsto (hasSum_single hp u) (Filter.Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ x ∈ s, Finsupp.single x (u x), ?_⟩
  rw [map_sum]
  rfl

/-- Squared $\ell^2(X, \mu)$ norm of a finitely supported function $\varphi \in C_c(X)$ as a finite
sum over `φ.support`. -/
theorem norm_two_sq_ofFinsupp (φ : X →₀ ℝ) :
    ‖ofFinsupp μ hμ 2 φ‖ ^ 2 = ∑ x ∈ φ.support, (φ x) ^ 2 * μ x := by
  rw [norm_two_sq_eq_tsum, tsum_eq_sum (s := φ.support)]
  · exact Finset.sum_congr rfl fun x _ ↦ by rw [coe_ofFinsupp]
  · intro x hx
    rw [coe_ofFinsupp, Finsupp.notMem_support_iff.mp hx, sq, zero_mul, zero_mul]

/-- Inner product of `ofFinsupp μ hμ 2 φ` with $u \in \ell^2(X, \mu)$ as a finite sum. -/
theorem inner_two_ofFinsupp_left (φ : X →₀ ℝ) (u : WeightedLp μ hμ 2) :
    ⟪ofFinsupp μ hμ 2 φ, u⟫_ℝ = ∑ x ∈ φ.support, φ x * u x * μ x := by
  rw [inner_two_eq_tsum, tsum_eq_sum (s := φ.support)]
  · exact Finset.sum_congr rfl fun x _ ↦ by rw [coe_ofFinsupp]
  · intro x hx
    rw [coe_ofFinsupp, Finsupp.notMem_support_iff.mp hx, zero_mul, zero_mul]

/-- Inner product of $u \in \ell^2(X, \mu)$ with `ofFinsupp μ hμ 2 φ` as a finite sum. -/
theorem inner_two_ofFinsupp_right (u : WeightedLp μ hμ 2) (φ : X →₀ ℝ) :
    ⟪u, ofFinsupp μ hμ 2 φ⟫_ℝ = ∑ x ∈ φ.support, u x * φ x * μ x := by
  rw [real_inner_comm, inner_two_ofFinsupp_left]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The nonnegative cone $\{u \in \ell^p(X, \mu) \mid \forall x,\, 0 \le u(x)\}$. -/
@[expose] def nonnegCone (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) : Set (WeightedLp μ hμ p) :=
  {u | ∀ x, 0 ≤ u x}

lemma nonnegCone_def (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) :
    nonnegCone μ hμ p = {u | ∀ x, 0 ≤ u x} := rfl

@[simp, grind =]
lemma mem_nonnegCone_iff {u : WeightedLp μ hμ p} :
    u ∈ nonnegCone μ hμ p ↔ ∀ x, 0 ≤ u x := Iff.rfl

/-- The nonpositive cone $\{u \in \ell^p(X, \mu) \mid \forall x,\, u(x) \le 0\}$. -/
@[expose] def nonposCone (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) : Set (WeightedLp μ hμ p) :=
  {u | ∀ x, u x ≤ 0}

lemma nonposCone_def (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞) :
    nonposCone μ hμ p = {u | ∀ x, u x ≤ 0} := rfl

@[simp, grind =]
lemma mem_nonposCone_iff {u : WeightedLp μ hμ p} :
    u ∈ nonposCone μ hμ p ↔ ∀ x, u x ≤ 0 := Iff.rfl

/-- `nonnegCone μ hμ p` is a convex subset of `WeightedLp μ hμ p`. -/
theorem convex_nonnegCone : Convex ℝ (nonnegCone μ hμ p) := fun u hu v hv a b ha hb _ x ↦ by
  simp only [add_apply, smul_apply]
  exact add_nonneg (mul_nonneg ha (hu x)) (mul_nonneg hb (hv x))

/-- `nonposCone μ hμ p` is a convex subset of `WeightedLp μ hμ p`. -/
theorem convex_nonposCone : Convex ℝ (nonposCone μ hμ p) := fun u hu v hv a b ha hb _ x ↦ by
  simp only [add_apply, smul_apply]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu x))
    (mul_nonpos_of_nonneg_of_nonpos hb (hv x))

/-- For $1 \le p \le \infty$, `nonnegCone μ hμ p` is norm-closed in `WeightedLp μ hμ p`. -/
theorem isClosed_nonnegCone [Fact (1 ≤ p)] : IsClosed (nonnegCone μ hμ p) := by
  have heq : nonnegCone μ hμ p = ⋂ x : X, {u : WeightedLp μ hμ p | 0 ≤ u x} := by
    ext u; simp [nonnegCone_def]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)

/-- For $1 \le p \le \infty$, `nonposCone μ hμ p` is norm-closed in `WeightedLp μ hμ p`. -/
theorem isClosed_nonposCone [Fact (1 ≤ p)] : IsClosed (nonposCone μ hμ p) := by
  have heq : nonposCone μ hμ p = ⋂ x : X, {u : WeightedLp μ hμ p | u x ≤ 0} := by
    ext u; simp [nonposCone_def]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_le (continuous_apply x) continuous_const

/-- For $1 \le p < \infty$, the norm closure of the image of nonnegative finitely supported
functions equals `nonnegCone μ hμ p`. -/
theorem closure_image_nonneg_ofFinsupp [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    closure (ofFinsupp μ hμ p '' {φ : X →₀ ℝ | ∀ x, 0 ≤ φ x}) = nonnegCone μ hμ p := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_nonnegCone) fun u hu ↦ ?_
  · rintro _ ⟨φ, hφ, rfl⟩ x
    simpa using hφ x
  · refine mem_closure_of_tendsto (hasSum_single hp u) (Filter.Eventually.of_forall fun s ↦ ?_)
    refine ⟨∑ x ∈ s, Finsupp.single x (u x), fun y ↦ ?_, by rw [map_sum]; rfl⟩
    have hy : (∑ x ∈ s, Finsupp.single x (u x)) y = ∑ x ∈ s, (Finsupp.single x (u x)) y := by
      rw [← coe_ofFinsupp (μ := μ) (hμ := hμ) (p := p), map_sum, sum_apply]
      exact Finset.sum_congr rfl fun x _ ↦ coe_ofFinsupp _ y
    rw [hy]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simpa using hu y
    · simp [Finsupp.single_eq_of_ne hyx]

/-- Pointwise positive part $u^+(x) = \max(u(x), 0)$ in `WeightedLp μ hμ p`. -/
@[expose] noncomputable def posPart (u : WeightedLp μ hμ p) : WeightedLp μ hμ p :=
  ofMem hμ (fun x ↦ max (u x) 0) (u.coe_memWeightedLp.mono fun x ↦ by
    rcases le_total 0 (u x) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _)

/-- Pointwise negative part $u^-(x) = \max(-u(x), 0)$ in `WeightedLp μ hμ p`. -/
@[expose] noncomputable def negPart (u : WeightedLp μ hμ p) : WeightedLp μ hμ p :=
  (-u).posPart

/-- Pointwise absolute value $|u|(x) = |u(x)|$ in `WeightedLp μ hμ p`. -/
@[expose] noncomputable def abs (u : WeightedLp μ hμ p) : WeightedLp μ hμ p :=
  ofMem hμ (fun x ↦ |u x|) u.coe_memWeightedLp.abs

@[simp, grind =]
lemma posPart_apply (u : WeightedLp μ hμ p) (x : X) : u.posPart x = max (u x) 0 :=
  coe_ofMem hμ _ _ x

@[simp, grind =]
lemma negPart_apply (u : WeightedLp μ hμ p) (x : X) : u.negPart x = max (-u x) 0 := by
  simp [negPart]

@[simp, grind =]
lemma abs_apply (u : WeightedLp μ hμ p) (x : X) : u.abs x = |u x| :=
  coe_ofMem hμ _ _ x

lemma posPart_mem_nonnegCone (u : WeightedLp μ hμ p) : u.posPart ∈ nonnegCone μ hμ p :=
  fun x ↦ by simp

lemma negPart_mem_nonnegCone (u : WeightedLp μ hμ p) : u.negPart ∈ nonnegCone μ hμ p :=
  fun x ↦ by simp

lemma neg_negPart_mem_nonposCone (u : WeightedLp μ hμ p) : -u.negPart ∈ nonposCone μ hμ p :=
  fun x ↦ by simp

lemma abs_mem_nonnegCone (u : WeightedLp μ hμ p) : u.abs ∈ nonnegCone μ hμ p :=
  fun x ↦ by simp

lemma posPart_sub_negPart (u : WeightedLp μ hμ p) : u.posPart - u.negPart = u := by
  ext x
  simp only [sub_apply, posPart_apply, negPart_apply]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

lemma posPart_add_negPart (u : WeightedLp μ hμ p) : u.posPart + u.negPart = u.abs := by
  ext x
  simp only [add_apply, posPart_apply, negPart_apply, abs_apply]
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

@[simp]
lemma norm_abs (hp : p ≠ 0) (u : WeightedLp μ hμ p) : ‖u.abs‖ = ‖u‖ := by
  apply le_antisymm
  · exact lp.norm_mono hp fun x ↦ by
      rw [u.abs.toLp_apply x, u.toLp_apply x, abs_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_abs]
  · exact lp.norm_mono hp fun x ↦ by
      rw [u.abs.toLp_apply x, u.toLp_apply x, abs_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_abs]

lemma norm_posPart_le (hp : p ≠ 0) (u : WeightedLp μ hμ p) : ‖u.posPart‖ ≤ ‖u‖ := by
  refine lp.norm_mono hp fun x ↦ ?_
  rw [u.posPart.toLp_apply x, u.toLp_apply x, posPart_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hμ x) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hμ x).le _)
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, abs_zero]; exact abs_nonneg _

lemma norm_negPart_le (hp : p ≠ 0) (u : WeightedLp μ hμ p) : ‖u.negPart‖ ≤ ‖u‖ := by
  change ‖(-u).posPart‖ ≤ ‖u‖
  refine (norm_posPart_le hp (-u)).trans_eq ?_
  change ‖(-u).toLp‖ = ‖u.toLp‖
  rw [toLp_neg, lp.norm_neg]

/-- The pointwise absolute value map $u \mapsto |u|$ on `WeightedLp μ hμ p` is $1$-Lipschitz for
$1 \le p \le \infty$. -/
theorem norm_abs_sub_le [Fact (1 ≤ p)] (u v : WeightedLp μ hμ p) :
    ‖u.abs - v.abs‖ ≤ ‖u - v‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine lp.norm_mono hp0 fun x ↦ ?_
  rw [toLp_sub, FunLike.coe_sub, Pi.sub_apply, u.abs.toLp_apply x, v.abs.toLp_apply x,
    abs_apply, abs_apply, (u - v).toLp_apply x, sub_apply, Real.norm_eq_abs,
    Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (u x) (v x)) (abs_nonneg _)

/-- The pointwise absolute value map $u \mapsto |u|$ is continuous on `WeightedLp μ hμ p` for
$1 \le p \le \infty$. -/
theorem continuous_abs [Fact (1 ≤ p)] : Continuous (abs (μ := μ) (hμ := hμ) (p := p)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    simpa [dist_eq_norm] using norm_abs_sub_le u v).continuous

/-- Under $\mu(x) \ge c > 0$, every $u \in \ell^1(X, \mu)$ satisfies $|u(x)| \le \|u\| / c$. -/
theorem abs_apply_le_div_of_lowerBound {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x)
    (u : WeightedLp μ hμ 1) (x : X) : |u x| ≤ ‖u‖ / c := by
  rw [le_div_iff₀ hc]
  calc |u x| * c ≤ |u x| * μ x := mul_le_mul_of_nonneg_left (hμ_ge x) (abs_nonneg _)
    _ ≤ ‖u‖ := u.abs_apply_mul_le_norm x

/-- Continuous linear embedding $\ell^1(X, \mu) \to \ell^p(X, \mu)$ for any $1 \le p \le \infty$
when $\mu(x) \ge c > 0$, with operator norm bounded by $c^{p^{-1} - 1}$. -/
@[expose] noncomputable def ofOneOfLowerBoundCLM [Fact (1 ≤ p)] {c : ℝ} (hc : 0 < c)
    (hμ_ge : ∀ x, c ≤ μ x) : WeightedLp μ hμ 1 →L[ℝ] WeightedLp μ hμ p :=
  LinearMap.mkContinuous
    { toFun u := ofMem (p := p) hμ u
        (memWeightedLp_of_memWeightedLp_one_of_le (p := p) hμ hc hμ_ge Fact.out u.coe_memWeightedLp)
      map_add' u v := by ext x; simp
      map_smul' a u := by ext x; simp }
    (c ^ (p.toReal⁻¹ - 1))
    fun u ↦ by
      let v : lp (fun _ : X ↦ ℝ) p := lp.inclusion (Fact.out : 1 ≤ p) u.toLp
      have hv : ‖v‖ ≤ ‖u.toLp‖ :=
        lp.norm_le_norm_of_exponent_le (p := 1) (q := p) one_ne_zero Fact.out fun _ ↦ le_rfl
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      have hdom : ‖(ofMem (p := p) hμ u
          (memWeightedLp_of_memWeightedLp_one_of_le (p := p) hμ hc hμ_ge Fact.out
            u.coe_memWeightedLp)).toLp‖ ≤ ‖c ^ (p.toReal⁻¹ - 1) • v‖ := by
        refine lp.norm_mono hp0 fun x ↦ ?_
        have hux : ((ofMem (p := p) hμ u
            (memWeightedLp_of_memWeightedLp_one_of_le (p := p) hμ hc hμ_ge Fact.out
              u.coe_memWeightedLp)).toLp) x = (μ x) ^ p.toReal⁻¹ * u x := rfl
        have hvx : v x = u.toLp x := lp.inclusion_apply (Fact.out : 1 ≤ p) u.toLp x
        rw [hux, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hvx,
          u.toLp_apply_one x, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (hμ x) _), abs_of_pos (Real.rpow_pos_of_pos hc _),
          abs_of_pos (hμ x), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (scale_le_of_lower_bound hc (hμ x) (hμ_ge x) Fact.out)
          (abs_nonneg _)
      calc ‖ofMem (p := p) hμ u
            (memWeightedLp_of_memWeightedLp_one_of_le (p := p) hμ hc hμ_ge Fact.out
              u.coe_memWeightedLp)‖
          ≤ ‖c ^ (p.toReal⁻¹ - 1) • v‖ := hdom
        _ = c ^ (p.toReal⁻¹ - 1) * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hc _)]
        _ ≤ c ^ (p.toReal⁻¹ - 1) * ‖u‖ :=
            mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hc.le _)

@[simp, grind =]
lemma coe_ofOneOfLowerBoundCLM [Fact (1 ≤ p)] {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x)
    (u : WeightedLp μ hμ 1) (x : X) :
    ofOneOfLowerBoundCLM (p := p) hc hμ_ge u x = u x :=
  coe_ofMem (p := p) hμ u _ x

/-- Continuous linear embedding $\ell^1(X, \mu) \to \ell^\infty(X, \mu)$ under $\mu(x) \ge c > 0$,
satisfying $\|u\|_{\ell^\infty(X, \mu)} \le c^{-1} \|u\|_{\ell^1(X, \mu)}$. -/
@[expose] noncomputable def toTopOfLowerBound {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x) :
    WeightedLp μ hμ 1 →L[ℝ] WeightedLp μ hμ ⊤ :=
  ofOneOfLowerBoundCLM (p := ⊤) hc hμ_ge

lemma toTopOfLowerBound_def {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x) :
    toTopOfLowerBound (μ := μ) (hμ := hμ) hc hμ_ge = ofOneOfLowerBoundCLM (p := ⊤) hc hμ_ge := rfl

@[simp, grind =]
lemma coe_toTopOfLowerBound {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x)
    (u : WeightedLp μ hμ 1) (x : X) :
    toTopOfLowerBound hc hμ_ge u x = u x :=
  coe_ofOneOfLowerBoundCLM (p := ⊤) hc hμ_ge u x

/-- Norm estimate $\|u\|_{\ell^\infty(X, \mu)} \le c^{-1} \|u\|_{\ell^1(X, \mu)}$ for
`toTopOfLowerBound`. -/
theorem norm_toTopOfLowerBound_apply_le {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x)
    (u : WeightedLp μ hμ 1) :
    ‖toTopOfLowerBound hc hμ_ge u‖ ≤ c⁻¹ * ‖u‖ := by
  rw [norm_top_le_iff (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg u))]
  intro x
  rw [coe_toTopOfLowerBound, inv_mul_eq_div]
  exact abs_apply_le_div_of_lowerBound hc hμ_ge u x

/-- Operator norm bound $\|{\mathrm{toTopOfLowerBound}}\| \le c^{-1}$. -/
theorem norm_toTopOfLowerBound_le {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x) :
    ‖toTopOfLowerBound (μ := μ) (hμ := hμ) hc hμ_ge‖ ≤ c⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
    (norm_toTopOfLowerBound_apply_le hc hμ_ge)

end FinsuppConesEmbeddings

end WeightedLp

/-! ### Measure-Normalized Formal Laplacian and Schrödinger Operator -/

section NormalizedOperators

variable {X : Type*} {b : X → X → ℝ} {κ μ : X → ℝ}

/-- The measure-normalized formal Laplacian
$(\Delta_{b, \mu} u)(x) = \mu(x)^{-1} (L_b u)(x)
= \mu(x)^{-1} \sum_{y \in X} b(x, y) (u(x) - u(y))$. -/
@[expose] noncomputable def weightedLaplacian (b : X → X → ℝ) (μ : X → ℝ) (u : X → ℝ)
    (x : X) : ℝ :=
  formalLaplacian b u x / μ x

lemma weightedLaplacian_def (b : X → X → ℝ) (μ : X → ℝ) (u : X → ℝ) (x : X) :
    weightedLaplacian b μ u x = formalLaplacian b u x / μ x := rfl

/-- The measure-normalized formal Schrödinger operator
$(\mathcal{H}_{b, \kappa, \mu} u)(x) = \mu(x)^{-1} ((L_b u)(x) + \kappa(x) u(x))
= \mu(x)^{-1} (H_{b, \kappa} u)(x)$. -/
@[expose] noncomputable def weightedSchrodinger (b : X → X → ℝ) (κ μ : X → ℝ) (u : X → ℝ)
    (x : X) : ℝ :=
  formalSchrodinger b κ u x / μ x

lemma weightedSchrodinger_def (b : X → X → ℝ) (κ μ : X → ℝ) (u : X → ℝ) (x : X) :
    weightedSchrodinger b κ μ u x = formalSchrodinger b κ u x / μ x := rfl

lemma weightedSchrodinger_eq_add_div (b : X → X → ℝ) (κ μ : X → ℝ) (u : X → ℝ) (x : X) :
    weightedSchrodinger b κ μ u x = (formalLaplacian b u x + κ x * u x) / μ x := by
  rw [weightedSchrodinger_def, formalSchrodinger_def]

@[simp, grind =]
lemma weightedLaplacian_zero (b : X → X → ℝ) (μ : X → ℝ) (x : X) :
    weightedLaplacian b μ 0 x = 0 := by
  simp [weightedLaplacian_def]

@[simp]
lemma weightedLaplacian_const (b : X → X → ℝ) (μ : X → ℝ) (c : ℝ) (x : X) :
    weightedLaplacian b μ (fun _ ↦ c) x = 0 := by
  simp [weightedLaplacian_def]

lemma weightedLaplacian_add (hb : IsGraphWeight b) (μ : X → ℝ) {u v : X → ℝ}
    (hu : InFormalDomain b u) (hv : InFormalDomain b v) (x : X) :
    weightedLaplacian b μ (u + v) x = weightedLaplacian b μ u x + weightedLaplacian b μ v x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def,
    formalLaplacian_add hb hu hv, add_div]

lemma weightedLaplacian_smul (b : X → X → ℝ) (μ : X → ℝ) (c : ℝ) (u : X → ℝ) (x : X) :
    weightedLaplacian b μ (c • u) x = c * weightedLaplacian b μ u x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, formalLaplacian_smul, mul_div_assoc]

lemma weightedLaplacian_neg (b : X → X → ℝ) (μ : X → ℝ) (u : X → ℝ) (x : X) :
    weightedLaplacian b μ (-u) x = -weightedLaplacian b μ u x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, formalLaplacian_neg, neg_div]

lemma weightedLaplacian_sub (hb : IsGraphWeight b) (μ : X → ℝ) {u v : X → ℝ}
    (hu : InFormalDomain b u) (hv : InFormalDomain b v) (x : X) :
    weightedLaplacian b μ (u - v) x = weightedLaplacian b μ u x - weightedLaplacian b μ v x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def,
    formalLaplacian_sub hb hu hv, sub_div]

@[simp, grind =]
lemma weightedSchrodinger_zero (b : X → X → ℝ) (κ μ : X → ℝ) (x : X) :
    weightedSchrodinger b κ μ 0 x = 0 := by
  simp [weightedSchrodinger_def]

@[simp, grind =]
lemma weightedSchrodinger_zero_pot (b : X → X → ℝ) (μ : X → ℝ) (u : X → ℝ) (x : X) :
    weightedSchrodinger b 0 μ u x = weightedLaplacian b μ u x := by
  simp [weightedSchrodinger_def, weightedLaplacian_def]

lemma weightedSchrodinger_add (hb : IsGraphWeight b) (κ μ : X → ℝ) {u v : X → ℝ}
    (hu : InFormalDomain b u) (hv : InFormalDomain b v) (x : X) :
    weightedSchrodinger b κ μ (u + v) x =
      weightedSchrodinger b κ μ u x + weightedSchrodinger b κ μ v x := by
  rw [weightedSchrodinger_def, weightedSchrodinger_def, weightedSchrodinger_def,
    formalSchrodinger_add hb hu hv, add_div]

lemma weightedSchrodinger_smul (b : X → X → ℝ) (κ μ : X → ℝ) (c : ℝ) (u : X → ℝ) (x : X) :
    weightedSchrodinger b κ μ (c • u) x = c * weightedSchrodinger b κ μ u x := by
  rw [weightedSchrodinger_def, weightedSchrodinger_def, formalSchrodinger_smul, mul_div_assoc]

lemma weightedSchrodinger_neg (b : X → X → ℝ) (κ μ : X → ℝ) (u : X → ℝ) (x : X) :
    weightedSchrodinger b κ μ (-u) x = -weightedSchrodinger b κ μ u x := by
  rw [weightedSchrodinger_def, weightedSchrodinger_def, formalSchrodinger_neg, neg_div]

lemma weightedSchrodinger_sub (hb : IsGraphWeight b) (κ μ : X → ℝ) {u v : X → ℝ}
    (hu : InFormalDomain b u) (hv : InFormalDomain b v) (x : X) :
    weightedSchrodinger b κ μ (u - v) x =
      weightedSchrodinger b κ μ u x - weightedSchrodinger b κ μ v x := by
  rw [weightedSchrodinger_def, weightedSchrodinger_def, weightedSchrodinger_def,
    formalSchrodinger_sub hb hu hv, sub_div]

/-- **Measure-weighted Green's formula**: for $u \in F(X)$, $\mu > 0$, and $\varphi \in C_c(X)$,
$\sum_{x \in X} (\mathcal{H}_{b, \kappa, \mu} u)(x) \varphi(x) \mu(x) =
\frac{1}{2} \sum_{x, y} b(x, y) (u(x) - u(y)) (\varphi(x) - \varphi(y)) +
\sum_{x \in X} \kappa(x) u(x) \varphi(x)$. -/
theorem green_formula_weighted (hb : IsGraphWeight b) (hμ : ∀ x, 0 < μ x) {u : X → ℝ}
    (hu : InFormalDomain b u) (φ : X →₀ ℝ) :
    ∑' x : X, weightedSchrodinger b κ μ u x * φ x * μ x =
      (1 / 2) * (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * (φ p.1 - φ p.2)) +
        ∑' x : X, κ x * u x * φ x := by
  have hL : ∑' x : X, weightedSchrodinger b κ μ u x * φ x * μ x =
      ∑ x ∈ φ.support, φ x * formalSchrodinger b κ u x := by
    rw [tsum_eq_sum (s := φ.support)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [weightedSchrodinger_def, mul_right_comm, div_mul_cancel₀ _ (hμ x).ne', mul_comm]
    · intro x hx
      rw [Finsupp.notMem_support_iff.mp hx, mul_zero, zero_mul]
  have hR : ∑' x : X, κ x * u x * φ x = ∑ x ∈ φ.support, κ x * u x * φ x :=
    tsum_eq_sum fun x hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, mul_zero]
  rw [hL, hR, green_formula hb hu φ]

/-- Measure-weighted Green's formula for $\varphi, \psi \in C_c(X)$:
$\sum_{x \in X} (\mathcal{H}_{b, \kappa, \mu} \varphi)(x) \psi(x) \mu(x)
= h_{b, \kappa}(\varphi, \psi)$. -/
theorem green_formula_weighted_finsupp (hb : IsGraphWeight b) (hμ : ∀ x, 0 < μ x)
    (φ ψ : X →₀ ℝ) :
    ∑' x : X, weightedSchrodinger b κ μ φ x * ψ x * μ x = schrodingerBilin b κ φ ψ := by
  rw [green_formula_weighted hb hμ (inFormalDomain_finsupp b φ) ψ, schrodingerBilin_symm,
    schrodingerBilin_eq_tsum]
  congr 1
  · congr 1; exact tsum_congr fun _ ↦ by ring
  · exact tsum_congr fun _ ↦ by ring

end NormalizedOperators

/-! ### Haeseler–Keller–Lenz–Wojciechowski Boundedness Theorem on $\ell^1(X, \mu)$ -/

section BoundedL1

variable {X : Type*} {b : X → X → ℝ} {κ μ : X → ℝ}

private lemma summable_prod_edge_abs_of_memWeightedLp_one (hb : IsGraphWeight b)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {M : ℝ}
    (hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M) {u : X → ℝ} (hu : MemWeightedLp μ 1 u) :
    Summable (fun p : X × X ↦ b p.1 p.2 * |u p.2|) ∧
      ∑' p : X × X, b p.1 p.2 * |u p.2| = ∑' y : X, weightedDegree b y * |u y| ∧
      Summable (fun y : X ↦ weightedDegree b y * |u y|) := by
  have hsum_u : Summable (fun y ↦ |u y| * μ y) := (memWeightedLp_one_iff hμ u).mp hu
  have hdeg_le : ∀ y, weightedDegree b y ≤ M * μ y := fun y ↦ by
    have h1 := (div_le_iff₀ (hμ y)).mp (hM y)
    linarith [hκ y]
  have hdeg_sum : Summable (fun y : X ↦ weightedDegree b y * |u y|) :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (weightedDegree_nonneg hb y) (abs_nonneg _))
      (fun y ↦ by
        calc weightedDegree b y * |u y|
            ≤ M * μ y * |u y| := mul_le_mul_of_nonneg_right (hdeg_le y) (abs_nonneg _)
          _ = M * (|u y| * μ y) := by ring)
      (hsum_u.mul_left M)
  have hg : Summable (fun p : X × X ↦ b p.1 p.2 * |u p.1|) := by
    refine (summable_prod_of_nonneg
      (f := fun p : X × X ↦ b p.1 p.2 * |u p.1|)
      (fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (abs_nonneg _))).mpr
      ⟨fun y ↦ (hb.summable y).mul_right |u y|, ?_⟩
    refine hdeg_sum.congr fun y ↦ ?_
    change weightedDegree b y * |u y| = ∑' z : X, b y z * |u y|
    rw [tsum_mul_right, ← weightedDegree_def]
  have hf : Summable (fun p : X × X ↦ b p.1 p.2 * |u p.2|) := by
    refine (hg.comp_injective (Equiv.prodComm X X).injective).congr fun p ↦ ?_
    change b p.2 p.1 * |u p.2| = b p.1 p.2 * |u p.2|
    rw [hb.symm p.2 p.1]
  have htsum : ∑' p : X × X, b p.1 p.2 * |u p.2| = ∑' y : X, weightedDegree b y * |u y| := by
    rw [← (Equiv.prodComm X X).tsum_eq]
    have hswap : (fun p : X × X ↦ b (Equiv.prodComm X X p).1 (Equiv.prodComm X X p).2 *
        |u (Equiv.prodComm X X p).2|) = fun p : X × X ↦ b p.1 p.2 * |u p.1| := by
      ext p
      change b p.2 p.1 * |u p.1| = b p.1 p.2 * |u p.1|
      rw [hb.symm p.2 p.1]
    rw [hswap, hg.tsum_prod]
    exact tsum_congr fun y ↦ by
      change ∑' z : X, b y z * |u y| = _
      rw [tsum_mul_right, ← weightedDegree_def]
  exact ⟨hf, htsum, hdeg_sum⟩

/-- Under $(\deg_b(x) + \kappa(x)) / \mu(x) \le M$, every $u \in \ell^1(X, \mu)$ lies in the formal
domain $F(X)$ of $b$. -/
theorem inFormalDomain_of_memWeightedLp_one (hb : IsGraphWeight b) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {M : ℝ} (hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M)
    {u : X → ℝ} (hu : MemWeightedLp μ 1 u) : InFormalDomain b u := fun x ↦
  (summable_prod_edge_abs_of_memWeightedLp_one hb hκ hμ hM hu).1.prod_factor x

/-- Under $(\deg_b(x) + \kappa(x)) / \mu(x) \le M$ ($M \ge 0$), for every $u \in \ell^1(X, \mu)$
the normalized Schrödinger image $\mathcal{H}_{b, \kappa, \mu} u$ belongs to $\ell^1(X, \mu)$ and
satisfies $\|\mathcal{H}_{b, \kappa, \mu} u\|_{\ell^1(X, \mu)} \le 2 M \|u\|_{\ell^1(X, \mu)}$. -/
theorem memWeightedLp_one_weightedSchrodinger (hb : IsGraphWeight b) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {M : ℝ} (hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M)
    (u : WeightedLp μ hμ 1) :
    MemWeightedLp μ 1 (weightedSchrodinger b κ μ u) ∧
      ∑' x : X, |weightedSchrodinger b κ μ u x| * μ x ≤ 2 * M * ‖u‖ := by
  obtain ⟨hf, htsum_prod, hdeg_sum⟩ :=
    summable_prod_edge_abs_of_memWeightedLp_one hb hκ hμ hM u.coe_memWeightedLp
  have hu_dom : InFormalDomain b u := fun x ↦ hf.prod_factor x
  have htot_le : ∀ x, weightedDegree b x + κ x ≤ M * μ x := fun x ↦
    (div_le_iff₀ (hμ x)).mp (hM x)
  have hdiag_sum : Summable (fun x : X ↦ (weightedDegree b x + κ x) * |u x|) :=
    Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (add_nonneg (weightedDegree_nonneg hb x) (hκ x)) (abs_nonneg _))
      (fun x ↦ by
        calc (weightedDegree b x + κ x) * |u x|
            ≤ M * μ x * |u x| := mul_le_mul_of_nonneg_right (htot_le x) (abs_nonneg _)
          _ = M * (|u x| * μ x) := by ring)
      (u.summable_abs_mul.mul_left M)
  have hrow_sum : Summable (fun x : X ↦ ∑' y : X, b x y * |u y|) := by
    have hp := summable_prod_of_nonneg (f := fun p : X × X ↦ b p.1 p.2 * |u p.2|)
      (fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (abs_nonneg _))
    exact (hp.mp hf).2
  have hpt : ∀ x, |weightedSchrodinger b κ μ u x| * μ x ≤
      (weightedDegree b x + κ x) * |u x| + ∑' y : X, b x y * |u y| := fun x ↦ by
    have hmul : |weightedSchrodinger b κ μ u x| * μ x = |formalSchrodinger b κ u x| := by
      rw [weightedSchrodinger_def, abs_div, abs_of_pos (hμ x), div_mul_cancel₀ _ (hμ x).ne']
    rw [hmul, formalSchrodinger_def, formalLaplacian_eq_deg_mul_sub hb hu_dom x,
      show weightedDegree b x * u x - (∑' y, b x y * u y) + κ x * u x =
        (weightedDegree b x + κ x) * u x - ∑' y, b x y * u y by ring]
    have htsum_abs : |∑' y, b x y * u y| ≤ ∑' y, b x y * |u y| := by
      have hs : Summable (fun y ↦ ‖b x y * u y‖) :=
        (hu_dom x).congr fun y ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb.nonneg x y)]
      have hle := norm_tsum_le_tsum_norm hs
      refine hle.trans_eq (tsum_congr fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb.nonneg x y)]
    calc |(weightedDegree b x + κ x) * u x - ∑' y, b x y * u y|
        ≤ |(weightedDegree b x + κ x) * u x| + |∑' y, b x y * u y| := abs_sub _ _
      _ = (weightedDegree b x + κ x) * |u x| + |∑' y, b x y * u y| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (weightedDegree_nonneg hb x) (hκ x))]
      _ ≤ (weightedDegree b x + κ x) * |u x| + ∑' y, b x y * |u y| := by linarith
  have hw_sum : Summable (fun x ↦ |weightedSchrodinger b κ μ u x| * μ x) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) hpt
      (hdiag_sum.add hrow_sum)
  refine ⟨(memWeightedLp_one_iff hμ _).mpr hw_sum, ?_⟩
  have h1 : ∑' x : X, (weightedDegree b x + κ x) * |u x| ≤ M * ‖u‖ := by
    rw [u.norm_one_eq_tsum, ← tsum_mul_left]
    exact hdiag_sum.tsum_le_tsum (fun x ↦ by
      calc (weightedDegree b x + κ x) * |u x|
          ≤ M * μ x * |u x| := mul_le_mul_of_nonneg_right (htot_le x) (abs_nonneg _)
        _ = M * (|u x| * μ x) := by ring) (u.summable_abs_mul.mul_left M)
  have h2 : ∑' x : X, (∑' y : X, b x y * |u y|) ≤ M * ‖u‖ := by
    rw [← hf.tsum_prod, htsum_prod, u.norm_one_eq_tsum, ← tsum_mul_left]
    exact hdeg_sum.tsum_le_tsum (fun y ↦ by
      calc weightedDegree b y * |u y|
          ≤ (weightedDegree b y + κ y) * |u y| :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hκ y)) (abs_nonneg _)
        _ ≤ M * μ y * |u y| := mul_le_mul_of_nonneg_right (htot_le y) (abs_nonneg _)
        _ = M * (|u y| * μ y) := by ring) (u.summable_abs_mul.mul_left M)
  calc ∑' x : X, |weightedSchrodinger b κ μ u x| * μ x
      ≤ ∑' x : X, ((weightedDegree b x + κ x) * |u x| + ∑' y : X, b x y * |u y|) :=
        hw_sum.tsum_le_tsum hpt (hdiag_sum.add hrow_sum)
    _ = (∑' x : X, (weightedDegree b x + κ x) * |u x|) + ∑' x : X, ∑' y : X, b x y * |u y| :=
        hdiag_sum.tsum_add hrow_sum
    _ ≤ M * ‖u‖ + M * ‖u‖ := add_le_add h1 h2
    _ = 2 * M * ‖u‖ := by ring

/-- The globally defined bounded linear Schrödinger operator
$\mathcal{H}_{b, \kappa, \mu} : \ell^1(X, \mu) \to \ell^1(X, \mu)$ under the uniform bound
$(\deg_b(x) + \kappa(x)) / \mu(x) \le M$, with operator norm at most $2 M$ when $M \ge 0$. -/
@[expose] noncomputable def boundedSchrodingerCLM (hb : IsGraphWeight b) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {M : ℝ} (hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M) :
    WeightedLp μ hμ 1 →L[ℝ] WeightedLp μ hμ 1 :=
  LinearMap.mkContinuous
    { toFun u := WeightedLp.ofMem (p := 1) hμ (weightedSchrodinger b κ μ u)
        (memWeightedLp_one_weightedSchrodinger hb hκ hμ hM u).1
      map_add' u v := by
        ext x
        have hu := inFormalDomain_of_memWeightedLp_one hb hκ hμ hM u.coe_memWeightedLp
        have hv := inFormalDomain_of_memWeightedLp_one hb hκ hμ hM v.coe_memWeightedLp
        simp only [WeightedLp.coe_ofMem, WeightedLp.add_apply, WeightedLp.coeFn_add]
        exact weightedSchrodinger_add hb κ μ hu hv x
      map_smul' c u := by
        ext x
        simp only [WeightedLp.coe_ofMem, RingHom.id_apply, WeightedLp.smul_apply,
          WeightedLp.coeFn_smul]
        exact weightedSchrodinger_smul b κ μ c u x }
    (2 * M)
    fun u ↦ by
      have h := memWeightedLp_one_weightedSchrodinger hb hκ hμ hM u
      change ‖WeightedLp.ofMem (p := 1) hμ (weightedSchrodinger b κ μ u) h.1‖ ≤ 2 * M * ‖u‖
      rw [(WeightedLp.ofMem (p := 1) hμ (weightedSchrodinger b κ μ u) h.1).norm_one_eq_tsum]
      have hle := h.2
      simpa only [WeightedLp.coe_ofMem] using hle

@[simp, grind =]
lemma coe_boundedSchrodingerCLM (hb : IsGraphWeight b) (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    {M : ℝ} (hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M)
    (u : WeightedLp μ hμ 1) (x : X) :
    boundedSchrodingerCLM hb hκ hμ hM u x = weightedSchrodinger b κ μ u x :=
  WeightedLp.coe_ofMem (p := 1) hμ _ _ x

/-- Operator norm bound $\|\mathcal{H}_{b, \kappa, \mu}\|_{\ell^1 \to \ell^1} \le 2 M$ for
$M \ge 0$. -/
theorem norm_boundedSchrodingerCLM_le (hb : IsGraphWeight b) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M) :
    ‖boundedSchrodingerCLM hb hκ hμ hM‖ ≤ 2 * M :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by norm_num) hM0) _

/-- Converse estimate: if $\mathcal{H}_{b, \kappa, \mu}$ is $\ell^1(X, \mu)$-bounded with constant
$C$ on finitely supported functions $C_c(X)$, then $(\deg_b(x) + \kappa(x)) / \mu(x) \le C$ at
every vertex $x \in X$. -/
theorem weightedDegree_add_div_le_of_finsupp_bound (hb : IsGraphWeight b) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {C : ℝ}
    (hC : ∀ φ : X →₀ ℝ, ∃ hmem : MemWeightedLp μ 1 (weightedSchrodinger b κ μ φ),
      ‖WeightedLp.ofMem hμ (weightedSchrodinger b κ μ φ) hmem‖ ≤
        C * ‖WeightedLp.ofFinsupp μ hμ 1 φ‖)
    (x₀ : X) :
    (weightedDegree b x₀ + κ x₀) / μ x₀ ≤ C := by
  let φ : X →₀ ℝ := Finsupp.single x₀ 1
  obtain ⟨hmem, hbound⟩ := hC φ
  have hnorm_φ : ‖WeightedLp.ofFinsupp μ hμ 1 φ‖ = μ x₀ := by
    change ‖WeightedLp.single μ hμ 1 x₀ 1‖ = μ x₀
    simp
  have hval_x₀ : formalSchrodinger b κ φ x₀ = weightedDegree b x₀ + κ x₀ := by
    rw [formalSchrodinger_def, formalLaplacian_eq_deg_mul_sub hb (inFormalDomain_finsupp b φ) x₀]
    have hzero : (∑' y : X, b x₀ y * φ y) = 0 := by
      rw [tsum_eq_sum (s := ∅)]
      · simp
      · intro y _
        by_cases hy : y = x₀
        · subst hy; rw [hb.diag y, zero_mul]
        · rw [show φ y = 0 from Finsupp.single_eq_of_ne hy, mul_zero]
    have hφx₀ : φ x₀ = 1 := Finsupp.single_eq_same
    rw [hzero, hφx₀, mul_one, sub_zero, mul_one]
  have hpt : weightedDegree b x₀ + κ x₀ ≤
      ‖WeightedLp.ofMem hμ (weightedSchrodinger b κ μ φ) hmem‖ := by
    have h1 := (WeightedLp.ofMem hμ (weightedSchrodinger b κ μ φ) hmem).abs_apply_mul_le_norm x₀
    rw [WeightedLp.coe_ofMem, weightedSchrodinger_def, hval_x₀, abs_div,
      abs_of_nonneg (add_nonneg (weightedDegree_nonneg hb x₀) (hκ x₀)), abs_of_pos (hμ x₀),
      div_mul_cancel₀ _ (hμ x₀).ne'] at h1
    exact h1
  rw [div_le_iff₀ (hμ x₀)]
  exact hpt.trans (by rwa [hnorm_φ] at hbound)

/-- **Haeseler–Keller–Lenz–Wojciechowski $\ell^1(X, \mu)$ Boundedness Theorem**: for a locally
summable graph weight $b$, nonnegative potential $\kappa \ge 0$, and strictly positive vertex
measure $\mu > 0$, the function $x \mapsto (\deg_b(x) + \kappa(x)) / \mu(x)$ is bounded above on
$X$ if and only if $\mathcal{H}_{b, \kappa, \mu}$ maps $C_c(X)$ into $\ell^1(X, \mu)$ boundedly
with respect to $\|\cdot\|_{\ell^1(X, \mu)}$. -/
theorem bddAbove_weightedDegree_add_div_iff_exists_bound (hb : IsGraphWeight b)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) :
    BddAbove (Set.range fun x ↦ (weightedDegree b x + κ x) / μ x) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : X →₀ ℝ,
        ∃ hmem : MemWeightedLp μ 1 (weightedSchrodinger b κ μ φ),
          ‖WeightedLp.ofMem hμ (weightedSchrodinger b κ μ φ) hmem‖ ≤
            C * ‖WeightedLp.ofFinsupp μ hμ 1 φ‖ := by
  constructor
  · rintro ⟨M₀, hM₀⟩
    let M : ℝ := max M₀ 0
    have hM0 : 0 ≤ M := le_max_right M₀ 0
    have hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M := fun x ↦
      (hM₀ ⟨x, rfl⟩).trans (le_max_left M₀ 0)
    refine ⟨2 * M, by positivity, fun φ ↦ ?_⟩
    have h := memWeightedLp_one_weightedSchrodinger hb hκ hμ hM (WeightedLp.ofFinsupp μ hμ 1 φ)
    rw [WeightedLp.coeFn_ofFinsupp] at h
    refine ⟨h.1, ?_⟩
    rw [(WeightedLp.ofMem hμ (weightedSchrodinger b κ μ φ) h.1).norm_one_eq_tsum]
    simpa only [WeightedLp.coe_ofMem] using h.2
  · rintro ⟨C, _, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact weightedDegree_add_div_le_of_finsupp_bound hb hκ hμ hC x

/-- Equivalent operator-theoretic characterization: $x \mapsto (\deg_b(x) + \kappa(x)) / \mu(x)$
is bounded above on $X$ if and only if there exists a bounded linear operator
$T : \ell^1(X, \mu) \to \ell^1(X, \mu)$ extending $\mathcal{H}_{b, \kappa, \mu}$ from $C_c(X)$. -/
theorem bddAbove_weightedDegree_add_div_iff_exists_clm (hb : IsGraphWeight b)
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) :
    BddAbove (Set.range fun x ↦ (weightedDegree b x + κ x) / μ x) ↔
      ∃ T : WeightedLp μ hμ 1 →L[ℝ] WeightedLp μ hμ 1,
        ∀ φ : X →₀ ℝ, ⇑(T (WeightedLp.ofFinsupp μ hμ 1 φ)) = weightedSchrodinger b κ μ φ := by
  rw [bddAbove_weightedDegree_add_div_iff_exists_bound hb hκ hμ]
  constructor
  · intro h
    have hbdd := (bddAbove_weightedDegree_add_div_iff_exists_bound hb hκ hμ).mpr h
    rcases hbdd with ⟨M₀, hM₀⟩
    let M : ℝ := max M₀ 0
    have hM : ∀ x, (weightedDegree b x + κ x) / μ x ≤ M := fun x ↦
      (hM₀ ⟨x, rfl⟩).trans (le_max_left M₀ 0)
    refine ⟨boundedSchrodingerCLM hb hκ hμ hM, fun φ ↦ funext fun x ↦ ?_⟩
    rw [coe_boundedSchrodingerCLM, WeightedLp.coeFn_ofFinsupp]
  · rintro ⟨T, hT⟩
    refine ⟨‖T‖, norm_nonneg T, fun φ ↦ ?_⟩
    have hmem : MemWeightedLp μ 1 (weightedSchrodinger b κ μ φ) := by
      rw [← hT φ]
      exact (T (WeightedLp.ofFinsupp μ hμ 1 φ)).coe_memWeightedLp
    refine ⟨hmem, ?_⟩
    have heq : WeightedLp.ofMem hμ (weightedSchrodinger b κ μ φ) hmem =
        T (WeightedLp.ofFinsupp μ hμ 1 φ) := by
      ext x; rw [WeightedLp.coe_ofMem, ← hT φ]
    rw [heq]
    exact T.le_opNorm (WeightedLp.ofFinsupp μ hμ 1 φ)

end BoundedL1

/-! ### Non-Vacuity and Sharpness Witnesses on $\mathbb{N}$ -/

section Witnesses

private def natPathWeight (m n : ℕ) : ℝ :=
  if m + 1 = n ∨ n + 1 = m then 1 else 0

private lemma isGraphWeight_natPathWeight : IsGraphWeight natPathWeight := by
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · dsimp only [natPathWeight]; split_ifs <;> norm_num
  · dsimp only [natPathWeight]; simp only [or_comm]
  · dsimp only [natPathWeight]; simp
  · refine summable_of_ne_finset_zero (s := {m - 1, m + 1}) fun n hn ↦ ?_
    have hnot : ¬ (m + 1 = n ∨ n + 1 = m) := by rintro (h | h) <;> apply hn <;> simp <;> omega
    dsimp only [natPathWeight]; simp [hnot]

/-- Sharpness witness for `toTopOfLowerBound`: on $\mathbb{N}$ with geometric measure
$\mu(n) = 4^{-n}$ ($\inf_n \mu(n) = 0$), the function $u(n) = 2^n$ belongs to
$\ell^1(\mathbb{N}, \mu)$ but does not belong to $\ell^\infty(\mathbb{N}, \mu)$. -/
theorem exists_memWeightedLp_one_not_top_nat :
    ∃ (μ : ℕ → ℝ) (u : ℕ → ℝ), (∀ n, 0 < μ n) ∧ MemWeightedLp μ 1 u ∧ ¬ MemWeightedLp μ ⊤ u := by
  let μ : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n
  let u : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hμ : ∀ n, 0 < μ n := fun n ↦ by positivity
  refine ⟨μ, u, hμ, ?_, ?_⟩
  · rw [memWeightedLp_one_iff hμ]
    refine summable_geometric_two.congr fun n ↦ ?_
    dsimp only [u, μ]
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    norm_num
  · rw [memWeightedLp_top_iff]
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    have hlt : C < (2 : ℝ) ^ n := by
      have h1 : (max C 0 : ℝ) < (n : ℝ) := hn
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      exact (le_max_left C 0).trans_lt (h1.trans h2)
    have hle : |(2 : ℝ) ^ n| ≤ C := hC ⟨n, rfl⟩
    rw [abs_of_nonneg (by positivity)] at hle
    linarith

/-- Positive and negative membership witnesses on $\mathbb{N}$ with unit measure $\mu(n) = 1$:
$u(n) = 2^{-n}$ belongs to both $\ell^1(\mathbb{N}, \mu)$ and $\ell^\infty(\mathbb{N}, \mu)$, while
the constant function $v(n) = 1$ belongs to $\ell^\infty(\mathbb{N}, \mu)$ but not
$\ell^1(\mathbb{N}, \mu)$. -/
theorem exists_memWeightedLp_top_not_one_nat :
    ∃ (μ : ℕ → ℝ) (u v : ℕ → ℝ), (∀ n, 1 ≤ μ n) ∧
      MemWeightedLp μ 1 u ∧ MemWeightedLp μ ⊤ u ∧
      MemWeightedLp μ ⊤ v ∧ ¬ MemWeightedLp μ 1 v := by
  let μ : ℕ → ℝ := fun _ ↦ 1
  have hμ : ∀ n, 0 < μ n := fun _ ↦ zero_lt_one
  refine ⟨μ, fun n ↦ (1 / 2 : ℝ) ^ n, fun _ ↦ 1, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [memWeightedLp_one_iff hμ]
    exact summable_geometric_two.congr fun n ↦ by simp [μ]
  · exact memWeightedLp_of_memWeightedLp_one_of_le hμ zero_lt_one (fun _ ↦ le_rfl) le_top
      ((memWeightedLp_one_iff hμ _).mpr <| summable_geometric_two.congr fun n ↦ by simp [μ])
  · rw [memWeightedLp_top_iff]
    exact ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩
  · rw [memWeightedLp_one_iff hμ]
    intro hs
    have h0 := hs.tendsto_atTop_zero
    simp only [μ, abs_one, mul_one] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Positive witness for `bddAbove_weightedDegree_add_div_iff_exists_clm` on $\mathbb{N}$: the
nearest-neighbor path graph with unit vertex measure $\mu(n) = 1$ has bounded degree ratio and
therefore induces a bounded linear operator on $\ell^1(\mathbb{N}, \mu)$. -/
theorem exists_bddAbove_weightedDegree_div_nat :
    ∃ (b : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n),
      IsGraphWeight b ∧ BddAbove (Set.range fun n ↦ (weightedDegree b n + (0 : ℕ → ℝ) n) / μ n) ∧
      ∃ T : WeightedLp μ hμ 1 →L[ℝ] WeightedLp μ hμ 1,
        ∀ φ : ℕ →₀ ℝ, ⇑(T (WeightedLp.ofFinsupp μ hμ 1 φ)) = weightedSchrodinger b 0 μ φ := by
  let μ : ℕ → ℝ := fun _ ↦ 1
  have hμ : ∀ n, 0 < μ n := fun _ ↦ zero_lt_one
  have hbdd :
      BddAbove (Set.range fun n ↦ (weightedDegree natPathWeight n + (0 : ℕ → ℝ) n) / μ n) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨m, rfl⟩
    simp only [Pi.zero_apply, add_zero, μ, div_one]
    rw [weightedDegree_def, tsum_eq_sum (s := {m - 1, m + 1})]
    · calc ∑ n ∈ ({m - 1, m + 1} : Finset ℕ), natPathWeight m n
          ≤ ∑ _n ∈ ({m - 1, m + 1} : Finset ℕ), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            dsimp only [natPathWeight]; split_ifs <;> norm_num
        _ = (({m - 1, m + 1} : Finset ℕ).card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast Finset.card_le_two
    · intro n hn
      have hnot : ¬ (m + 1 = n ∨ n + 1 = m) := by rintro (h | h) <;> apply hn <;> simp <;> omega
      dsimp only [natPathWeight]; simp [hnot]
  exact ⟨natPathWeight, μ, hμ, isGraphWeight_natPathWeight, hbdd,
    (bddAbove_weightedDegree_add_div_iff_exists_clm isGraphWeight_natPathWeight
      (fun _ ↦ le_rfl) hμ).mp hbdd⟩

/-- Negative witness for `bddAbove_weightedDegree_add_div_iff_exists_clm` on $\mathbb{N}$: the
nearest-neighbor path graph with geometric vertex measure $\mu(n) = 2^{-n}$ has unbounded ratio
$\deg_b(n) / \mu(n) \ge 2^n$ and therefore admits no bounded extension on $\ell^1(\mathbb{N}, \mu)$.
-/
theorem exists_not_bddAbove_weightedDegree_div_nat :
    ∃ (b : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n),
      IsGraphWeight b ∧
      ¬ BddAbove (Set.range fun n ↦ (weightedDegree b n + (0 : ℕ → ℝ) n) / μ n) ∧
      ¬ ∃ T : WeightedLp μ hμ 1 →L[ℝ] WeightedLp μ hμ 1,
          ∀ φ : ℕ →₀ ℝ, ⇑(T (WeightedLp.ofFinsupp μ hμ 1 φ)) = weightedSchrodinger b 0 μ φ := by
  let μ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hμ : ∀ n, 0 < μ n := fun n ↦ by positivity
  have hnot_bdd :
      ¬ BddAbove (Set.range fun n ↦ (weightedDegree natPathWeight n + (0 : ℕ → ℝ) n) / μ n) := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    have hdeg_ge : 1 ≤ weightedDegree natPathWeight n := by
      have h1 : natPathWeight n (n + 1) = 1 := by dsimp only [natPathWeight]; simp
      rw [← h1, weightedDegree_def]
      exact (isGraphWeight_natPathWeight.summable n).le_tsum (n + 1)
        fun k _ ↦ isGraphWeight_natPathWeight.nonneg n k
    have hratio_ge : (2 : ℝ) ^ n ≤ (weightedDegree natPathWeight n + (0 : ℕ → ℝ) n) / μ n := by
      simp only [Pi.zero_apply, add_zero, μ, one_div, inv_pow, div_inv_eq_mul]
      exact le_mul_of_one_le_left (by positivity) hdeg_ge
    have hlt : C < (2 : ℝ) ^ n := by
      have h1 : (max C 0 : ℝ) < (n : ℝ) := hn
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      exact (le_max_left C 0).trans_lt (h1.trans h2)
    linarith [hC ⟨n, rfl⟩]
  exact ⟨natPathWeight, μ, hμ, isGraphWeight_natPathWeight, hnot_bdd, fun hT ↦
    hnot_bdd ((bddAbove_weightedDegree_add_div_iff_exists_clm isGraphWeight_natPathWeight
      (fun _ ↦ le_rfl) hμ).mpr hT)⟩

end Witnesses

end WeightedGraph
