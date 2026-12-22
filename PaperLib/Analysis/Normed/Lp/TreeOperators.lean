module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Tree Difference, Sector-Sum, and Toeplitz Operators on `ℓ^p` Spaces

This module develops operator calculus on an arbitrary rooted tree `(G, o)` (`hG : G.IsTree`)
over `V → ℂ` and canonical Mathlib sequence spaces `lp (fun _ : V ↦ ℂ) p`: backward difference
`∇` (`IsTree.treeNabla`), sector sum `Δ` (`IsTree.treeDelta`), parent shift `φ₋`
(`IsTree.parentShift`), tree derivative `φ' = φ - φ₋` (`IsTree.treeDeriv`), depth-weighted
derivative `φ̂` (`IsTree.weightedTreeDeriv`), sesquilinear `ℓ²` pairing `treePairing`, and tree
Toeplitz operator `T_φ f = Δ(φ · ∇f)` (`IsTree.toeplitzFun`), together with Hölder duality
(`ENNReal.HolderConjugate`), sector/ancestor Fubini double counting, the mutual-inverse theorem
`∇ ∘ Δ = id` and `Δ ∘ ∇ = id` on `ℓ¹`, the uniform summation-by-parts identity
`T_φ f(u) = f(u) φ₋(u) + Δ(f · φ')(u)`, and closed-form coordinate-vector evaluations.

## Main declarations

- `SimpleGraph.IsTree.treeNabla`, `SimpleGraph.IsTree.treeDelta`, `SimpleGraph.IsTree.parentShift`,
  `SimpleGraph.IsTree.treeDeriv`, `SimpleGraph.IsTree.weightedTreeDeriv`, `SimpleGraph.treePairing`,
  `SimpleGraph.IsTree.toeplitzFun`
- `SimpleGraph.memℓp_of_norm_le_mul`, `SimpleGraph.memℓp_of_eq_zero_outside_finset`,
  `SimpleGraph.IsTree.memℓp_weightedTreeDeriv_piSingle`,
  `SimpleGraph.IsTree.memℓp_treeDeriv_piSingle`, `SimpleGraph.IsTree.memℓp_parentShift_infty`,
  `SimpleGraph.IsTree.norm_parentShift_le_norm_infty`,
  `SimpleGraph.memℓp_one_mul_of_holderConjugate`,
  `SimpleGraph.summable_norm_mul_of_holderConjugate`, `SimpleGraph.tsum_norm_mul_le_mul_norm`
- `SimpleGraph.IsTree.summable_sigma_sector_iff`,
  `SimpleGraph.IsTree.tsum_tsum_sector_eq_tsum_weighted`,
  `SimpleGraph.IsTree.memℓp_one_treeDelta_of_weighted`,
  `SimpleGraph.IsTree.tsum_norm_treeDelta_le_weighted`
- `SimpleGraph.IsTree.sigmaChildrenEquivNeRoot`, `SimpleGraph.IsTree.sigmaSectorChildrenEquiv`,
  `SimpleGraph.IsTree.treeDelta_eq_add_sum_children`, `SimpleGraph.IsTree.treeNabla_treeDelta`,
  `SimpleGraph.IsTree.treeDelta_treeNabla`, `SimpleGraph.IsTree.memℓp_one_treeNabla_of_memℓp_one`,
  `SimpleGraph.IsTree.tsum_norm_treeNabla_le`
- `SimpleGraph.IsTree.memℓp_parentShift`, `SimpleGraph.IsTree.memℓp_one_mul_treeNabla`,
  `SimpleGraph.IsTree.toeplitzFun_eq_mul_parentShift_add_treeDelta`,
  `SimpleGraph.IsTree.treeNabla_toeplitzFun_eq`
- `SimpleGraph.IsTree.treeNabla_piSingle_self`, `SimpleGraph.IsTree.treeNabla_piSingle_of_isChild`,
  `SimpleGraph.IsTree.treeNabla_piSingle_of_ne_of_not_isChild`,
  `SimpleGraph.IsTree.toeplitzFun_piSingle_self`,
  `SimpleGraph.IsTree.toeplitzFun_piSingle_of_isAncestor_ne`,
  `SimpleGraph.IsTree.toeplitzFun_piSingle_of_not_isAncestor`,
  `SimpleGraph.toeplitzFun_hasse_int_piSingle_zero`

## References

* Mingmei Huang, Xiaoyan Zhang, Xianfeng Zhao, *Toeplitz operators on $\mathcal L^p$-spaces of a
  tree*, arXiv:2301.08370 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace SimpleGraph

/-! ### Difference, Sector-Sum, Derivative, Pairing, and Toeplitz Operators -/

section TreeNabla

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (o : V)

/-- The backward difference operator `∇f(u) = f(u) - ∑_{v ∈ children(u)} f(v)` on `(G, o)`. -/
noncomputable def IsTree.treeNabla (f : V → ℂ) (u : V) : ℂ :=
  f u - ∑ v ∈ hG.childrenFinset o u, f v

/-- Definitional unfolding of `IsTree.treeNabla` as a function on vertices. -/
theorem IsTree.treeNabla_def (f : V → ℂ) :
    hG.treeNabla o f = fun u ↦ f u - ∑ v ∈ hG.childrenFinset o u, f v := rfl

/-- Pointwise evaluation of `IsTree.treeNabla` at a vertex `u`. -/
@[simp, grind =] theorem IsTree.treeNabla_apply (f : V → ℂ) (u : V) :
    hG.treeNabla o f u = f u - ∑ v ∈ hG.childrenFinset o u, f v := rfl

/-- The backward difference operator vanishes on the zero function. -/
theorem IsTree.treeNabla_zero : hG.treeNabla o 0 = 0 := by funext u; simp

/-- The backward difference operator is additive. -/
theorem IsTree.treeNabla_add (f g : V → ℂ) :
    hG.treeNabla o (f + g) = hG.treeNabla o f + hG.treeNabla o g := by
  funext u; simp only [treeNabla_apply, Pi.add_apply, Finset.sum_add_distrib]; ring

/-- The backward difference operator preserves subtraction. -/
theorem IsTree.treeNabla_sub (f g : V → ℂ) :
    hG.treeNabla o (f - g) = hG.treeNabla o f - hG.treeNabla o g := by
  funext u; simp only [treeNabla_apply, Pi.sub_apply, Finset.sum_sub_distrib]; ring

/-- The backward difference operator preserves negation. -/
theorem IsTree.treeNabla_neg (f : V → ℂ) : hG.treeNabla o (-f) = -hG.treeNabla o f := by
  funext u; simp only [treeNabla_apply, Pi.neg_apply, Finset.sum_neg_distrib]; ring

/-- The backward difference operator is homogeneous with respect to complex scalar
multiplication. -/
theorem IsTree.treeNabla_smul (c : ℂ) (f : V → ℂ) :
    hG.treeNabla o (c • f) = c • hG.treeNabla o f := by
  funext u; simp only [treeNabla_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

end TreeNabla

section TreeDeltaDeriv

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)

/-- The sector-sum operator `Δf(u) = ∑'_{v ∈ sector(u)} f(v)` on a rooted tree `(G, o)`. -/
noncomputable def IsTree.treeDelta (f : V → ℂ) (u : V) : ℂ := ∑' v : hG.sector o u, f v.val

/-- Definitional unfolding of `IsTree.treeDelta` as a function on vertices. -/
theorem IsTree.treeDelta_def (f : V → ℂ) :
    hG.treeDelta o f = fun u ↦ ∑' v : hG.sector o u, f v.val := rfl

/-- Pointwise evaluation of `IsTree.treeDelta` as the `tsum` over `hG.sector o u`. -/
@[simp, grind =] theorem IsTree.treeDelta_apply (f : V → ℂ) (u : V) :
    hG.treeDelta o f u = ∑' v : hG.sector o u, f v.val := rfl

/-- The sector-sum operator vanishes on the zero function. -/
theorem IsTree.treeDelta_zero : hG.treeDelta o 0 = 0 := by funext u; simp

/-- The sector-sum operator is homogeneous with respect to complex scalar multiplication. -/
theorem IsTree.treeDelta_smul (c : ℂ) (f : V → ℂ) :
    hG.treeDelta o (c • f) = c • hG.treeDelta o f := by
  funext u; simp only [treeDelta_apply, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

/-- The sector-sum operator is additive on summable functions. -/
theorem IsTree.treeDelta_add {f g : V → ℂ} (hf : Summable f) (hg : Summable g) :
    hG.treeDelta o (f + g) = hG.treeDelta o f + hG.treeDelta o g := funext fun _ ↦
  (hf.comp_injective Subtype.val_injective).tsum_add (hg.comp_injective Subtype.val_injective)

/-- The sector-sum operator preserves subtraction on summable functions. -/
theorem IsTree.treeDelta_sub {f g : V → ℂ} (hf : Summable f) (hg : Summable g) :
    hG.treeDelta o (f - g) = hG.treeDelta o f - hG.treeDelta o g := funext fun _ ↦
  (hf.comp_injective Subtype.val_injective).tsum_sub (hg.comp_injective Subtype.val_injective)

/-- The parent-shift operator `f₋` on `(G, o)`: `0` at `o` and `f(treeParent o v)` for `v ≠ o`. -/
noncomputable def IsTree.parentShift (f : V → ℂ) (v : V) : ℂ := by
  classical exact if v = o then 0 else f (hG.treeParent o v)

/-- Definitional unfolding of `IsTree.parentShift` as a function on vertices. -/
theorem IsTree.parentShift_def (f : V → ℂ) :
    hG.parentShift o f = fun v ↦ by classical exact if v = o then 0 else f (hG.treeParent o v) :=
  rfl

/-- The parent shift vanishes at the root `o`. -/
@[simp, grind =] theorem IsTree.parentShift_root (f : V → ℂ) :
    hG.parentShift o f o = 0 := by classical simp [IsTree.parentShift]

/-- At any non-root vertex `v ≠ o`, the parent shift evaluates `f` at `hG.treeParent o v`. -/
theorem IsTree.parentShift_of_ne (f : V → ℂ) {v : V} (hv : v ≠ o) :
    hG.parentShift o f v = f (hG.treeParent o v) := by classical simp [IsTree.parentShift, hv]

/-- At a child `c` of `v`, the parent shift evaluates `f` at `v`. -/
theorem IsTree.parentShift_of_isChild {o v c : V} (h : hG.IsChild o v c) (f : V → ℂ) :
    hG.parentShift o f c = f v := by
  rw [hG.parentShift_of_ne o f h.ne_root, hG.isAncestor_treeParent_of_isChild h]

/-- The parent shift vanishes on the zero function. -/
theorem IsTree.parentShift_zero : hG.parentShift o 0 = 0 := by
  funext v; by_cases hv : v = o <;> simp [hv, hG.parentShift_of_ne]

/-- The parent shift is additive. -/
theorem IsTree.parentShift_add (f g : V → ℂ) :
    hG.parentShift o (f + g) = hG.parentShift o f + hG.parentShift o g := by
  funext v; by_cases hv : v = o <;> simp [hv, hG.parentShift_of_ne]

/-- The parent shift preserves subtraction. -/
theorem IsTree.parentShift_sub (f g : V → ℂ) :
    hG.parentShift o (f - g) = hG.parentShift o f - hG.parentShift o g := by
  funext v; by_cases hv : v = o <;> simp [hv, hG.parentShift_of_ne]

/-- The parent shift is homogeneous with respect to complex scalar multiplication. -/
theorem IsTree.parentShift_smul (c : ℂ) (f : V → ℂ) :
    hG.parentShift o (c • f) = c • hG.parentShift o f := by
  funext v; by_cases hv : v = o <;> simp [hv, hG.parentShift_of_ne]

/-- The tree derivative `f'(v) = f(v) - f₋(v)` on `(G, o)`. -/
noncomputable def IsTree.treeDeriv (f : V → ℂ) (v : V) : ℂ := f v - hG.parentShift o f v

/-- Definitional unfolding of `IsTree.treeDeriv` as a function on vertices. -/
theorem IsTree.treeDeriv_def (f : V → ℂ) :
    hG.treeDeriv o f = fun v ↦ f v - hG.parentShift o f v := rfl

/-- Pointwise evaluation `f'(v) = f(v) - f₋(v)` of `IsTree.treeDeriv`. -/
@[simp, grind =] theorem IsTree.treeDeriv_apply (f : V → ℂ) (v : V) :
    hG.treeDeriv o f v = f v - hG.parentShift o f v := rfl

/-- At the root `o`, the tree derivative agrees with `f o`. -/
theorem IsTree.treeDeriv_root (f : V → ℂ) : hG.treeDeriv o f o = f o := by simp

/-- At any non-root vertex `v ≠ o`, `f'(v) = f(v) - f(treeParent o v)`. -/
theorem IsTree.treeDeriv_of_ne (f : V → ℂ) {v : V} (hv : v ≠ o) :
    hG.treeDeriv o f v = f v - f (hG.treeParent o v) := by
  rw [treeDeriv_apply, hG.parentShift_of_ne o f hv]

/-- Decomposition of `f v` as the sum of its parent shift and tree derivative. -/
theorem IsTree.parentShift_add_treeDeriv (f : V → ℂ) (v : V) :
    hG.parentShift o f v + hG.treeDeriv o f v = f v := by simp

/-- The tree derivative vanishes on the zero function. -/
theorem IsTree.treeDeriv_zero : hG.treeDeriv o 0 = 0 := by funext v; simp [hG.parentShift_zero o]

/-- The tree derivative is additive. -/
theorem IsTree.treeDeriv_add (f g : V → ℂ) :
    hG.treeDeriv o (f + g) = hG.treeDeriv o f + hG.treeDeriv o g := by
  funext v; simp only [treeDeriv_apply, Pi.add_apply, hG.parentShift_add o]; ring

/-- The tree derivative preserves subtraction. -/
theorem IsTree.treeDeriv_sub (f g : V → ℂ) :
    hG.treeDeriv o (f - g) = hG.treeDeriv o f - hG.treeDeriv o g := by
  funext v; simp only [treeDeriv_apply, Pi.sub_apply, hG.parentShift_sub o]; ring

/-- The tree derivative is homogeneous with respect to complex scalar multiplication. -/
theorem IsTree.treeDeriv_smul (c : ℂ) (f : V → ℂ) :
    hG.treeDeriv o (c • f) = c • hG.treeDeriv o f := by
  funext v; simp only [treeDeriv_apply, Pi.smul_apply, hG.parentShift_smul o, smul_eq_mul, mul_sub]

/-- The depth-weighted tree derivative `φ̂(v) = (vertexLength o v + 1) · φ'(v)` on `(G, o)`. -/
noncomputable def IsTree.weightedTreeDeriv (f : V → ℂ) (v : V) : ℂ :=
  ((G.vertexLength o v + 1 : ℕ) : ℂ) * hG.treeDeriv o f v

/-- Definitional unfolding of `IsTree.weightedTreeDeriv` as a function on vertices. -/
theorem IsTree.weightedTreeDeriv_def (f : V → ℂ) :
    hG.weightedTreeDeriv o f = fun v ↦ ((G.vertexLength o v + 1 : ℕ) : ℂ) * hG.treeDeriv o f v :=
  rfl

/-- Pointwise evaluation of `IsTree.weightedTreeDeriv` at a vertex `v`. -/
@[simp, grind =] theorem IsTree.weightedTreeDeriv_apply (f : V → ℂ) (v : V) :
    hG.weightedTreeDeriv o f v = ((G.vertexLength o v + 1 : ℕ) : ℂ) * hG.treeDeriv o f v := rfl

/-- The pointwise norm of `treeDeriv` is bounded by that of `weightedTreeDeriv`. -/
theorem IsTree.norm_treeDeriv_le_norm_weightedTreeDeriv (f : V → ℂ) (v : V) :
    ‖hG.treeDeriv o f v‖ ≤ ‖hG.weightedTreeDeriv o f v‖ := by
  rw [weightedTreeDeriv_apply, norm_mul, Complex.norm_natCast]
  have h1 : (1 : ℝ) ≤ (G.vertexLength o v + 1 : ℕ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (hG.treeDeriv o f v))

/-- Membership of `weightedTreeDeriv` in `ℓ^q` implies membership of `treeDeriv` in `ℓ^q`. -/
theorem IsTree.memℓp_treeDeriv_of_weightedTreeDeriv {f : V → ℂ} {q : ℝ≥0∞}
    (hf : Memℓp (hG.weightedTreeDeriv o f) q) : Memℓp (hG.treeDeriv o f) q :=
  hf.mono' (hG.norm_treeDeriv_le_norm_weightedTreeDeriv o f)

end TreeDeltaDeriv

section PairingAndToeplitz

variable {V : Type*}

/-- The sesquilinear pairing `⟨f, g⟩ = ∑'_v f(v) conj(g(v))` on `V → ℂ`. -/
noncomputable def treePairing (f g : V → ℂ) : ℂ := ∑' v : V, f v * starRingEnd ℂ (g v)

/-- Definitional unfolding of `treePairing` as a `tsum` over `V`. -/
theorem treePairing_def (f g : V → ℂ) :
    treePairing f g = ∑' v : V, f v * starRingEnd ℂ (g v) := rfl

/-- The sesquilinear pairing vanishes when its first argument is zero. -/
@[simp] theorem treePairing_zero_left (g : V → ℂ) :
    treePairing (0 : V → ℂ) g = 0 := by simp [treePairing]

/-- The sesquilinear pairing vanishes when its second argument is zero. -/
@[simp] theorem treePairing_zero_right (f : V → ℂ) :
    treePairing f (0 : V → ℂ) = 0 := by simp [treePairing]

/-- The sesquilinear pairing is complex-linear in its first argument. -/
theorem treePairing_smul_left (c : ℂ) (f g : V → ℂ) :
    treePairing (c • f) g = c * treePairing f g := by simp [treePairing, mul_assoc, tsum_mul_left]

/-- On `lp (fun _ : V ↦ ℂ) 2`, `treePairing f g` coincides with Mathlib's `inner ℂ g f`. -/
theorem treePairing_eq_inner (f g : lp (fun _ : V ↦ ℂ) 2) : treePairing f g = inner ℂ g f := by
  rw [treePairing_def, lp.inner_eq_tsum]; congr 1

variable {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (o : V)

/-- The tree Toeplitz operator `T_φ f = Δ(φ · ∇f)` with symbol `φ : V → ℂ` on `(G, o)`. -/
noncomputable def IsTree.toeplitzFun (φ f : V → ℂ) : V → ℂ :=
  hG.treeDelta o (fun v ↦ φ v * hG.treeNabla o f v)

/-- Definitional unfolding of `IsTree.toeplitzFun` in terms of `treeDelta` and `treeNabla`. -/
theorem IsTree.toeplitzFun_def (φ f : V → ℂ) :
    hG.toeplitzFun o φ f = hG.treeDelta o (fun v ↦ φ v * hG.treeNabla o f v) := rfl

/-- Pointwise evaluation of `IsTree.toeplitzFun` as the sector `tsum` of `φ · ∇f`. -/
@[simp, grind =] theorem IsTree.toeplitzFun_apply (φ f : V → ℂ) (u : V) :
    hG.toeplitzFun o φ f u = ∑' v : hG.sector o u, φ v.val * hG.treeNabla o f v.val := rfl

/-- The tree Toeplitz operator with zero symbol vanishes identically. -/
theorem IsTree.toeplitzFun_zero_symbol (f : V → ℂ) : hG.toeplitzFun o 0 f = 0 := by funext u; simp

/-- Every tree Toeplitz operator vanishes on the zero function. -/
theorem IsTree.toeplitzFun_zero_fun (φ : V → ℂ) : hG.toeplitzFun o φ 0 = 0 := by funext u; simp

/-- A tree Toeplitz operator is homogeneous with respect to complex scalar multiplication. -/
theorem IsTree.toeplitzFun_smul_fun (φ : V → ℂ) (c : ℂ) (f : V → ℂ) :
    hG.toeplitzFun o φ (c • f) = c • hG.toeplitzFun o φ f := by
  funext u; simp only [toeplitzFun_apply, hG.treeNabla_smul o, Pi.smul_apply, smul_eq_mul,
    mul_left_comm, tsum_mul_left]

/-- A tree Toeplitz operator is additive whenever `φ · ∇f₁` and `φ · ∇f₂` are summable. -/
theorem IsTree.toeplitzFun_add_fun {φ f₁ f₂ : V → ℂ}
    (h₁ : Summable (fun v ↦ φ v * hG.treeNabla o f₁ v))
    (h₂ : Summable (fun v ↦ φ v * hG.treeNabla o f₂ v)) :
    hG.toeplitzFun o φ (f₁ + f₂) = hG.toeplitzFun o φ f₁ + hG.toeplitzFun o φ f₂ := by
  funext u; simp only [toeplitzFun_apply, hG.treeNabla_add o, Pi.add_apply, mul_add]
  exact (h₁.comp_injective Subtype.val_injective).tsum_add (h₂.comp_injective Subtype.val_injective)

end PairingAndToeplitz

/-! ### Summability, Hölder Duality, and Sector Double Counting -/

section LpHelpers

variable {V : Type*}

/-- If `‖f v‖ ≤ C * ‖g v‖` pointwise and `g ∈ ℓ^q`, then `f ∈ ℓ^q`. -/
theorem memℓp_of_norm_le_mul {f g : V → ℂ} {q : ℝ≥0∞} {C : ℝ}
    (hg : Memℓp g q) (hle : ∀ v, ‖f v‖ ≤ C * ‖g v‖) : Memℓp f q :=
  (hg.norm.const_mul C).mono hle

/-- Any function vanishing outside a finite set belongs to `ℓ^q` for every `q : ℝ≥0∞`. -/
theorem memℓp_of_eq_zero_outside_finset {f : V → ℂ} {q : ℝ≥0∞} (s : Finset V)
    (hs : ∀ v, v ∉ s → f v = 0) : Memℓp f q :=
  (memℓp_zero (s.finite_toSet.subset fun v hv ↦ by
    by_contra hvs; exact hv (hs v hvs))).of_exponent_ge bot_le

/-- Hölder product membership: if `p, q` are conjugate, `f ∈ ℓ^p`, `g ∈ ℓ^q`, then `f · g ∈ ℓ¹`. -/
theorem memℓp_one_mul_of_holderConjugate {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f g : V → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) : Memℓp (fun v ↦ f v * g v) 1 := by
  simpa [ContinuousLinearMap.mul_apply'] using hf.holder 1 hg
    (fun _ ↦ ContinuousLinearMap.mul ℂ ℂ)
    (fun _ ↦ ContinuousLinearMap.opNorm_mul_le (𝕜 := ℂ) (R := ℂ))

/-- Under `ENNReal.HolderConjugate p q`, `‖f v * g v‖` is summable for `f ∈ ℓ^p` and `g ∈ ℓ^q`. -/
theorem summable_norm_mul_of_holderConjugate {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f g : V → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) : Summable (fun v ↦ ‖f v * g v‖) := by
  simpa using (memℓp_one_mul_of_holderConjugate hf hg).summable (by simp)

/-- Hölder's inequality in `tsum` form on `lp (fun _ : V ↦ ℂ) p` and `lp (fun _ : V ↦ ℂ) q` for
arbitrary conjugate exponents `ENNReal.HolderConjugate p q`. -/
theorem tsum_norm_mul_le_mul_norm {p q : ℝ≥0∞} [p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f : lp (fun _ : V ↦ ℂ) p) (g : lp (fun _ : V ↦ ℂ) q) :
    ∑' v : V, ‖f v * g v‖ ≤ ‖f‖ * ‖g‖ := by
  let B := lp.holderL (p := p) (q := q) 1
    (fun _ : V ↦ ContinuousLinearMap.mul ℂ ℂ) (K := 1) (fun _ ↦ by simp)
  have htsum : ∑' v : V, ‖f v * g v‖ = ‖B f g‖ := by
    simpa [B, lp.holderL, ContinuousLinearMap.mul_apply'] using (lp.hasSum_norm_one (B f g)).tsum_eq
  rw [htsum]
  calc ‖B f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := B.le_opNorm₂ f g
    _ ≤ ((1 : ℝ≥0) : ℝ) * ‖f‖ * ‖g‖ := by
        gcongr; exact lp.norm_holderL_le (p := p) (q := q) 1 _ _
    _ = ‖f‖ * ‖g‖ := by simp

end LpHelpers

section TreeSummability

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)

/-- The weighted tree derivative of `Pi.single ξ (1 : ℂ)` lies in `ℓ^q` for every `q : ℝ≥0∞`. -/
theorem IsTree.memℓp_weightedTreeDeriv_piSingle [G.LocallyFinite] (o ξ : V) (q : ℝ≥0∞)
    [DecidableEq V] : Memℓp (hG.weightedTreeDeriv o (Pi.single ξ (1 : ℂ))) q := by
  refine memℓp_of_eq_zero_outside_finset (insert ξ (hG.childrenFinset o ξ)) fun v hv ↦ ?_
  simp only [Finset.mem_insert, IsTree.mem_childrenFinset_iff, not_or] at hv
  rw [weightedTreeDeriv_apply, treeDeriv_apply, Pi.single_eq_of_ne hv.1, zero_sub]
  have hshift : hG.parentShift o (Pi.single ξ (1 : ℂ)) v = 0 := by
    by_cases hvo : v = o
    · rw [hvo]; exact hG.parentShift_root o _
    · rw [hG.parentShift_of_ne o _ hvo]
      exact Pi.single_eq_of_ne (M := fun _ : V ↦ ℂ)
        (fun hp ↦ hv.2 ((hG.treeParent_eq_iff hvo).mp hp)) (1 : ℂ)
  simp [hshift]

/-- The tree derivative of `Pi.single ξ (1 : ℂ)` lies in `ℓ^q` for every `q : ℝ≥0∞`. -/
theorem IsTree.memℓp_treeDeriv_piSingle [G.LocallyFinite] (o ξ : V) (q : ℝ≥0∞) [DecidableEq V] :
    Memℓp (hG.treeDeriv o (Pi.single ξ (1 : ℂ))) q :=
  hG.memℓp_treeDeriv_of_weightedTreeDeriv o (hG.memℓp_weightedTreeDeriv_piSingle o ξ q)

/-- The parent shift preserves `ℓ^∞`. -/
theorem IsTree.memℓp_parentShift_infty (o : V) {φ : V → ℂ} (hφ : Memℓp φ ⊤) :
    Memℓp (hG.parentShift o φ) ⊤ := by
  obtain ⟨C, hC⟩ := hφ.bddAbove
  refine memℓp_infty ⟨max 0 C, fun _ ⟨v, hv⟩ ↦ ?_⟩
  subst hv; dsimp only; by_cases hvo : v = o
  · rw [hvo]; simp
  · rw [hG.parentShift_of_ne o φ hvo]; exact (hC ⟨hG.treeParent o v, rfl⟩).trans (le_max_right 0 C)

/-- The parent shift is a contraction on `ℓ^∞`. -/
theorem IsTree.norm_parentShift_le_norm_infty (o : V) (φ : lp (fun _ : V ↦ ℂ) ⊤) :
    ‖(⟨hG.parentShift o φ, hG.memℓp_parentShift_infty o (lp.memℓp φ)⟩ :
      lp (fun _ : V ↦ ℂ) ⊤)‖ ≤ ‖φ‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg φ) fun v ↦ ?_
  change ‖hG.parentShift o φ v‖ ≤ ‖φ‖
  by_cases hv : v = o
  · rw [hv]; simp
  · rw [hG.parentShift_of_ne o φ hv]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero φ _

private noncomputable def IsTree.ancestorSubtypeEquivFinset [DecidableEq V] (o u : V) :
    {v : V // hG.IsAncestor o v u} ≃ hG.ancestorFinset o u :=
  ⟨fun v ↦ ⟨v.val, hG.mem_ancestorFinset_iff.mpr v.property⟩,
    fun v ↦ ⟨v.val, hG.mem_ancestorFinset_iff.mp v.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem IsTree.tsum_const_ancestor (o u : V) (c : ℝ) :
    (∑' _ : {v : V // hG.IsAncestor o v u}, c) = ((G.vertexLength o u + 1 : ℕ) : ℝ) * c := by
  classical
  rw [(hG.ancestorSubtypeEquivFinset o u).tsum_eq (fun _ ↦ c), tsum_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, hG.card_ancestorFinset o u, nsmul_eq_mul]

private theorem IsTree.finite_ancestorSubtype (o u : V) : Finite {v : V // hG.IsAncestor o v u} :=
  by classical exact Finite.of_equiv _ (hG.ancestorSubtypeEquivFinset o u).symm

/-- Double-counting summability criterion: a nonnegative `a : V → ℝ` is summable over
`Σ v, sector o v` iff `(vertexLength o u + 1) * a u` is summable over `V`. -/
theorem IsTree.summable_sigma_sector_iff (o : V) {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) :
    Summable (fun x : Σ v : V, hG.sector o v ↦ a x.2.val) ↔
      Summable (fun u : V ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ) * a u) := by
  have heq : Summable (fun x : Σ v : V, hG.sector o v ↦ a x.2.val) ↔
      Summable (fun q : Σ u : V, {v : V // hG.IsAncestor o v u} ↦ a q.1) := by
    simpa [Function.comp_def] using (hG.sigmaSectorEquivSigmaAncestor o).summable_iff
      (f := fun q : Σ u : V, {v : V // hG.IsAncestor o v u} ↦ a q.1)
  rw [heq, summable_sigma_of_nonneg (fun q ↦ ha q.1)]
  refine ⟨fun ⟨_, hsum⟩ ↦ by simpa [hG.tsum_const_ancestor o] using hsum, fun hsum ↦ ⟨fun u ↦ ?_,
    by simpa [hG.tsum_const_ancestor o] using hsum⟩⟩
  have := hG.finite_ancestorSubtype o u; exact Summable.of_finite

/-- Sector/ancestor Fubini identity for nonnegative functions on a rooted tree:
`∑'_v ∑'_{u ∈ sector o v} a u = ∑'_u (vertexLength o u + 1) * a u`. -/
theorem IsTree.tsum_tsum_sector_eq_tsum_weighted (o : V) {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    (hsum : Summable (fun u : V ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ) * a u)) :
    (∑' v : V, ∑' u : hG.sector o v, a u.val) =
      ∑' u : V, ((G.vertexLength o u + 1 : ℕ) : ℝ) * a u := by
  have hσ := (hG.summable_sigma_sector_iff o ha).mpr hsum
  have hσ' : Summable (fun q : Σ u : V, {v : V // hG.IsAncestor o v u} ↦ a q.1) := by
    simpa [Function.comp_def] using ((hG.sigmaSectorEquivSigmaAncestor o).summable_iff
      (f := fun q : Σ u : V, {v : V // hG.IsAncestor o v u} ↦ a q.1)).mp hσ
  calc (∑' v : V, ∑' u : hG.sector o v, a u.val)
      = ∑' x : Σ v : V, hG.sector o v, a x.2.val :=
        (hσ.tsum_sigma' fun v ↦ hσ.comp_injective (sigma_mk_injective (i := v))).symm
    _ = ∑' q : Σ u : V, {v : V // hG.IsAncestor o v u}, a q.1 :=
        (hG.sigmaSectorEquivSigmaAncestor o).tsum_eq (fun q ↦ a q.1)
    _ = ∑' u : V, ∑' _ : {v : V // hG.IsAncestor o v u}, a u :=
        hσ'.tsum_sigma' fun u ↦ by have := hG.finite_ancestorSubtype o u; exact Summable.of_finite
    _ = ∑' u : V, ((G.vertexLength o u + 1 : ℕ) : ℝ) * a u := by simp_rw [hG.tsum_const_ancestor o]

private theorem IsTree.summable_norm_treeDelta_and_outer (o : V) {a : V → ℂ}
    (hsum : Summable (fun u : V ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ) * ‖a u‖)) :
    Summable (fun v : V ↦ ‖hG.treeDelta o a v‖) ∧
      Summable (fun v : V ↦ ∑' u : hG.sector o v, ‖a u.val‖) ∧
      ∀ v : V, ‖hG.treeDelta o a v‖ ≤ ∑' u : hG.sector o v, ‖a u.val‖ := by
  have hσ := (hG.summable_sigma_sector_iff o fun _ ↦ norm_nonneg _).mpr hsum
  have houter := (summable_sigma_of_nonneg (fun x : Σ v : V, hG.sector o v ↦
    norm_nonneg (a x.2.val))).mp hσ |>.2
  have hle : ∀ v : V, ‖hG.treeDelta o a v‖ ≤ ∑' u : hG.sector o v, ‖a u.val‖ := fun v ↦
    norm_tsum_le_tsum_norm (hσ.comp_injective (sigma_mk_injective (i := v)))
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle houter, houter, hle⟩

/-- If `(vertexLength o u + 1) * ‖a u‖` is summable, then `Δa ∈ ℓ¹`. -/
theorem IsTree.memℓp_one_treeDelta_of_weighted (o : V) {a : V → ℂ}
    (hsum : Summable (fun u : V ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ) * ‖a u‖)) :
    Memℓp (hG.treeDelta o a) 1 :=
  memℓp_gen (by simpa using (hG.summable_norm_treeDelta_and_outer o hsum).1)

/-- Quantitative `ℓ¹` bound for `Δa` via the depth-weighted norm sum. -/
theorem IsTree.tsum_norm_treeDelta_le_weighted (o : V) {a : V → ℂ}
    (hsum : Summable (fun u : V ↦ ((G.vertexLength o u + 1 : ℕ) : ℝ) * ‖a u‖)) :
    (∑' v : V, ‖hG.treeDelta o a v‖) ≤
      ∑' u : V, ((G.vertexLength o u + 1 : ℕ) : ℝ) * ‖a u‖ := by
  obtain ⟨hdom, houter, hle⟩ := hG.summable_norm_treeDelta_and_outer o hsum
  exact (hdom.tsum_le_tsum hle houter).trans_eq
    (hG.tsum_tsum_sector_eq_tsum_weighted o (fun _ ↦ norm_nonneg _) hsum)

end TreeSummability

/-! ### Mutual Inverses `Δ` and `∇` on `ℓ¹` -/

section NablaDeltaInverse

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)

/-- Canonical bijection between parent-child pairs `(v, c)` and non-root vertices `w ≠ o`. -/
noncomputable def IsTree.sigmaChildrenEquivNeRoot (o : V) :
    (Σ v : V, hG.children o v) ≃ {w : V // w ≠ o} where
  toFun p := ⟨p.2.val, (hG.mem_children_iff.mp p.2.property).ne_root⟩
  invFun w := ⟨hG.treeParent o w.val, ⟨w.val, hG.mem_children_iff.mpr
      (hG.isChild_treeParent w.property)⟩⟩
  left_inv p := by
    rcases p with ⟨v, c, hvc⟩
    have hp := hG.isAncestor_treeParent_of_isChild (hG.mem_children_iff.mp hvc)
    refine Sigma.ext hp ?_
    exact (Subtype.heq_iff_coe_eq fun y ↦ by dsimp only; rw [hp]).mpr rfl
  right_inv _ := Subtype.ext rfl

/-- Forward evaluation of `IsTree.sigmaChildrenEquivNeRoot` on the underlying vertex. -/
@[simp] theorem IsTree.sigmaChildrenEquivNeRoot_apply_val (o : V)
    (p : Σ v : V, hG.children o v) : (hG.sigmaChildrenEquivNeRoot o p).val = p.2.val := rfl

/-- Inverse evaluation of `IsTree.sigmaChildrenEquivNeRoot` on the child vertex. -/
@[simp] theorem IsTree.sigmaChildrenEquivNeRoot_symm_snd_val (o : V)
    (w : {w : V // w ≠ o}) : ((hG.sigmaChildrenEquivNeRoot o).symm w).2.val = w.val := rfl

/-- Canonical bijection between pairs `(v, c)` with `v ∈ sector o u`, `c ∈ children o v` and
strict descendants `{w : V // w ∈ sector o u ∧ w ≠ u}`. -/
noncomputable def IsTree.sigmaSectorChildrenEquiv (o u : V) :
    (Σ v : hG.sector o u, hG.children o v.val) ≃ {w : V // w ∈ hG.sector o u ∧ w ≠ u} where
  toFun p :=
    let hvc := hG.mem_children_iff.mp p.2.property
    ⟨p.2.val, hG.isAncestor_trans p.1.property hvc.isAncestor, fun h ↦ hvc.ne
      ((hG.isAncestor_antisymm p.1.property (by simpa [h] using hvc.isAncestor)).symm.trans h.symm)⟩
  invFun w :=
    have hwo : w.val ≠ o := fun h ↦
      w.property.2 (h.trans (hG.isAncestor_root_iff.mp (by simpa [h] using w.property.1)).symm)
    have hpar : hG.treeParent o w.val ∈ hG.sector o u :=
      ((hG.isAncestor_iff_eq_or_isAncestor_treeParent hwo).mp w.property.1).resolve_left
          w.property.2.symm
    ⟨⟨hG.treeParent o w.val, hpar⟩, ⟨w.val, hG.mem_children_iff.mpr (hG.isChild_treeParent hwo)⟩⟩
  left_inv p := by
    rcases p with ⟨⟨v, hv⟩, c, hvc⟩
    have hp := hG.isAncestor_treeParent_of_isChild (hG.mem_children_iff.mp hvc)
    refine Sigma.ext (Subtype.ext hp) ?_
    exact (Subtype.heq_iff_coe_eq fun y ↦ by dsimp only; rw [hp]).mpr rfl
  right_inv _ := Subtype.ext rfl

/-- Forward evaluation of `IsTree.sigmaSectorChildrenEquiv` on the underlying vertex. -/
@[simp] theorem IsTree.sigmaSectorChildrenEquiv_apply_val (o u : V)
    (p : Σ v : hG.sector o u, hG.children o v.val) : (hG.sigmaSectorChildrenEquiv o u p).val =
        p.2.val :=
  rfl

/-- Inverse evaluation of `IsTree.sigmaSectorChildrenEquiv` on the child vertex. -/
@[simp] theorem IsTree.sigmaSectorChildrenEquiv_symm_snd_val (o u : V)
    (w : {w : V // w ∈ hG.sector o u ∧ w ≠ u}) :
    ((hG.sigmaSectorChildrenEquiv o u).symm w).2.val = w.val := rfl

private theorem IsTree.tsum_sector_eq_add_strict (o u : V) {g : V → ℂ} (hg : Summable g) :
    (∑' v : hG.sector o u, g v.val) =
      g u + ∑' v : {v : V // v ∈ hG.sector o u ∧ v ≠ u}, g v.val := by
  classical
  have hsub : Summable (fun v : hG.sector o u ↦ g v.val) := hg.comp_injective Subtype.val_injective
  rw [hsub.tsum_eq_add_tsum_ite ⟨u, hG.self_mem_sector o u⟩]; congr 1
  let ι : {v : V // v ∈ hG.sector o u ∧ v ≠ u} → hG.sector o u := fun v ↦ ⟨v.val, v.property.1⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (·.val) h)
  rw [← hι.tsum_eq (f := fun v : hG.sector o u ↦
      if v = ⟨u, hG.self_mem_sector o u⟩ then 0 else g v.val)]
  · exact tsum_congr fun v ↦ by simp [ι, Subtype.ext_iff, v.property.2]
  · refine fun x hx ↦ ⟨⟨x.val, x.property, fun hxu ↦ ?_⟩, rfl⟩
    simp [Function.mem_support, show x = ⟨u, hG.self_mem_sector o u⟩ from Subtype.ext hxu] at hx
variable [G.LocallyFinite]
private theorem IsTree.tsum_children_eq_sum_childrenFinset (o u : V) {E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] (g : V → E) :
    (∑' c : hG.children o u, g c.val) = ∑ c ∈ hG.childrenFinset o u, g c := by
  let e : hG.children o u ≃ hG.childrenFinset o u :=
    ⟨fun c ↦ ⟨c.val, hG.mem_childrenFinset_iff.mpr c.property⟩,
      fun c ↦ ⟨c.val, hG.mem_childrenFinset_iff.mp c.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.symm.tsum_eq (fun c ↦ g c.val), tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (hG.childrenFinset o u) g

private theorem IsTree.summable_and_tsum_sum_children_le (o : V) {a : V → ℝ}
    (ha : ∀ v, 0 ≤ a v) (hsum : Summable a) :
    Summable (fun v : V ↦ ∑ c ∈ hG.childrenFinset o v, a c) ∧
      (∑' v : V, ∑ c ∈ hG.childrenFinset o v, a c) ≤ ∑' w : V, a w := by
  have hne : Summable (fun w : {w : V // w ≠ o} ↦ a w.val) :=
    hsum.comp_injective Subtype.val_injective
  have hσ : Summable (fun p : Σ v : V, hG.children o v ↦ a p.2.val) := by
    simpa [Function.comp_def] using ((hG.sigmaChildrenEquivNeRoot o).summable_iff
      (f := fun w : {w : V // w ≠ o} ↦ a w.val)).mpr hne
  refine ⟨by simpa [hG.tsum_children_eq_sum_childrenFinset o] using
    (summable_sigma_of_nonneg (fun p : Σ v : V, hG.children o v ↦ ha p.2.val)).mp hσ |>.2, ?_⟩
  calc (∑' v : V, ∑ c ∈ hG.childrenFinset o v, a c)
      = ∑' v : V, ∑' c : hG.children o v, a c.val := by
        simp_rw [hG.tsum_children_eq_sum_childrenFinset o]
    _ = ∑' p : Σ v : V, hG.children o v, a p.2.val :=
        (hσ.tsum_sigma' fun v ↦ hσ.comp_injective (sigma_mk_injective (i := v))).symm
    _ = ∑' w : {w : V // w ≠ o}, a w.val :=
        (hG.sigmaChildrenEquivNeRoot o).tsum_eq (fun w ↦ a w.val)
    _ ≤ ∑' w : V, a w := hne.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ ↦ ha _) (fun _ ↦ le_rfl) hsum

private theorem IsTree.summable_and_tsum_sector_sum_children (o u : V) {g : V → ℂ}
    (hg : Summable (fun v ↦ ‖g v‖)) :
    Summable (fun v : hG.sector o u ↦ ∑ c ∈ hG.childrenFinset o v.val, g c) ∧
      (∑' v : hG.sector o u, ∑ c ∈ hG.childrenFinset o v.val, g c) =
        ∑' w : {w : V // w ∈ hG.sector o u ∧ w ≠ u}, g w.val := by
  have hσ_norm : Summable (fun p : Σ v : hG.sector o u, hG.children o v.val ↦ ‖g p.2.val‖) := by
    simpa [Function.comp_def] using ((hG.sigmaSectorChildrenEquiv o u).summable_iff
      (f := fun w : {w : V // w ∈ hG.sector o u ∧ w ≠ u} ↦ ‖g w.val‖)).mpr
      (hg.comp_injective Subtype.val_injective)
  have hσ : Summable (fun p : Σ v : hG.sector o u, hG.children o v.val ↦ g p.2.val) :=
      hσ_norm.of_norm
  have houter : Summable (fun v : hG.sector o u ↦ ∑' c : hG.children o v.val, g c.val) :=
    Summable.of_norm_bounded ((summable_sigma_of_nonneg (fun p : Σ v : hG.sector o u,
      hG.children o v.val ↦ norm_nonneg (g p.2.val))).mp hσ_norm |>.2) fun v ↦
        norm_tsum_le_tsum_norm (hσ_norm.comp_injective (sigma_mk_injective (i := v)))
  have htsum : (∑' v : hG.sector o u, ∑' c : hG.children o v.val, g c.val) =
      ∑' w : {w : V // w ∈ hG.sector o u ∧ w ≠ u}, g w.val := by
    rw [← hσ.tsum_sigma' fun v ↦ hσ.comp_injective (sigma_mk_injective (i := v))]
    exact (hG.sigmaSectorChildrenEquiv o u).tsum_eq (fun w ↦ g w.val)
  simpa only [hG.tsum_children_eq_sum_childrenFinset o] using And.intro houter htsum

/-- Sector-telescoping identity: for `h ∈ ℓ¹`, the sector sum at `u` splits as `h u` plus the sum
of the sector sums over the children of `u`. -/
theorem IsTree.treeDelta_eq_add_sum_children {o : V} {h : V → ℂ} (hh : Memℓp h 1) (u : V) :
    hG.treeDelta o h u = h u + ∑ c ∈ hG.childrenFinset o u, hG.treeDelta o h c := by
  have hh_norm : Summable (fun v ↦ ‖h v‖) := by simpa using hh.summable (by simp)
  rw [treeDelta_apply, hG.tsum_sector_eq_add_strict o u hh.summable_of_one]
  congr 1
  have hσ_norm : Summable (fun p : Σ c : hG.children o u, hG.sector o c.val ↦ ‖h p.2.val‖) := by
    simpa [Function.comp_def] using ((hG.sigmaChildrenSectorEquiv o u).summable_iff
      (f := fun v : {v : V // v ∈ hG.sector o u ∧ v ≠ u} ↦ ‖h v.val‖)).mpr
      (hh_norm.comp_injective Subtype.val_injective)
  have hσ : Summable (fun p : Σ c : hG.children o u, hG.sector o c.val ↦ h p.2.val) :=
      hσ_norm.of_norm
  calc (∑' v : {v : V // v ∈ hG.sector o u ∧ v ≠ u}, h v.val)
      = ∑' p : Σ c : hG.children o u, hG.sector o c.val, h p.2.val :=
        ((hG.sigmaChildrenSectorEquiv o u).tsum_eq (fun v ↦ h v.val)).symm
    _ = ∑' c : hG.children o u, ∑' w : hG.sector o c.val, h w.val :=
        hσ.tsum_sigma' fun c ↦ hσ.comp_injective (sigma_mk_injective (i := c))
    _ = ∑ c ∈ hG.childrenFinset o u, hG.treeDelta o h c :=
        hG.tsum_children_eq_sum_childrenFinset o u (hG.treeDelta o h)

/-- Left inverse identity on `ℓ¹`: `∇(Δh) = h` for every `h ∈ ℓ¹`. -/
theorem IsTree.treeNabla_treeDelta {o : V} {h : V → ℂ} (hh : Memℓp h 1) :
    hG.treeNabla o (hG.treeDelta o h) = h := by
  funext u; rw [treeNabla_apply, hG.treeDelta_eq_add_sum_children hh u, add_sub_cancel_right]

/-- Right inverse identity on `ℓ¹`: `Δ(∇f) = f` for every `f ∈ ℓ¹`. -/
theorem IsTree.treeDelta_treeNabla {o : V} {f : V → ℂ} (hf : Memℓp f 1) :
    hG.treeDelta o (hG.treeNabla o f) = f := by
  have hf_norm : Summable (fun v ↦ ‖f v‖) := by simpa using hf.summable (by simp)
  have hf_sum : Summable f := hf.summable_of_one
  funext u
  obtain ⟨hchild_sum, hchild_eq⟩ := hG.summable_and_tsum_sector_sum_children o u hf_norm
  have hf_sec : Summable (fun v : hG.sector o u ↦ f v.val) :=
    hf_sum.comp_injective Subtype.val_injective
  rw [treeDelta_apply]; simp only [treeNabla_apply]
  rw [hf_sec.tsum_sub hchild_sum, hG.tsum_sector_eq_add_strict o u hf_sum, hchild_eq,
    add_sub_cancel_right]

private theorem IsTree.norm_treeNabla_le (o : V) (f : V → ℂ) (v : V) :
    ‖hG.treeNabla o f v‖ ≤ ‖f v‖ + ∑ c ∈ hG.childrenFinset o v, ‖f c‖ := by
  rw [treeNabla_apply]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

/-- `∇` maps `ℓ¹` into `ℓ¹`. -/
theorem IsTree.memℓp_one_treeNabla_of_memℓp_one {o : V} {f : V → ℂ} (hf : Memℓp f 1) :
    Memℓp (hG.treeNabla o f) 1 := by
  have hf_norm : Summable (fun v ↦ ‖f v‖) := by simpa using hf.summable (by simp)
  have hchild := (hG.summable_and_tsum_sum_children_le o (fun _ ↦ norm_nonneg _) hf_norm).1
  have hdom := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hG.norm_treeNabla_le o f)
    (hf_norm.add hchild)
  exact memℓp_gen (by simpa using hdom)

/-- `ℓ¹` operator-norm bound for `∇`: `∑'_v ‖∇f(v)‖ ≤ 2 ∑'_v ‖f(v)‖`. -/
theorem IsTree.tsum_norm_treeNabla_le {o : V} {f : V → ℂ} (hf : Memℓp f 1) :
    (∑' v : V, ‖hG.treeNabla o f v‖) ≤ 2 * ∑' v : V, ‖f v‖ := by
  have hf_norm : Summable (fun v ↦ ‖f v‖) := by simpa using hf.summable (by simp)
  obtain ⟨hchild, hchild_le⟩ :=
    hG.summable_and_tsum_sum_children_le o (fun _ ↦ norm_nonneg _) hf_norm
  have hnab : Summable (fun v ↦ ‖hG.treeNabla o f v‖) := by
    simpa using (hG.memℓp_one_treeNabla_of_memℓp_one hf).summable (by simp)
  calc (∑' v : V, ‖hG.treeNabla o f v‖)
      ≤ ∑' v : V, (‖f v‖ + ∑ c ∈ hG.childrenFinset o v, ‖f c‖) :=
        hnab.tsum_le_tsum (hG.norm_treeNabla_le o f) (hf_norm.add hchild)
    _ = (∑' v : V, ‖f v‖) + ∑' v : V, ∑ c ∈ hG.childrenFinset o v, ‖f c‖ := hf_norm.tsum_add hchild
    _ ≤ (∑' v : V, ‖f v‖) + ∑' v : V, ‖f v‖ := add_le_add le_rfl hchild_le
    _ = 2 * ∑' v : V, ‖f v‖ := (two_mul _).symm

end NablaDeltaInverse

/-! ### Summation-by-Parts Formula for Tree Toeplitz Operators -/

section ToeplitzRepresentation

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)

/-- If `φ` and `φ'` belong to `ℓ^q`, then the parent shift `φ₋ = φ - φ'` belongs to `ℓ^q`. -/
theorem IsTree.memℓp_parentShift (o : V) {q : ℝ≥0∞} {φ : V → ℂ}
    (hφ : Memℓp φ q) (hφ' : Memℓp (hG.treeDeriv o φ) q) : Memℓp (hG.parentShift o φ) q := by
  rw [show hG.parentShift o φ = φ - hG.treeDeriv o φ by funext v; simp]; exact hφ.sub hφ'

variable [G.LocallyFinite]

/-- Rewriting `φ(v) · ∇f(v)` in terms of `φ(v) f(v)` and child values `φ₋(c) f(c)`. -/
theorem IsTree.mul_treeNabla_eq (o : V) (φ f : V → ℂ) (v : V) :
    φ v * hG.treeNabla o f v =
      φ v * f v - ∑ c ∈ hG.childrenFinset o v, hG.parentShift o φ c * f c := by
  rw [treeNabla_apply, mul_sub, Finset.mul_sum]
  exact congrArg (φ v * f v - ·) <| Finset.sum_congr rfl fun c hc ↦ by
    rw [hG.parentShift_of_isChild (hG.mem_childrenFinset_iff.mp hc) φ]

/-- For conjugate exponents `ENNReal.HolderConjugate p q`, if `φ, φ' ∈ ℓ^q` and `f ∈ ℓ^p`, then
`φ · ∇f ∈ ℓ¹`. -/
theorem IsTree.memℓp_one_mul_treeNabla {o : V} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {φ f : V → ℂ} (hφ : Memℓp φ q) (hφ' : Memℓp (hG.treeDeriv o φ) q) (hf : Memℓp f p) :
    Memℓp (fun v ↦ φ v * hG.treeNabla o f v) 1 := by
  have h1 := summable_norm_mul_of_holderConjugate hφ hf
  have h2 := (hG.summable_and_tsum_sum_children_le o (fun _ ↦ norm_nonneg _)
    (summable_norm_mul_of_holderConjugate (hG.memℓp_parentShift o hφ hφ') hf)).1
  have hdom : Summable (fun v ↦ ‖φ v * hG.treeNabla o f v‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ by
      rw [hG.mul_treeNabla_eq o φ f v]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) (h1.add h2)
  exact memℓp_gen (by simpa using hdom)

/-- Summation-by-parts representation of the tree Toeplitz operator: for any conjugate exponents
`ENNReal.HolderConjugate p q`, `φ, φ' ∈ ℓ^q`, and `f ∈ ℓ^p`,
`T_φ f(u) = f(u) φ₋(u) + Δ(f · φ')(u)` at every vertex `u`. -/
theorem IsTree.toeplitzFun_eq_mul_parentShift_add_treeDelta {o : V} {p q : ℝ≥0∞}
    [p.HolderConjugate q] {φ f : V → ℂ} (hφ : Memℓp φ q)
    (hφ' : Memℓp (hG.treeDeriv o φ) q) (hf : Memℓp f p) (u : V) :
    hG.toeplitzFun o φ f u =
      f u * hG.parentShift o φ u + hG.treeDelta o (fun v ↦ f v * hG.treeDeriv o φ v) u := by
  let a : V → ℂ := fun v ↦ φ v * f v
  let b : V → ℂ := fun v ↦ hG.parentShift o φ v * f v
  have ha : Summable a := (summable_norm_mul_of_holderConjugate hφ hf).of_norm
  have hb_norm : Summable (fun v ↦ ‖b v‖) :=
    summable_norm_mul_of_holderConjugate (hG.memℓp_parentShift o hφ hφ') hf
  have hb : Summable b := hb_norm.of_norm
  have hab : ∀ v, a v - b v = f v * hG.treeDeriv o φ v := fun v ↦ by
    simp only [a, b, treeDeriv_apply]; ring
  obtain ⟨hchild_sum, hchild_eq⟩ := hG.summable_and_tsum_sector_sum_children o u hb_norm
  have ha_sec : Summable (fun v : hG.sector o u ↦ a v.val) :=
      ha.comp_injective Subtype.val_injective
  have ha_str : Summable (fun w : {w : V // w ∈ hG.sector o u ∧ w ≠ u} ↦ a w.val) :=
    ha.comp_injective Subtype.val_injective
  have hb_str : Summable (fun w : {w : V // w ∈ hG.sector o u ∧ w ≠ u} ↦ b w.val) :=
    hb.comp_injective Subtype.val_injective
  have h1 : hG.toeplitzFun o φ f u =
      a u + ∑' w : {w : V // w ∈ hG.sector o u ∧ w ≠ u}, (a w.val - b w.val) := by
    rw [toeplitzFun_apply]; simp_rw [hG.mul_treeNabla_eq o φ f]
    change (∑' v : hG.sector o u, (a v.val - ∑ c ∈ hG.childrenFinset o v.val, b c)) = _
    rw [ha_sec.tsum_sub hchild_sum, hG.tsum_sector_eq_add_strict o u ha, hchild_eq, add_sub_assoc,
      ← ha_str.tsum_sub hb_str]
  have h2 : hG.treeDelta o (fun v ↦ f v * hG.treeDeriv o φ v) u =
      (a u - b u) + ∑' w : {w : V // w ∈ hG.sector o u ∧ w ≠ u}, (a w.val - b w.val) := by
    rw [treeDelta_apply]; simp_rw [← hab]; exact hG.tsum_sector_eq_add_strict o u (ha.sub hb)
  rw [h1, h2, show f u * hG.parentShift o φ u = b u from mul_comm _ _]; ring

/-- Applying `∇` to `T_φ f` recovers `φ · ∇f` whenever `φ, φ' ∈ ℓ^q` and `f ∈ ℓ^p` for conjugate
exponents `ENNReal.HolderConjugate p q`. -/
theorem IsTree.treeNabla_toeplitzFun_eq {o : V} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {φ f : V → ℂ} (hφ : Memℓp φ q) (hφ' : Memℓp (hG.treeDeriv o φ) q) (hf : Memℓp f p) :
    hG.treeNabla o (hG.toeplitzFun o φ f) = fun v ↦ φ v * hG.treeNabla o f v :=
  hG.treeNabla_treeDelta (hG.memℓp_one_mul_treeNabla hφ hφ' hf)

end ToeplitzRepresentation

/-! ### Coordinate-Vector Evaluation and Concrete Witness -/

section CoordinateVectors

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]

/-- At `ξ`, `∇(Pi.single ξ 1) ξ = 1`. -/
theorem IsTree.treeNabla_piSingle_self (o ξ : V) :
    hG.treeNabla o (Pi.single ξ (1 : ℂ)) ξ = 1 := by
  rw [treeNabla_apply, Pi.single_eq_same, Finset.sum_eq_zero, sub_zero]
  exact fun _ hv ↦
    Pi.single_eq_of_ne (M := fun _ : V ↦ ℂ) (hG.mem_childrenFinset_iff.mp hv).ne.symm 1

/-- At the parent `u` of `ξ`, `∇(Pi.single ξ 1) u = -1`. -/
theorem IsTree.treeNabla_piSingle_of_isChild {o u ξ : V} (h : hG.IsChild o u ξ) :
    hG.treeNabla o (Pi.single ξ (1 : ℂ)) u = -1 := by
  rw [treeNabla_apply, Pi.single_eq_of_ne h.ne, Finset.sum_eq_single ξ]
  · simp
  · exact fun _ _ hv ↦ Pi.single_eq_of_ne (M := fun _ : V ↦ ℂ) hv 1
  · exact fun hnot ↦ False.elim (hnot (hG.mem_childrenFinset_iff.mpr h))

/-- Outside `ξ` and its parent, `∇(Pi.single ξ 1) u = 0`. -/
theorem IsTree.treeNabla_piSingle_of_ne_of_not_isChild {o u ξ : V} (hne : u ≠ ξ)
    (h : ¬ hG.IsChild o u ξ) : hG.treeNabla o (Pi.single ξ (1 : ℂ)) u = 0 := by
  rw [treeNabla_apply, Pi.single_eq_of_ne hne, Finset.sum_eq_zero, sub_zero]
  exact fun _ hv ↦ Pi.single_eq_of_ne (M := fun _ : V ↦ ℂ)
    (fun hveq ↦ h (by simpa [hveq] using hG.mem_childrenFinset_iff.mp hv)) 1

/-- At `u = ξ`, `T_φ(Pi.single ξ 1) ξ = φ ξ` for every symbol `φ : V → ℂ`. -/
theorem IsTree.toeplitzFun_piSingle_self (o ξ : V) (φ : V → ℂ) :
    hG.toeplitzFun o φ (Pi.single ξ (1 : ℂ)) ξ = φ ξ := by
  rw [toeplitzFun_apply, tsum_eq_single (⟨ξ, hG.self_mem_sector o ξ⟩ : hG.sector o ξ)]
  · rw [hG.treeNabla_piSingle_self o ξ, mul_one]
  · intro v hv
    have hne : v.val ≠ ξ := fun h ↦ hv (Subtype.ext h)
    rw [hG.treeNabla_piSingle_of_ne_of_not_isChild hne
      (fun hc ↦ hne (hG.isAncestor_antisymm hc.isAncestor v.property)), mul_zero]

/-- At any strict ancestor `u` of `ξ`, `T_φ(Pi.single ξ 1) u = φ'(ξ)` for every `φ : V → ℂ`. -/
theorem IsTree.toeplitzFun_piSingle_of_isAncestor_ne {o u ξ : V} (φ : V → ℂ)
    (hanc : hG.IsAncestor o u ξ) (hne : u ≠ ξ) :
    hG.toeplitzFun o φ (Pi.single ξ (1 : ℂ)) u = hG.treeDeriv o φ ξ := by
  have hξo : ξ ≠ o := by rintro rfl; exact hne (hG.isAncestor_root_iff.mp hanc)
  have hpar_mem : hG.treeParent o ξ ∈ hG.sector o u :=
    ((hG.isAncestor_iff_eq_or_isAncestor_treeParent hξo).mp hanc).resolve_left hne
  let s : Finset (hG.sector o u) := {⟨ξ, hanc⟩, ⟨hG.treeParent o ξ, hpar_mem⟩}
  have hne_pair : (⟨ξ, hanc⟩ : hG.sector o u) ≠ ⟨hG.treeParent o ξ, hpar_mem⟩ := fun h ↦
    (hG.isChild_treeParent hξo).ne (congrArg Subtype.val h).symm
  rw [toeplitzFun_apply, tsum_eq_sum (s := s)]
  · rw [Finset.sum_pair hne_pair, hG.treeNabla_piSingle_self o ξ,
      hG.treeNabla_piSingle_of_isChild (hG.isChild_treeParent hξo), hG.treeDeriv_of_ne o φ hξo]
    ring
  · intro v hv
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [hG.treeNabla_piSingle_of_ne_of_not_isChild (fun h ↦ hv.1 (Subtype.ext h))
      (fun hc ↦ hv.2 (Subtype.ext (hG.isAncestor_treeParent_of_isChild hc).symm)), mul_zero]

/-- Outside the ancestor chain of `ξ`, `T_φ(Pi.single ξ 1) u = 0` for every `φ : V → ℂ`. -/
theorem IsTree.toeplitzFun_piSingle_of_not_isAncestor {o u ξ : V} (φ : V → ℂ)
    (hanc : ¬ hG.IsAncestor o u ξ) : hG.toeplitzFun o φ (Pi.single ξ (1 : ℂ)) u = 0 := by
  rw [toeplitzFun_apply]
  have hzero : ∀ v : hG.sector o u, φ v.val * hG.treeNabla o (Pi.single ξ (1 : ℂ)) v.val = 0 :=
    fun v ↦ by rw [hG.treeNabla_piSingle_of_ne_of_not_isChild (fun h : v.val =
        ξ ↦ hanc (h ▸ v.property))
      (fun hc ↦ hanc (hG.isAncestor_trans v.property hc.isAncestor)), mul_zero]
  simp only [hzero, tsum_zero]

end CoordinateVectors

/-- Concrete witness on `SimpleGraph.hasse ℤ` rooted at `0`: `T_φ(Pi.single 1 1) 0 = φ 1 - φ 0`. -/
theorem toeplitzFun_hasse_int_piSingle_zero (φ : ℤ → ℂ) :
    isTree_hasse_int.toeplitzFun 0 φ (Pi.single (1 : ℤ) (1 : ℂ)) 0 = φ 1 - φ 0 := by
  have hpar : isTree_hasse_int.treeParent 0 (1 : ℤ) = 0 :=
    (isTree_hasse_int.treeParent_eq_iff (by decide : (1 : ℤ) ≠ 0)).mpr
      ⟨hasse_int_adj_iff.mpr (Or.inl rfl), isTree_hasse_int.isAncestor_root 0 1⟩
  rw [isTree_hasse_int.toeplitzFun_piSingle_of_isAncestor_ne φ
      (isTree_hasse_int.isAncestor_root 0 1) (by decide),
    isTree_hasse_int.treeDeriv_of_ne 0 φ (by decide : (1 : ℤ) ≠ 0), hpar]

end SimpleGraph
