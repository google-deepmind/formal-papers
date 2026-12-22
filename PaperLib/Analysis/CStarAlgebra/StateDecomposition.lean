module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Grothendieck–Takesaki State Decomposition and Weak-Space Convergence in $C^*$-Algebras

This module proves the Grothendieck–Takesaki state decomposition for continuous linear functionals
on unital complex $C^*$-algebras (Grothendieck, *Canad. J. Math.* 7 (1955), 552–561; Takesaki,
*Theory of Operator Algebras I*, Theorem III.2.1): on any nontrivial unital complex $C^*$-algebra
$A$, every $f \in A^*$ admits a decomposition
$$f = c_1 \varphi_1 - c_2 \varphi_2 + i (c_3 \varphi_3 - c_4 \varphi_4)$$
into four states $\varphi_1, \varphi_2, \varphi_3, \varphi_4 \in \mathcal{S}(A)$ with nonnegative
weights $0 \le c_k \le \lVert f \rVert$. As consequences, states separate points of $A$, weak
convergence in $A$ is characterized by pointwise convergence on $\mathcal{S}(A)$, and Mazur's
theorem implies that any element $x \in A$ approximated pointwise on $\mathcal{S}(A)$ by a common
net in a convex set $C \subseteq A$ belongs to the norm closure $\overline{C}$ (together with a
concrete counterexample on $\mathbb{C} \times \mathbb{C}$ showing that statewise image membership
$\varphi(x) \in \overline{\varphi(C)}$ without a common net does not suffice).

Every result in this module is proved strictly under standard Lean axioms.

## Main declarations

* `CStarAlgebra.exists_four_states_norm_le_eq_strongDual`,
  `CStarAlgebra.exists_four_states_eq_strongDual`,
  `CStarAlgebra.exists_four_states_eq_weakDual`: decomposition of every continuous linear functional
  on a nontrivial unital $C^*$-algebra into four states with nonnegative real weights bounded by
  $\lVert f \rVert$.
* `CStarAlgebra.ext_of_forall_stateSpace_eq`: states separate points of any unital complex
  $C^*$-algebra.
* `CStarAlgebra.tendsto_toWeakSpace_iff_forall_stateSpace`: characterization of weak convergence in
  `WeakSpace ℂ A` via pointwise convergence on `TauCeti.stateSpace A`.
* `CStarAlgebra.mem_closure_of_forall_stateSpace_tendsto`: Mazur–state closure criterion for convex
  subsets of a nontrivial unital $C^*$-algebra.
* `CStarAlgebra.exists_convex_forall_stateSpace_mem_image_notMem_closure`: concrete sharpness
  witness on $\mathbb{C} \times \mathbb{C}$ demonstrating the necessity of a common net across
  states.

## References

* Mikaël Pichot, Erik Séguin, *Separation theorems for bounded convex sets of bounded
  operators*, arXiv:2405.17614 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set WeakDual
open scoped ComplexOrder Pointwise Topology

namespace CStarAlgebra

section StateDecomposition

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (A) in
private noncomputable def subStateSet : Set (WeakDual ℂ A) :=
  Set.image2 (fun (t : ℝ) (φ : WeakDual ℂ A) ↦ t • φ) (Set.Icc (0 : ℝ) 1) (TauCeti.stateSpace A)

private lemma zero_mem_subStateSet [Nontrivial A] : (0 : WeakDual ℂ A) ∈ subStateSet A := by
  obtain ⟨φ₀, hφ₀⟩ := TauCeti.stateSpace_nonempty (A := A)
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, φ₀, hφ₀, zero_smul ℝ φ₀⟩

omit [StarOrderedRing A] in
private lemma mem_subStateSet_of_mem_stateSpace {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) : φ ∈ subStateSet A :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, φ, hφ, one_smul ℝ φ⟩

private lemma isCompact_subStateSet : IsCompact (subStateSet A) := by
  have : ContinuousSMul ℝ (WeakDual ℂ A) := IsScalarTower.continuousSMul ℂ
  change IsCompact (Set.image2 (fun (t : ℝ) (φ : WeakDual ℂ A) ↦ t • φ)
    (Set.Icc (0 : ℝ) 1) (TauCeti.stateSpace A))
  rw [← image_prod]
  exact (isCompact_Icc.prod TauCeti.isCompact_stateSpace).image
    (continuous_fst.smul continuous_snd)

private lemma convex_subStateSet [Nontrivial A] : Convex ℝ (subStateSet A) := by
  rintro _ ⟨t₁, ⟨ht₁0, ht₁1⟩, φ₁, hφ₁, rfl⟩ _ ⟨t₂, ⟨ht₂0, ht₂1⟩, φ₂, hφ₂, rfl⟩ a b ha hb hab
  dsimp only
  let t : ℝ := a * t₁ + b * t₂
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    calc a * t₁ + b * t₂
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left ht₁1 ha)
          (mul_le_mul_of_nonneg_left ht₂1 hb)
      _ = 1 := by linarith
  by_cases ht_eq : t = 0
  · have hat₁ : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁0, mul_nonneg hb ht₂0]
    have hbt₂ : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁0, mul_nonneg hb ht₂0]
    rw [smul_smul, smul_smul, hat₁, hbt₂, zero_smul, zero_smul, add_zero]
    exact zero_mem_subStateSet
  · let w₁ : ℝ := a * t₁ / t
    let w₂ : ℝ := b * t₂ / t
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg ha ht₁0) ht0
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hb ht₂0) ht0
    have hw12 : w₁ + w₂ = 1 := by rw [← add_div]; exact div_self ht_eq
    have hψ : w₁ • φ₁ + w₂ • φ₂ ∈ TauCeti.stateSpace A :=
      TauCeti.convex_stateSpace hφ₁ hφ₂ hw₁ hw₂ hw12
    refine ⟨t, ⟨ht0, ht1⟩, w₁ • φ₁ + w₂ • φ₂, hψ, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ ht_eq, mul_div_cancel₀ _ ht_eq]

private lemma im_eq_zero_of_mem_subStateSet {q : WeakDual ℂ A} (hq : q ∈ subStateSet A)
    {s : A} (hs : IsSelfAdjoint s) : (q s).im = 0 := by
  obtain ⟨t, -, φ, hφ, rfl⟩ := hq
  have hφ_im : (φ s).im = 0 := TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hs φ hφ
  simp [hφ_im]

private lemma exists_subStateSet_re_sub_eq_norm [Nontrivial A] {s : A} (hs : IsSelfAdjoint s) :
    ∃ q₁ ∈ subStateSet A, ∃ q₂ ∈ subStateSet A, (q₁ s).re - (q₂ s).re = ‖s‖ := by
  have : IsStarNormal s := hs.isStarNormal
  obtain ⟨ψ, hψ_ext, hψ_norm⟩ := TauCeti.exists_mem_extremePoints_stateSpace_norm_eq s
  have hψ_im : (ψ s).im = 0 :=
    TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hs ψ hψ_ext.1
  have hψ_abs : |(ψ s).re| = ‖s‖ := by
    have hcoe : ((ψ s).re : ℂ) = ψ s := Complex.ext rfl (by simp [hψ_im])
    have h1 : ‖((ψ s).re : ℂ)‖ = ‖s‖ := by rw [hcoe, hψ_norm]
    rwa [Complex.norm_real, Real.norm_eq_abs] at h1
  have hψ_mem : ψ ∈ subStateSet A := mem_subStateSet_of_mem_stateSpace hψ_ext.1
  have h0_mem : (0 : WeakDual ℂ A) ∈ subStateSet A := zero_mem_subStateSet
  have h0_eval : ((0 : WeakDual ℂ A) s).re = 0 := rfl
  by_cases hsign : 0 ≤ (ψ s).re
  · refine ⟨ψ, hψ_mem, 0, h0_mem, ?_⟩
    rw [h0_eval, sub_zero, ← hψ_abs, abs_of_nonneg hsign]
  · refine ⟨0, h0_mem, ψ, hψ_mem, ?_⟩
    rw [h0_eval, zero_sub, ← hψ_abs, abs_of_neg (lt_of_not_ge hsign)]

private lemma toWeakDual_mem_subState_polar [Nontrivial A] {g : StrongDual ℂ A}
    (hg : ‖g‖ ≤ 1) :
    StrongDual.toWeakDual g ∈
      (subStateSet A - subStateSet A) + Complex.I • (subStateSet A - subStateSet A) := by
  let U : Set (WeakDual ℂ A) := subStateSet A - subStateSet A
  let D : Set (WeakDual ℂ A) := U + Complex.I • U
  have hU_cpt : IsCompact U := by
    change IsCompact (Set.image2 (· - ·) (subStateSet A) (subStateSet A))
    rw [← image_prod]
    exact (isCompact_subStateSet.prod isCompact_subStateSet).image
      (continuous_fst.sub continuous_snd)
  have hIU_cpt : IsCompact (Complex.I • U) := by
    rw [← image_smul]
    exact hU_cpt.image (continuous_const_smul Complex.I)
  have hD_cpt : IsCompact D := by
    change IsCompact (Set.image2 (· + ·) U (Complex.I • U))
    rw [← image_prod]
    exact (hU_cpt.prod hIU_cpt).image (continuous_fst.add continuous_snd)
  have hD_closed : IsClosed D := hD_cpt.isClosed
  have hU_conv : Convex ℝ U := convex_subStateSet.sub convex_subStateSet
  have hIU_conv : Convex ℝ (Complex.I • U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hU_conv hx hy ha hb hab, DFunLike.ext _ _ fun z ↦ ?_⟩
    change Complex.I * ((a • x) z + (b • y) z) =
      (a • (Complex.I • x)) z + (b • (Complex.I • y)) z
    simp only [WeakDual.real_smul_apply]
    change Complex.I * ((a : ℂ) * x z + (b : ℂ) * y z) =
      (a : ℂ) * (Complex.I * x z) + (b : ℂ) * (Complex.I * y z)
    ring
  have hD_conv : Convex ℝ D := hU_conv.add hIU_conv
  change StrongDual.toWeakDual g ∈ D
  by_contra hnot
  obtain ⟨l, u, hl_D, hl_g⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hD_conv hD_closed hnot
  obtain ⟨a, ha_eval⟩ := WeakDual.exists_forall_apply_eq_apply l
  let h : A := (realPart a : A)
  let k : A := (imaginaryPart a : A)
  have hh : IsSelfAdjoint h := (realPart a).property
  have hk : IsSelfAdjoint k := (imaginaryPart a).property
  have ha_eq : h + Complex.I • k = a := realPart_add_I_smul_imaginaryPart a
  obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := exists_subStateSet_re_sub_eq_norm hh
  obtain ⟨q₄, hq₄, q₃, hq₃, hq43⟩ := exists_subStateSet_re_sub_eq_norm hk
  let ω : WeakDual ℂ A := (q₁ - q₂) + Complex.I • (q₃ - q₄)
  have hω_mem : ω ∈ D :=
    add_mem_add (sub_mem_sub hq₁ hq₂) (smul_mem_smul_set (sub_mem_sub hq₃ hq₄))
  have hω_re : (ω a).re = ‖h‖ + ‖k‖ := by
    have h_eval : ∀ q : WeakDual ℂ A, q a = q h + Complex.I * q k := fun q ↦ by
      conv_lhs => rw [← ha_eq]
      rw [map_add, map_smul, smul_eq_mul]
    have hω_expand : ω a = (q₁ a - q₂ a) + Complex.I * (q₃ a - q₄ a) := rfl
    rw [hω_expand, h_eval q₁, h_eval q₂, h_eval q₃, h_eval q₄]
    have him3h := im_eq_zero_of_mem_subStateSet hq₃ hh
    have him4h := im_eq_zero_of_mem_subStateSet hq₄ hh
    have him1k := im_eq_zero_of_mem_subStateSet hq₁ hk
    have him2k := im_eq_zero_of_mem_subStateSet hq₂ hk
    have him3k := im_eq_zero_of_mem_subStateSet hq₃ hk
    have him4k := im_eq_zero_of_mem_subStateSet hq₄ hk
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, him3h, him4h, him1k, him2k, him3k, him4k]
    linarith
  have hg_le : (g a).re ≤ ‖h‖ + ‖k‖ := by
    calc (g a).re
      _ ≤ ‖g a‖ := Complex.re_le_norm (g a)
      _ ≤ ‖g‖ * ‖a‖ := g.le_opNorm a
      _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg a)
      _ = ‖h + Complex.I • k‖ := by rw [one_mul, ha_eq]
      _ ≤ ‖h‖ + ‖Complex.I • k‖ := norm_add_le h (Complex.I • k)
      _ = ‖h‖ + ‖k‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hlt1 : (ω a).re < u := by simpa [ha_eval ω] using hl_D ω hω_mem
  have hlt2 : u < (g a).re := by simpa [ha_eval (StrongDual.toWeakDual g)] using hl_g
  linarith

/-- **Quantitative Grothendieck–Takesaki state decomposition.** On a nontrivial unital complex
$C^*$-algebra `A`, every continuous linear functional `f : StrongDual ℂ A` decomposes into four
states `φ₁, φ₂, φ₃, φ₄ ∈ TauCeti.stateSpace A` with real coefficients `0 ≤ cᵢ ≤ ‖f‖` satisfying
`f a = c₁ * φ₁ a - c₂ * φ₂ a + I * (c₃ * φ₃ a - c₄ * φ₄ a)` for all `a : A`. -/
theorem exists_four_states_norm_le_eq_strongDual [Nontrivial A] (f : StrongDual ℂ A) :
    ∃ (φ₁ φ₂ φ₃ φ₄ : WeakDual ℂ A) (c₁ c₂ c₃ c₄ : ℝ),
      φ₁ ∈ TauCeti.stateSpace A ∧ φ₂ ∈ TauCeti.stateSpace A ∧
      φ₃ ∈ TauCeti.stateSpace A ∧ φ₄ ∈ TauCeti.stateSpace A ∧
      0 ≤ c₁ ∧ c₁ ≤ ‖f‖ ∧ 0 ≤ c₂ ∧ c₂ ≤ ‖f‖ ∧
      0 ≤ c₃ ∧ c₃ ≤ ‖f‖ ∧ 0 ≤ c₄ ∧ c₄ ≤ ‖f‖ ∧
      ∀ a : A, f a = (c₁ : ℂ) * φ₁ a - (c₂ : ℂ) * φ₂ a +
        Complex.I * ((c₃ : ℂ) * φ₃ a - (c₄ : ℂ) * φ₄ a) := by
  by_cases hf : f = 0
  · obtain ⟨φ₀, hφ₀⟩ := TauCeti.stateSpace_nonempty (A := A)
    refine ⟨φ₀, φ₀, φ₀, φ₀, 0, 0, 0, 0, hφ₀, hφ₀, hφ₀, hφ₀,
      le_rfl, norm_nonneg f, le_rfl, norm_nonneg f,
      le_rfl, norm_nonneg f, le_rfl, norm_nonneg f, fun a ↦ ?_⟩
    simp [hf]
  · have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let g : StrongDual ℂ A := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfnorm_pos.le),
        inv_mul_cancel₀ hfnorm_pos.ne']
    have hg_mem := toWeakDual_mem_subState_polar hg_norm
    rcases hg_mem with ⟨u, hu, v, ⟨w, hw, rfl⟩, h_eq⟩
    rcases hu with ⟨_, ⟨t₁, ⟨ht₁0, ht₁1⟩, φ₁, hφ₁, rfl⟩, _, ⟨t₂, ⟨ht₂0, ht₂1⟩, φ₂, hφ₂, rfl⟩, rfl⟩
    rcases hw with ⟨_, ⟨t₃, ⟨ht₃0, ht₃1⟩, φ₃, hφ₃, rfl⟩, _, ⟨t₄, ⟨ht₄0, ht₄1⟩, φ₄, hφ₄, rfl⟩, rfl⟩
    refine ⟨φ₁, φ₂, φ₃, φ₄, ‖f‖ * t₁, ‖f‖ * t₂, ‖f‖ * t₃, ‖f‖ * t₄,
      hφ₁, hφ₂, hφ₃, hφ₄,
      mul_nonneg hfnorm_pos.le ht₁0, mul_le_of_le_one_right hfnorm_pos.le ht₁1,
      mul_nonneg hfnorm_pos.le ht₂0, mul_le_of_le_one_right hfnorm_pos.le ht₂1,
      mul_nonneg hfnorm_pos.le ht₃0, mul_le_of_le_one_right hfnorm_pos.le ht₃1,
      mul_nonneg hfnorm_pos.le ht₄0, mul_le_of_le_one_right hfnorm_pos.le ht₄1, fun a ↦ ?_⟩
    have hga : g a = ((t₁ : ℂ) * φ₁ a - (t₂ : ℂ) * φ₂ a) +
        Complex.I * ((t₃ : ℂ) * φ₃ a - (t₄ : ℂ) * φ₄ a) := by
      have happ := DFunLike.congr_fun h_eq.symm a
      change g a = ((t₁ • φ₁) a - (t₂ • φ₂) a) +
        Complex.I * ((t₃ • φ₃) a - (t₄ • φ₄) a) at happ
      simpa [WeakDual.real_smul_apply] using happ
    have hfa : f a = (‖f‖ : ℂ) * g a := by
      dsimp [g]
      rw [smul_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hfnorm_pos.ne', Complex.ofReal_one, one_mul]
    rw [hfa, hga]
    push_cast
    ring

/-- **Grothendieck–Takesaki state decomposition.** On a nontrivial unital complex $C^*$-algebra `A`,
every continuous linear functional `f : StrongDual ℂ A` is a complex linear combination
`c₁ φ₁ - c₂ φ₂ + I (c₃ φ₃ - c₄ φ₄)` of four states in `TauCeti.stateSpace A` with nonnegative
real weights `c₁, c₂, c₃, c₄ ≥ 0`. -/
theorem exists_four_states_eq_strongDual [Nontrivial A] (f : StrongDual ℂ A) :
    ∃ (φ₁ φ₂ φ₃ φ₄ : WeakDual ℂ A) (c₁ c₂ c₃ c₄ : ℝ),
      φ₁ ∈ TauCeti.stateSpace A ∧ φ₂ ∈ TauCeti.stateSpace A ∧
      φ₃ ∈ TauCeti.stateSpace A ∧ φ₄ ∈ TauCeti.stateSpace A ∧
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧
      ∀ a : A, f a = (c₁ : ℂ) * φ₁ a - (c₂ : ℂ) * φ₂ a +
        Complex.I * ((c₃ : ℂ) * φ₃ a - (c₄ : ℂ) * φ₄ a) := by
  obtain ⟨φ₁, φ₂, φ₃, φ₄, c₁, c₂, c₃, c₄, hφ₁, hφ₂, hφ₃, hφ₄,
    hc₁, -, hc₂, -, hc₃, -, hc₄, -, hf⟩ := exists_four_states_norm_le_eq_strongDual f
  exact ⟨φ₁, φ₂, φ₃, φ₄, c₁, c₂, c₃, c₄, hφ₁, hφ₂, hφ₃, hφ₄, hc₁, hc₂, hc₃, hc₄, hf⟩

/-- **Weak-* dual state decomposition.** Every element `f : WeakDual ℂ A` on a nontrivial unital
complex $C^*$-algebra `A` decomposes into four states in `TauCeti.stateSpace A` with nonnegative
real weights. -/
theorem exists_four_states_eq_weakDual [Nontrivial A] (f : WeakDual ℂ A) :
    ∃ (φ₁ φ₂ φ₃ φ₄ : WeakDual ℂ A) (c₁ c₂ c₃ c₄ : ℝ),
      φ₁ ∈ TauCeti.stateSpace A ∧ φ₂ ∈ TauCeti.stateSpace A ∧
      φ₃ ∈ TauCeti.stateSpace A ∧ φ₄ ∈ TauCeti.stateSpace A ∧
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧
      ∀ a : A, f a = (c₁ : ℂ) * φ₁ a - (c₂ : ℂ) * φ₂ a +
        Complex.I * ((c₃ : ℂ) * φ₃ a - (c₄ : ℂ) * φ₄ a) :=
  exists_four_states_eq_strongDual (WeakDual.toStrongDual f)

/-- **State separation of points.** In any unital complex $C^*$-algebra `A`, if `φ x = φ y` for
every state `φ ∈ TauCeti.stateSpace A`, then `x = y`. -/
theorem ext_of_forall_stateSpace_eq {x y : A}
    (h : ∀ φ ∈ TauCeti.stateSpace A, φ x = φ y) : x = y := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact Subsingleton.elim x y
  · by_contra hne
    obtain ⟨f, hf_lt⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hne
    obtain ⟨φ₁, φ₂, φ₃, φ₄, c₁, c₂, c₃, c₄, hφ₁, hφ₂, hφ₃, hφ₄, -, -, -, -, hf⟩ :=
      exists_four_states_eq_strongDual f
    have hfx_eq : f x = f y := by
      rw [hf x, hf y, h φ₁ hφ₁, h φ₂ hφ₂, h φ₃ hφ₃, h φ₄ hφ₄]
    exact lt_irrefl _ (hfx_eq ▸ hf_lt)

/-- **Statewise characterization of weak convergence.** In a nontrivial unital complex $C^*$-algebra
`A`, a family `y : ι → A` converges to `x : A` in `WeakSpace ℂ A` along a filter `l` if and only if
`φ (y i) → φ x` along `l` for every state `φ ∈ TauCeti.stateSpace A`. -/
theorem tendsto_toWeakSpace_iff_forall_stateSpace [Nontrivial A] {ι : Type*} {l : Filter ι}
    {y : ι → A} {x : A} :
    Tendsto (fun i ↦ toWeakSpace ℂ A (y i)) l (𝓝 (toWeakSpace ℂ A x)) ↔
      ∀ φ ∈ TauCeti.stateSpace A, Tendsto (fun i ↦ φ (y i)) l (𝓝 (φ x)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h φ _ ↦ h (WeakDual.toStrongDual φ), fun h f ↦ ?_⟩
  obtain ⟨φ₁, φ₂, φ₃, φ₄, c₁, c₂, c₃, c₄, hφ₁, hφ₂, hφ₃, hφ₄, -, -, -, -, hf⟩ :=
    exists_four_states_eq_strongDual f
  simp_rw [hf]
  exact (((h φ₁ hφ₁).const_mul (c₁ : ℂ)).sub ((h φ₂ hφ₂).const_mul (c₂ : ℂ))).add
    ((((h φ₃ hφ₃).const_mul (c₃ : ℂ)).sub ((h φ₄ hφ₄).const_mul (c₄ : ℂ))).const_mul Complex.I)

/-- **Mazur–state norm-closure criterion.** Let `C` be a convex subset of a nontrivial unital
complex $C^*$-algebra `A`. If a net `y : ι → A` in `C` along a nontrivial filter `l` satisfies
`φ (y i) → φ x` for every state `φ ∈ TauCeti.stateSpace A`, then `x ∈ closure C`. -/
theorem mem_closure_of_forall_stateSpace_tendsto [Nontrivial A] {C : Set A} (hC : Convex ℝ C)
    {x : A} {ι : Type*} {l : Filter ι} [l.NeBot] {y : ι → A} (hy : ∀ i, y i ∈ C)
    (hlim : ∀ φ ∈ TauCeti.stateSpace A, Tendsto (fun i ↦ φ (y i)) l (𝓝 (φ x))) :
    x ∈ closure C := by
  have hweak : Tendsto (fun i ↦ toWeakSpace ℂ A (y i)) l (𝓝 (toWeakSpace ℂ A x)) :=
    tendsto_toWeakSpace_iff_forall_stateSpace.mpr hlim
  have hmem_weak : toWeakSpace ℂ A x ∈ closure (toWeakSpace ℂ A '' C) :=
    mem_closure_of_tendsto hweak (Filter.Eventually.of_forall fun i ↦ mem_image_of_mem _ (hy i))
  rw [← hC.toWeakSpace_closure (𝕜 := ℂ)] at hmem_weak
  exact (toWeakSpace ℂ A).injective.mem_set_image.mp hmem_weak

/-- **Sharpness of the common-net hypothesis.** On the unital $C^*$-algebra `ℂ × ℂ`, there exist a
closed convex subset `C` and an element `x` such that `φ x ∈ φ '' C` for every state
`φ ∈ TauCeti.stateSpace (ℂ × ℂ)` (so statewise `φ x ∈ closure (φ '' C)` holds), yet
`x ∉ closure C`. -/
theorem exists_convex_forall_stateSpace_mem_image_notMem_closure :
    ∃ (C : Set (ℂ × ℂ)) (x : ℂ × ℂ),
      Convex ℝ C ∧ IsClosed C ∧
      (∀ φ ∈ TauCeti.stateSpace (ℂ × ℂ), φ x ∈ φ '' C) ∧
      x ∉ closure C := by
  let C : Set (ℂ × ℂ) := (fun t : ℝ ↦ t • (1 : ℂ × ℂ)) '' Set.Icc (0 : ℝ) 1
  let x : ℂ × ℂ := (1, 0)
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, convex_Icc (0 : ℝ) 1 ht₁ ht₂ ha hb hab, ?_⟩
    dsimp only
    rw [add_smul, mul_smul, mul_smul]
  have hC_closed : IsClosed C :=
    (isCompact_Icc.image (continuous_id.smul continuous_const)).isClosed
  refine ⟨C, x, hC_conv, hC_closed, fun φ hφ ↦ ?_, ?_⟩
  · have hx_nn : (0 : ℂ × ℂ) ≤ (1, 0) := ⟨zero_le_one, le_rfl⟩
    have hy_nn : (0 : ℂ × ℂ) ≤ (0, 1) := ⟨le_rfl, zero_le_one⟩
    have hφx_nn : 0 ≤ φ (1, 0) := TauCeti.map_nonneg_of_mem_stateSpace hφ hx_nn
    have hφy_nn : 0 ≤ φ (0, 1) := TauCeti.map_nonneg_of_mem_stateSpace hφ hy_nn
    have hsum : φ (1, 0) + φ (0, 1) = 1 := by
      rw [← map_add]
      have hone : ((1 : ℂ), (0 : ℂ)) + (0, 1) = (1 : ℂ × ℂ) := by ext <;> simp
      rw [hone, TauCeti.map_one_of_mem_stateSpace hφ]
    obtain ⟨hx_re, hx_im⟩ := Complex.nonneg_iff.mp hφx_nn
    obtain ⟨hy_re, -⟩ := Complex.nonneg_iff.mp hφy_nn
    have hsum_re : (φ (1, 0)).re + (φ (0, 1)).re = 1 := by
      simpa using congrArg Complex.re hsum
    let t : ℝ := (φ (1, 0)).re
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_re, by linarith⟩
    refine ⟨t • (1 : ℂ × ℂ), ⟨t, ht_mem, rfl⟩, ?_⟩
    have hφ_smul : φ (t • (1 : ℂ × ℂ)) = (t : ℂ) * φ 1 := by
      change (WeakDual.toStrongDual φ) (t • (1 : ℂ × ℂ)) = (t : ℂ) * φ 1
      rw [← Complex.coe_smul, map_smul, smul_eq_mul, WeakDual.toStrongDual_apply]
    rw [hφ_smul, TauCeti.map_one_of_mem_stateSpace hφ, mul_one]
    exact Complex.ext (by simp [t, x]) (by simp [t, x, ← hx_im])
  · rw [hC_closed.closure_eq]
    rintro ⟨t, -, ht_eq⟩
    have h1 : (t : ℂ) = 1 := by simpa [x] using congrArg Prod.fst ht_eq
    have h2 : (t : ℂ) = 0 := by simpa [x] using congrArg Prod.snd ht_eq
    exact one_ne_zero (h1.symm.trans h2)

end StateDecomposition

end CStarAlgebra
