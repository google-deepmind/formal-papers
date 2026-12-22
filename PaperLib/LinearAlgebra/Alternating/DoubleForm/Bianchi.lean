module

public import PaperLib.LinearAlgebra.Alternating.Wedge
public import PaperLib.LinearAlgebra.Alternating.DoubleForm.Basic

import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.SymmetricPower.Basis

/-!
# Exterior Wedge Map, Natural Inclusion, and Algebraic Bianchi Decomposition

Develops the characteristic-free exterior wedge map
`PaperLib.SymDoubleTwoForm.wedge : SymDoubleTwoForm R M →ₗ[R] (M [⋀^Fin 4]→ₗ[R] R)`, its kernel
`PaperLib.SymDoubleTwoForm.bianchiSubmodule R M` (symmetric double `2`-forms satisfying the
algebraic Bianchi identity), the natural inclusion
`PaperLib.SymDoubleTwoForm.incl : (M [⋀^Fin 4]→ₗ[R] R) →ₗ[R] SymDoubleTwoForm R M`, the identity
`wedge (incl η) = (3 : R) • η`, the `24`-term expansion of `incl (α₁ ∧ α₂ ∧ α₃ ∧ α₄)` into three
symmetric products, the split direct-sum decomposition
`SymDoubleTwoForm R M = bianchiSubmodule R M ⊕ range (incl R M)` when `3` is invertible, exact
polynomial rank formulas when `2` and `3` are invertible on finite free modules, and nontrivial
examples in dimension `4` together with a characteristic-`3` sharpness counterexample.

## Main definitions

* `PaperLib.SymDoubleTwoForm.wedge`: exterior wedge map
  $\wedge \colon \Lambda^{2,2}_{\mathrm{sym}}(M) \to \Lambda^4(M)$ defined via the Bianchi cyclic
  sum.
* `PaperLib.SymDoubleTwoForm.bianchiSubmodule`: submodule $\Lambda^{2,2}_0(M) = \ker(\wedge)$ of
  forms satisfying the algebraic Bianchi identity.
* `PaperLib.SymDoubleTwoForm.incl`: natural inclusion
  $i \colon \Lambda^4(M) \hookrightarrow \Lambda^{2,2}_{\mathrm{sym}}(M)$.
* `PaperLib.SymDoubleTwoForm.decompEquiv`: canonical direct-sum isomorphism when `3` is invertible.

## Main results

* `PaperLib.SymDoubleTwoForm.wedge_symProd`: compatibility
  $\wedge(\alpha \odot \beta) = \alpha \wedge \beta$ with `AlternatingMap.pairedWedge`.
* `PaperLib.SymDoubleTwoForm.wedge_incl`, `PaperLib.SymDoubleTwoForm.incl_wedge_four`: the $3$-fold
  splitting law $\wedge(i(\eta)) = 3\eta$ and the three-term symmetric product decomposition of
  $i(\alpha_1 \wedge \alpha_2 \wedge \alpha_3 \wedge \alpha_4)$.
* `PaperLib.SymDoubleTwoForm.wedge_surjective`,
  `PaperLib.SymDoubleTwoForm.isCompl_bianchiSubmodule_range_incl`: surjectivity of $\wedge$ and
  direct-sum decomposition
  $\Lambda^{2,2}_{\mathrm{sym}}(M) = \Lambda^{2,2}_0(M) \oplus \mathrm{im}(i)$ when `3` is
  invertible.
* `PaperLib.SymDoubleTwoForm.finrank_symDoubleTwoForm`,
  `PaperLib.SymDoubleTwoForm.finrank_bianchiSubmodule`: exact rank formulas
  $\frac{1}{8}n(n-1)(n^2-n+2)$ and $\frac{1}{12}n^2(n+1)(n-1)$.
* `PaperLib.SymDoubleTwoForm.exists_bianchiSubmodule_ne_zero_fin_four`,
  `PaperLib.SymDoubleTwoForm.exists_incl_mem_bianchiSubmodule_zmod_three`: nontrivial rank-`4`
  Bianchi result and characteristic-`3` sharpness result.

## References

* A. L. Besse, *Einstein Manifolds*, Springer, 1987, DOI: `10.1007/978-3-540-74311-8`.
* R. S. Kulkarni, *On the Bianchi identities*, Math. Ann. 199 (1972), 175–204,
  DOI: `10.1007/bf01429873`.
* A. Gray, *Some relations between curvature and characteristic classes*, Math. Ann. 184 (1970),
  257–267, DOI: `10.1007/bf01350854`.
* Yakov Berchenko-Kogan, Lily DiPaulo, *Finite Element Spaces of Double Two-Forms With
  Polynomial Coefficients*, arXiv:2511.19297 (2025) (source licensed under CC BY 4.0).
-/

public section

open Equiv

namespace PaperLib

namespace SymDoubleTwoForm

/-! ### 1. The Wedge Map and Bianchi Kernel -/

section WedgeAndBianchi

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma eval4_self_fst (ω : SymDoubleTwoForm R M) (x z w : M) : eval4 ω x x z w = 0 := by
  rw [← equivFourLinearSymm_apply_four]
  exact (mem_fourLinearSymmSubmodule_iff.mp (equivFourLinearSymm ω).property).2.1 x z w

private lemma eval4_self_snd (ω : SymDoubleTwoForm R M) (x y z : M) : eval4 ω x y z z = 0 := by
  rw [← equivFourLinearSymm_apply_four]
  exact (mem_fourLinearSymmSubmodule_iff.mp (equivFourLinearSymm ω).property).2.2 x y z

private def bianchiCyclePerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3

private lemma bianchiCyclePerm_symm_fun {α : Type*} (v : Fin 4 → α) :
    (fun i ↦ v (bianchiCyclePerm.symm i)) = ![v 0, v 2, v 3, v 1] := by
  ext k; fin_cases k <;> rfl

private lemma bianchiCyclePerm_fun {α : Type*} (v : Fin 4 → α) :
    (fun i ↦ v (bianchiCyclePerm i)) = ![v 0, v 3, v 1, v 2] := by
  ext k; fin_cases k <;> rfl

private lemma fin_two_eq_cons' {α : Type*} (u : Fin 2 → α) : u = ![u 0, u 1] := by
  ext k; fin_cases k <;> rfl

private lemma fin_four_eq_cons {α : Type*} (v : Fin 4 → α) :
    v = ![v 0, v 1, v 2, v 3] := by
  ext k; fin_cases k <;> rfl

private lemma wedgeAltMap_toMultilinear (ω : SymDoubleTwoForm R M) (v : Fin 4 → M) :
    ((equivFourLinearSymm ω).val + (equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm +
        (equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm.symm) v =
      eval4 ω (v 0) (v 1) (v 2) (v 3) + eval4 ω (v 0) (v 2) (v 3) (v 1) +
        eval4 ω (v 0) (v 3) (v 1) (v 2) := by
  have h1 : (equivFourLinearSymm ω).val v = eval4 ω (v 0) (v 1) (v 2) (v 3) := by
    have hv := fin_four_eq_cons v
    conv_lhs => rw [hv]
    exact equivFourLinearSymm_apply_four ω _ _ _ _
  have h2 : ((equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm) v =
      eval4 ω (v 0) (v 3) (v 1) (v 2) := by
    rw [MultilinearMap.domDomCongr_apply]
    change (equivFourLinearSymm ω).val (fun i ↦ v (bianchiCyclePerm i)) = _
    rw [bianchiCyclePerm_fun, equivFourLinearSymm_apply_four]
  have h3 : ((equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm.symm) v =
      eval4 ω (v 0) (v 2) (v 3) (v 1) := by
    rw [MultilinearMap.domDomCongr_apply]
    change (equivFourLinearSymm ω).val (fun i ↦ v (bianchiCyclePerm.symm i)) = _
    rw [bianchiCyclePerm_symm_fun, equivFourLinearSymm_apply_four]
  simp only [add_apply]
  rw [h1, h2, h3]
  ring

private def wedgeAltMap (ω : SymDoubleTwoForm R M) : M [⋀^Fin 4]→ₗ[R] R :=
  let T := (equivFourLinearSymm ω).val
  { toMultilinearMap :=
      T + T.domDomCongr bianchiCyclePerm + T.domDomCongr bianchiCyclePerm.symm
    map_eq_zero_of_eq' := fun v i j hv hij ↦ by
      change ((equivFourLinearSymm ω).val +
          (equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm +
          (equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm.symm) v = 0
      rw [wedgeAltMap_toMultilinear]
      wlog hij' : i < j generalizing i j
      · exact this j i hv.symm hij.symm ((lt_or_gt_of_ne hij).resolve_left hij')
      fin_cases i <;> fin_cases j
      all_goals try exact absurd hij' (by decide)
      · have h01 : v 0 = v 1 := hv
        rw [h01, eval4_self_fst, zero_add, eval4_swap_pairs ω (v 1) (v 2) (v 1) (v 3),
          eval4_swap_snd ω (v 1) (v 2) (v 3) (v 1)]
        ring
      · have h02 : v 0 = v 2 := hv
        rw [h02, eval4_self_fst, eval4_swap_pairs ω (v 1) (v 2) (v 2) (v 3),
          eval4_swap_fst ω (v 2) (v 1) (v 2) (v 3)]
        ring
      · have h03 : v 0 = v 3 := hv
        rw [h03, eval4_self_fst, add_zero, eval4_swap_pairs ω (v 3) (v 1) (v 3) (v 2),
          eval4_swap_snd ω (v 3) (v 1) (v 2) (v 3)]
        ring
      · have h12 : v 1 = v 2 := hv
        rw [h12, eval4_self_snd, add_zero, eval4_swap_snd ω (v 0) (v 2) (v 3) (v 2)]
        ring
      · have h13 : v 1 = v 3 := hv
        rw [h13, eval4_self_snd, eval4_swap_snd ω (v 0) (v 3) (v 3) (v 2)]
        ring
      · have h23 : v 2 = v 3 := hv
        rw [h23, eval4_self_snd, zero_add, eval4_swap_snd ω (v 0) (v 3) (v 3) (v 1)]
        ring }

variable (R M) in
/-- The exterior wedge map `∧ : SymDoubleTwoForm R M →ₗ[R] (M [⋀^Fin 4]→ₗ[R] R)`, defined
characteristic-free via the algebraic Bianchi cyclic sum
`(∧ ω)(v₀, v₁, v₂, v₃) = ω(v₀, v₁; v₂, v₃) + ω(v₀, v₂; v₃, v₁) + ω(v₀, v₃; v₁, v₂)`. -/
def wedge : SymDoubleTwoForm R M →ₗ[R] (M [⋀^Fin 4]→ₗ[R] R) where
  toFun ω := wedgeAltMap ω
  map_add' ω₁ ω₂ := by
    ext v
    change ((equivFourLinearSymm (ω₁ + ω₂)).val +
        (equivFourLinearSymm (ω₁ + ω₂)).val.domDomCongr bianchiCyclePerm +
        (equivFourLinearSymm (ω₁ + ω₂)).val.domDomCongr bianchiCyclePerm.symm) v = _
    rw [wedgeAltMap_toMultilinear, add_apply]
    have hw₁ : (wedgeAltMap ω₁) v = eval4 ω₁ (v 0) (v 1) (v 2) (v 3) +
        eval4 ω₁ (v 0) (v 2) (v 3) (v 1) + eval4 ω₁ (v 0) (v 3) (v 1) (v 2) :=
      wedgeAltMap_toMultilinear ω₁ v
    have hw₂ : (wedgeAltMap ω₂) v = eval4 ω₂ (v 0) (v 1) (v 2) (v 3) +
        eval4 ω₂ (v 0) (v 2) (v 3) (v 1) + eval4 ω₂ (v 0) (v 3) (v 1) (v 2) :=
      wedgeAltMap_toMultilinear ω₂ v
    rw [hw₁, hw₂]
    simp only [eval4_add]
    ring
  map_smul' c ω := by
    ext v
    change ((equivFourLinearSymm (c • ω)).val +
        (equivFourLinearSymm (c • ω)).val.domDomCongr bianchiCyclePerm +
        (equivFourLinearSymm (c • ω)).val.domDomCongr bianchiCyclePerm.symm) v = _
    rw [wedgeAltMap_toMultilinear, RingHom.id_apply, smul_apply, smul_eq_mul]
    have hw : (wedgeAltMap ω) v = eval4 ω (v 0) (v 1) (v 2) (v 3) +
        eval4 ω (v 0) (v 2) (v 3) (v 1) + eval4 ω (v 0) (v 3) (v 1) (v 2) :=
      wedgeAltMap_toMultilinear ω v
    rw [hw]
    simp only [eval4_smul]
    ring

/-- Definitional formula for `SymDoubleTwoForm.wedge` evaluated on `v : Fin 4 → M`. -/
theorem wedge_def (ω : SymDoubleTwoForm R M) (v : Fin 4 → M) :
    wedge R M ω v =
      eval4 ω (v 0) (v 1) (v 2) (v 3) + eval4 ω (v 0) (v 2) (v 3) (v 1) +
        eval4 ω (v 0) (v 3) (v 1) (v 2) := by
  rw [wedge]
  change ((equivFourLinearSymm ω).val +
      (equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm +
      (equivFourLinearSymm ω).val.domDomCongr bianchiCyclePerm.symm) v = _
  exact wedgeAltMap_toMultilinear ω v

/-- Pointwise evaluation of `SymDoubleTwoForm.wedge`. -/
@[simp, grind =]
theorem wedge_apply (ω : SymDoubleTwoForm R M) (v : Fin 4 → M) :
    wedge R M ω v =
      eval4 ω (v 0) (v 1) (v 2) (v 3) + eval4 ω (v 0) (v 2) (v 3) (v 1) +
        eval4 ω (v 0) (v 3) (v 1) (v 2) :=
  wedge_def ω v

/-- Functoriality of `SymDoubleTwoForm.wedge` under linear pullback. -/
@[simp]
theorem wedge_pullback {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M' →ₗ[R] M) (ω : SymDoubleTwoForm R M) :
    wedge R M' (pullback f ω) = (wedge R M ω).compLinearMap f := by
  ext v
  simp only [wedge_apply, AlternatingMap.compLinearMap_apply, Function.comp_def, eval4_def,
    pullback_apply]
  have hcomp : ∀ a b : M', (fun x ↦ f (![a, b] x)) = ![f a, f b] := fun a b ↦ by
    ext k; fin_cases k <;> rfl
  simp only [hcomp]

private lemma pairedWedge_one_two_apply
    (φ : M [⋀^Fin 1]→ₗ[R] R) (ψ : M [⋀^Fin 2]→ₗ[R] R) (a b c : M) :
    AlternatingMap.pairedWedge (LinearMap.mul R R) φ ψ ![a, b, c] =
      φ ![a] * ψ ![b, c] - φ ![b] * ψ ![a, c] + φ ![c] * ψ ![a, b] := by
  let B := LinearMap.mul R R
  have hcons : ![a, b, c] = Matrix.vecCons a ![b, c] := by
    ext k; fin_cases k <;> rfl
  rw [hcons, ← AlternatingMap.curryLeft_apply_apply,
    AlternatingMap.curryLeft_pairedWedge B φ ψ a]
  simp only [add_apply, AlternatingMap.domDomCongr_apply, smul_apply, zsmul_eq_mul,
    Int.cast_neg, Int.cast_one, Nat.zero_add, pow_one, neg_mul, one_mul]
  rw [AlternatingMap.pairedWedge_zero_deg_left_apply, AlternatingMap.pairedWedge_one_one_apply]
  have h0 : φ.curryLeft a 0 = φ ![a] := by
    rw [AlternatingMap.curryLeft_apply_apply]
    congr 1; ext i; fin_cases i; rfl
  have hbc : ((![b, c] ∘ finCongr (by omega : 0 + 2 = 2)) ∘ Fin.natAdd 0) = ![b, c] := by
    ext i; fin_cases i <;> rfl
  have hψc : (ψ.curryLeft a) ![c] = ψ ![a, c] := by
    rw [AlternatingMap.curryLeft_apply_apply]
  have hψb : (ψ.curryLeft a) ![b] = ψ ![a, b] := by
    rw [AlternatingMap.curryLeft_apply_apply]
  rw [h0, hbc, hψc, hψb]
  simp only [B, LinearMap.mul_apply']
  ring

private lemma pairedWedge_two_two_apply
    (α β : M [⋀^Fin 2]→ₗ[R] R) (x y z w : M) :
    AlternatingMap.pairedWedge (LinearMap.mul R R) α β ![x, y, z, w] =
      α ![x, y] * β ![z, w] + β ![x, y] * α ![z, w] +
      α ![x, z] * β ![w, y] + β ![x, z] * α ![w, y] +
      α ![x, w] * β ![y, z] + β ![x, w] * α ![y, z] := by
  let B := LinearMap.mul R R
  have hcons : ![x, y, z, w] = Matrix.vecCons x ![y, z, w] := by
    ext k; fin_cases k <;> rfl
  rw [hcons, ← AlternatingMap.curryLeft_apply_apply,
    AlternatingMap.curryLeft_pairedWedge B α β x]
  simp only [add_apply, AlternatingMap.domDomCongr_apply, smul_apply, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have h2 : ((-1 : R) ^ 2) = 1 := by norm_num
  rw [h2, one_mul]
  have hid1 : ![y, z, w] ∘ finCongr (by omega : 1 + 2 = 3) = ![y, z, w] := by
    ext k; fin_cases k <;> rfl
  rw [hid1, pairedWedge_one_two_apply]
  have hcomm := congrArg (fun f : M [⋀^Fin (2 + 1)]→ₗ[R] R ↦ f ![y, z, w])
    (AlternatingMap.pairedWedge_comm_of_symm (B := B) (fun u v ↦ mul_comm u v) (β.curryLeft x) α)
  simp only [AlternatingMap.domDomCongr_apply, smul_apply, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one] at hcomm
  have hid2 : ![y, z, w] ∘ finCongr (Nat.add_comm 1 2) = ![y, z, w] := by
    ext k; fin_cases k <;> rfl
  have h12 : ((-1 : R) ^ (2 * 1)) = 1 := by norm_num
  rw [hid2, h12, one_mul] at hcomm
  rw [hcomm, pairedWedge_one_two_apply]
  have hα : ∀ u : M, (α.curryLeft x) ![u] = α ![x, u] := fun u ↦ by
    rw [AlternatingMap.curryLeft_apply_apply]
  have hβ : ∀ u : M, (β.curryLeft x) ![u] = β ![x, u] := fun u ↦ by
    rw [AlternatingMap.curryLeft_apply_apply]
  have hβwy : β ![w, y] = -β ![y, w] := by
    have hs := AlternatingMap.map_swap β ![y, w] (show (0 : Fin 2) ≠ 1 by decide)
    have hp : ![y, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, y] := by ext i; fin_cases i <;> rfl
    rwa [hp] at hs
  have hαwy : α ![w, y] = -α ![y, w] := by
    have hs := AlternatingMap.map_swap α ![y, w] (show (0 : Fin 2) ≠ 1 by decide)
    have hp : ![y, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, y] := by ext i; fin_cases i <;> rfl
    rwa [hp] at hs
  rw [hα y, hα z, hα w, hβ y, hβ z, hβ w, hβwy, hαwy]
  ring

/-- The exterior wedge map sends a symmetric product `α ⊙ β` to the characteristic-free paired
wedge product `α ∧ β`. -/
theorem wedge_symProd (α β : M [⋀^Fin 2]→ₗ[R] R) :
    wedge R M (symProd α β) = AlternatingMap.pairedWedge (LinearMap.mul R R) α β := by
  ext v
  rw [wedge_apply]
  conv_rhs => rw [fin_four_eq_cons v, pairedWedge_two_two_apply]
  simp only [eval4_symProd]
  ring

variable (R M) in
/-- The Bianchi kernel submodule $\Lambda^{2,2}_0(M) = \ker(\wedge) \subseteq
\Lambda^{2,2}_{\mathrm{sym}}(M)$ consisting of symmetric double `2`-forms satisfying the algebraic
Bianchi identity. -/
def bianchiSubmodule : Submodule R (SymDoubleTwoForm R M) :=
  LinearMap.ker (wedge R M)

/-- Direct `AddCommGroup` instance on `bianchiSubmodule R M` avoiding nested instance
backtracking. -/
instance instAddCommGroupBianchi : AddCommGroup (bianchiSubmodule R M) :=
  @Submodule.addCommGroup R (SymDoubleTwoForm R M) _
    (instAddCommGroup R M) (instModule R M) (bianchiSubmodule R M)

/-- Direct `Module R` instance on `bianchiSubmodule R M` avoiding nested instance
backtracking. -/
instance instModuleBianchi : Module R (bianchiSubmodule R M) :=
  @Submodule.module R (SymDoubleTwoForm R M) _
    (instAddCommGroup R M).toAddCommMonoid (instModule R M) (bianchiSubmodule R M)

/-- Definitional characterization of `SymDoubleTwoForm.bianchiSubmodule`. -/
theorem bianchiSubmodule_def :
    bianchiSubmodule R M = LinearMap.ker (wedge R M) := by
  rw [bianchiSubmodule]

/-- Membership characterization of `SymDoubleTwoForm.bianchiSubmodule`. -/
@[simp, grind =]
theorem mem_bianchiSubmodule_iff {ω : SymDoubleTwoForm R M} :
    ω ∈ bianchiSubmodule R M ↔ wedge R M ω = 0 := by
  rw [bianchiSubmodule_def]; exact LinearMap.mem_ker

/-- Explicit algebraic Bianchi cyclic-sum characterization of
`SymDoubleTwoForm.bianchiSubmodule`. -/
theorem mem_bianchiSubmodule_iff_four {ω : SymDoubleTwoForm R M} :
    ω ∈ bianchiSubmodule R M ↔
      ∀ x y z w : M,
        eval4 ω x y z w + eval4 ω x z w y + eval4 ω x w y z = 0 := by
  rw [mem_bianchiSubmodule_iff, AlternatingMap.ext_iff]
  refine ⟨fun h x y z w ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h ![x, y, z, w]
    rw [wedge_apply, zero_apply] at hv
    exact hv
  · rw [wedge_apply, zero_apply]
    exact h (v 0) (v 1) (v 2) (v 3)

/-- Pullback preserves the Bianchi kernel submodule. -/
theorem pullback_mem_bianchiSubmodule {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M' →ₗ[R] M) {ω : SymDoubleTwoForm R M} (hω : ω ∈ bianchiSubmodule R M) :
    pullback f ω ∈ bianchiSubmodule R M' := by
  rw [mem_bianchiSubmodule_iff, wedge_pullback, mem_bianchiSubmodule_iff.mp hω]
  ext v; rfl

/-- Pullback of forms in the Bianchi kernel along an `R`-linear map `f : M' →ₗ[R] M`. -/
def bianchiPullback {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M' →ₗ[R] M) : bianchiSubmodule R M →ₗ[R] bianchiSubmodule R M' where
  toFun ω := ⟨pullback f ω.val, pullback_mem_bianchiSubmodule f ω.property⟩
  map_add' _ _ := Subtype.ext (map_add (pullback f) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (pullback f) _ _)

/-- Pointwise evaluation of `SymDoubleTwoForm.bianchiPullback`. -/
@[simp, grind =]
theorem bianchiPullback_apply {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M' →ₗ[R] M) (ω : bianchiSubmodule R M) :
    (bianchiPullback f ω).val = pullback f ω.val := by
  rw [bianchiPullback]; rfl

/-! ### 2. Natural Inclusion `Λ⁴(M) ↪ Λ^{2,2}_sym(M)` and `3`-Fold Splitting Law -/

private def inclFourLinear (η : M [⋀^Fin 4]→ₗ[R] R) : fourLinearSymmSubmodule R M :=
  ⟨η.toMultilinearMap,
   mem_fourLinearSymmSubmodule_iff.mpr
     ⟨fun x y z w ↦ by
        change η ![x, y, z, w] = η ![z, w, x, y]
        let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
        have hσ : ![x, y, z, w] ∘ σ = ![z, w, x, y] := by ext k; fin_cases k <;> rfl
        have hsign : Perm.sign σ = 1 := by decide
        have h := η.map_congr_perm ![x, y, z, w] σ
        rw [hσ, hsign, one_smul] at h
        exact h,
      fun x z w ↦ η.map_eq_zero_of_eq ![x, x, z, w] (i := 0) (j := 1) rfl (by decide),
      fun x y z ↦ η.map_eq_zero_of_eq ![x, y, z, z] (i := 2) (j := 3) rfl (by decide)⟩⟩

variable (R M) in
/-- The natural inclusion $i \colon \Lambda^4(M) \to \Lambda^{2,2}_{\mathrm{sym}}(M)$ viewing a
fully alternating `4`-form as a symmetric double `2`-form via `(i η)(u)(v) = η(u₀, u₁, v₀, v₁)`. -/
def incl : (M [⋀^Fin 4]→ₗ[R] R) →ₗ[R] SymDoubleTwoForm R M where
  toFun η := (equivFourLinearSymm (R := R) (M := M)).symm (inclFourLinear η)
  map_add' η₁ η₂ :=
    (equivFourLinearSymm (R := R) (M := M)).symm.map_add (inclFourLinear η₁)
      (inclFourLinear η₂)
  map_smul' c η :=
    (equivFourLinearSymm (R := R) (M := M)).symm.map_smul c (inclFourLinear η)

/-- Four-vector evaluation of `SymDoubleTwoForm.incl`. -/
@[simp]
theorem eval4_incl (η : M [⋀^Fin 4]→ₗ[R] R) (x y z w : M) :
    eval4 (incl R M η) x y z w = η ![x, y, z, w] := by
  rw [← equivFourLinearSymm_apply_four, incl]
  change (equivFourLinearSymm ((equivFourLinearSymm (R := R) (M := M)).symm
      (inclFourLinear η))).val ![x, y, z, w] = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Definitional formula for `SymDoubleTwoForm.incl`. -/
theorem incl_def (η : M [⋀^Fin 4]→ₗ[R] R) (u v : Fin 2 → M) :
    (incl R M η).val u v = η ![u 0, u 1, v 0, v 1] := by
  have h : (incl R M η).val u v = eval4 (incl R M η) (u 0) (u 1) (v 0) (v 1) := by
    rw [eval4_def, ← fin_two_eq_cons' u, ← fin_two_eq_cons' v]
  rw [h, eval4_incl]

/-- Pointwise evaluation of `SymDoubleTwoForm.incl`. -/
@[simp, grind =]
theorem incl_apply (η : M [⋀^Fin 4]→ₗ[R] R) (u v : Fin 2 → M) :
    (incl R M η).val u v = η ![u 0, u 1, v 0, v 1] :=
  incl_def η u v

/-- The natural inclusion `SymDoubleTwoForm.incl` is injective over any commutative ring. -/
theorem incl_injective : Function.Injective (incl R M) := by
  intro η₁ η₂ h
  ext v
  have h1 := eval4_incl η₁ (v 0) (v 1) (v 2) (v 3)
  have h2 := eval4_incl η₂ (v 0) (v 1) (v 2) (v 3)
  rw [fin_four_eq_cons v, ← h1, ← h2, h]

/-- Pullback commutes with the natural inclusion `SymDoubleTwoForm.incl`. -/
@[simp]
theorem pullback_incl {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M' →ₗ[R] M) (η : M [⋀^Fin 4]→ₗ[R] R) :
    pullback f (incl R M η) = incl R M' (η.compLinearMap f) := by
  refine ext_four fun x y z w ↦ ?_
  rw [pullback_apply, incl_apply, incl_apply]
  simp only [AlternatingMap.compLinearMap_apply]
  congr 1
  ext k; fin_cases k <;> rfl

/-- The `3`-fold splitting identity `∧ (i η) = 3 • η` for every `4`-form `η`. -/
@[simp]
theorem wedge_incl (η : M [⋀^Fin 4]→ₗ[R] R) :
    wedge R M (incl R M η) = (3 : R) • η := by
  ext v
  rw [wedge_apply, eval4_incl, eval4_incl, eval4_incl, smul_apply, smul_eq_mul]
  have hsign1 : Perm.sign bianchiCyclePerm = 1 := by decide
  have hsign2 : Perm.sign bianchiCyclePerm.symm = 1 := by decide
  have h1 : η ![v 0, v 1, v 2, v 3] = η v := congrArg η (fin_four_eq_cons v).symm
  have h2 : η ![v 0, v 2, v 3, v 1] = η v := by
    have hs := η.map_congr_perm v bianchiCyclePerm.symm
    rw [hsign2, one_smul] at hs
    simp only [Function.comp_def, bianchiCyclePerm_symm_fun] at hs
    exact hs.symm
  have h3 : η ![v 0, v 3, v 1, v 2] = η v := by
    have hs := η.map_congr_perm v bianchiCyclePerm
    rw [hsign1, one_smul] at hs
    simp only [Function.comp_def, bianchiCyclePerm_fun] at hs
    exact hs.symm
  rw [h1, h2, h3]
  ring

/-- Three-term symmetric-product expansion of the image under `incl` of a wedge product of four
`1`-forms `α₁ ∧ α₂ ∧ α₃ ∧ α₄`. -/
theorem incl_wedge_four (α₁ α₂ α₃ α₄ : M [⋀^Fin 1]→ₗ[R] R) :
    incl R M (AlternatingMap.pairedWedge (LinearMap.mul R R) α₁
        (AlternatingMap.pairedWedge (LinearMap.mul R R) α₂
          (AlternatingMap.pairedWedge (LinearMap.mul R R) α₃ α₄))) =
      symProd (AlternatingMap.pairedWedge (LinearMap.mul R R) α₁ α₂)
          (AlternatingMap.pairedWedge (LinearMap.mul R R) α₃ α₄) +
        symProd (AlternatingMap.pairedWedge (LinearMap.mul R R) α₁ α₃)
          (AlternatingMap.pairedWedge (LinearMap.mul R R) α₄ α₂) +
        symProd (AlternatingMap.pairedWedge (LinearMap.mul R R) α₁ α₄)
          (AlternatingMap.pairedWedge (LinearMap.mul R R) α₂ α₃) := by
  let B := LinearMap.mul R R
  have hassoc := AlternatingMap.pairedWedge_assoc B B B B (fun a b c ↦ mul_assoc a b c)
    α₁ α₂ (AlternatingMap.pairedWedge B α₃ α₄)
  have hre : ((AlternatingMap.pairedWedge B (AlternatingMap.pairedWedge B α₁ α₂)
      (AlternatingMap.pairedWedge B α₃ α₄)).domDomCongr (finCongr (Nat.add_assoc 1 1 2))) =
      AlternatingMap.pairedWedge B (AlternatingMap.pairedWedge B α₁ α₂)
        (AlternatingMap.pairedWedge B α₃ α₄) := by
    ext v; rfl
  rw [hre] at hassoc
  refine ext_four fun x y z w ↦ ?_
  rw [← eval4_def, ← eval4_def, eval4_incl, ← hassoc, pairedWedge_two_two_apply]
  simp only [eval4_add, eval4_symProd, AlternatingMap.pairedWedge_one_one_apply, B,
    LinearMap.mul_apply']
  ring

/-! ### 3. Direct-Sum Decomposition When `3` Is Invertible -/

section Splitting

variable [Invertible (3 : R)]

/-- When `3` is invertible in `R`, the wedge map `SymDoubleTwoForm.wedge` is surjective with right
inverse `⅟3 • incl R M`. -/
theorem wedge_surjective : Function.Surjective (wedge R M) := fun η ↦
  ⟨⅟(3 : R) • incl R M η, by
    rw [LinearMap.map_smul, wedge_incl, smul_smul, invOf_mul_self, one_smul]⟩

/-- Direct-sum decomposition `SymDoubleTwoForm R M = bianchiSubmodule R M ⊕ range (incl R M)`
when `3` is invertible in `R`. -/
theorem isCompl_bianchiSubmodule_range_incl :
    IsCompl (bianchiSubmodule R M) (LinearMap.range (incl R M)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun ω ⟨hker, η, hη⟩ ↦ ?_, fun ω _ ↦ ?_⟩
  · have hw := congrArg (wedge R M) hη
    rw [wedge_incl, mem_bianchiSubmodule_iff.mp hker] at hw
    have hη0 : η = 0 := by
      have h := congrArg (⅟(3 : R) • ·) hw.symm
      rwa [smul_smul, invOf_mul_self, one_smul, smul_zero, eq_comm] at h
    rw [← hη, hη0, LinearMap.map_zero, Submodule.mem_bot]
  · refine Submodule.mem_sup.mpr
      ⟨ω - ⅟(3 : R) • incl R M (wedge R M ω), ?_, ⅟(3 : R) • incl R M (wedge R M ω),
        ⟨⅟(3 : R) • wedge R M ω, by rw [LinearMap.map_smul]⟩, sub_add_cancel _ _⟩
    rw [mem_bianchiSubmodule_iff, LinearMap.map_sub, LinearMap.map_smul, wedge_incl, smul_smul,
      invOf_mul_self, one_smul, sub_self]

variable (R M) in
/-- Canonical `R`-linear isomorphism `SymDoubleTwoForm R M ≃ₗ[R] bianchiSubmodule R M × Λ⁴(M)`
splitting `ω ↦ (ω - ⅟3 • incl(∧ω), ⅟3 • ∧ω)` when `3` is invertible in `R`. -/
def decompEquiv :
    SymDoubleTwoForm R M ≃ₗ[R] (bianchiSubmodule R M × (M [⋀^Fin 4]→ₗ[R] R)) where
  toFun ω :=
    (⟨ω - ⅟(3 : R) • incl R M (wedge R M ω), by
        rw [mem_bianchiSubmodule_iff, LinearMap.map_sub, LinearMap.map_smul, wedge_incl, smul_smul,
          invOf_mul_self, one_smul, sub_self]⟩,
     ⅟(3 : R) • wedge R M ω)
  invFun p := p.1.val + incl R M p.2
  map_add' ω₁ ω₂ := by
    refine Prod.ext (Subtype.ext (ext fun u v ↦ ?_)) (AlternatingMap.ext fun v ↦ ?_)
    · simp only [Prod.fst_add, Submodule.coe_add, add_apply, LinearMap.map_add,
        smul_add, Submodule.coe_sub, sub_apply]
      ring
    · simp only [Prod.snd_add, add_apply, smul_apply, LinearMap.map_add, smul_eq_mul]
      ring
  map_smul' c ω := by
    refine Prod.ext (Subtype.ext (ext fun u v ↦ ?_)) (AlternatingMap.ext fun v ↦ ?_)
    · simp only [Prod.smul_fst, Submodule.coe_smul, Submodule.coe_sub, smul_apply, sub_apply,
        LinearMap.map_smul, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_snd, RingHom.id_apply, smul_apply, LinearMap.map_smul, smul_eq_mul]
      ring
  left_inv ω := by
    simp only [LinearMap.map_smul, sub_add_cancel]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [LinearMap.map_add, mem_bianchiSubmodule_iff.mp p.1.property, zero_add, wedge_incl]
      rw [LinearMap.map_smul_of_tower, smul_smul, invOf_mul_self, one_smul, add_sub_cancel_right]
    · simp only [LinearMap.map_add, mem_bianchiSubmodule_iff.mp p.1.property, zero_add, wedge_incl,
        smul_smul, invOf_mul_self, one_smul]

/-- Forward action of `SymDoubleTwoForm.decompEquiv`. -/
@[simp, grind =]
theorem decompEquiv_apply (ω : SymDoubleTwoForm R M) :
    decompEquiv R M ω =
      (⟨ω - ⅟(3 : R) • incl R M (wedge R M ω), by
        rw [mem_bianchiSubmodule_iff, LinearMap.map_sub, LinearMap.map_smul, wedge_incl, smul_smul,
          invOf_mul_self, one_smul, sub_self]⟩,
       ⅟(3 : R) • wedge R M ω) := by
  rw [decompEquiv]; rfl

/-- Inverse action of `SymDoubleTwoForm.decompEquiv`. -/
@[simp, grind =]
theorem decompEquiv_symm_apply (p : bianchiSubmodule R M × (M [⋀^Fin 4]→ₗ[R] R)) :
    (decompEquiv R M).symm p = p.1.val + incl R M p.2 := by
  rw [decompEquiv]; rfl

end Splitting

end WedgeAndBianchi

/-! ### 4. Polynomial Rank Formulas -/

section RankFormulas

private lemma multichoose_one_right' (n : ℕ) : Nat.multichoose n 1 = n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.multichoose_succ_succ, ih, Nat.multichoose_zero_right]

private lemma multichoose_two_eq (k : ℕ) : Nat.multichoose k 2 = (k + 1).choose 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.multichoose_succ_succ, ih, multichoose_one_right']
    conv_rhs => rw [Nat.choose_succ_succ]
    rw [Nat.choose_one_right, add_comm]

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rcases m with _ | m
  · simp
  · have hm := Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
    rw [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, mul_one, Nat.sub_zero, Nat.add_sub_cancel,
      mul_comm m (m + 1)] at hm
    exact hm.symm

private lemma choose_two_add_one_choose_two_mul_eight (n : ℕ) :
    8 * ((n.choose 2 + 1).choose 2) = n * (n - 1) * (n ^ 2 - n + 2) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have h2 : n + 2 - 1 = n + 1 := by omega
    have h4 : (n + 2) ^ 2 ≥ n + 2 := by nlinarith
    have hd1 : (2 : ℤ) * ((n + 2).choose 2 : ℤ) = ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
      have hm := two_mul_choose_two (n + 2)
      rw [h2] at hm
      zify at hm
      exact hm
    have hd2 : (2 : ℤ) * (((n + 2).choose 2 + 1).choose 2 : ℤ) =
        (((n + 2).choose 2 : ℤ) + 1) * ((n + 2).choose 2 : ℤ) := by
      have hm := two_mul_choose_two ((n + 2).choose 2 + 1)
      rw [Nat.add_sub_cancel] at hm
      zify at hm
      exact hm
    zify [h2, h4]
    nlinarith

private lemma choose_four_le_sym (n : ℕ) :
    n.choose 4 ≤ (n.choose 2 + 1).choose 2 := by
  have hm1 := choose_two_add_one_choose_two_mul_eight n
  have hm2 : 24 * n.choose 4 = n.descFactorial 4 := by
    simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose n 4).symm
  rcases n with _ | _ | _ | _ | n
  · simp
  · simp [Nat.choose]
  · simp [Nat.choose]
  · simp [Nat.choose]
  · have hd : (n + 4).descFactorial 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hd] at hm2
    have hsub : n + 4 - 1 = n + 3 := by omega
    have h1 : (n + 4) ^ 2 ≥ n + 4 := by nlinarith
    rw [hsub] at hm1
    zify [h1] at hm1 hm2 ⊢
    nlinarith

private lemma bianchi_rank_arith (n : ℕ) :
    12 * ((n.choose 2 + 1).choose 2 - n.choose 4) = n ^ 2 * (n + 1) * (n - 1) := by
  have hle := choose_four_le_sym n
  have hm1 := choose_two_add_one_choose_two_mul_eight n
  have hm2 : 24 * n.choose 4 = n.descFactorial 4 := by
    simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose n 4).symm
  rcases n with _ | _ | _ | _ | n
  · simp
  · simp [Nat.choose]
  · simp [Nat.choose]
  · simp [Nat.choose]
  · have hd : (n + 4).descFactorial 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hd] at hm2
    have hsub : n + 4 - 1 = n + 3 := by omega
    have h1 : (n + 4) ^ 2 ≥ n + 4 := by nlinarith
    rw [hsub] at hm1 ⊢
    zify [hle, h1] at hm1 hm2 ⊢
    linarith

/-- Exact binomial rank formula for symmetric double `2`-forms on a finite free module over a
commutative ring satisfying the strong rank condition with `2` invertible:
`rank(SymDoubleTwoForm R M) = ((n choose 2) + 1) choose 2`, where `n = finrank R M`. -/
theorem finrank_symDoubleTwoForm_eq_choose {R : Type} {M : Type*} [CommRing R]
    [StrongRankCondition R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    Module.finrank R (SymDoubleTwoForm R M) =
      ((Module.finrank R M).choose 2 + 1).choose 2 := by
  rw [← LinearEquiv.finrank_eq (symPowerEquiv R M), SymmetricPower.finrank_eq,
    AlternatingMap.finrank_eq_choose R M 2, multichoose_two_eq]

/-- Polynomial identity `8 * rank(SymDoubleTwoForm R M) = n * (n - 1) * (n ^ 2 - n + 2)`. -/
theorem eight_mul_finrank_symDoubleTwoForm {R : Type} {M : Type*} [CommRing R]
    [StrongRankCondition R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    8 * Module.finrank R (SymDoubleTwoForm R M) =
      Module.finrank R M * (Module.finrank R M - 1) *
        (Module.finrank R M ^ 2 - Module.finrank R M + 2) := by
  rw [finrank_symDoubleTwoForm_eq_choose]
  exact choose_two_add_one_choose_two_mul_eight (Module.finrank R M)

/-- Exact rank formula `rank(SymDoubleTwoForm R M) = n * (n - 1) * (n ^ 2 - n + 2) / 8`
(with exact divisibility). -/
theorem finrank_symDoubleTwoForm {R : Type} {M : Type*} [CommRing R]
    [StrongRankCondition R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    Module.finrank R (SymDoubleTwoForm R M) =
      Module.finrank R M * (Module.finrank R M - 1) *
        (Module.finrank R M ^ 2 - Module.finrank R M + 2) / 8 := by
  rw [← eight_mul_finrank_symDoubleTwoForm (R := R) (M := M), Nat.mul_div_cancel_left _ (by omega)]

/-- Binomial rank formula for the Bianchi kernel when `bianchiSubmodule R M` is free. -/
theorem finrank_bianchiSubmodule_eq_choose_of_free {R : Type} {M : Type*} [CommRing R]
    [StrongRankCondition R] [Invertible (2 : R)] [Invertible (3 : R)]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [Module.Free R (bianchiSubmodule R M)] :
    Module.finrank R (bianchiSubmodule R M) =
      ((Module.finrank R M).choose 2 + 1).choose 2 - (Module.finrank R M).choose 4 := by
  have hfin : Module.Finite R (bianchiSubmodule R M) :=
    Module.Finite.of_surjective (LinearMap.fst R _ _ ∘ₗ (decompEquiv R M).toLinearMap)
      (fun p ↦ ⟨(decompEquiv R M).symm (p, 0), by simp [mem_bianchiSubmodule_iff.mp p.property]⟩)
  have hprod := Module.finrank_prod (R := R) (M := bianchiSubmodule R M) (M' := M [⋀^Fin 4]→ₗ[R] R)
  rw [← LinearEquiv.finrank_eq (decompEquiv R M),
    finrank_symDoubleTwoForm_eq_choose (R := R) (M := M),
    AlternatingMap.finrank_eq_choose R M 4] at hprod
  omega

/-- Polynomial identity `12 * rank(bianchiSubmodule R M) = n ^ 2 * (n + 1) * (n - 1)` over a
field with `2` and `3` invertible. -/
theorem twelve_mul_finrank_bianchiSubmodule {R : Type} {M : Type*} [Field R]
    [Invertible (2 : R)] [Invertible (3 : R)] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    12 * Module.finrank R (bianchiSubmodule R M) =
      Module.finrank R M ^ 2 * (Module.finrank R M + 1) * (Module.finrank R M - 1) := by
  let : Module.Free R (bianchiSubmodule R M) :=
    @Module.Free.of_divisionRing R (bianchiSubmodule R M) _
      (instAddCommGroupBianchi (R := R) (M := M)) (instModuleBianchi (R := R) (M := M))
  rw [finrank_bianchiSubmodule_eq_choose_of_free (R := R) (M := M)]
  exact bianchi_rank_arith (Module.finrank R M)

/-- Exact rank formula `rank(bianchiSubmodule R M) = n ^ 2 * (n + 1) * (n - 1) / 12` over a field
with `2` and `3` invertible (with exact divisibility). -/
theorem finrank_bianchiSubmodule {R : Type} {M : Type*} [Field R]
    [Invertible (2 : R)] [Invertible (3 : R)] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.finrank R (bianchiSubmodule R M) =
      Module.finrank R M ^ 2 * (Module.finrank R M + 1) * (Module.finrank R M - 1) / 12 := by
  rw [← twelve_mul_finrank_bianchiSubmodule (R := R) (M := M), Nat.mul_div_cancel_left _ (by omega)]

end RankFormulas

/-! ### 5. Dimension-`4` Witness and Characteristic-`3` Sharpness Counterexample -/

section Witnesses

private noncomputable def stdTwoForm {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) :
    (Fin n → R) [⋀^Fin 2]→ₗ[R] R :=
  AlternatingMap.pairedWedge (LinearMap.mul R R)
    ((Pi.basisFun R (Fin n)).alternatingElem 1 (Set.powersetCard.ofSingleton i))
    ((Pi.basisFun R (Fin n)).alternatingElem 1 (Set.powersetCard.ofSingleton j))

private lemma stdTwoForm_apply {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n)
    (u v : Fin n → R) :
    stdTwoForm i j ![u, v] = u i * v j - v i * u j := by
  rw [stdTwoForm, AlternatingMap.pairedWedge_one_one_apply]
  simp only [Module.Basis.alternatingElem_one_ofSingleton_apply, LinearMap.mul_apply',
    Module.Basis.coord_apply, Pi.basisFun_repr, Matrix.cons_val_zero]

/-- Non-vacuity witness: on `Fin 4 → ℝ`, the Bianchi kernel `bianchiSubmodule ℝ (Fin 4 → ℝ)` has
dimension `20` and contains the nonzero curvature-type double form
`γ₀₁₂₃ = dx₀₂ ⊙ dx₃₁ - dx₀₃ ⊙ dx₁₂`. -/
theorem exists_bianchiSubmodule_ne_zero_fin_four :
    ∃ ω : SymDoubleTwoForm ℝ (Fin 4 → ℝ),
      ω ∈ bianchiSubmodule ℝ (Fin 4 → ℝ) ∧
        ω ≠ 0 ∧
        Module.finrank ℝ (bianchiSubmodule ℝ (Fin 4 → ℝ)) = 20 := by
  let γ : SymDoubleTwoForm ℝ (Fin 4 → ℝ) :=
    symProd (stdTwoForm 0 2) (stdTwoForm 3 1) - symProd (stdTwoForm 0 3) (stdTwoForm 1 2)
  have hker : γ ∈ bianchiSubmodule ℝ (Fin 4 → ℝ) := by
    rw [mem_bianchiSubmodule_iff]
    ext v
    simp only [γ, LinearMap.map_sub, wedge_symProd, sub_apply, zero_apply, sub_eq_zero]
    rw [fin_four_eq_cons v, pairedWedge_two_two_apply, pairedWedge_two_two_apply]
    simp only [stdTwoForm_apply]
    ring
  have hne : γ ≠ 0 := by
    intro h
    have hev := congrArg (fun ω : SymDoubleTwoForm ℝ (Fin 4 → ℝ) ↦
      eval4 ω (Pi.single 0 1) (Pi.single 2 1) (Pi.single 3 1) (Pi.single 1 1)) h
    simp only [γ, eval4_sub, eval4_symProd, eval4_zero, stdTwoForm_apply] at hev
    norm_num [Pi.single_apply] at hev
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3 : ℝ) := invertibleOfNonzero (by norm_num)
  have hrank : Module.finrank ℝ (bianchiSubmodule ℝ (Fin 4 → ℝ)) = 20 := by
    rw [finrank_bianchiSubmodule (R := ℝ) (M := Fin 4 → ℝ), Module.finrank_fin_fun]
    norm_num
  exact ⟨γ, hker, hne, hrank⟩

/-- Sharpness witness for `Invertible (3 : R)`: over `ZMod 3` on `Fin 4 → ZMod 3`, the natural
inclusion `incl _ _ det` is nonzero yet lies inside `bianchiSubmodule (ZMod 3) (Fin 4 → ZMod 3)`,
showing that `bianchiSubmodule` and `range (incl)` fail to be complementary when `3 = 0`. -/
theorem exists_incl_mem_bianchiSubmodule_zmod_three :
    ∃ η : (Fin 4 → ZMod 3) [⋀^Fin 4]→ₗ[ZMod 3] ZMod 3,
      incl (ZMod 3) (Fin 4 → ZMod 3) η ≠ 0 ∧
        incl (ZMod 3) (Fin 4 → ZMod 3) η ∈ bianchiSubmodule (ZMod 3) (Fin 4 → ZMod 3) := by
  let b := Pi.basisFun (ZMod 3) (Fin 4)
  refine ⟨b.det, ?_, ?_⟩
  · intro h
    have hev := congrArg (fun ω : SymDoubleTwoForm (ZMod 3) (Fin 4 → ZMod 3) ↦
      eval4 ω (b 0) (b 1) (b 2) (b 3)) h
    simp only [eval4_incl, eval4_zero] at hev
    have hdet : b.det ![b 0, b 1, b 2, b 3] = 1 := by
      rw [show (![b 0, b 1, b 2, b 3] : Fin 4 → Fin 4 → ZMod 3) = b from by
        ext k; fin_cases k <;> rfl]
      exact b.det_self
    rw [hdet] at hev
    exact one_ne_zero hev
  · rw [mem_bianchiSubmodule_iff, wedge_incl]
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_smul]

end Witnesses

end SymDoubleTwoForm

end PaperLib

end
