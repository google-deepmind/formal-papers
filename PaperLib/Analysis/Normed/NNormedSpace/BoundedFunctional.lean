module

public import PaperLib.Analysis.Normed.NNormedSpace.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Bounded Multilinear `n`-Functionals and the `(n, n)`-Dual Banach Space

This module develops the multilinear `(n, 1)`-dual quotient characterization and the `(n, n)`-dual
Banach space `PaperLib.NormedSpace.BoundedNFunctional ν` of a Gähler `n`-normed real vector space
`(E, ν)` built on `PaperLib.NNorm n E` (`PaperLib.Analysis.Normed.NNormedSpace.Defs`), together
with the continuous linear isomorphism `PaperLib.NormedSpace.BoundedNFunctional.equivOfNNormEquiv`
induced by equivalent `n`-norms and its sharp two-sided dual-norm bounds.

## Main definitions

* `PaperLib.NormedSpace.multilinearQuotientSet`: quotient set computing the `(n, 1)`-dual norm of
  a continuous multilinear `n`-functional.
* `PaperLib.NormedSpace.BoundedNFunctional`: bundled `ν`-bounded multilinear `n`-functionals on
  `(E, ν)` for `ν : PaperLib.NNorm n E`, equipped with `FunLike`, `AddCommGroup`, `Module ℝ`,
  `NormedAddCommGroup`, `NormedSpace ℝ`, and Banach space `CompleteSpace` instances.
* `PaperLib.NormedSpace.BoundedNFunctional.toAlternatingMap`: alternating `n`-linear map induced by
  a `ν`-bounded `n`-functional.
* `PaperLib.NormedSpace.BoundedNFunctional.nDualQuotientSet`: `(n, n)`-dual quotient set of a
  bounded `n`-functional.
* `PaperLib.NormedSpace.BoundedNFunctional.equivOfNNormEquiv`: continuous linear isomorphism
  between `(n, n)`-dual Banach spaces induced by equivalent `n`-norms.

## Main results

* `PaperLib.NormedSpace.map_add_eq_sum_bool`, `PaperLib.NormedSpace.map_smul_eq_prod_mul`,
  `PaperLib.NormedSpace.le_norm_of_mem_multilinearQuotientSet`,
  `PaperLib.NormedSpace.bddAbove_multilinearQuotientSet`,
  `PaperLib.NormedSpace.nonempty_multilinearQuotientSet`,
  `PaperLib.NormedSpace.norm_eq_sSup_multilinearQuotientSet`: algebraic expansion and
  `(n, 1)`-dual supremum norm formula for `ContinuousMultilinearMap`.
* `PaperLib.NormedSpace.BoundedNFunctional.apply_eq_zero_of_not_linearIndependent`,
  `PaperLib.NormedSpace.BoundedNFunctional.apply_comp_perm`,
  `PaperLib.NormedSpace.BoundedNFunctional.apply_swap_two`: vanishing on linearly dependent
  `n`-tuples and alternating symmetry.
* `PaperLib.NormedSpace.BoundedNFunctional.norm_eq_sSup_nDualQuotientSet`,
  `PaperLib.NormedSpace.BoundedNFunctional.norm_equivOfNNormEquiv_bounds`: `(n, n)`-dual
  quotient-supremum norm formula and sharp two-sided dual-norm bounds under equivalent `n`-norms.

## References

* S. Gähler, *Lineare 2-normierte Räume*, Math. Nachr. **28** (1964), 1–43.
* S. Gähler, *Untersuchungen über verallgemeinerte $m$-metrische Räume. I*, Math. Nachr. **40**
  (1969), 165–189.
* H. Gunawan and M. Mashadi, *On $n$-normed spaces*, Int. J. Math. Math. Sci. **27** (2001),
  no. 10, 631–639.
* Y. E. P. Pangalela and H. Gunawan, *The $n$-dual space of the space of $p$-summable sequences*,
  Math. Bohem. **138** (2013), no. 4, 439–448.
* Akshay S. Rane, *A note on the 2-dual space of $L^p[0,1]$*, arXiv:2106.04394 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace NormedSpace

/-! ### Multilinear `n`-functionals and the `(n, 1)`-dual norm -/

section MultilinearAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- Binary-choice coordinatewise additivity expansion for a real multilinear `n`-functional. -/
theorem map_add_eq_sum_bool (f : (Fin n → E) →ₘₗ[ℝ] ℝ) (x y : Fin n → E) :
    f (x + y) = ∑ b : Fin n → Bool, f (fun i ↦ cond (b i) (x i) (y i)) := by
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun s i ↦ decide (i ∈ s)
      invFun := fun b ↦ Finset.univ.filter fun i ↦ b i = true
      left_inv := fun s ↦ by ext i; simp
      right_inv := fun b ↦ by ext i; rcases Bool.dichotomy (b i) with h | h <;> simp [h] }
  rw [f.map_add_univ x y, ← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg f ?_
  ext i; by_cases hi : i ∈ s <;> simp [e, Finset.piecewise, hi]

/-- Simultaneous coordinatewise homogeneity for a real multilinear `n`-functional. -/
theorem map_smul_eq_prod_mul (f : (Fin n → E) →ₘₗ[ℝ] ℝ) (c : Fin n → ℝ)
    (x : Fin n → E) : f (fun i ↦ c i • x i) = (∏ i, c i) * f x := by
  simpa [smul_eq_mul] using f.map_smul_univ c x

end MultilinearAlgebraic

section MultilinearNormed

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] {n : ℕ}

/-- The quotient set `{ |f x| / ∏ i, ‖x i‖ | ∀ i, ‖x i‖ ≠ 0 }` computing the `(n, 1)`-dual norm. -/
def multilinearQuotientSet (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ) : Set ℝ :=
  { r : ℝ | ∃ x : Fin n → E, (∀ i, ‖x i‖ ≠ 0) ∧ r = |f x| / ∏ i, ‖x i‖ }

/-- Definitional unfolding of `multilinearQuotientSet`. -/
theorem multilinearQuotientSet_def (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ) :
    multilinearQuotientSet f =
      { r : ℝ | ∃ x : Fin n → E, (∀ i, ‖x i‖ ≠ 0) ∧ r = |f x| / ∏ i, ‖x i‖ } := by rfl

/-- Membership characterization for `multilinearQuotientSet f`. -/
@[grind =]
theorem mem_multilinearQuotientSet_iff
    {f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ} {r : ℝ} :
    r ∈ multilinearQuotientSet f ↔
      ∃ x : Fin n → E, (∀ i, ‖x i‖ ≠ 0) ∧ r = |f x| / ∏ i, ‖x i‖ := by rfl

/-- Every element of `multilinearQuotientSet f` is at most `‖f‖`. -/
theorem le_norm_of_mem_multilinearQuotientSet
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ)
    {r : ℝ} (hr : r ∈ multilinearQuotientSet f) : r ≤ ‖f‖ :=
  let ⟨x, _, hx⟩ := hr
  hx ▸ by simpa [Real.norm_eq_abs] using f.ratio_le_opNorm x

/-- `multilinearQuotientSet f` is bounded above by `‖f‖`. -/
theorem bddAbove_multilinearQuotientSet (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ) :
    BddAbove (multilinearQuotientSet f) :=
  ⟨‖f‖, fun _ hr ↦ le_norm_of_mem_multilinearQuotientSet f hr⟩

/-- On a nontrivial real normed space, `multilinearQuotientSet f` is nonempty. -/
theorem nonempty_multilinearQuotientSet [Nontrivial E]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ) :
    (multilinearQuotientSet f).Nonempty :=
  let ⟨v, hv⟩ := exists_ne (0 : E)
  ⟨|f fun _ ↦ v| / ∏ _ : Fin n, ‖v‖, fun _ ↦ v, fun _ ↦ norm_ne_zero_iff.mpr hv, rfl⟩

/-- On a nontrivial real normed space, `‖f‖ = sSup (multilinearQuotientSet f)`. -/
theorem norm_eq_sSup_multilinearQuotientSet [Nontrivial E]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ) :
    ‖f‖ = sSup (multilinearQuotientSet f) := by
  apply le_antisymm
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩⟩ := nonempty_multilinearQuotientSet f
    have hsSup_nonneg : 0 ≤ sSup (multilinearQuotientSet f) :=
      (div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans
        (le_csSup (bddAbove_multilinearQuotientSet f) ⟨x₀, hx₀, rfl⟩)
    refine f.opNorm_le_bound hsSup_nonneg fun x ↦ ?_
    by_cases hzero : ∃ i, x i = 0
    · obtain ⟨i, hi⟩ := hzero
      rw [Real.norm_eq_abs, f.map_coord_zero i hi, abs_zero]
      exact mul_nonneg hsSup_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · push Not at hzero; rw [Real.norm_eq_abs]
      exact (div_le_iff₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hzero i))).mp <|
        le_csSup (bddAbove_multilinearQuotientSet f)
          ⟨x, fun i ↦ norm_ne_zero_iff.mpr (hzero i), rfl⟩
  · refine csSup_le (nonempty_multilinearQuotientSet f) fun _ ⟨x, _, hr⟩ ↦ ?_
    exact hr ▸ by simpa [Real.norm_eq_abs] using f.ratio_le_opNorm x

end MultilinearNormed

/-! ### Bounded `n`-functionals and the `(n, n)`-dual Banach space -/

section BoundedNFunctional

/-- A `ν`-bounded multilinear `n`-functional on `(E, ν)`, i.e. an element of the `(n, n)`-dual
consisting of multilinear maps `f : (Fin n → E) → ℝ` with `|f x| ≤ K * ν x` for some `K ≥ 0`. -/
@[ext]
structure BoundedNFunctional {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (ν : NNorm n E) where
  /-- Underlying real multilinear `n`-functional on `E`. -/
  toMultilinearMap : (Fin n → E) →ₘₗ[ℝ] ℝ
  /-- Existence of a nonnegative Lipschitz-type constant relative to `ν`. -/
  exists_bound' : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin n → E, |toMultilinearMap x| ≤ K * ν x

namespace BoundedNFunctional

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {ν : NNorm n E}

/-- Coercion of a bounded `n`-functional to a function `(Fin n → E) → ℝ`. -/
instance instFunLike : FunLike (BoundedNFunctional ν) (Fin n → E) ℝ where
  coe f := f.toMultilinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =]
theorem toMultilinearMap_apply (f : BoundedNFunctional ν) (x : Fin n → E) :
    f.toMultilinearMap x = f x := rfl

@[simp, grind =]
theorem coe_mk (f : (Fin n → E) →ₘₗ[ℝ] ℝ) (h) :
    ⇑(⟨f, h⟩ : BoundedNFunctional ν) = f := rfl

/-- Zero bounded `n`-functional. -/
instance instZero : Zero (BoundedNFunctional ν) := ⟨⟨0, 0, le_rfl, fun _ ↦ by simp⟩⟩

/-- Sum of two bounded `n`-functionals. -/
instance instAdd : Add (BoundedNFunctional ν) where
  add f g := ⟨f.toMultilinearMap + g.toMultilinearMap,
    let ⟨K₁, h₁0, h₁⟩ := f.exists_bound'
    let ⟨K₂, h₂0, h₂⟩ := g.exists_bound'
    ⟨K₁ + K₂, add_nonneg h₁0 h₂0, fun x ↦ by
      simpa [add_mul] using (abs_add_le (f x) (g x)).trans (add_le_add (h₁ x) (h₂ x))⟩⟩

/-- Negation of a bounded `n`-functional. -/
instance instNeg : Neg (BoundedNFunctional ν) where
  neg f := ⟨-f.toMultilinearMap,
    let ⟨K, h0, h⟩ := f.exists_bound'
    ⟨K, h0, fun x ↦ by simpa using h x⟩⟩

/-- Difference of two bounded `n`-functionals. -/
instance instSub : Sub (BoundedNFunctional ν) where
  sub f g := ⟨f.toMultilinearMap - g.toMultilinearMap,
    let ⟨K₁, h₁0, h₁⟩ := f.exists_bound'
    let ⟨K₂, h₂0, h₂⟩ := g.exists_bound'
    ⟨K₁ + K₂, add_nonneg h₁0 h₂0, fun x ↦ by
      simpa [add_mul] using (abs_sub (f x) (g x)).trans (add_le_add (h₁ x) (h₂ x))⟩⟩

/-- Scalar multiplication of a bounded `n`-functional by `c : ℝ`. -/
instance instSMulReal : SMul ℝ (BoundedNFunctional ν) where
  smul c f := ⟨c • f.toMultilinearMap,
    let ⟨K, h0, h⟩ := f.exists_bound'
    ⟨|c| * K, mul_nonneg (abs_nonneg c) h0, fun x ↦ by
      simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)⟩⟩

@[simp, grind =]
theorem zero_apply (x : Fin n → E) : (0 : BoundedNFunctional ν) x = 0 := rfl

@[simp, grind =]
theorem add_apply (f g : BoundedNFunctional ν) (x : Fin n → E) :
    (f + g) x = f x + g x := rfl

@[simp, grind =]
theorem neg_apply (f : BoundedNFunctional ν) (x : Fin n → E) : (-f) x = -f x := rfl

@[simp, grind =]
theorem sub_apply (f g : BoundedNFunctional ν) (x : Fin n → E) :
    (f - g) x = f x - g x := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (f : BoundedNFunctional ν) (x : Fin n → E) :
    (c • f) x = c * f x := rfl

/-- Additive commutative group structure on `BoundedNFunctional ν`. -/
instance instAddCommGroup : AddCommGroup (BoundedNFunctional ν) :=
  { add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext; exact zero_add _
    add_zero := fun _ ↦ by ext; exact add_zero _
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _
    nsmul := fun m f ↦ (m : ℝ) • f
    neg_add_cancel := fun _ ↦ by ext; exact neg_add_cancel _
    zsmul := fun z f ↦ (z : ℝ) • f
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _
    nsmul_zero := fun f ↦ by ext x; change ((0 : ℕ) : ℝ) * f x = 0; simp
    nsmul_succ := fun m f ↦ by
      ext x; change ((m + 1 : ℕ) : ℝ) * f x = (m : ℝ) * f x + f x; push_cast; ring
    zsmul_zero' := fun f ↦ by ext x; change ((0 : ℤ) : ℝ) * f x = 0; simp
    zsmul_succ' := fun m f ↦ by
      ext x; change ((Int.ofNat (m + 1) : ℤ) : ℝ) * f x = (Int.ofNat m : ℝ) * f x + f x
      simp; ring
    zsmul_neg' := fun m f ↦ by
      ext x; change ((Int.negSucc m : ℤ) : ℝ) * f x = -(((m + 1 : ℕ) : ℝ) * f x)
      push_cast; ring }

/-- Real vector space structure on `BoundedNFunctional ν`. -/
instance instModule : Module ℝ (BoundedNFunctional ν) where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  zero_smul _ := by ext; exact zero_mul _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _

/-- Every `ν`-bounded `n`-functional vanishes on every `ℝ`-linearly dependent `n`-tuple. -/
theorem apply_eq_zero_of_not_linearIndependent (f : BoundedNFunctional ν) {x : Fin n → E}
    (hx : ¬ LinearIndependent ℝ x) : f x = 0 :=
  let ⟨_, _, hK⟩ := f.exists_bound'
  abs_nonpos_iff.mp (by simpa [(ν.apply_eq_zero_iff x).mpr hx] using hK x)

/-- Every `ν`-bounded `n`-functional is an alternating `n`-linear map on `E`. -/
def toAlternatingMap (f : BoundedNFunctional ν) : AlternatingMap ℝ E ℝ (Fin n) :=
  { f.toMultilinearMap with
    map_eq_zero_of_eq' := fun x i j h hij ↦ f.apply_eq_zero_of_not_linearIndependent (x := x)
      fun hx ↦ by have hij' : i = j := hx.injective h; exact hij hij' }

@[simp, grind =]
theorem toAlternatingMap_apply (f : BoundedNFunctional ν) (x : Fin n → E) :
    f.toAlternatingMap x = f x := by rfl

/-- Permuting the arguments of a bounded `n`-functional multiplies its value by `Perm.sign σ`. -/
theorem apply_comp_perm (f : BoundedNFunctional ν) (x : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    f (x ∘ σ) = Equiv.Perm.sign σ • f x := f.toAlternatingMap.map_perm x σ

/-- Every bounded `2`-functional on a linear `2`-normed space is antisymmetric. -/
theorem apply_swap_two {ν₂ : NNorm 2 E} (f : BoundedNFunctional ν₂) (u v : E) :
    f ![v, u] = -f ![u, v] := by
  have hswap : (![v, u] : Fin 2 → E) = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [hswap]; exact f.toAlternatingMap.map_swap ![u, v] (by decide)

/-- Normed additive commutative group structure on the `(n, n)`-dual `BoundedNFunctional ν`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedNFunctional ν) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ sInf { K : ℝ | 0 ≤ K ∧ ∀ x : Fin n → E, |f x| ≤ K * ν x }
      map_zero' := le_antisymm
        (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun _ ↦ by simp⟩)
        (le_csInf (0 : BoundedNFunctional ν).exists_bound' fun _ h ↦ h.1)
      add_le' := fun f g ↦ by
        have hmem (h : BoundedNFunctional ν) :
            0 ≤ sInf { K : ℝ | 0 ≤ K ∧ ∀ x : Fin n → E, |h x| ≤ K * ν x } ∧
              ∀ x : Fin n → E,
                |h x| ≤ sInf { K : ℝ | 0 ≤ K ∧ ∀ x : Fin n → E, |h x| ≤ K * ν x } * ν x := by
          refine ⟨le_csInf h.exists_bound' fun _ hK ↦ hK.1, fun x ↦ ?_⟩
          by_cases hx : ν x = 0
          · simp [h.apply_eq_zero_of_not_linearIndependent ((ν.apply_eq_zero_iff x).mp hx), hx]
          · have hpos : 0 < ν x := lt_of_le_of_ne (ν.apply_nonneg x) (Ne.symm hx)
            refine (div_le_iff₀ hpos).mp (le_csInf h.exists_bound' fun K hK ↦ ?_)
            exact (div_le_iff₀ hpos).mpr (hK.2 x)
        refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨add_nonneg (hmem f).1 (hmem g).1, fun x ↦ ?_⟩
        simpa [add_mul] using
          (abs_add_le (f x) (g x)).trans (add_le_add ((hmem f).2 x) ((hmem g).2 x))
      neg' := fun f ↦ by
        congr 1; ext K; simp
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        ext x
        by_cases hx : ν x = 0
        · exact f.apply_eq_zero_of_not_linearIndependent ((ν.apply_eq_zero_iff x).mp hx)
        · have hpos : 0 < ν x := lt_of_le_of_ne (ν.apply_nonneg x) (Ne.symm hx)
          have hle : |f x| / ν x ≤ 0 := hf ▸ le_csInf f.exists_bound' fun K hK ↦
            (div_le_iff₀ hpos).mpr (hK.2 x)
          exact abs_nonpos_iff.mp (by simpa using (div_le_iff₀ hpos).mp hle) }

/-- Definitional characterization of the `(n, n)`-dual norm on `BoundedNFunctional ν`. -/
theorem norm_def (f : BoundedNFunctional ν) :
    ‖f‖ = sInf { K : ℝ | 0 ≤ K ∧ ∀ x : Fin n → E, |f x| ≤ K * ν x } := rfl

/-- Fundamental pointwise bound `|f x| ≤ ‖f‖ * ν x` for a bounded `n`-functional. -/
theorem abs_apply_le_norm_mul (f : BoundedNFunctional ν) (x : Fin n → E) :
    |f x| ≤ ‖f‖ * ν x := by
  by_cases hx : ν x = 0
  · simp [f.apply_eq_zero_of_not_linearIndependent ((ν.apply_eq_zero_iff x).mp hx), hx]
  · have hpos : 0 < ν x := lt_of_le_of_ne (ν.apply_nonneg x) (Ne.symm hx)
    refine (div_le_iff₀ hpos).mp ?_
    rw [norm_def]
    exact le_csInf f.exists_bound' fun K hK ↦ (div_le_iff₀ hpos).mpr (hK.2 x)

/-- For `K ≥ 0`, `‖f‖ ≤ K` holds if and only if `|f x| ≤ K * ν x` for all `x`. -/
theorem norm_le_iff (f : BoundedNFunctional ν) {K : ℝ} (hK : 0 ≤ K) :
    ‖f‖ ≤ K ↔ ∀ x : Fin n → E, |f x| ≤ K * ν x :=
  ⟨fun h x ↦ (f.abs_apply_le_norm_mul x).trans (mul_le_mul_of_nonneg_right h (ν.apply_nonneg x)),
    fun h ↦ by rw [norm_def]; exact csInf_le ⟨0, fun _ hb ↦ hb.1⟩ ⟨hK, h⟩⟩

/-- Real normed space structure on the `(n, n)`-dual `BoundedNFunctional ν`. -/
noncomputable instance instNormedSpace : _root_.NormedSpace ℝ (BoundedNFunctional ν) where
  norm_smul_le c f :=
    (norm_le_iff (c • f) (mul_nonneg (abs_nonneg c) (norm_nonneg f))).mpr fun x ↦ by
      simpa [abs_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (f.abs_apply_le_norm_mul x) (abs_nonneg c)

/-- Banach space completeness of the `(n, n)`-dual `BoundedNFunctional ν`. -/
instance instCompleteSpace : CompleteSpace (BoundedNFunctional ν) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : Fin n → E, ∃ y : ℝ, Filter.Tendsto (fun k ↦ u k x) Filter.atTop (nhds y) := by
    intro x; refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hpos : 0 < ν x + 1 := by linarith [ν.apply_nonneg x]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / (ν x + 1)) (div_pos hε hpos)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hkm : ‖u k - u m‖ < ε / (ν x + 1) := by simpa [dist_eq_norm] using hN k hk m hm
    rw [Real.dist_eq]
    calc
      |u k x - u m x| ≤ ‖u k - u m‖ * ν x := (u k - u m).abs_apply_le_norm_mul x
      _ ≤ ‖u k - u m‖ * (ν x + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ε / (ν x + 1) * (ν x + 1) := mul_lt_mul_of_pos_right hkm hpos
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  choose gFun hgFun using hpt
  let gMulti : (Fin n → E) →ₘₗ[ℝ] ℝ :=
    { toFun := gFun
      map_update_add' := fun x i v w ↦ tendsto_nhds_unique (hgFun (Function.update x i (v + w))) <|
        by rw [show (fun k ↦ u k (Function.update x i (v + w))) =
             fun k ↦ u k (Function.update x i v) + u k (Function.update x i w) from
               funext fun k ↦ (u k).toMultilinearMap.map_update_add x i v w]
           exact (hgFun _).add (hgFun _)
      map_update_smul' := fun x i c v ↦ tendsto_nhds_unique (hgFun (Function.update x i (c • v))) <|
        by rw [show (fun k ↦ u k (Function.update x i (c • v))) =
             fun k ↦ c * u k (Function.update x i v) from
               funext fun k ↦
                 ((u k).toMultilinearMap.map_update_smul x i c v).trans (smul_eq_mul c _)]
           exact (hgFun _).const_mul c }
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hgBound : ∀ x : Fin n → E, |gFun x| ≤ (‖u N₀‖ + 1) * ν x := fun x ↦ by
    refine le_of_tendsto (hgFun x).abs ?_; filter_upwards [Filter.eventually_ge_atTop N₀] with k hk
    have hdist : ‖u k - u N₀‖ ≤ 1 := by simpa [dist_eq_norm] using (hN₀ k hk N₀ le_rfl).le
    have htri := norm_add_le (u N₀) (u k - u N₀); rw [add_sub_cancel] at htri
    exact ((u k).abs_apply_le_norm_mul x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (ν.apply_nonneg x))
  let g : BoundedNFunctional ν := ⟨gMulti, ‖u N₀‖ + 1, by positivity, hgBound⟩
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
  have hle : ‖u k - g‖ ≤ ε / 2 := (norm_le_iff (u k - g) (half_pos hε).le).mpr fun x ↦ by
    refine le_of_tendsto ((tendsto_const_nhds.sub (hgFun x)).abs) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hkm : ‖u k - u m‖ ≤ ε / 2 := by simpa [dist_eq_norm] using (hN k hk m hm).le
    exact ((u k - u m).abs_apply_le_norm_mul x).trans
      (mul_le_mul_of_nonneg_right hkm (ν.apply_nonneg x))
  linarith

/-- The `(n, n)`-dual quotient set `{ |f x| / ν x | ν x ≠ 0 }` of a bounded `n`-functional `f`. -/
def nDualQuotientSet (f : BoundedNFunctional ν) : Set ℝ :=
  { r : ℝ | ∃ x : Fin n → E, ν x ≠ 0 ∧ r = |f x| / ν x }

/-- Definitional unfolding of `nDualQuotientSet`. -/
theorem nDualQuotientSet_def (f : BoundedNFunctional ν) :
    f.nDualQuotientSet = { r : ℝ | ∃ x : Fin n → E, ν x ≠ 0 ∧ r = |f x| / ν x } := by rfl

/-- Membership characterization for `f.nDualQuotientSet`. -/
@[grind =]
theorem mem_nDualQuotientSet_iff {f : BoundedNFunctional ν} {r : ℝ} :
    r ∈ f.nDualQuotientSet ↔ ∃ x : Fin n → E, ν x ≠ 0 ∧ r = |f x| / ν x := by rfl

/-- `f.nDualQuotientSet` is bounded above by `‖f‖`. -/
theorem bddAbove_nDualQuotientSet (f : BoundedNFunctional ν) : BddAbove f.nDualQuotientSet :=
  ⟨‖f‖, fun _ ⟨x, hx, hr⟩ ↦ hr ▸
    (div_le_iff₀ (lt_of_le_of_ne (ν.apply_nonneg x) hx.symm)).mpr (f.abs_apply_le_norm_mul x)⟩

/-- Whenever `ν` does not vanish identically, `f.nDualQuotientSet` is nonempty. -/
theorem nonempty_nDualQuotientSet (f : BoundedNFunctional ν) (hν : ∃ x : Fin n → E, ν x ≠ 0) :
    f.nDualQuotientSet.Nonempty := let ⟨x, hx⟩ := hν; ⟨|f x| / ν x, x, hx, rfl⟩

/-- Unconditional quotient-supremum formula `‖f‖ = sSup f.nDualQuotientSet`. -/
theorem norm_eq_sSup_nDualQuotientSet (f : BoundedNFunctional ν) :
    ‖f‖ = sSup f.nDualQuotientSet := by
  by_cases hν : ∃ x : Fin n → E, ν x ≠ 0
  · apply le_antisymm
    · obtain ⟨x₀, hx₀⟩ := hν
      have hsSup_nonneg : 0 ≤ sSup f.nDualQuotientSet :=
        (div_nonneg (abs_nonneg _) (ν.apply_nonneg x₀)).trans
          (le_csSup f.bddAbove_nDualQuotientSet ⟨x₀, hx₀, rfl⟩)
      refine (f.norm_le_iff hsSup_nonneg).mpr fun x ↦ ?_
      by_cases hx : ν x = 0
      · simp [f.apply_eq_zero_of_not_linearIndependent ((ν.apply_eq_zero_iff x).mp hx), hx]
      · exact (div_le_iff₀ (lt_of_le_of_ne (ν.apply_nonneg x) (Ne.symm hx))).mp
          (le_csSup f.bddAbove_nDualQuotientSet ⟨x, hx, rfl⟩)
    · refine csSup_le (f.nonempty_nDualQuotientSet hν) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ ?_
      exact (div_le_iff₀ (lt_of_le_of_ne (ν.apply_nonneg x) hx.symm)).mpr
        (f.abs_apply_le_norm_mul x)
  · push Not at hν
    have hf0 : ‖f‖ = 0 := le_antisymm ((f.norm_le_iff le_rfl).mpr fun x ↦ by
      simp [f.apply_eq_zero_of_not_linearIndependent ((ν.apply_eq_zero_iff x).mp (hν x)), hν x])
      (norm_nonneg f)
    have hempty : f.nDualQuotientSet = ∅ := by ext r; simp [mem_nDualQuotientSet_iff, hν]
    simp [hf0, hempty]

section Equiv

variable {ν₁ ν₂ : NNorm n E} {c₁ c₂ : ℝ}

private lemma bound_of_le_nnorm (hc : 0 < c₁) (hν : ∀ x : Fin n → E, c₁ * ν₁ x ≤ ν₂ x)
    (f : BoundedNFunctional ν₁) (x : Fin n → E) : |f x| ≤ (c₁⁻¹ * ‖f‖) * ν₂ x := by
  calc
    |f x| ≤ ‖f‖ * ν₁ x := f.abs_apply_le_norm_mul x
    _ = (c₁⁻¹ * ‖f‖) * (c₁ * ν₁ x) := by field_simp
    _ ≤ (c₁⁻¹ * ‖f‖) * ν₂ x := mul_le_mul_of_nonneg_left (hν x) (by positivity)

private lemma bound_of_ge_nnorm (hν : ∀ x : Fin n → E, ν₂ x ≤ c₂ * ν₁ x)
    (g : BoundedNFunctional ν₂) (x : Fin n → E) : |g x| ≤ (c₂ * ‖g‖) * ν₁ x := by
  calc
    |g x| ≤ ‖g‖ * ν₂ x := g.abs_apply_le_norm_mul x
    _ ≤ ‖g‖ * (c₂ * ν₁ x) := mul_le_mul_of_nonneg_left (hν x) (norm_nonneg g)
    _ = (c₂ * ‖g‖) * ν₁ x := by ring

/-- Continuous linear equivalence between `(n, n)`-dual Banach spaces induced by two equivalent
`n`-norms `ν₁` and `ν₂` satisfying `c₁ * ν₁ x ≤ ν₂ x ≤ c₂ * ν₁ x` (`0 < c₁`, `0 < c₂`). -/
noncomputable def equivOfNNormEquiv (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hν : ∀ x : Fin n → E, c₁ * ν₁ x ≤ ν₂ x ∧ ν₂ x ≤ c₂ * ν₁ x) :
    BoundedNFunctional ν₁ ≃L[ℝ] BoundedNFunctional ν₂ :=
  let e : BoundedNFunctional ν₁ ≃ₗ[ℝ] BoundedNFunctional ν₂ :=
    { toFun := fun f ↦ ⟨f.toMultilinearMap, c₁⁻¹ * ‖f‖, by positivity,
        bound_of_le_nnorm hc₁ (fun x ↦ (hν x).1) f⟩
      invFun := fun g ↦ ⟨g.toMultilinearMap, c₂ * ‖g‖, by positivity,
        bound_of_ge_nnorm (fun x ↦ (hν x).2) g⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  e.toContinuousLinearEquivOfBounds c₁⁻¹ c₂
    (fun f ↦ (norm_le_iff (e f) (by positivity)).mpr fun x ↦ by
      change |f x| ≤ c₁⁻¹ * ‖f‖ * ν₂ x; exact bound_of_le_nnorm hc₁ (fun y ↦ (hν y).1) f x)
    (fun g ↦ (norm_le_iff (e.symm g) (by positivity)).mpr fun x ↦ by
      change |g x| ≤ c₂ * ‖g‖ * ν₁ x; exact bound_of_ge_nnorm (fun y ↦ (hν y).2) g x)

@[simp, grind =]
theorem equivOfNNormEquiv_apply (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hν : ∀ x : Fin n → E, c₁ * ν₁ x ≤ ν₂ x ∧ ν₂ x ≤ c₂ * ν₁ x)
    (f : BoundedNFunctional ν₁) (x : Fin n → E) : equivOfNNormEquiv hc₁ hc₂ hν f x = f x := by
  unfold equivOfNNormEquiv; rfl

@[simp, grind =]
theorem equivOfNNormEquiv_symm_apply (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hν : ∀ x : Fin n → E, c₁ * ν₁ x ≤ ν₂ x ∧ ν₂ x ≤ c₂ * ν₁ x)
    (g : BoundedNFunctional ν₂) (x : Fin n → E) :
    (equivOfNNormEquiv hc₁ hc₂ hν).symm g x = g x := by
  unfold equivOfNNormEquiv; rfl

/-- Sharp two-sided dual-norm bounds under equivalent `n`-norms:
`c₂⁻¹ * ‖f‖ ≤ ‖equivOfNNormEquiv hc₁ hc₂ hν f‖ ≤ c₁⁻¹ * ‖f‖`. -/
theorem norm_equivOfNNormEquiv_bounds (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hν : ∀ x : Fin n → E, c₁ * ν₁ x ≤ ν₂ x ∧ ν₂ x ≤ c₂ * ν₁ x) (f : BoundedNFunctional ν₁) :
    c₂⁻¹ * ‖f‖ ≤ ‖equivOfNNormEquiv hc₁ hc₂ hν f‖ ∧
      ‖equivOfNNormEquiv hc₁ hc₂ hν f‖ ≤ c₁⁻¹ * ‖f‖ := by
  let g := equivOfNNormEquiv hc₁ hc₂ hν f
  have hup : ‖g‖ ≤ c₁⁻¹ * ‖f‖ :=
    (g.norm_le_iff (by positivity)).mpr (bound_of_le_nnorm hc₁ (fun x ↦ (hν x).1) f)
  have hlo : ‖f‖ ≤ c₂ * ‖g‖ :=
    (f.norm_le_iff (by positivity)).mpr (bound_of_ge_nnorm (fun x ↦ (hν x).2) g)
  exact ⟨by simpa [inv_mul_cancel_left₀ hc₂.ne'] using
    mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc₂.le), hup⟩

end Equiv

end BoundedNFunctional

end BoundedNFunctional

end NormedSpace

end PaperLib
