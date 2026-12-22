module

public import PaperLib.Algebra.Group.GroupPolynomial
public import PaperLib.LinearAlgebra.Multilinear.PartitionRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Non-Classical Polynomials and Tidor's Strong Symmetry

Non-classical polynomials over `𝔽_p^n` and Tidor's strong symmetry characterization:

1. `MultilinearMap.IsStronglySymmetric`: strong symmetry (`α(x,…,x [p],y,a) = α(x,y,…,y [p],a)`).
2. `GroupPolynomial.nonClassicalDeriv`, Tao–Ziegler degree lowering (`nsmul_prime`), and operator
   commutation (`fwdDiff_iter_prime_comm_of_deg_le`).
3. `MultilinearMap.nonClassicalMonomial`, Tidor's characterization
   (`isStronglySymmetric_iff_exists_nonClassicalDeriv` / `_of_finite`), and `asymCubicFinTwo`.
4. `TidorApproxSymmBoundFor`, `TidorApproxSymmConjecture`, uniform variants, and base cases.

## Main declarations

* `MultilinearMap.strongSymmLeft`, `MultilinearMap.strongSymmRight`,
  `MultilinearMap.IsStronglySymmetric`, `GroupPolynomial.nonClassicalDeriv`,
  `GroupPolynomial.toAddCircle_nonClassicalDeriv`,
  `GroupPolynomial.IsGroupPolynomialOfDegLe.nsmul_prime`,
  `GroupPolynomial.fwdDiff_iter_prime_comm_of_deg_le`,
  `GroupPolynomial.isStronglySymmetric_nonClassicalDeriv`, `MultilinearMap.nonClassicalMonomial`,
  `MultilinearMap.isStronglySymmetric_iff_exists_nonClassicalDeriv`,
  `MultilinearMap.isStronglySymmetric_iff_exists_nonClassicalDeriv_of_finite`,
  `MultilinearMap.asymCubicFinTwo`, `MultilinearMap.TidorApproxSymmBoundFor`,
  `MultilinearMap.TidorApproxSymmConjecture`, `MultilinearMap.TidorApproxSymmUniformBoundFor`,
  `MultilinearMap.TidorApproxSymmUniformConjecture`,
  `MultilinearMap.tidorApproxSymmUniformBoundFor_zero`,
  `MultilinearMap.tidorApproxSymmBoundFor_of_le_one`,
  `MultilinearMap.tidorApproxSymmBoundFor_of_lt_prime`.

## References

* Luka Milićević, *Approximately Symmetric Forms Far From Being Exactly Symmetric*,
  arXiv:2112.14755 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators fwdDiff

/-! ### Strong symmetry for multilinear maps -/

namespace MultilinearMap

section StrongSymmTuples
variable {V : Type*}

/-- Argument tuple `(x, …, x [p times], y, a₀, …, a_{d-p-2})` for testing strong symmetry. -/
def strongSymmLeft (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V) (a : Fin (d - (p + 1)) → V) :
    Fin d → V := fun i ↦
  if _ : i.val < p then x else if _ : i.val = p then y
  else a ⟨i.val - (p + 1), by have := i.isLt; omega⟩

/-- Definitional unfolding of `MultilinearMap.strongSymmLeft`. -/
theorem strongSymmLeft_def (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V) (a : Fin (d - (p + 1)) → V) :
    strongSymmLeft p d hpd x y a = fun i ↦ if _ : i.val < p then x else if _ : i.val = p then y
      else a ⟨i.val - (p + 1), by have := i.isLt; omega⟩ := rfl

/-- Argument tuple `(x, y, …, y [p times], a₀, …, a_{d-p-2})` for testing strong symmetry. -/
def strongSymmRight (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V) (a : Fin (d - (p + 1)) → V) :
    Fin d → V := fun i ↦
  if _ : i.val = 0 then x else if _ : i.val ≤ p then y
  else a ⟨i.val - (p + 1), by have := i.isLt; omega⟩

/-- Definitional unfolding of `MultilinearMap.strongSymmRight`. -/
theorem strongSymmRight_def (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V) (a : Fin (d - (p + 1)) → V) :
    strongSymmRight p d hpd x y a = fun i ↦ if _ : i.val = 0 then x else if _ : i.val ≤ p then y
      else a ⟨i.val - (p + 1), by have := i.isLt; omega⟩ := rfl

private lemma ofFn_strongSymmLeft (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V)
    (a : Fin (d - (p + 1)) → V) :
    List.ofFn (strongSymmLeft p d hpd x y a) = List.replicate p x ++ (y :: List.ofFn a) :=
  List.ext_getElem (by simp; omega) fun i _ _ ↦ by
    rw [List.getElem_ofFn]; dsimp only [strongSymmLeft]; split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · subst h2; rw [List.getElem_append_right (by simp)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i - p ≠ 0 by omega)
      simp_rw [hk, List.getElem_cons_succ, List.getElem_ofFn]; congr 1; apply Fin.ext; dsimp; omega

private lemma ofFn_strongSymmRight (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V)
    (a : Fin (d - (p + 1)) → V) :
    List.ofFn (strongSymmRight p d hpd x y a) = x :: (List.replicate p y ++ List.ofFn a) :=
  List.ext_getElem (by simp; omega) fun i _ _ ↦ by
    rw [List.getElem_ofFn]; dsimp only [strongSymmRight]; cases i with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ]; split_ifs
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; simp

end StrongSymmTuples

section StrongSymmetry
variable {R V M : Type*} [Semiring R] [AddCommMonoid V] [AddCommMonoid M] [Module R V] [Module R M]

/-- A multilinear form `α : V^d → M` is `p`-**strongly symmetric** if it is symmetric and
satisfies `α(x, …, x, y, a) = α(x, y, …, y, a)` (`p` copies of `x` on the left and `p` of `y` on
the right) whenever `p + 1 ≤ d`. -/
def IsStronglySymmetric (p : ℕ) {d : ℕ} (α : (Fin d → V) →ₘₗ[R] M) : Prop :=
  α.IsSymmetric ∧ ∀ (hpd : p + 1 ≤ d) (x y : V) (a : Fin (d - (p + 1)) → V),
    α (strongSymmLeft p d hpd x y a) = α (strongSymmRight p d hpd x y a)

/-- Explicit definition of `MultilinearMap.IsStronglySymmetric`. -/
theorem isStronglySymmetric_def (p : ℕ) {d : ℕ} (α : (Fin d → V) →ₘₗ[R] M) :
    α.IsStronglySymmetric p = (α.IsSymmetric ∧ ∀ (hpd : p + 1 ≤ d) (x y : V)
      (a : Fin (d - (p + 1)) → V), α (strongSymmLeft p d hpd x y a) =
        α (strongSymmRight p d hpd x y a)) := rfl

/-- Characterization of `MultilinearMap.IsStronglySymmetric`. -/
@[simp, grind =] theorem isStronglySymmetric_iff (p : ℕ) {d : ℕ}
    (α : (Fin d → V) →ₘₗ[R] M) : α.IsStronglySymmetric p ↔
      α.IsSymmetric ∧ ∀ (hpd : p + 1 ≤ d) (x y : V) (a : Fin (d - (p + 1)) → V),
        α (strongSymmLeft p d hpd x y a) = α (strongSymmRight p d hpd x y a) := Iff.rfl

/-- Symmetry projection for `MultilinearMap.IsStronglySymmetric`. -/
theorem IsStronglySymmetric.isSymmetric {p d : ℕ} {α : (Fin d → V) →ₘₗ[R] M}
    (h : α.IsStronglySymmetric p) : α.IsSymmetric := h.1

/-- For `d ≤ p`, every symmetric `d`-multilinear form is automatically `p`-strongly symmetric. -/
theorem IsStronglySymmetric.of_le {p d : ℕ} (hd : d ≤ p)
    {α : (Fin d → V) →ₘₗ[R] M} (h : α.IsSymmetric) :
    α.IsStronglySymmetric p := ⟨h, fun hpd ↦ by omega⟩

/-- The zero multilinear form is `p`-strongly symmetric. -/
theorem IsStronglySymmetric.zero (p d : ℕ) :
    (0 : (Fin d → V) →ₘₗ[R] M).IsStronglySymmetric p :=
  ⟨IsSymmetric.zero, fun _ _ _ _ ↦ rfl⟩

/-- Sums of `p`-strongly symmetric multilinear forms are `p`-strongly symmetric. -/
theorem IsStronglySymmetric.add {p d : ℕ} {α₁ α₂ : (Fin d → V) →ₘₗ[R] M}
    (h₁ : α₁.IsStronglySymmetric p) (h₂ : α₂.IsStronglySymmetric p) :
    (α₁ + α₂).IsStronglySymmetric p :=
  ⟨h₁.isSymmetric.add h₂.isSymmetric, fun hpd x y a ↦ by simp [h₁.2 hpd x y a, h₂.2 hpd x y a]⟩

/-- Scalar multiples of `p`-strongly symmetric multilinear forms are `p`-strongly symmetric. -/
theorem IsStronglySymmetric.smul {S : Type*} [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    {p d : ℕ} (c : S) {α : (Fin d → V) →ₘₗ[R] M} (h : α.IsStronglySymmetric p) :
    (c • α).IsStronglySymmetric p :=
  ⟨h.isSymmetric.smul c, fun hpd x y a ↦ by simp [h.2 hpd x y a]⟩

/-- Finite sums of `p`-strongly symmetric multilinear forms are `p`-strongly symmetric. -/
theorem IsStronglySymmetric.sum {κ : Type*} (s : Finset κ) {p d : ℕ}
    {f : κ → (Fin d → V) →ₘₗ[R] M}
    (hf : ∀ i ∈ s, (f i).IsStronglySymmetric p) : (∑ i ∈ s, f i).IsStronglySymmetric p :=
  ⟨IsSymmetric.sum s fun i hi ↦ (hf i hi).1, fun hpd x y a ↦ by
    simp only [sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2 hpd x y a⟩

/-- Pullback along a linear map `φ : W →ₗ[R] V` preserves `p`-strong symmetry. -/
theorem IsStronglySymmetric.compLinearMap {W : Type*} [AddCommMonoid W] [Module R W]
    {p d : ℕ} {α : (Fin d → V) →ₘₗ[R] M} (h : α.IsStronglySymmetric p)
    (φ : W →ₗ[R] V) : (α.compLinearMap fun _ ↦ φ).IsStronglySymmetric p := by
  refine ⟨isSymmetric_iff.mpr fun σ w ↦
    by simpa [Function.comp_def] using h.isSymmetric.apply_comp σ (fun i ↦ φ (w i)),
    fun hpd x y a ↦ ?_⟩
  have hL : (fun i ↦ φ (strongSymmLeft p d hpd x y a i)) =
      strongSymmLeft p d hpd (φ x) (φ y) (fun i ↦ φ (a i)) := by
    ext i; simp only [strongSymmLeft]; split_ifs <;> rfl
  have hR : (fun i ↦ φ (strongSymmRight p d hpd x y a i)) =
      strongSymmRight p d hpd (φ x) (φ y) (fun i ↦ φ (a i)) := by
    ext i; simp only [strongSymmRight]; split_ifs <;> rfl
  simp only [compLinearMap_apply, hL, hR]; exact h.2 hpd (φ x) (φ y) (fun i ↦ φ (a i))

/-- Pullback along a linear equivalence preserves `p`-strong symmetry in both directions. -/
theorem isStronglySymmetric_compLinearMap_iff {W : Type*} [AddCommMonoid W] [Module R W]
    (e : W ≃ₗ[R] V) {p d : ℕ} (α : (Fin d → V) →ₘₗ[R] M) :
    (α.compLinearMap fun _ ↦ e.toLinearMap).IsStronglySymmetric p ↔ α.IsStronglySymmetric p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.compLinearMap e.toLinearMap⟩
  have hback := h.compLinearMap e.symm.toLinearMap
  rwa [show (α.compLinearMap fun _ ↦ e.toLinearMap).compLinearMap (fun _ ↦ e.symm.toLinearMap) =
    α from by ext v; simp] at hback

/-- Reindexing along `Equiv.Perm (Fin d)` preserves `p`-strong symmetry. -/
theorem IsStronglySymmetric.domDomCongr {p d : ℕ} (σ : Equiv.Perm (Fin d))
    {α : (Fin d → V) →ₘₗ[R] M} (h : α.IsStronglySymmetric p) :
    (α.domDomCongr σ).IsStronglySymmetric p := by rw [h.isSymmetric σ]; exact h

end StrongSymmetry

section StrongSymmetryGroup
variable {R V M : Type*} [Semiring R] [AddCommMonoid V] [AddCommGroup M] [Module R V] [Module R M]

/-- Negation preserves `p`-strong symmetry. -/
theorem IsStronglySymmetric.neg {p d : ℕ} {α : (Fin d → V) →ₘₗ[R] M}
    (h : α.IsStronglySymmetric p) : (-α).IsStronglySymmetric p :=
  ⟨h.isSymmetric.neg, fun hpd x y a ↦ by simp [h.2 hpd x y a]⟩

/-- Subtraction preserves `p`-strong symmetry. -/
theorem IsStronglySymmetric.sub {p d : ℕ} {α₁ α₂ : (Fin d → V) →ₘₗ[R] M}
    (h₁ : α₁.IsStronglySymmetric p) (h₂ : α₂.IsStronglySymmetric p) :
    (α₁ - α₂).IsStronglySymmetric p :=
  ⟨h₁.isSymmetric.sub h₂.isSymmetric, fun hpd x y a ↦ by simp [h₁.2 hpd x y a, h₂.2 hpd x y a]⟩

end StrongSymmetryGroup

end MultilinearMap

/-! ### Discrete derivatives of non-classical polynomials and Tao–Ziegler degree lowering -/

namespace GroupPolynomial

section NonClassicalDeriv

/-- Every `p`-torsion element of `UnitAddCircle` lies in the range of `ZMod.toAddCircle`. -/
theorem exists_zmod_toAddCircle_eq_of_nsmul_eq_zero {p : ℕ} [NeZero p] {v : UnitAddCircle}
    (hv : p • v = 0) : ∃ c : ZMod p, ZMod.toAddCircle c = v := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hv
  obtain ⟨j, hj⟩ := hv; refine ⟨(j : ZMod p), ?_⟩
  rw [ZMod.toAddCircle_intCast, show t = (j : ℝ) / p from by
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hj
    rw [hj, mul_div_cancel_left₀ t (Nat.cast_ne_zero.mpr (NeZero.ne p))]]

private lemma fwdDiffList_ofFn_perm_insertNth {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    {m : ℕ} (i : Fin (m + 1)) (w : Y) (b : Fin m → Y) (f : Y → G) :
    TauCeti.fwdDiffList (List.ofFn (i.insertNth (α := fun _ ↦ Y) w b)) f =
      Δ_[w] (TauCeti.fwdDiffList (List.ofFn b) f) := by
  classical
  have hperm : (List.ofFn (i.insertNth (α := fun _ ↦ Y) w b)).Perm (w :: List.ofFn b) := by
    rw [List.perm_iff_count]; intro y
    simp only [List.count_cons, List.count_ofFn, Finset.card_filter, Fin.sum_univ_succAbove
      (fun k : Fin (m + 1) ↦ if i.insertNth (α := fun _ ↦ Y) w b k = y then 1 else 0) i,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [add_comm]; congr 1; by_cases h : w = y <;> simp [h]
  exact (TauCeti.fwdDiffList_eq_of_perm hperm f).trans (TauCeti.fwdDiffList_cons w (List.ofFn b) f)

/-- If `q` has degree at most `d`, then `TauCeti.fwdDiffList (List.ofFn a) q x` is independent of
the basepoint `x`. -/
theorem fwdDiffList_ofFn_const_of_deg_le {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    {d : ℕ} {q : Y → G} (hq : IsGroupPolynomialOfDegLe d q) (a : Fin d → Y) (x : Y) :
    TauCeti.fwdDiffList (List.ofFn a) q x = TauCeti.fwdDiffList (List.ofFn a) q 0 := by
  have hdiff := congr_fun (hq (x :: List.ofFn a) (by simp)) 0
  rw [TauCeti.fwdDiffList_cons, fwdDiff_apply, zero_add] at hdiff; exact sub_eq_zero.mp hdiff

private lemma update_eq_insertNth {Y : Type*} {m : ℕ} (a : Fin (m + 1) → Y)
    (i : Fin (m + 1)) (w : Y) :
    Function.update a i w = i.insertNth (α := fun _ ↦ Y) w (i.removeNth a) :=
  Fin.eq_insertNth_iff.mpr ⟨by simp, funext fun j ↦ by simp [Fin.removeNth_apply]⟩

private lemma fwdDiffList_ofFn_add_coord {Y G : Type*} [AddCommGroup Y] [AddCommGroup G]
    {d : ℕ} {q : Y → G} (hq : IsGroupPolynomialOfDegLe d q) (a : Fin d → Y) (i : Fin d)
    (u v x : Y) :
    TauCeti.fwdDiffList (List.ofFn (Function.update a i (u + v))) q x =
      TauCeti.fwdDiffList (List.ofFn (Function.update a i u)) q x +
        TauCeti.fwdDiffList (List.ofFn (Function.update a i v)) q x := by
  cases d with
  | zero => exact i.elim0
  | succ m =>
    simp_rw [update_eq_insertNth, fwdDiffList_ofFn_perm_insertNth]
    have hconst : Δ_[v] (TauCeti.fwdDiffList (List.ofFn (i.removeNth a)) q) (x + u) =
        Δ_[v] (TauCeti.fwdDiffList (List.ofFn (i.removeNth a)) q) x := by
      have h0 := congr_fun (hq ([u, v] ++ List.ofFn (i.removeNth a)) (by simp)) x
      rw [TauCeti.fwdDiffList_append, TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_singleton,
        fwdDiff_apply] at h0; exact sub_eq_zero.mp h0
    simp only [fwdDiff_apply] at hconst ⊢
    rw [show x + (u + v) = x + u + v by rw [add_assoc], sub_eq_iff_eq_add.mp hconst]; abel

private lemma fwdDiffList_ofFn_nsmul_coord {Y G : Type*} [AddCommGroup Y] [AddCommGroup G]
    {d : ℕ} {q : Y → G} (hq : IsGroupPolynomialOfDegLe d q) (a : Fin d → Y) (i : Fin d)
    (k : ℕ) (u x : Y) :
    TauCeti.fwdDiffList (List.ofFn (Function.update a i (k • u))) q x =
      k • TauCeti.fwdDiffList (List.ofFn (Function.update a i u)) q x := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul]; cases d with
    | zero => exact i.elim0
    | succ m => rw [update_eq_insertNth, fwdDiffList_ofFn_perm_insertNth, fwdDiff_zero_left]; rfl
  | succ k ih => rw [succ_nsmul, succ_nsmul, fwdDiffList_ofFn_add_coord hq a i (k • u) u x, ih]

/-- For a group polynomial `q : V → UnitAddCircle` of degree at most `d ≥ 1` on a `ZMod p`-module
`V`, its `d`-fold discrete derivative at `0` is `p`-torsion. -/
theorem nonClassicalDeriv_torsion (p : ℕ) {d : ℕ} (hd : d ≠ 0)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (q : V → UnitAddCircle)
    (hq : IsGroupPolynomialOfDegLe d q) (a : Fin d → V) :
    p • TauCeti.fwdDiffList (List.ofFn a) q 0 = 0 := by
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hnsmul := fwdDiffList_ofFn_nsmul_coord hq a i0 p (a i0) 0
  have hp0 : p • a i0 = 0 := by
    simpa [ZMod.natCast_self] using (Nat.cast_smul_eq_nsmul (ZMod p) p (a i0)).symm
  have hz := fwdDiffList_ofFn_nsmul_coord hq a i0 0 (a i0) 0
  rw [zero_nsmul, zero_nsmul] at hz; rw [hp0, Function.update_eq_self] at hnsmul; rw [← hnsmul, hz]

variable (p : ℕ) in
/-- For a non-classical polynomial `q : V → UnitAddCircle` of degree at most `d` on a
`ZMod p`-module `V`, `TauCeti.fwdDiffList (List.ofFn a) q 0` is `p`-torsion for `1 ≤ d` and defines
a canonical `ZMod p`-multilinear form via `ZMod.toAddCircle` (and `0` when `d = 0`). -/
noncomputable def nonClassicalDeriv {d : ℕ} [NeZero p] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (q : V → UnitAddCircle) (hq : IsGroupPolynomialOfDegLe d q) :
    (Fin d → V) →ₘₗ[ZMod p] ZMod p :=
  if hd : d = 0 then 0
  else
    { toFun := fun a ↦ Classical.choose (exists_zmod_toAddCircle_eq_of_nsmul_eq_zero
        (nonClassicalDeriv_torsion p hd q hq a))
      map_update_add' := fun {dec} a i u v ↦ by
        obtain rfl : dec = instDecidableEqFin d := Subsingleton.elim _ _
        apply ZMod.toAddCircle_injective p; rw [map_add]
        simp only [Classical.choose_spec (exists_zmod_toAddCircle_eq_of_nsmul_eq_zero
          (nonClassicalDeriv_torsion p hd q hq _))]
        exact fwdDiffList_ofFn_add_coord hq a i u v 0
      map_update_smul' := fun {dec} a i c u ↦ by
        obtain rfl : dec = instDecidableEqFin d := Subsingleton.elim _ _
        apply ZMod.toAddCircle_injective p
        have hspec (b : Fin d → V) := Classical.choose_spec
          (exists_zmod_toAddCircle_eq_of_nsmul_eq_zero (nonClassicalDeriv_torsion p hd q hq b))
        conv_rhs =>
          rw [RingHom.id_apply, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod p)]
        rw [map_nsmul, hspec, hspec, show c • u = c.val • u by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]]
        exact fwdDiffList_ofFn_nsmul_coord hq a i c.val u 0 }

/-- Explicit evaluation of `GroupPolynomial.nonClassicalDeriv` via `ZMod.toAddCircle` (`1 ≤ d`). -/
theorem toAddCircle_nonClassicalDeriv {p d : ℕ} [NeZero p] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] {q : V → UnitAddCircle} (hq : IsGroupPolynomialOfDegLe d q)
    (hd : 1 ≤ d) (a : Fin d → V) (x : V) :
    ZMod.toAddCircle (nonClassicalDeriv p q hq a) = TauCeti.fwdDiffList (List.ofFn a) q x := by
  rw [fwdDiffList_ofFn_const_of_deg_le hq a x]; dsimp only [nonClassicalDeriv]
  split_ifs with h <;> [omega; exact Classical.choose_spec
    (exists_zmod_toAddCircle_eq_of_nsmul_eq_zero (nonClassicalDeriv_torsion p h q hq a))]

/-- At `d = 0`, `GroupPolynomial.nonClassicalDeriv` is the zero `0`-multilinear map. -/
@[simp] theorem nonClassicalDeriv_zero_deg {p : ℕ} [NeZero p] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] {q : V → UnitAddCircle} (hq : IsGroupPolynomialOfDegLe 0 q) :
    nonClassicalDeriv p q hq = 0 := by
  dsimp only [nonClassicalDeriv]; split_ifs with h <;> [rfl; exact absurd rfl h]

/-! #### Cyclotomic operator identities and Tao–Ziegler degree lowering -/

open Polynomial in
private lemma polynomial_cyclotomic_identities (p : ℕ) [hp : Fact p.Prime] :
    ∃ E A B : Polynomial ℤ, E.eval 1 = -1 ∧
      (Polynomial.X - 1 : Polynomial ℤ) ^ (p - 1) - Polynomial.cyclotomic p ℤ =
        (p : Polynomial ℤ) * E ∧ A * E + B * Polynomial.cyclotomic p ℤ = 1 := by
  have hp_prime : p.Prime := hp.out; let D : ℤ[X] := (X - 1) ^ (p - 1) - cyclotomic p ℤ
  have hD_mod : Polynomial.map (Int.castRingHom (ZMod p)) D = 0 := by
    have hmul : (X - 1 : (ZMod p)[X]) * Polynomial.map (Int.castRingHom (ZMod p)) D = 0 := by
      simp only [D, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        map_cyclotomic_int, mul_sub]
      rw [← pow_succ', Nat.sub_add_cancel hp_prime.one_le, sub_pow_char, one_pow, mul_comm (X - 1),
        cyclotomic_prime_mul_X_sub_one, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (X_sub_C_ne_zero 1)
  let E : ℤ[X] := ∑ i ∈ D.support, monomial i (D.coeff i / (p : ℤ))
  have hDE : D = (p : ℤ[X]) * E := by
    ext i; simp only [show (p : ℤ[X]) = C (p : ℤ) from (C_eq_natCast p).symm, coeff_C_mul, E,
      finsetSum_coeff, coeff_monomial]
    rw [sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ by simp [notMem_support_iff.mp h])]
    have hdvd : (p : ℤ) ∣ D.coeff i := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp (by
      simpa [coeff_map] using congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) hD_mod)
    simpa using (Int.mul_ediv_cancel' hdvd).symm
  have hE1 : E.eval 1 = -1 := by
    have hD1 : D.eval 1 = -(p : ℤ) := by
      simp [D, zero_pow (Nat.sub_ne_zero_of_lt hp_prime.one_lt), eval_one_cyclotomic_prime]
    rw [hDE, eval_mul, eval_natCast] at hD1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero) (by linarith)
  let A : ℤ[X] := (-1) ^ (p - 1) * ∏ k ∈ Ico 1 p, ∑ j ∈ range k, X ^ j
  have hdvd : cyclotomic p ℤ ∣ 1 - A * E := by
    have hmonic : (cyclotomic p ℤ).Monic := cyclotomic.monic p ℤ
    rw [← modByMonic_eq_zero_iff_dvd hmonic]
    have hmap : Polynomial.map (Int.castRingHom ℂ) ((1 - A * E) %ₘ cyclotomic p ℤ) = 0 := by
      rw [map_modByMonic _ hmonic, map_cyclotomic_int, modByMonic_eq_zero_iff_dvd
        (cyclotomic.monic p ℂ), cyclotomic_eq_prod_X_sub_primitiveRoots
          (Complex.isPrimitiveRoot_exp p hp_prime.ne_zero)]
      refine prod_dvd_of_coprime (fun μ₁ _ μ₂ _ hne ↦
          isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit) fun μ hμ ↦
        dvd_iff_isRoot.mpr ?_
      have hμ_prim : IsPrimitiveRoot μ p := (mem_primitiveRoots hp_prime.pos).mp hμ
      have hPhi_μ : (cyclotomic p ℂ).eval μ = 0 := by
        rw [cyclotomic_eq_prod_X_sub_primitiveRoots hμ_prim, eval_prod]
        exact prod_eq_zero hμ (by simp)
      have hDE_C := congrArg (fun f : ℤ[X] ↦ (Polynomial.map (Int.castRingHom ℂ) f).eval μ) hDE
      simp only [D, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        map_cyclotomic_int, Polynomial.map_mul, Polynomial.map_natCast, eval_sub, eval_pow,
        eval_X, eval_one, eval_mul, eval_natCast, hPhi_μ, sub_zero] at hDE_C
      have hA_mul : (Polynomial.map (Int.castRingHom ℂ) A).eval μ * (μ - 1) ^ (p - 1) = p := by
        rw [eval_map, ← coe_eval₂RingHom]
        simp only [A, map_mul, map_pow, map_neg, map_one, map_prod, map_sum, coe_eval₂RingHom,
          eval₂_X, show (-1 : ℂ) ^ (p - 1) = ∏ _k ∈ Ico 1 p, (-1 : ℂ) by simp,
          show (μ - 1) ^ (p - 1) = ∏ _k ∈ Ico 1 p, (μ - 1) by simp, ← prod_mul_distrib]
        have hgeom : (∏ k ∈ Ico 1 p, (-1 : ℂ) * (∑ j ∈ range k, μ ^ j) * (μ - 1)) =
            ∏ k ∈ Ico 1 p, (1 - μ ^ k) :=
          prod_congr rfl fun k _ ↦ by rw [mul_assoc, geom_sum_mul]; ring
        have hbij : (∏ k ∈ Ico 1 p, (1 - μ ^ k)) = ∏ ξ ∈ primitiveRoots p ℂ, (1 - ξ) :=
          prod_bij (fun k _ ↦ μ ^ k)
            (fun k hk ↦ (mem_primitiveRoots hp_prime.pos).mpr <| hμ_prim.pow_of_coprime k
              (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
                (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)).symm)
            (fun k₁ hk₁ k₂ hk₂ heq ↦ hμ_prim.pow_inj (mem_Ico.mp hk₁).2 (mem_Ico.mp hk₂).2 heq)
            (fun ξ hξ ↦ by
              obtain ⟨k, hkp, hcop, rfl⟩ :=
                hμ_prim.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hp_prime.pos).mp hξ)
              exact ⟨k, mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h ↦ by
                subst h; simp [hp_prime.ne_one] at hcop, hkp⟩, rfl⟩) fun _ _ ↦ rfl
        rw [hgeom, hbij]; simpa [eval_one_cyclotomic_prime, eval_prod] using
          (congrArg (eval (1 : ℂ)) (cyclotomic_eq_prod_X_sub_primitiveRoots hμ_prim)).symm
      rw [hDE_C] at hA_mul
      simp [IsRoot, mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
        (by linear_combination hA_mul : (Polynomial.map (Int.castRingHom ℂ) A).eval μ *
          (Polynomial.map (Int.castRingHom ℂ) E).eval μ * (p : ℂ) = 1 * p)]
    ext i; simpa using congrArg (fun f : ℂ[X] ↦ f.coeff i) hmap
  obtain ⟨B, hB⟩ := hdvd; exact ⟨E, A, B, hE1, hDE, by linear_combination -hB⟩

private noncomputable def shiftPolyEval {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (P : Polynomial ℤ) (u : Y) (f : Y → G) : Y → G :=
  (Polynomial.aeval (fwdDiffLinearMap ℤ (Y := Y) (G := G) u + 1) P : Module.End ℤ (Y → G)) f
private lemma shiftPolyEval_add {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (P Q : Polynomial ℤ) (u : Y) (f : Y → G) :
    shiftPolyEval (P + Q) u f = shiftPolyEval P u f + shiftPolyEval Q u f := by simp [shiftPolyEval]
private lemma shiftPolyEval_mul {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (P Q : Polynomial ℤ) (u : Y) (f : Y → G) :
    shiftPolyEval (P * Q) u f = shiftPolyEval P u (shiftPolyEval Q u f) := by
  dsimp [shiftPolyEval]; rw [map_mul]; rfl
private lemma shiftPolyEval_C {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (c : ℤ) (u : Y) (f : Y → G) : shiftPolyEval (Polynomial.C c) u f = c • f := by
  ext x; simp [shiftPolyEval]
private lemma shiftPolyEval_pow_X {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (k : ℕ) (u : Y) (f : Y → G) (x : Y) :
    (shiftPolyEval (Polynomial.X ^ k) u f) x = f (x + k • u) := by
  induction k generalizing x with
  | zero => simp [shiftPolyEval]
  | succ k ih => rw [pow_succ', shiftPolyEval_mul, show shiftPolyEval Polynomial.X u
      (shiftPolyEval (Polynomial.X ^ k) u f) x = shiftPolyEval (Polynomial.X ^ k) u f (x + u) by
        simp [shiftPolyEval, fwdDiff_apply], ih (x + u), add_assoc, ← succ_nsmul']
private lemma shiftPolyEval_X_sub_one_pow {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (k : ℕ) (u : Y) (f : Y → G) : shiftPolyEval ((Polynomial.X - 1) ^ k) u f = Δ_[u]^[k] f := by
  rw [shiftPolyEval, show (Polynomial.aeval (fwdDiffLinearMap ℤ (Y := Y) (G := G) u + 1)
    ((Polynomial.X - 1 : Polynomial ℤ) ^ k) : Module.End ℤ (Y → G)) =
      fwdDiffLinearMap ℤ (Y := Y) (G := G) u ^ k by simp, fwdDiffLinearMap_pow_apply]
private lemma shiftPolyEval_X_pow_sub_one {p : ℕ} {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    {u : Y} (hu : p • u = 0) (f : Y → G) : shiftPolyEval (Polynomial.X ^ p - 1) u f = 0 := by
  ext x; simp only [shiftPolyEval, map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self]
  change shiftPolyEval (Polynomial.X ^ p) u f x - f x = 0
  rw [shiftPolyEval_pow_X, hu, add_zero, sub_self]

private lemma nsmul_fwdDiff_eq_shiftPolyEval {p : ℕ} [hp : Fact p.Prime]
    {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G] {u : Y} (hu : p • u = 0) (f : Y → G) :
    ∃ A : Polynomial ℤ, p • Δ_[u] f = shiftPolyEval A u (Δ_[u]^[p] f) ∧
      ∃ E : Polynomial ℤ, E.eval 1 = -1 ∧ Δ_[u]^[p] f = p • shiftPolyEval E u (Δ_[u] f) := by
  obtain ⟨E, A, B, hE1, hD, hBez⟩ := polynomial_cyclotomic_identities p
  have hP : (Polynomial.X - 1 : Polynomial ℤ) ^ p =
      (Polynomial.X ^ p - 1) + (p : Polynomial ℤ) * ((Polynomial.X - 1) * E) := by
    have h1 := congrArg ((Polynomial.X - 1 : Polynomial ℤ) * ·) hD
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hp.out.one_le, mul_comm (Polynomial.X - 1),
      Polynomial.cyclotomic_prime_mul_X_sub_one] at h1; linear_combination h1
  have hiter : Δ_[u]^[p] f = p • shiftPolyEval E u (Δ_[u] f) := by
    rw [← shiftPolyEval_X_sub_one_pow p u f, hP, shiftPolyEval_add,
      shiftPolyEval_X_pow_sub_one hu f, zero_add, mul_comm (Polynomial.X - 1) E,
      show (p : Polynomial ℤ) * (E * (Polynomial.X - 1)) =
        Polynomial.C (p : ℤ) * (E * (Polynomial.X - 1)) by simp, shiftPolyEval_mul,
      shiftPolyEval_mul, show shiftPolyEval (Polynomial.X - 1) u f = Δ_[u] f by
        simpa using shiftPolyEval_X_sub_one_pow 1 u f, shiftPolyEval_C]; ext z; simp
  have hcyc : shiftPolyEval (Polynomial.cyclotomic p ℤ) u (Δ_[u] f) = 0 := by
    rw [← Function.iterate_one Δ_[u], ← shiftPolyEval_X_sub_one_pow 1 u f, pow_one,
      ← shiftPolyEval_mul, Polynomial.cyclotomic_prime_mul_X_sub_one,
      shiftPolyEval_X_pow_sub_one hu f]
  have hAE := congrArg (fun R : Polynomial ℤ ↦ shiftPolyEval R u (Δ_[u] f)) hBez
  rw [shiftPolyEval_add, shiftPolyEval_mul, shiftPolyEval_mul, hcyc,
    show shiftPolyEval B u (0 : Y → G) = 0 by simp [shiftPolyEval], add_zero,
    show shiftPolyEval (1 : Polynomial ℤ) u (Δ_[u] f) = Δ_[u] f by simp [shiftPolyEval]] at hAE
  refine ⟨A, ?_, E, hE1, hiter⟩
  rw [hiter, show shiftPolyEval A u (p • shiftPolyEval E u (Δ_[u] f)) =
    p • shiftPolyEval A u (shiftPolyEval E u (Δ_[u] f)) by simp [shiftPolyEval, map_nsmul], hAE]

private lemma shiftPolyEval_comm_fwdDiff {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    (P : Polynomial ℤ) (u v : Y) (f : Y → G) :
    Δ_[v] (shiftPolyEval P u f) = shiftPolyEval P u (Δ_[v] f) := by
  let Φ : Module.End ℤ (Y → G) := fwdDiffLinearMap ℤ (Y := Y) (G := G) v
  let T : Module.End ℤ (Y → G) := fwdDiffLinearMap ℤ (Y := Y) (G := G) u + 1
  have hcomm : _root_.Commute Φ (Polynomial.aeval T P) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact hP.add_right hQ
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X]
      exact (show _root_.Commute Φ (algebraMap ℤ (Module.End ℤ (Y → G)) c) from
        (Algebra.commutes c Φ).symm).mul_right
        (((fwdDiffLinearMap_comm ℤ v u).add_right (_root_.Commute.one_right _)).pow_right n)
  exact DFunLike.congr_fun hcomm f

private lemma isGroupPolynomialOfDegLe_shiftPolyEval {Y G : Type*} [AddCommMonoid Y]
    [AddCommGroup G] {n : ℕ} {f : Y → G} (hf : IsGroupPolynomialOfDegLe n f)
    (P : Polynomial ℤ) (u : Y) : IsGroupPolynomialOfDegLe n (shiftPolyEval P u f) := by
  rw [isGroupPolynomialOfDegLe_iff]; intro hs hlen
  have hcomm (l : List Y) : TauCeti.fwdDiffList l (shiftPolyEval P u f) =
      shiftPolyEval P u (TauCeti.fwdDiffList l f) := by
    induction l with
    | nil => simp [TauCeti.fwdDiffList_nil]
    | cons v l ih => rw [TauCeti.fwdDiffList_cons, ih, shiftPolyEval_comm_fwdDiff,
        TauCeti.fwdDiffList_cons]
  rw [hcomm hs, hf hs hlen]; simp [shiftPolyEval]

/-- **Tao–Ziegler degree lowering**: for prime `p` and a `ZMod p`-module `V`, multiplying a
non-classical polynomial `q : V → G` of degree at most `d` by `p` lowers its degree by at least
`p - 1` (to `d - (p - 1)`). -/
theorem IsGroupPolynomialOfDegLe.nsmul_prime {p d : ℕ} [hp : Fact p.Prime]
    {V G : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup G]
    {q : V → G} (hq : IsGroupPolynomialOfDegLe d q) :
    IsGroupPolynomialOfDegLe (d - (p - 1)) (p • q) := by
  have hp_smul (u : V) : p • u = 0 := by
    simpa [ZMod.natCast_self] using (Nat.cast_smul_eq_nsmul (ZMod p) p u).symm
  by_cases hpd : p ≤ d
  · rw [isGroupPolynomialOfDegLe_iff]; intro hs hlen; cases hs with
    | nil => simp at hlen
    | cons u tl =>
      rw [TauCeti.fwdDiffList_cons, TauCeti.fwdDiff_fwdDiffList_comm, fwdDiff_const_smul u p q]
      obtain ⟨A, hA, _⟩ := nsmul_fwdDiff_eq_shiftPolyEval (hp_smul u) q; rw [hA]
      have hdeg_up : IsGroupPolynomialOfDegLe (d - p) (Δ_[u]^[p] q) := by
        rw [isGroupPolynomialOfDegLe_iff]; intro l hl
        rw [← TauCeti.fwdDiffList_replicate, ← TauCeti.fwdDiffList_append]
        exact hq (l ++ List.replicate p u) (by have := hp.out.one_le; simp [hl]; omega)
      exact isGroupPolynomialOfDegLe_shiftPolyEval hdeg_up A u tl
        (by have := hp.out.one_le; simp at hlen; omega)
  · rw [show d - (p - 1) = 0 by omega, isGroupPolynomialOfDegLe_zero_iff]; intro u
    obtain ⟨A, hA, _⟩ := nsmul_fwdDiff_eq_shiftPolyEval (hp_smul u) q
    rw [fwdDiff_const_smul u p q, hA, show Δ_[u]^[p] q = 0 from by
      have hm := (hq.mono (Nat.le_sub_one_of_lt (not_le.mp hpd))).fwdDiff_iter_eq_zero u
      rwa [Nat.sub_add_cancel hp.out.one_le] at hm]; simp [shiftPolyEval]

private lemma shiftPolyEval_const_of_fwdDiff_eq_zero {Y G : Type*} [AddCommMonoid Y]
    [AddCommGroup G] {u : Y} {h : Y → G} (hh : Δ_[u] h = 0) (P : Polynomial ℤ) :
    shiftPolyEval P u h = P.eval 1 • h := by
  have hind (k : ℕ) : shiftPolyEval (Polynomial.X ^ k) u h = h := by
    induction k with
    | zero => simp [shiftPolyEval]
    | succ k ih => ext z; rw [shiftPolyEval_pow_X, succ_nsmul, ← add_assoc,
        sub_eq_zero.mp (congr_fun hh (z + k • u) : h _ - h _ = 0),
        ← shiftPolyEval_pow_X k u h z, ih]
  rw [P.as_sum_support_C_mul_X_pow]
  have hS : shiftPolyEval (∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ i) u h =
      ∑ i ∈ P.support, P.coeff i • h := by
    ext z; simp only [shiftPolyEval, map_sum, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    change shiftPolyEval (Polynomial.C (P.coeff i) * Polynomial.X ^ i) u h z = _
    rw [shiftPolyEval_mul, hind i, shiftPolyEval_C]; rfl
  rw [hS]; ext z; simp [Polynomial.eval_finsetSum, sum_smul]

/-- **Strong-symmetry operator identity**: for prime `p`, a `ZMod p`-module `V`, and any group
polynomial `g : V → G` of degree at most `p + 1`, we have
`Δ_[x]^[p] (Δ_[y] g) = Δ_[x] (Δ_[y]^[p] g)`. -/
theorem fwdDiff_iter_prime_comm_of_deg_le {p : ℕ} [hp : Fact p.Prime]
    {V G : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup G]
    {g : V → G} (hg : IsGroupPolynomialOfDegLe (p + 1) g) (x y : V) :
    Δ_[x]^[p] (Δ_[y] g) = Δ_[x] (Δ_[y]^[p] g) := by
  have hp_smul (u : V) : p • u = 0 := by
    simpa [ZMod.natCast_self] using (Nat.cast_smul_eq_nsmul (ZMod p) p u).symm
  obtain ⟨_, _, Ex, hEx1, hEx⟩ := nsmul_fwdDiff_eq_shiftPolyEval (hp_smul x) (Δ_[y] g)
  obtain ⟨_, _, Ey, hEy1, hEy⟩ := nsmul_fwdDiff_eq_shiftPolyEval (hp_smul y) g
  have hdeg2 : IsGroupPolynomialOfDegLe 2 (p • g) :=
    (show p + 1 - (p - 1) = 2 by have := hp.out.two_le; omega) ▸ hg.nsmul_prime (p := p)
  let h : V → G := Δ_[x] (Δ_[y] (p • g))
  have hh_const : Δ_[x] h = 0 ∧ Δ_[y] h = 0 :=
    have h0 := isGroupPolynomialOfDegLe_zero_iff.mp
      ((isGroupPolynomialOfDegLe_succ_iff.mp ((isGroupPolynomialOfDegLe_succ_iff.mp hdeg2) y)) x)
    ⟨h0 x, h0 y⟩
  have hcomm (P : Polynomial ℤ) (u : V) :
      p • shiftPolyEval P u (Δ_[x] (Δ_[y] g)) = shiftPolyEval P u h := by
    rw [show p • shiftPolyEval P u (Δ_[x] (Δ_[y] g)) =
      shiftPolyEval P u (p • Δ_[x] (Δ_[y] g)) by simp [shiftPolyEval, map_nsmul]]
    exact congrArg (shiftPolyEval P u)
      ((fwdDiff_const_smul x p _).symm.trans (congrArg _ (fwdDiff_const_smul y p g).symm))
  rw [hEx, hcomm Ex x, shiftPolyEval_const_of_fwdDiff_eq_zero hh_const.1 Ex, hEx1, hEy,
    fwdDiff_const_smul x p, shiftPolyEval_comm_fwdDiff, hcomm Ey y,
    shiftPolyEval_const_of_fwdDiff_eq_zero hh_const.2 Ey, hEy1]

/-- Forward direction of Tidor's characterization: the `d`-th discrete derivative of any
non-classical polynomial of degree at most `d` is `p`-strongly symmetric. -/
theorem isStronglySymmetric_nonClassicalDeriv {p d : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (q : V → UnitAddCircle)
    (hq : IsGroupPolynomialOfDegLe d q) :
    (nonClassicalDeriv p q hq).IsStronglySymmetric p := by
  by_cases hd : d = 0
  · subst hd; rw [nonClassicalDeriv_zero_deg]; exact .zero p 0
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  refine ⟨MultilinearMap.isSymmetric_iff.mpr fun σ v ↦ ?_, fun hpd x y a ↦ ?_⟩
  · apply ZMod.toAddCircle_injective p
    rw [toAddCircle_nonClassicalDeriv hq hd1 (v ∘ σ) 0, toAddCircle_nonClassicalDeriv hq hd1 v 0]
    exact congr_fun (TauCeti.fwdDiffList_eq_of_perm (σ.ofFn_comp_perm v) q) 0
  · apply ZMod.toAddCircle_injective p
    rw [toAddCircle_nonClassicalDeriv hq hd1 _ 0, toAddCircle_nonClassicalDeriv hq hd1 _ 0,
      MultilinearMap.ofFn_strongSymmLeft, MultilinearMap.ofFn_strongSymmRight,
      TauCeti.fwdDiffList_append, TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_replicate,
      TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_append, TauCeti.fwdDiffList_replicate]
    have hg : IsGroupPolynomialOfDegLe (p + 1) (TauCeti.fwdDiffList (List.ofFn a) q) := by
      rw [isGroupPolynomialOfDegLe_iff]; intro l hl
      rw [← TauCeti.fwdDiffList_append]; exact hq (l ++ List.ofFn a) (by simp [hl]; omega)
    exact congr_fun (fwdDiff_iter_prime_comm_of_deg_le hg x y) 0

private lemma shiftPolyEval_addMonoidHom_comp {Y G H : Type*} [AddCommMonoid Y] [AddCommGroup G]
    [AddCommGroup H] (a : G →+ H) (P : Polynomial ℤ) (u : Y) (f : Y → G) :
    shiftPolyEval P u (a ∘ f) = a ∘ shiftPolyEval P u f := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [shiftPolyEval_add, shiftPolyEval_add, hP, hQ]; ext x; simp
  | monomial n c => rw [← Polynomial.C_mul_X_pow_eq_monomial, shiftPolyEval_mul,
      shiftPolyEval_mul, shiftPolyEval_C, shiftPolyEval_C]; ext x; simp [shiftPolyEval_pow_X]
private lemma fwdDiffList_eq_zero_of_addSubmonoid_closure {Y G : Type*} [AddCommMonoid Y]
    [AddCommGroup G] {S : Set Y} (hS : AddSubmonoid.closure S = ⊤) (f : Y → G) (m : ℕ)
    (hf : ∀ l : List Y, l.length = m → (∀ x ∈ l, x ∈ S) → TauCeti.fwdDiffList l f = 0) :
    ∀ l : List Y, l.length = m → TauCeti.fwdDiffList l f = 0 := by
  have hstep : ∀ k : ℕ, k ≤ m → ∀ l₁ l₂ : List Y, l₁.length = k → l₂.length = m - k →
      (∀ x ∈ l₂, x ∈ S) → TauCeti.fwdDiffList (l₁ ++ l₂) f = 0 := fun k ↦ by
    induction k with
    | zero => intro _ l₁ l₂ hl₁ _ hmem; obtain rfl := List.length_eq_zero_iff.mp hl₁
              simpa using hf l₂ (by omega) hmem
    | succ k ih =>
      intro hkm l₁ l₂ hl₁ hl₂ hmem; rcases l₁ with _ | ⟨h, tl⟩; · simp at hl₁
      let Z : AddSubmonoid Y :=
        { carrier := {u : Y | Δ_[u] (TauCeti.fwdDiffList (tl ++ l₂) f) = 0}
          zero_mem' := fwdDiff_zero_left _
          add_mem' := fun {u v} hu hv ↦ by
            ext x; have h1 := sub_eq_zero.mp (congr_fun hu x)
            have h2 := sub_eq_zero.mp (congr_fun hv (x + u))
            simp only [fwdDiff_apply, Pi.zero_apply, sub_eq_zero] at h1 h2 ⊢
            rw [← add_assoc, h2, h1] }
      have hSZ : S ⊆ (Z : Set Y) := fun u hu ↦ by
        change Δ_[u] _ = 0; rw [← TauCeti.fwdDiffList_cons]
        exact (TauCeti.fwdDiffList_eq_of_perm
          (List.perm_middle (l₁ := tl) (a := u) (l₂ := l₂)).symm f).trans
          (ih (by omega) tl (u :: l₂) (by simp at hl₁; omega) (by simp; omega) fun x hx ↦
            (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hu) (hmem x))
      change TauCeti.fwdDiffList (h :: (tl ++ l₂)) f = 0; rw [TauCeti.fwdDiffList_cons]
      exact (hS ▸ AddSubmonoid.closure_le.mpr hSZ) (AddSubmonoid.mem_top h)
  intro l hl; simpa using hstep m le_rfl l [] hl (by simp) (fun _ hx ↦ by simp at hx)
private lemma addSubmonoid_closure_piSingle_zmod (p n : ℕ) [NeZero p] :
    AddSubmonoid.closure (Set.range fun i : Fin n ↦ Pi.single i (1 : ZMod p)) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  rw [show x = ∑ i : Fin n, (x i).val • Pi.single i (1 : ZMod p) from by
    ext j; rw [Finset.sum_apply, sum_eq_single j (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h.symm])
      (by simp)]; simp]
  exact AddSubmonoid.sum_mem _ fun i _ ↦
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
private lemma fwdDiff_iter_one_pow_eq {R : Type*} [CommRing R] :
    ∀ (d k : ℕ), k ≤ d →
      Δ_[(1 : R)]^[d] (fun z : R ↦ z ^ k) = fun _ ↦ if k = d then (d.factorial : R) else 0 := by
  intro d; induction d with
  | zero => intro k hk; obtain rfl := Nat.le_zero.mp hk; ext z; simp
  | succ d ih =>
    intro k hk
    have h1 : Δ_[(1 : R)] (fun z : R ↦ z ^ k) =
        ∑ j ∈ range k, (k.choose j : R) • fun z : R ↦ z ^ j := by
      ext z; simp only [fwdDiff_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_pow,
        one_pow, mul_one, sum_range_succ, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      exact sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [Function.iterate_succ_apply, ← fwdDiffLinearMap_pow_apply R (G := R) (1 : R) d, h1, map_sum]
    ext z; simp only [Finset.sum_apply, map_smul, fwdDiffLinearMap_pow_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [sum_congr rfl fun j hj ↦ by rw [congr_fun (ih j (by have := mem_range.mp hj; omega)) z]]
    by_cases hkd : k = d + 1
    · subst hkd; rw [sum_eq_single d (fun _ _ h ↦ by simp [h]) (by simp)]
      simp [Nat.choose_succ_self_right, Nat.factorial_succ]
    · simp only [hkd, ↓reduceIte]
      exact sum_eq_zero fun j hj ↦ by have := mem_range.mp hj; simp [show j ≠ d by omega]
private lemma fwdDiff_iter_zmod_pow_mod {p : ℕ} [Fact p.Prime] (c : ℕ) (z : ZMod p) :
    ((Δ_[(1 : ZMod p)]^[c] (fun w : ZMod p ↦ (w.val : ℤ) ^ c) z : ℤ) : ZMod p) =
      (c.factorial : ZMod p) := by
  have hmod (k : ℕ) (w : ZMod p) :
      ((Δ_[(1 : ZMod p)]^[k] (fun y : ZMod p ↦ (y.val : ℤ) ^ c) w : ℤ) : ZMod p) =
        Δ_[(1 : ZMod p)]^[k] (fun y : ZMod p ↦ y ^ c) w := by
    induction k generalizing w with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        fwdDiff_apply, fwdDiff_apply, Int.cast_sub, ih (w + 1), ih w]
  rw [hmod, fwdDiff_iter_one_pow_eq c c le_rfl]; simp
private lemma fwdDiff_iter_pred_prime_of_sum_zero {p : ℕ} [Fact p.Prime]
    {h : ZMod p → ℤ} (hsum : ∑ w : ZMod p, h w = 0) :
    ∃ E : Polynomial ℤ, E.eval 1 = -1 ∧
      Δ_[(1 : ZMod p)]^[p - 1] h = p • shiftPolyEval E (1 : ZMod p) h := by
  obtain ⟨E, _, _, hE1, hD, _⟩ := polynomial_cyclotomic_identities p
  have hcyc : shiftPolyEval (Polynomial.cyclotomic p ℤ) (1 : ZMod p) h = 0 := by
    rw [Polynomial.cyclotomic_prime]; simp only [shiftPolyEval, map_sum, LinearMap.sum_apply]
    ext z; simp only [Finset.sum_apply, Pi.zero_apply]
    have hpow (i : ℕ) : (Polynomial.aeval (fwdDiffLinearMap ℤ (1 : ZMod p) + 1)
        ((Polynomial.X : Polynomial ℤ) ^ i)) h z = h (z + (i : ZMod p)) := by
      simpa [shiftPolyEval] using shiftPolyEval_pow_X i (1 : ZMod p) h z
    simp_rw [hpow, ← Fin.sum_univ_eq_sum_range fun i : ℕ ↦ h (z + (i : ZMod p))]
    let e : Fin p ≃ ZMod p := ⟨fun i ↦ (i.val : ZMod p), fun w ↦ ⟨w.val, ZMod.val_lt w⟩,
      fun i ↦ Fin.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]),
      ZMod.natCast_zmod_val⟩
    exact (Fintype.sum_equiv e (fun i : Fin p ↦ h (z + (i.val : ZMod p))) (fun w ↦ h (z + w))
      fun _ ↦ rfl).trans ((Fintype.sum_equiv (Equiv.addLeft z) _ h fun _ ↦ rfl).trans hsum)
  refine ⟨E, hE1, ?_⟩
  rw [← shiftPolyEval_X_sub_one_pow (p - 1) (1 : ZMod p) h, show (Polynomial.X - 1 : Polynomial ℤ) ^
      (p - 1) = (p : Polynomial ℤ) * E + Polynomial.cyclotomic p ℤ by linear_combination hD,
    shiftPolyEval_add, hcyc, add_zero, shiftPolyEval_mul, show shiftPolyEval (p : Polynomial ℤ)
      (1 : ZMod p) (shiftPolyEval E 1 h) = (p : ℤ) • shiftPolyEval E 1 h by simp [shiftPolyEval]]
  ext z; simp
private lemma sum_eq_zero_of_fwdDiff_iter_succ {p : ℕ} [NeZero p] {k : ℕ} (hk : 1 ≤ k)
    {M : ℤ} (hM : M ≠ 0) {g r : ZMod p → ℤ} (hgr : Δ_[(1 : ZMod p)]^[k] g = M • r) :
    ∑ w : ZMod p, r w = 0 := by
  have hzero : ∑ w : ZMod p, Δ_[(1 : ZMod p)]^[k] g w = 0 := by
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
    simp only [fwdDiff_apply, sum_sub_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (1 : ZMod p))
      (fun x ↦ Δ_[(1 : ZMod p)]^[k - 1] g (x + 1)) _ (fun _ ↦ rfl), sub_self]
  rw [hgr] at hzero; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hM
private lemma fwdDiff_iter_dvd_of_dvd {Y : Type*} [AddCommMonoid Y] (u : Y) {M : ℤ} :
    ∀ (t : ℕ) (g : Y → ℤ), (∀ z : Y, M ∣ g z) → ∀ z : Y, M ∣ Δ_[u]^[t] g z
  | 0, _, hg, z => by simpa using hg z
  | t + 1, g, hg, z => by rw [Function.iterate_succ_apply', fwdDiff_apply]
                          exact dvd_sub (fwdDiff_iter_dvd_of_dvd u t g hg (z + u))
                            (fwdDiff_iter_dvd_of_dvd u t g hg z)
private lemma fwdDiffList_addMonoidHom_comp {Y G H : Type*} [AddCommMonoid Y] [AddCommGroup G]
    [AddCommGroup H] (a : G →+ H) : ∀ (l : List Y) (f : Y → G),
    TauCeti.fwdDiffList l (a ∘ f) = a ∘ TauCeti.fwdDiffList l f
  | [], _ => by simp [TauCeti.fwdDiffList_nil]
  | u :: tl, f => by
    rw [TauCeti.fwdDiffList_cons, fwdDiffList_addMonoidHom_comp a tl f, TauCeti.fwdDiffList_cons]
    ext y; simp [fwdDiff_apply]

private lemma fwdDiff_iter_zmod_pow_exact {p : ℕ} [hp : Fact p.Prime] {c : ℕ} (hc0 : 1 ≤ c) :
    ∀ a : ℕ, ∃ r : ZMod p → ℤ,
      Δ_[(1 : ZMod p)]^[c + a * (p - 1)] (fun w : ZMod p ↦ (w.val : ℤ) ^ c) = (p : ℤ) ^ a • r ∧
      ∀ z : ZMod p, ((r z : ℤ) : ZMod p) = (-1 : ZMod p) ^ a * (c.factorial : ZMod p) := fun a ↦ by
  induction a with
  | zero => exact ⟨Δ_[(1 : ZMod p)]^[c] (fun w : ZMod p ↦ (w.val : ℤ) ^ c), by simp,
      fun z ↦ by simpa using fwdDiff_iter_zmod_pow_mod c z⟩
  | succ a ih =>
    obtain ⟨r, hr_eq, hr_mod⟩ := ih
    obtain ⟨E, hE1, hE⟩ := fwdDiff_iter_pred_prime_of_sum_zero (sum_eq_zero_of_fwdDiff_iter_succ
      (by omega) (pow_ne_zero a (Int.natCast_ne_zero.mpr hp.out.ne_zero)) hr_eq)
    refine ⟨shiftPolyEval E (1 : ZMod p) r, ?_, fun z ↦ ?_⟩
    · rw [show c + (a + 1) * (p - 1) = (p - 1) + (c + a * (p - 1)) by ring,
        Function.iterate_add_apply, hr_eq, ← fwdDiffLinearMap_pow_apply ℤ, map_zsmul,
        fwdDiffLinearMap_pow_apply, hE, pow_succ]; ext z; simp [nsmul_eq_mul, mul_assoc]
    · have hcomp := congr_fun (shiftPolyEval_addMonoidHom_comp
        (Int.castRingHom (ZMod p)).toAddMonoidHom E (1 : ZMod p) r) z
      simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        Int.coe_castRingHom] at hcomp
      rw [← hcomp, show ((fun x : ℤ ↦ (x : ZMod p)) ∘ r) =
        fun _ ↦ (-1 : ZMod p) ^ a * (c.factorial : ZMod p) from funext hr_mod,
        shiftPolyEval_const_of_fwdDiff_eq_zero (by ext w; simp) E, hE1]; simp [pow_succ]

private lemma fwdDiff_iter_zmod_pow_gt_dvd {p : ℕ} [hp : Fact p.Prime] {c : ℕ} :
    ∀ m : ℕ, c < m → ∀ z : ZMod p,
      (p : ℤ) ^ ((m - c - 1) / (p - 1) + 1) ∣
        Δ_[(1 : ZMod p)]^[m] (fun w : ZMod p ↦ (w.val : ℤ) ^ c) z := fun m hm z ↦ by
  by_cases hc0 : c = 0
  · subst hc0; rw [show (fun w : ZMod p ↦ (w.val : ℤ) ^ 0) = fun _ ↦ 1 by simp,
      show m = (m - 1) + 1 by omega, fwdDiff_iter_const_succ]; exact dvd_zero _
  · let a := (m - c - 1) / (p - 1); let b := (m - c - 1) % (p - 1)
    have hsplit : m = b + 1 + (c + a * (p - 1)) := by
      have := Nat.div_add_mod (m - c - 1) (p - 1); dsimp [a, b]; rw [mul_comm] at this; omega
    obtain ⟨r, hr_eq, hr_mod⟩ := fwdDiff_iter_zmod_pow_exact (p := p) (Nat.pos_of_ne_zero hc0) a
    have hbase (w : ZMod p) : (p : ℤ) ∣ Δ_[(1 : ZMod p)] r w :=
      (CharP.intCast_eq_zero_iff (ZMod p) p _).mp (by
        rw [fwdDiff_apply, Int.cast_sub, hr_mod (w + 1), hr_mod w, sub_self])
    have hpow : Δ_[(1 : ZMod p)]^[m] (fun w : ZMod p ↦ (w.val : ℤ) ^ c) z =
        (p : ℤ) ^ a * Δ_[(1 : ZMod p)]^[b + 1] r z := by
      rw [hsplit, Function.iterate_add_apply, hr_eq, ← fwdDiffLinearMap_pow_apply ℤ,
        map_zsmul, fwdDiffLinearMap_pow_apply]; rfl
    rw [hpow, pow_succ, Function.iterate_add_apply, Function.iterate_one]
    exact mul_dvd_mul_left _ (fwdDiff_iter_dvd_of_dvd (1 : ZMod p) b _ hbase z)

private lemma fwdDiffList_prod_piSingle {p n : ℕ} (g : Fin n → ZMod p → ℤ)
    (ls : List (Fin n)) (x : Fin n → ZMod p) :
    TauCeti.fwdDiffList (ls.map fun i ↦ Pi.single i (1 : ZMod p))
      (fun y ↦ ∏ i : Fin n, g i (y i)) x =
      ∏ i : Fin n, (Δ_[(1 : ZMod p)]^[ls.count i] (g i)) (x i) := by
  induction ls generalizing g x with
  | nil => simp [TauCeti.fwdDiffList_nil]
  | cons j tl ih =>
    rw [List.map_cons, TauCeti.fwdDiffList_cons, fwdDiff_apply, ih g, ih g]
    have hstep (h : Fin n → ZMod p → ℤ) :
        (∏ i : Fin n, h i ((x + (Pi.single j (1 : ZMod p) : Fin n → ZMod p)) i)) -
            (∏ i : Fin n, h i (x i)) =
          ∏ i : Fin n, (if i = j then Δ_[(1 : ZMod p)] (h i) else h i) (x i) := by
      rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i ↦ h i (x i))
        (mem_univ j), prod_congr rfl fun i hi ↦ show h i ((x + (Pi.single j (1 : ZMod p) :
          Fin n → ZMod p)) i) = h i (x i) by simp [Pi.single_eq_of_ne (mem_erase.mp hi).1],
        ← sub_mul, ← mul_prod_erase univ _ (mem_univ j), prod_congr rfl fun i hi ↦
          show (if i = j then Δ_[(1 : ZMod p)] (h i) else h i) (x i) = h i (x i) by
            simp [(mem_erase.mp hi).1]]; simp [fwdDiff_apply]
    rw [hstep]; exact prod_congr rfl fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simp [List.count_cons_self, Function.iterate_succ_apply']
      · simp [hij, List.count_cons_of_ne (Ne.symm hij)]

end NonClassicalDeriv

end GroupPolynomial

namespace MultilinearMap

section NonClassicalMonomial

open GroupPolynomial

/-- Non-classical monomial on `Fin n → ZMod p` of weight `d` and reduced exponent tuple
`c : Fin n → ℕ`, given by `x ↦ (∏ i, (x i).val ^ c i) / p ^ ((d - ∑ i, c i) / (p - 1) + 1)`
in `UnitAddCircle`. -/
noncomputable def nonClassicalMonomial (p d : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (x : Fin n → ZMod p) : UnitAddCircle :=
  ↑(((∏ i : Fin n, ((x i).val : ℤ) ^ c i : ℤ) : ℝ) /
    (p : ℝ) ^ ((d - ∑ i : Fin n, c i) / (p - 1) + 1))

/-- Definitional unfolding of `MultilinearMap.nonClassicalMonomial`. -/
theorem nonClassicalMonomial_def (p d : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    nonClassicalMonomial p d c = fun x : Fin n → ZMod p ↦
      ↑(((∏ i : Fin n, ((x i).val : ℤ) ^ c i : ℤ) : ℝ) /
        (p : ℝ) ^ ((d - ∑ i : Fin n, c i) / (p - 1) + 1)) := rfl
/-- Evaluation of `MultilinearMap.nonClassicalMonomial`. -/
@[simp, grind =] theorem nonClassicalMonomial_apply (p d : ℕ) {n : ℕ} (c : Fin n → ℕ)
    (x : Fin n → ZMod p) : nonClassicalMonomial p d c x =
      ↑(((∏ i : Fin n, ((x i).val : ℤ) ^ c i : ℤ) : ℝ) /
        (p : ℝ) ^ ((d - ∑ i : Fin n, c i) / (p - 1) + 1)) := rfl
private noncomputable def unitCircleDivHom (p k : ℕ) : ℤ →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun m ↦ ↑((m : ℝ) / (p : ℝ) ^ (k + 1))) fun _ _ ↦ by
    push_cast; rw [add_div]; rfl
private lemma unitCircleDivHom_pow_dvd {p k : ℕ} (hp : p ≠ 0) {z : ℤ}
    (hz : (p : ℤ) ^ (k + 1) ∣ z) : unitCircleDivHom p k z = 0 := by
  obtain ⟨q, rfl⟩ := hz
  simp only [unitCircleDivHom, AddMonoidHom.mk'_apply, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)), ← zsmul_one,
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
private lemma unitCircleDivHom_pow_mul {p k : ℕ} [NeZero p] (m : ℤ) :
    unitCircleDivHom p k ((p : ℤ) ^ k * m) = ZMod.toAddCircle (m : ZMod p) := by
  simp only [unitCircleDivHom, AddMonoidHom.mk'_apply, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, pow_succ]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))),
    ZMod.toAddCircle_intCast]
private lemma sum_list_count_fin {n : ℕ} (ls : List (Fin n)) :
    ∑ i : Fin n, ls.count i = ls.length := by
  induction ls with
  | nil => simp
  | cons j tl ih => simp only [List.count_cons, List.length_cons, sum_add_distrib, ih]
                    rw [sum_eq_single j (fun _ _ hbj ↦ by simp [Ne.symm hbj]) (by simp)]; simp
private lemma dvd_prod_fwdDiff_iter_of_sum_e {p n : ℕ} [Fact p.Prime] {c m : Fin n → ℕ} {k : ℕ}
    (x : Fin n → ZMod p) (hsum_e : k + 1 ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ c i < m i),
      ((m i - c i - 1) / (p - 1) + 1)) :
    (p : ℤ) ^ (k + 1) ∣
      ∏ i : Fin n, (Δ_[(1 : ZMod p)]^[m i] (fun w : ZMod p ↦ (w.val : ℤ) ^ c i)) (x i) := by
  let S := univ.filter (fun i : Fin n ↦ c i < m i)
  have hdvd : (p : ℤ) ^ (∑ i ∈ S, ((m i - c i - 1) / (p - 1) + 1)) ∣
      ∏ i ∈ S, (Δ_[(1 : ZMod p)]^[m i] (fun w : ZMod p ↦ (w.val : ℤ) ^ c i)) (x i) := by
    rw [← prod_pow_eq_pow_sum]; exact prod_dvd_prod_of_dvd _ _ fun i hi ↦
      fwdDiff_iter_zmod_pow_gt_dvd (m i) (mem_filter.mp hi).2 (x i)
  rw [← prod_sdiff (filter_subset (fun i : Fin n ↦ c i < m i) univ)
    (f := fun i ↦ (Δ_[(1 : ZMod p)]^[m i] (fun w : ZMod p ↦ (w.val : ℤ) ^ c i)) (x i))]
  exact (pow_dvd_pow (p : ℤ) hsum_e).trans (dvd_mul_of_dvd_right hdvd _)

private lemma dvd_prod_fwdDiff_iter_of_sum_excess {p n : ℕ} [hp : Fact p.Prime]
    {c m : Fin n → ℕ} {k : ℕ} (x : Fin n → ZMod p)
    (hge : (∃ i : Fin n, c i < m i ∧ c i = 0) ∨
      k * (p - 1) + 1 ≤ ∑ i ∈ univ.filter (fun i ↦ c i < m i), (m i - c i)) :
    (p : ℤ) ^ (k + 1) ∣
      ∏ i : Fin n, (Δ_[(1 : ZMod p)]^[m i] (fun w : ZMod p ↦ (w.val : ℤ) ^ c i)) (x i) := by
  let S := univ.filter (fun i : Fin n ↦ c i < m i)
  by_cases hz : ∃ i ∈ S, c i = 0
  · obtain ⟨i, hiS, hci⟩ := hz; have hmi : 0 < m i := by simpa [S, hci] using hiS
    rw [prod_eq_zero (mem_univ i) (by rw [show (fun w : ZMod p ↦ (w.val : ℤ) ^ c i) =
      fun _ ↦ 1 by simp [hci], show m i = (m i - 1) + 1 by omega, fwdDiff_iter_const_succ]; rfl)]
    exact dvd_zero _
  · push Not at hz
    have hlin : k * (p - 1) + 1 ≤ ∑ i ∈ S, (m i - c i) := hge.elim
      (fun ⟨i, hlt, hc0⟩ ↦ absurd hc0 (hz i (mem_filter.mpr ⟨mem_univ i, hlt⟩))) id
    let e : Fin n → ℕ := fun i ↦ (m i - c i - 1) / (p - 1) + 1
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hm1 : k * (p - 1) + 1 ≤ (∑ i ∈ S, e i) * (p - 1) := hlin.trans ((sum_le_sum fun i hi ↦ by
      have := (mem_filter.mp hi).2; have := Nat.lt_div_mul_add hp1 (a := m i - c i - 1)
      dsimp [e]; rw [add_mul, one_mul]; omega).trans_eq (sum_mul S e (p - 1)).symm)
    refine dvd_prod_fwdDiff_iter_of_sum_e x ?_; change k + 1 ≤ ∑ i ∈ S, e i
    by_contra hlt; have := Nat.mul_le_mul_right (p - 1) (show ∑ i ∈ S, e i ≤ k by omega); omega

private lemma sum_filter_lt_sub_ge {n : ℕ} (c m : Fin n → ℕ) {K R : ℕ}
    (hK : (K : ℤ) ≤ (∑ i : Fin n, ((m i : ℤ) - c i)) + R)
    (hR : (R : ℤ) ≤ ∑ i ∈ univ \ univ.filter (fun i ↦ c i < m i), ((c i : ℤ) - m i)) :
    K ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ c i < m i), (m i - c i) := by
  let S := univ.filter (fun i : Fin n ↦ c i < m i)
  have hsplit := sum_sdiff (filter_subset (fun i : Fin n ↦ c i < m i) univ)
    (f := fun i : Fin n ↦ ((m i : ℤ) - c i))
  have hs1 : ∑ i ∈ S, ((m i : ℤ) - c i) = ∑ i ∈ S, ((m i - c i : ℕ) : ℤ) :=
    sum_congr rfl fun i hi ↦ by have := (mem_filter.mp hi).2; omega
  have hs2 : ∑ i ∈ univ \ S, ((m i : ℤ) - c i) = -∑ i ∈ univ \ S, ((c i : ℤ) - m i) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  exact_mod_cast (by linarith : (K : ℤ) ≤ ∑ i ∈ S, ((m i - c i : ℕ) : ℤ))

/-- Every non-classical monomial with `∑ i, c i ≤ d` is a group polynomial of degree `≤ d`. -/
theorem isGroupPolynomialOfDegLe_nonClassicalMonomial {p d n : ℕ} [hp : Fact p.Prime]
    {c : Fin n → ℕ} (hsum : ∑ i, c i ≤ d) :
    GroupPolynomial.IsGroupPolynomialOfDegLe d (nonClassicalMonomial p d c) := by
  let k := (d - ∑ i, c i) / (p - 1)
  rw [show nonClassicalMonomial p d c = (unitCircleDivHom p k) ∘
    fun x : Fin n → ZMod p ↦ ∏ i : Fin n, ((x i).val : ℤ) ^ c i from rfl]
  refine fwdDiffList_eq_zero_of_addSubmonoid_closure (addSubmonoid_closure_piSingle_zmod p n) _
    (d + 1) fun l hlen hmem ↦ ?_
  have hl_eq : ∀ l' : List (Fin n → ZMod p), (∀ u ∈ l', u ∈ Set.range fun i : Fin n ↦
      Pi.single i (1 : ZMod p)) → ∃ ls : List (Fin n), ls.length = l'.length ∧
        l' = ls.map (fun i ↦ Pi.single i (1 : ZMod p)) := fun l' ↦ by
    induction l' with
    | nil => exact fun _ ↦ ⟨[], rfl, rfl⟩
    | cons _ _ ih => intro hu; obtain ⟨j, hj⟩ := hu _ List.mem_cons_self
                     obtain ⟨ls, h1, h2⟩ := ih fun v hv ↦ hu v (List.mem_cons_of_mem _ hv)
                     exact ⟨j :: ls, by simp [h1], by simp [hj, h2]⟩
  obtain ⟨ls, hls_len, rfl⟩ := hl_eq l hmem; ext x
  rw [fwdDiffList_addMonoidHom_comp, Function.comp_apply,
    fwdDiffList_prod_piSingle (g := fun i w ↦ (w.val : ℤ) ^ c i), Pi.zero_apply]
  refine unitCircleDivHom_pow_dvd hp.out.ne_zero (dvd_prod_fwdDiff_iter_of_sum_excess x
    (Or.inr (sum_filter_lt_sub_ge c ls.count (R := 0) ?_ ?_)))
  · have hm_sum : ∑ i : Fin n, ls.count i = d + 1 := (sum_list_count_fin ls).trans (by omega)
    have hk_z : ((k * (p - 1) : ℕ) : ℤ) ≤ (d : ℤ) - ∑ i : Fin n, (c i : ℤ) := by
      rw [← Nat.cast_sum, ← Int.ofNat_sub hsum]; exact_mod_cast Nat.div_mul_le_self _ _
    push_cast at hk_z; rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hm_sum]; push_cast
    linarith
  · exact sum_nonneg fun i hi ↦ by
      have := (mem_sdiff.mp hi).2; simp only [mem_filter, mem_univ, true_and] at this; omega

end NonClassicalMonomial

section TidorCharacterization

open GroupPolynomial

/-- Evaluation of `GroupPolynomial.nonClassicalDeriv` of `MultilinearMap.nonClassicalMonomial` on
standard basis vectors `t ↦ Pi.single (idx t) (1 : ZMod p)`. -/
theorem nonClassicalDeriv_nonClassicalMonomial_basis {p d n : ℕ} [hp : Fact p.Prime]
    (hd : 1 ≤ d) {c : Fin n → ℕ} (hc_le : ∑ i, c i ≤ d) (hc_dvd : p - 1 ∣ d - ∑ i, c i)
    (idx : Fin d → Fin n) :
    GroupPolynomial.nonClassicalDeriv p (nonClassicalMonomial p d c)
        (isGroupPolynomialOfDegLe_nonClassicalMonomial hc_le)
        (fun t ↦ Pi.single (idx t) (1 : ZMod p)) =
      let m : Fin n → ℕ := fun i ↦ #{t : Fin d | idx t = i}
      if ∀ i, (c i = 0 → m i = 0) ∧ c i ≤ m i ∧ p - 1 ∣ m i - c i then
        (-1 : ZMod p) ^ ((d - ∑ i, c i) / (p - 1)) * ∏ i : Fin n, ((c i).factorial : ZMod p)
      else 0 := by
  let k := (d - ∑ i, c i) / (p - 1); let m : Fin n → ℕ := fun i ↦ #{t : Fin d | idx t = i}
  have hm_count (i : Fin n) : (List.ofFn idx).count i = m i := by simp [m, List.count_ofFn]
  have hm_sum : ∑ i : Fin n, m i = d := by
    simpa [hm_count, List.length_ofFn] using sum_list_count_fin (List.ofFn idx)
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hk_eq : k * (p - 1) = d - ∑ i, c i := Nat.div_mul_cancel hc_dvd
  have hof : List.ofFn (fun t : Fin d ↦ Pi.single (idx t) (1 : ZMod p)) =
      (List.ofFn idx).map fun i ↦ Pi.single i (1 : ZMod p) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  apply ZMod.toAddCircle_injective p
  change ZMod.toAddCircle _ = ZMod.toAddCircle (if ∀ i : Fin n, (c i = 0 → m i = 0) ∧ c i ≤ m i ∧
    p - 1 ∣ m i - c i then (-1 : ZMod p) ^ ((d - ∑ i, c i) / (p - 1)) *
      ∏ i : Fin n, ((c i).factorial : ZMod p) else 0)
  rw [toAddCircle_nonClassicalDeriv _ hd _ 0, hof, show nonClassicalMonomial p d c =
      (unitCircleDivHom p k) ∘ fun x : Fin n → ZMod p ↦ ∏ i : Fin n, ((x i).val : ℤ) ^ c i from
      rfl, fwdDiffList_addMonoidHom_comp, Function.comp_apply,
    fwdDiffList_prod_piSingle (g := fun i w ↦ (w.val : ℤ) ^ c i)]
  simp_rw [hm_count, Pi.zero_apply]
  by_cases hcond : ∀ i : Fin n, (c i = 0 → m i = 0) ∧ c i ≤ m i ∧ p - 1 ∣ m i - c i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hex (i : Fin n) : ∃ r : ZMod p → ℤ,
        Δ_[(1 : ZMod p)]^[m i] (fun w : ZMod p ↦ (w.val : ℤ) ^ c i) =
          (p : ℤ) ^ ((m i - c i) / (p - 1)) • r ∧
        ((r 0 : ℤ) : ZMod p) = (-1 : ZMod p) ^ ((m i - c i) / (p - 1)) *
          ((c i).factorial : ZMod p) := by
      by_cases hc0 : c i = 0
      · exact ⟨fun _ ↦ 1, by simp [hc0, (hcond i).1 hc0], by simp [hc0, (hcond i).1 hc0]⟩
      · obtain ⟨r, hr_eq, hr_mod⟩ := fwdDiff_iter_zmod_pow_exact (p := p)
          (Nat.pos_of_ne_zero hc0) ((m i - c i) / (p - 1))
        rw [Nat.div_mul_cancel (hcond i).2.2, Nat.add_sub_cancel' (hcond i).2.1] at hr_eq
        exact ⟨r, hr_eq, hr_mod 0⟩
    choose r hr_eq hr_mod using hex; let a : Fin n → ℕ := fun i ↦ (m i - c i) / (p - 1)
    have ha_sum : ∑ i : Fin n, a i = k := Nat.eq_of_mul_eq_mul_right hp1 <| by
      have hm_add : ∑ i : Fin n, (m i - c i) + ∑ i, c i = d := by
        rw [← sum_add_distrib, sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hcond i).2.1, hm_sum]
      rw [sum_mul, sum_congr rfl fun i _ ↦ Nat.div_mul_cancel (hcond i).2.2, hk_eq]; omega
    rw [show (∏ i : Fin n, Δ_[(1 : ZMod p)]^[m i] (fun w : ZMod p ↦ (w.val : ℤ) ^ c i) 0) =
        (p : ℤ) ^ k * ∏ i : Fin n, r i 0 from by
      rw [prod_congr rfl fun i _ ↦ show Δ_[(1 : ZMod p)]^[m i] (fun w : ZMod p ↦
          (w.val : ℤ) ^ c i) 0 = (p : ℤ) ^ a i * r i 0 by rw [hr_eq i]; rfl,
        prod_mul_distrib, prod_pow_eq_pow_sum, ha_sum], unitCircleDivHom_pow_mul]
    congr 1; push_cast
    rw [prod_congr rfl fun i _ ↦ hr_mod i, prod_mul_distrib, prod_pow_eq_pow_sum, ha_sum]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
      show ZMod.toAddCircle (0 : ZMod p) = 0 by simp]
    refine unitCircleDivHom_pow_dvd hp.out.ne_zero ?_
    by_cases hz : ∃ i : Fin n, c i < m i ∧ c i = 0
    · exact dvd_prod_fwdDiff_iter_of_sum_excess 0 (Or.inl hz)
    · push Not at hz; let S := univ.filter (fun i : Fin n ↦ c i < m i)
      by_cases hlt : ∃ i : Fin n, m i < c i
      · obtain ⟨i₁, hi₁⟩ := hlt
        refine dvd_prod_fwdDiff_iter_of_sum_excess 0
          (Or.inr (sum_filter_lt_sub_ge c m (R := 1) ?_ ?_))
        · rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hm_sum, ← Int.ofNat_sub hc_le,
            ← hk_eq]; push_cast; linarith
        · have hmem : i₁ ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,
            fun h ↦ by have := (mem_filter.mp h).2; omega⟩
          have hle := single_le_sum (fun i hi ↦ Int.sub_nonneg.mpr <| Int.ofNat_le.mpr <|
            le_of_not_gt fun h ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)) hmem
          exact le_trans (by omega) hle
      · push Not at hlt; obtain ⟨i₀, hi₀⟩ := not_forall.mp hcond
        have hi₀_ndvd : ¬ p - 1 ∣ m i₀ - c i₀ := fun hdvd ↦ hi₀
          ⟨fun hc0 ↦ by by_contra hm0; exact absurd hc0 (hz i₀ (by omega)), hlt i₀, hdvd⟩
        have hi₀_mem : i₀ ∈ S := mem_filter.mpr ⟨mem_univ _, by
          by_contra hle; exact hi₀_ndvd ((show m i₀ - c i₀ = 0 by omega) ▸ dvd_zero _)⟩
        let e : Fin n → ℕ := fun i ↦ (m i - c i - 1) / (p - 1) + 1
        have he_le : ∀ i ∈ S, m i - c i ≤ e i * (p - 1) := fun i hi ↦ by
          have := (mem_filter.mp hi).2; have := Nat.lt_div_mul_add hp1 (a := m i - c i - 1)
          dsimp [e]; rw [add_mul, one_mul]; omega
        have hsum_eq : ∑ i ∈ S, (m i - c i) = k * (p - 1) := by
          have hzero : ∑ i ∈ univ \ S, (m i - c i) = 0 := sum_eq_zero fun i hi ↦ by
            have := (mem_sdiff.mp hi).2
            simp only [S, mem_filter, mem_univ, true_and] at this; omega
          have hm_add : ∑ i, (m i - c i) + ∑ i, c i = d := by
            rw [← sum_add_distrib, sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hlt i), hm_sum]
          have hsp := sum_sdiff (filter_subset (fun i : Fin n ↦ c i < m i) univ)
            (f := fun i : Fin n ↦ m i - c i)
          change ∑ i ∈ univ \ S, _ + ∑ i ∈ S, _ = _ at hsp; omega
        exact dvd_prod_fwdDiff_iter_of_sum_e 0 (lt_of_mul_lt_mul_right (by
          rw [← hsum_eq, sum_mul]; exact sum_lt_sum he_le ⟨i₀, hi₀_mem,
            lt_of_le_of_ne (he_le i₀ hi₀_mem) fun heq ↦ hi₀_ndvd (heq ▸ dvd_mul_left _ _)⟩)
          (Nat.zero_le _))

private def reduceExp {n : ℕ} (p : ℕ) (m : Fin n → ℕ) (i : Fin n) : ℕ :=
  if m i = 0 then 0 else (m i - 1) % (p - 1) + 1
private lemma reduceExp_spec {p n : ℕ} [hp : Fact p.Prime] (m : Fin n → ℕ) (i : Fin n) :
    (reduceExp p m i = 0 → m i = 0) ∧ reduceExp p m i < p ∧ reduceExp p m i ≤ m i ∧
      p - 1 ∣ m i - reduceExp p m i := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  by_cases hm : m i = 0
  · simp [reduceExp, hm, hp.out.pos]
  · simp only [reduceExp, hm, ↓reduceIte]; have := Nat.mod_lt (m i - 1) hp1
    have := Nat.mod_le (m i - 1) (p - 1); have := Nat.div_add_mod (m i - 1) (p - 1)
    exact ⟨by omega, by omega, by omega, ⟨(m i - 1) / (p - 1), by omega⟩⟩
private lemma reduceExp_unique {p n : ℕ} {c m : Fin n → ℕ} (hlt : ∀ i, c i < p)
    (hcond : ∀ i, (c i = 0 → m i = 0) ∧ c i ≤ m i ∧ p - 1 ∣ m i - c i) : c = reduceExp p m := by
  funext i; obtain ⟨hz, _, ⟨q, hq⟩⟩ := hcond i; have := hlt i
  by_cases hm : m i = 0
  · simp [reduceExp, hm]; omega
  · have hc0 : 1 ≤ c i := Nat.pos_of_ne_zero fun h ↦ hm (hz h)
    simp only [reduceExp, hm, ↓reduceIte]
    rw [show m i - 1 = (p - 1) * q + (c i - 1) by omega, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega
private def canonCount (d : ℕ) {n : ℕ} (i₀ : Fin n) (c : Fin n → ℕ) (i : Fin n) : ℕ :=
  if i = i₀ then c i₀ + (d - ∑ j, c j) else c i
private lemma sum_canonCount {d n : ℕ} (i₀ : Fin n) {c : Fin n → ℕ} (hle : ∑ j, c j ≤ d) :
    ∑ i, canonCount d i₀ c i = d := by
  have h1 := (add_sum_erase univ (canonCount d i₀ c) (mem_univ i₀)).symm
  have h2 := add_sum_erase univ c (mem_univ i₀)
  have hcon : ∑ i ∈ univ.erase i₀, canonCount d i₀ c i = ∑ i ∈ univ.erase i₀, c i :=
    sum_congr rfl fun i hi ↦ by simp [canonCount, (mem_erase.mp hi).1]
  rw [hcon, show canonCount d i₀ c i₀ = c i₀ + (d - ∑ j, c j) by simp [canonCount]] at h1; omega
private lemma exists_idx_of_sum_eq {d n : ℕ} {m : Fin n → ℕ} (hm : ∑ i, m i = d) :
    ∃ idx : Fin d → Fin n, ∀ i : Fin n, #{t : Fin d | idx t = i} = m i := by
  let L : List (Fin n) := (List.ofFn fun i : Fin n ↦ List.replicate (m i) i).flatten
  have hlen : L.length = d := by simpa [L, Function.comp_def, Fin.sum_ofFn] using hm
  refine ⟨fun t ↦ L[t.val]'(hlen ▸ t.isLt), fun i ↦ ?_⟩
  rw [← List.count_ofFn, show List.ofFn (fun t : Fin d ↦ L[t.val]'(hlen ▸ t.isLt)) = L from
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp, List.count_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.count_replicate, Fin.sum_ofFn]
  rw [sum_eq_single i (fun _ _ hji ↦ by simp [hji]) (by simp)]; simp
private lemma apply_eq_of_card_filter_eq {p d n : ℕ}
    {α : (Fin d → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p} (hα : α.IsSymmetric)
    {idx₁ idx₂ : Fin d → Fin n} (hcard : ∀ i : Fin n, #{t | idx₁ t = i} = #{t | idx₂ t = i}) :
    α (fun t ↦ Pi.single (idx₁ t) (1 : ZMod p)) = α (fun t ↦ Pi.single (idx₂ t) (1 : ZMod p)) := by
  let eF : (Σ i, {t : Fin d // idx₁ t = i}) ≃ (Σ i, {t : Fin d // idx₂ t = i}) :=
    Equiv.sigmaCongrRight fun i ↦ Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hcard i])
  let π : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv idx₂).symm.trans (eF.symm.trans (Equiv.sigmaFiberEquiv idx₁))
  have hπ (t : Fin d) : idx₁ (π t) = idx₂ t := (eF.symm ⟨idx₂ t, ⟨t, rfl⟩⟩).2.property
  rw [show (fun t ↦ Pi.single (idx₂ t) (1 : ZMod p)) =
    (fun t ↦ Pi.single (idx₁ t) (1 : ZMod p)) ∘ π from funext fun t ↦ by dsimp; rw [hπ t],
    hα.apply_comp π]
private lemma apply_eq_canon_of_isStronglySymmetric {p d n : ℕ} [hp : Fact p.Prime]
    {α : (Fin d → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p}
    (hα : α.IsStronglySymmetric p) (i₀ : Fin n) (c : Fin n → ℕ)
    (idx_c : Fin d → Fin n) (hidx_c : ∀ i, #{t | idx_c t = i} = canonCount d i₀ c i) :
    ∀ (E : ℕ) (idx : Fin d → Fin n), c = reduceExp p (fun i ↦ #{t | idx t = i}) →
      1 ≤ #{t | idx t = i₀} → (∑ j ∈ univ.erase i₀, (#{t | idx t = j} - c j)) = E →
      α (fun t ↦ Pi.single (idx t) (1 : ZMod p)) =
        α (fun t ↦ Pi.single (idx_c t) (1 : ZMod p)) := fun E ↦ by
  induction E using Nat.strong_induction_on with | _ E ih =>
    intro idx hc_eq hi₀ hE; let m : Fin n → ℕ := fun i ↦ #{t : Fin d | idx t = i}
    change c = reduceExp p m at hc_eq; change 1 ≤ m i₀ at hi₀
    change ∑ j ∈ univ.erase i₀, (m j - c j) = E at hE
    have hc_m (j : Fin n) : c j ≤ m j := by simpa [hc_eq] using (reduceExp_spec m j).2.2.1
    have hsum_m : ∑ i : Fin n, m i = d := by
      simpa [m, Fintype.card_subtype] using
        (Fintype.card_congr (Equiv.sigmaFiberEquiv idx).symm).symm
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hE0 : E = 0
    · subst hE0; refine apply_eq_of_card_filter_eq hα.isSymmetric fun i ↦ ?_; rw [hidx_c i]
      by_cases hi : i = i₀
      · subst hi; have hs1 := add_sum_erase univ m (mem_univ i)
        have hs2 := add_sum_erase univ c (mem_univ i)
        have hcon : ∑ j ∈ univ.erase i, m j = ∑ j ∈ univ.erase i, c j := sum_congr rfl fun j hj ↦
          by have := sum_eq_zero_iff.mp hE j hj; have := hc_m j; omega
        have hsum_c : ∑ j, c j ≤ d := hsum_m ▸ sum_le_sum fun j _ ↦ hc_m j
        rw [hcon] at hs1; simp only [canonCount, ↓reduceIte]; change m i = _; omega
      · have := sum_eq_zero_iff.mp hE i (mem_erase.mpr ⟨hi, mem_univ _⟩)
        have := hc_m i; simp only [canonCount, hi, ↓reduceIte]; change m i = _; omega
    · obtain ⟨i, hi_mem, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hE.symm ▸ hE0)
      have hi_ne : i ≠ i₀ := (mem_erase.mp hi_mem).1
      have hmi_p : p ≤ m i := by
        by_contra hlt; have hne0 : m i ≠ 0 := by have := hc_m i; omega
        have hred : c i = m i := by
          rw [hc_eq]; simp only [reduceExp, hne0, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        omega
      have hpd : p + 1 ≤ d := by
        have := add_sum_erase univ m (mem_univ i); have := single_le_sum (fun j _ ↦ Nat.zero_le
          (m j)) (mem_erase.mpr ⟨hi_ne.symm, mem_univ i₀⟩); omega
      let m'' : Fin n → ℕ := fun j ↦ if j = i then m i - p else if j = i₀ then m i₀ - 1 else m j
      have hm''_sum : ∑ j, m'' j = d - (p + 1) := by
        have hs : ∑ j, m j = ∑ j, (m'' j + (if j = i then p else 0) + if j = i₀ then 1 else 0) :=
          sum_congr rfl fun j _ ↦ by
            by_cases h1 : j = i <;> by_cases h2 : j = i₀ <;>
              simp [m'', h1, h2, hi_ne, hi_ne.symm] <;> omega
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hsum_m] at hs; omega
      obtain ⟨idx_a, hidx_a⟩ := exists_idx_of_sum_eq hm''_sum
      let idx₁ := strongSymmLeft p d hpd i i₀ idx_a; let idx' := strongSymmRight p d hpd i i₀ idx_a
      have hcnt₁ (j : Fin n) : #{t : Fin d | idx₁ t = j} = m j := by
        rw [← List.count_ofFn, ofFn_strongSymmLeft, List.count_append, List.count_cons,
          List.count_replicate, List.count_ofFn, hidx_a j]
        by_cases hji : j = i <;> by_cases hji₀ : j = i₀ <;>
          simp [m'', hji, hji₀, Ne.symm, hi_ne, hi_ne.symm] <;> omega
      have hcnt' (j : Fin n) : #{t : Fin d | idx' t = j} =
          if j = i then m i - (p - 1) else if j = i₀ then m i₀ + (p - 1) else m j := by
        rw [← List.count_ofFn, ofFn_strongSymmRight, List.count_cons, List.count_append,
          List.count_replicate, List.count_ofFn, hidx_a j]
        by_cases hji : j = i <;> by_cases hji₀ : j = i₀ <;>
          simp [m'', hji, hji₀, Ne.symm, hi_ne, hi_ne.symm] <;> omega
      let a : Fin (d - (p + 1)) → (Fin n → ZMod p) := fun r ↦ Pi.single (idx_a r) 1
      have hα_eq : α (fun t ↦ Pi.single (idx t) (1 : ZMod p)) =
          α (fun t ↦ Pi.single (idx' t) (1 : ZMod p)) := by
        rw [apply_eq_of_card_filter_eq hα.isSymmetric fun j ↦ (hcnt₁ j).symm,
          show (fun t ↦ Pi.single (idx₁ t) (1 : ZMod p)) =
            strongSymmLeft p d hpd (Pi.single i 1) (Pi.single i₀ 1) a from
            funext fun k ↦ by dsimp only [idx₁, strongSymmLeft, a]; split_ifs <;> rfl,
          hα.2 hpd, show strongSymmRight p d hpd (Pi.single i (1 : ZMod p)) (Pi.single i₀ 1) a =
            fun t ↦ Pi.single (idx' t) 1 from
            funext fun k ↦ by dsimp only [idx', strongSymmRight, a]; split_ifs <;> rfl]
      let m' : Fin n → ℕ := fun j ↦ #{t : Fin d | idx' t = j}
      have hc'_eq : c = reduceExp p m' := funext fun j ↦ by
        rw [hc_eq]; by_cases hji : j = i
        · subst hji; have hm'j : m' j = m j - (p - 1) := by simp [m', hcnt' j]
          simp only [reduceExp, hm'j, show m j - (p - 1) ≠ 0 by omega, show m j ≠ 0 by omega,
            ↓reduceIte, show m j - (p - 1) - 1 = (m j - 1) - (p - 1) by omega]
          have := Nat.mod_eq_sub_mod (by omega : p - 1 ≤ m j - 1); omega
        · by_cases hji₀ : j = i₀
          · subst hji₀; have hm'j : m' j = m j + (p - 1) := by simp [m', hcnt' j, hji]
            simp only [reduceExp, hm'j, show m j ≠ 0 by omega, show m j + (p - 1) ≠ 0 by omega,
              ↓reduceIte, show m j + (p - 1) - 1 = (m j - 1) + (p - 1) by omega, Nat.add_mod_right]
          · simp [reduceExp, show m' j = m j by simp [m', hcnt' j, hji, hji₀]]
      have hE' : ∑ j ∈ univ.erase i₀, (m' j - c j) = E - (p - 1) := by
        have hci_le' : c i ≤ m' i := by simpa [hc'_eq] using (reduceExp_spec m' i).2.2.1
        have hm'i : m' i = m i - (p - 1) := by simp [m', hcnt' i]
        have hs : ∑ j ∈ univ.erase i₀, (m j - c j) =
            ∑ j ∈ univ.erase i₀, ((m' j - c j) + if j = i then p - 1 else 0) :=
          sum_congr rfl fun j hj ↦ by
            by_cases hji : j = i
            · subst hji; simp [hm'i]; omega
            · simp [show m' j = m j by simp [m', hcnt' j, hji, (mem_erase.mp hj).1], hji]
        simp only [sum_add_distrib, sum_ite_eq', hi_mem, ↓reduceIte] at hs; rw [hE] at hs; omega
      exact hα_eq.trans (ih (E - (p - 1)) (by omega) idx' hc'_eq
        (by change 1 ≤ m' i₀; simp [m', hcnt' i₀, hi_ne.symm]; omega) hE')

private noncomputable def tidorDen {p d n : ℕ} (c : Fin n → ℕ) : ZMod p :=
  (-1 : ZMod p) ^ ((d - ∑ i, c i) / (p - 1)) * ∏ i : Fin n, ((c i).factorial : ZMod p)

private lemma tidorDen_ne_zero {p d n : ℕ} [hp : Fact p.Prime] {c : Fin n → ℕ}
    (hc : ∀ i, c i < p) : tidorDen (p := p) (d := d) c ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) <| Finset.prod_ne_zero_iff.mpr
    fun i _ ↦ by rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hp.out.dvd_factorial.mp (not_le.mpr
      (hc i))

/-- **Tidor's strong symmetry characterization (`Fin n → ZMod p`)**: for prime `p` and `1 ≤ d`,
a `d`-multilinear form `α : (Fin n → ZMod p)^d → ZMod p` is the `d`-fold discrete derivative of a
non-classical polynomial of degree at most `d` if and only if `α` is `p`-strongly symmetric. -/
theorem isStronglySymmetric_iff_exists_nonClassicalDeriv {p d n : ℕ} [hp : Fact p.Prime]
    (hd : 1 ≤ d) (α : (Fin d → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p) :
    α.IsStronglySymmetric p ↔
      ∃ (q : (Fin n → ZMod p) → UnitAddCircle)
        (hq : GroupPolynomial.IsGroupPolynomialOfDegLe d q),
        α = GroupPolynomial.nonClassicalDeriv p q hq := by
  classical
  refine ⟨fun hα ↦ ?_, fun ⟨q, hq, h⟩ ↦ h ▸ isStronglySymmetric_nonClassicalDeriv q hq⟩
  let S : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
    fun c ↦ 1 ≤ ∑ i, c i ∧ ∑ i, c i ≤ d ∧ p - 1 ∣ d - ∑ i, c i
  have hpick (c : Fin n → ℕ) (hc : c ∈ S) : ∃ i₀ : Fin n, c i₀ ≠ 0 :=
    let ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt (mem_filter.mp hc).2.1)
    ⟨i₀, hi₀⟩
  let pickI₀ (c : Fin n → ℕ) (hc : c ∈ S) : Fin n := Classical.choose (hpick c hc)
  have hpick_ex (c : Fin n → ℕ) (hc : c ∈ S) : ∃ idx_c : Fin d → Fin n,
      ∀ i, #{t : Fin d | idx_c t = i} = canonCount d (pickI₀ c hc) c i :=
    exists_idx_of_sum_eq (sum_canonCount _ (mem_filter.mp hc).2.2.1)
  let pickIdx (c : Fin n → ℕ) (hc : c ∈ S) : Fin d → Fin n := Classical.choose (hpick_ex c hc)
  let coeff (c : Fin n → ℕ) : ZMod p :=
    if hc : c ∈ S then α (fun t ↦ Pi.single (pickIdx c hc t) 1) * (tidorDen (p := p) (d := d) c)⁻¹
    else 0
  let q : (Fin n → ZMod p) → UnitAddCircle := ∑ c ∈ S, (coeff c).val • nonClassicalMonomial p d c
  have hq : IsGroupPolynomialOfDegLe d q := Finset.sum_induction (p := IsGroupPolynomialOfDegLe d)
    _ (fun _ _ ha hb ↦ ha.add hb) (isGroupPolynomialOfDegLe_zero d) fun c hc ↦
    (isGroupPolynomialOfDegLe_nonClassicalMonomial (mem_filter.mp hc).2.2.1).smul _
  refine ⟨q, hq, Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun (ZMod p) (Fin n)) fun idx ↦ ?_⟩
  simp only [Pi.basisFun_apply]; apply ZMod.toAddCircle_injective p
  rw [toAddCircle_nonClassicalDeriv hq hd _ 0]
  let l : List (Fin n → ZMod p) := List.ofFn fun t : Fin d ↦ Pi.single (idx t) (1 : ZMod p)
  have hlin : TauCeti.fwdDiffList l q 0 =
      ∑ c ∈ S, (coeff c).val • TauCeti.fwdDiffList l (nonClassicalMonomial p d c) 0 := by
    have hL : fwdDiffListLinearMap ℤ l q =
        ∑ c ∈ S, (coeff c).val • fwdDiffListLinearMap ℤ l (nonClassicalMonomial p d c) := by
      dsimp only [q]; rw [_root_.map_sum]; exact sum_congr rfl fun c _ ↦ map_nsmul _ _ _
    simpa [fwdDiffListLinearMap_apply] using congrArg (· 0) hL
  let m : Fin n → ℕ := fun i ↦ #{t : Fin d | idx t = i}; let c₀ : Fin n → ℕ := reduceExp p m
  have hm_sum : ∑ i : Fin n, m i = d := by
    simpa [m, Fintype.card_subtype] using (Fintype.card_congr (Equiv.sigmaFiberEquiv idx).symm).symm
  have hc₀_mem : c₀ ∈ S := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (reduceExp_spec m i).2.1,
      ?_, hm_sum ▸ sum_le_sum fun i _ ↦ (reduceExp_spec m i).2.2.1, ?_⟩
    · obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hm_sum]; omega)
      exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        (fun h ↦ hj ((reduceExp_spec m j).1 h)) (sum_eq_zero_iff.mp h0 j (mem_univ _))
    · have hm_add : ∑ i, (m i - c₀ i) + ∑ i, c₀ i = d := by
        rw [← sum_add_distrib, sum_congr rfl fun i _ ↦
          Nat.sub_add_cancel (reduceExp_spec m i).2.2.1, hm_sum]
      rw [show d - ∑ i, c₀ i = ∑ i, (m i - c₀ i) by omega]
      exact Finset.dvd_sum fun i _ ↦ (reduceExp_spec m i).2.2.2
  rw [hlin, sum_eq_single c₀]
  · have hc_le := (mem_filter.mp hc₀_mem).2.2.1; have hc_dvd := (mem_filter.mp hc₀_mem).2.2.2
    have hmc := isGroupPolynomialOfDegLe_nonClassicalMonomial (p := p) hc_le
    rw [← toAddCircle_nonClassicalDeriv (p := p) hmc hd _ 0,
      nonClassicalDeriv_nonClassicalMonomial_basis hd hc_le hc_dvd idx,
      ite_eq_left_of_eq_true _ _ (eq_true fun i ↦
        ⟨(reduceExp_spec m i).1, (reduceExp_spec m i).2.2.1, (reduceExp_spec m i).2.2.2⟩)]
    change ZMod.toAddCircle (α (fun t ↦ Pi.single (idx t) 1)) =
      (coeff c₀).val • ZMod.toAddCircle (tidorDen (p := p) (d := d) c₀)
    have hcoeff_c₀ : coeff c₀ = α (fun t ↦ Pi.single (pickIdx c₀ hc₀_mem t) 1) *
        (tidorDen (p := p) (d := d) c₀)⁻¹ := by dsimp only [coeff]; split_ifs; rfl
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, hcoeff_c₀, mul_assoc,
      inv_mul_cancel₀ (tidorDen_ne_zero (p := p) (d := d) fun i ↦
        mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hc₀_mem).1 i)), mul_one]
    have hnz : 1 ≤ #{t : Fin d | idx t = pickI₀ c₀ hc₀_mem} := by
      have h1 : c₀ (pickI₀ c₀ hc₀_mem) ≠ 0 := Classical.choose_spec (hpick c₀ hc₀_mem)
      have h2 := (reduceExp_spec (p := p) m (pickI₀ c₀ hc₀_mem)).2.2.1
      change c₀ _ ≤ _ at h2; change 1 ≤ m (pickI₀ c₀ hc₀_mem); omega
    rw [apply_eq_canon_of_isStronglySymmetric (p := p) hα (pickI₀ c₀ hc₀_mem) c₀
      (pickIdx c₀ hc₀_mem) (Classical.choose_spec (hpick_ex c₀ hc₀_mem)) _ idx rfl hnz rfl]
  · intro c hc hne
    have hc_le := (mem_filter.mp hc).2.2.1; have hc_dvd := (mem_filter.mp hc).2.2.2
    have hfail : ¬ ∀ i : Fin n, (c i = 0 → m i = 0) ∧ c i ≤ m i ∧ p - 1 ∣ m i - c i := fun h ↦
      hne (reduceExp_unique (fun i ↦
        mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hc).1 i)) h)
    have hzero : nonClassicalDeriv p (nonClassicalMonomial p d c)
        (isGroupPolynomialOfDegLe_nonClassicalMonomial hc_le)
        (fun t ↦ Pi.single (idx t) (1 : ZMod p)) = 0 := by
      rw [nonClassicalDeriv_nonClassicalMonomial_basis hd hc_le hc_dvd idx]; dsimp only
      split_ifs with h <;> [exact absurd h hfail; rfl]
    rw [← toAddCircle_nonClassicalDeriv (p := p)
      (isGroupPolynomialOfDegLe_nonClassicalMonomial hc_le) hd _ 0, hzero]; simp
  · exact absurd hc₀_mem

/-- **Tidor's strong symmetry characterization** for arbitrary finite-dimensional `𝔽_p`-vector
spaces `V` and `1 ≤ d`. -/
theorem isStronglySymmetric_iff_exists_nonClassicalDeriv_of_finite {p d : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (α : (Fin d → V) →ₘₗ[ZMod p] ZMod p) :
    α.IsStronglySymmetric p ↔
      ∃ (q : V → UnitAddCircle) (hq : GroupPolynomial.IsGroupPolynomialOfDegLe d q),
        α = GroupPolynomial.nonClassicalDeriv p q hq := by
  refine ⟨fun hα ↦ ?_, fun ⟨q, hq, h⟩ ↦ h ▸ isStronglySymmetric_nonClassicalDeriv q hq⟩
  let e := (Module.finBasis (ZMod p) V).equivFun
  obtain ⟨q', hq', hα'⟩ := (isStronglySymmetric_iff_exists_nonClassicalDeriv hd
    (α.compLinearMap fun _ ↦ e.symm.toLinearMap)).mp (hα.compLinearMap e.symm.toLinearMap)
  let φ := e.toAddMonoidHom; let q : V → UnitAddCircle := q' ∘ φ
  have hq : IsGroupPolynomialOfDegLe d q := hq'.comp_addMonoidHom φ
  refine ⟨q, hq, ext fun a ↦ ?_⟩; apply ZMod.toAddCircle_injective p
  rw [toAddCircle_nonClassicalDeriv (p := p) hq hd a 0]
  have hcomp : TauCeti.fwdDiffList (List.ofFn a) q 0 =
      TauCeti.fwdDiffList (List.ofFn fun t ↦ e (a t)) q' 0 := by
    have hmap : List.ofFn (fun t ↦ e (a t)) = (List.ofFn a).map φ := by rw [List.map_ofFn]; rfl
    rw [show q = q' ∘ φ from rfl, TauCeti.fwdDiffList_comp_addMonoidHom,
      Function.comp_apply, _root_.map_zero φ, hmap]
  rw [hcomp, ← toAddCircle_nonClassicalDeriv (p := p) hq' hd (fun t ↦ e (a t)) 0, ← hα']; simp

end TidorCharacterization

section AsymCubicWitness

/-- Symmetric trilinear form over `ZMod 2` on `Fin 2 → ZMod 2` that is not `2`-strongly symmetric:
`v ↦ v₀ 1 * v₁ 0 * v₂ 0 + v₀ 0 * v₁ 1 * v₂ 0 + v₀ 0 * v₁ 0 * v₂ 1`. -/
def asymCubicFinTwo : (Fin 3 → Fin 2 → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 :=
  ∑ k : Fin 3, (MultilinearMap.mkPiRing (ZMod 2) (Fin 3) 1).compLinearMap fun j ↦
    LinearMap.proj (if j = k then 1 else 0)
/-- Definitional unfolding of `MultilinearMap.asymCubicFinTwo`. -/
theorem asymCubicFinTwo_def : (asymCubicFinTwo : (Fin 3 → Fin 2 → ZMod 2) → ZMod 2) =
    fun v ↦ ∑ k : Fin 3, ∏ j : Fin 3, v j (if j = k then 1 else 0) := by
  ext v; simp [asymCubicFinTwo]
/-- Evaluation of `MultilinearMap.asymCubicFinTwo`. -/
@[simp, grind =] theorem asymCubicFinTwo_apply (v : Fin 3 → Fin 2 → ZMod 2) :
    asymCubicFinTwo v = ∑ k : Fin 3, ∏ j : Fin 3, v j (if j = k then 1 else 0) := by
  simp [asymCubicFinTwo]
/-- `MultilinearMap.asymCubicFinTwo` is symmetric. -/
theorem isSymmetric_asymCubicFinTwo : asymCubicFinTwo.IsSymmetric := by
  rw [isSymmetric_iff]; intro σ v; simp only [asymCubicFinTwo_apply]
  refine (Fintype.sum_equiv σ _ (fun k' ↦ ∏ j' : Fin 3, v j' (if j' = k' then 1 else 0)) fun k ↦
    Fintype.prod_equiv σ _ (fun j' ↦ v j' (if j' = σ k then 1 else 0)) fun j ↦ by
      simp [σ.apply_eq_iff_eq]).trans rfl
/-- `MultilinearMap.asymCubicFinTwo` is not `2`-strongly symmetric. -/
theorem not_isStronglySymmetric_asymCubicFinTwo : ¬ asymCubicFinTwo.IsStronglySymmetric 2 := by
  intro h; have h1 := h.2 le_rfl ![1, 0] ![0, 1] Fin.elim0
  simp only [asymCubicFinTwo_apply, strongSymmLeft, strongSymmRight, Fin.sum_univ_three,
    Fin.prod_univ_three] at h1; revert h1; decide
/-- `MultilinearMap.asymCubicFinTwo` is not the `3`-fold discrete derivative of any degree-`≤ 3`
non-classical polynomial. -/
theorem not_exists_nonClassicalDeriv_asymCubicFinTwo :
    ¬ ∃ (q : (Fin 2 → ZMod 2) → UnitAddCircle)
      (hq : GroupPolynomial.IsGroupPolynomialOfDegLe 3 q),
      asymCubicFinTwo = GroupPolynomial.nonClassicalDeriv 2 q hq :=
  fun ⟨q, hq, h⟩ ↦ not_isStronglySymmetric_asymCubicFinTwo
    (h ▸ GroupPolynomial.isStronglySymmetric_nonClassicalDeriv q hq)

end AsymCubicWitness

/-! ### Tidor's approximate symmetry conjecture and base cases -/

section TidorApproxSymm

/-- Polynomial-in-`r` approximate symmetry bound for `k`-multilinear forms over `ZMod p`. -/
def TidorApproxSymmBoundFor (p k : ℕ) : Prop :=
  ∃ C D : ℕ, ∀ (n r : ℕ) (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p),
    α.IsApproxSymmetric r → ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
      σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe (C * r ^ D)
/-- Definitional unfolding of `MultilinearMap.TidorApproxSymmBoundFor`. -/
theorem tidorApproxSymmBoundFor_def (p k : ℕ) : TidorApproxSymmBoundFor p k =
    (∃ C D : ℕ, ∀ (n r : ℕ) (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p),
      α.IsApproxSymmetric r → ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
        σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe (C * r ^ D)) := rfl
/-- Characterization of `MultilinearMap.TidorApproxSymmBoundFor`. -/
@[simp, grind =] theorem tidorApproxSymmBoundFor_iff (p k : ℕ) : TidorApproxSymmBoundFor p k ↔
    ∃ C D : ℕ, ∀ (n r : ℕ) (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p),
      α.IsApproxSymmetric r → ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
        σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe (C * r ^ D) := Iff.rfl
/-- **Tidor's approximate symmetry conjecture** (Tidor 2021): fails for `p = 2, k = 4`. -/
def TidorApproxSymmConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), TidorApproxSymmBoundFor p k
/-- Definitional unfolding of `MultilinearMap.TidorApproxSymmConjecture`. -/
theorem tidorApproxSymmConjecture_def : TidorApproxSymmConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), TidorApproxSymmBoundFor p k) := rfl
/-- Characterization of `MultilinearMap.TidorApproxSymmConjecture`. -/
@[simp, grind =] theorem tidorApproxSymmConjecture_iff : TidorApproxSymmConjecture ↔
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), TidorApproxSymmBoundFor p k := Iff.rfl
/-- Uniform-in-`n` approximate symmetry bound for `k`-multilinear forms over `ZMod p`. -/
def TidorApproxSymmUniformBoundFor (p k : ℕ) : Prop :=
  ∀ r : ℕ, ∃ R : ℕ, ∀ (n : ℕ)
    (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p),
    α.IsApproxSymmetric r → ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
      σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe R
/-- Definitional unfolding of `MultilinearMap.TidorApproxSymmUniformBoundFor`. -/
theorem tidorApproxSymmUniformBoundFor_def (p k : ℕ) : TidorApproxSymmUniformBoundFor p k =
    (∀ r : ℕ, ∃ R : ℕ, ∀ (n : ℕ)
      (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p),
      α.IsApproxSymmetric r → ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
        σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe R) := rfl
/-- Characterization of `MultilinearMap.TidorApproxSymmUniformBoundFor`. -/
@[simp, grind =] theorem tidorApproxSymmUniformBoundFor_iff (p k : ℕ) :
    TidorApproxSymmUniformBoundFor p k ↔ ∀ r : ℕ, ∃ R : ℕ, ∀ (n : ℕ)
      (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p),
      α.IsApproxSymmetric r → ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
        σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe R := Iff.rfl
/-- Uniform approximate symmetry conjecture across all primes `p` and orders `k`. -/
def TidorApproxSymmUniformConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), TidorApproxSymmUniformBoundFor p k
/-- Definitional unfolding of `MultilinearMap.TidorApproxSymmUniformConjecture`. -/
theorem tidorApproxSymmUniformConjecture_def : TidorApproxSymmUniformConjecture =
    (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), TidorApproxSymmUniformBoundFor p k) := rfl
/-- Characterization of `MultilinearMap.TidorApproxSymmUniformConjecture`. -/
@[simp, grind =] theorem tidorApproxSymmUniformConjecture_iff : TidorApproxSymmUniformConjecture ↔
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), TidorApproxSymmUniformBoundFor p k := Iff.rfl
/-- Any polynomial approximate symmetry bound yields the corresponding uniform bound. -/
theorem TidorApproxSymmBoundFor.tidorApproxSymmUniformBoundFor {p k : ℕ}
    (h : TidorApproxSymmBoundFor p k) : TidorApproxSymmUniformBoundFor p k :=
  let ⟨C, D, hCD⟩ := h; fun r ↦ ⟨C * r ^ D, fun n α hα ↦ hCD n r α hα⟩
/-- Polynomial approximate symmetry implies the uniform approximate symmetry conjecture. -/
theorem TidorApproxSymmConjecture.tidorApproxSymmUniformConjecture
    (h : TidorApproxSymmConjecture) : TidorApproxSymmUniformConjecture :=
  fun p _ k ↦ (h p k).tidorApproxSymmUniformBoundFor
/-- Specialization at `r = 0`: every `0`-approximately symmetric form is symmetric. -/
theorem tidorApproxSymmUniformBoundFor_zero (p k n : ℕ)
    (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p)
    (hα : α.IsApproxSymmetric 0) :
    ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
      σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe 0 :=
  ⟨α, (isApproxSymmetric_zero_iff_isSymmetric).mp hα, by simp⟩
/-- Unconditional base case `k ≤ 1`: every `k`-multilinear form is symmetric. -/
theorem tidorApproxSymmBoundFor_of_le_one {p k : ℕ} (hk : k ≤ 1) :
    TidorApproxSymmBoundFor p k :=
  ⟨0, 0, fun _ _ α _ ↦ ⟨α, isSymmetric_iff.mpr fun σ _ ↦ by
    have : Subsingleton (Fin k) := ⟨fun _ _ ↦ Fin.ext (by omega)⟩
    rw [Subsingleton.elim σ 1]; rfl, by simp⟩⟩

/-- Unconditional high-characteristic case `k < p`: symmetrization gives `C = k!, D = 1`. -/
theorem tidorApproxSymmBoundFor_of_lt_prime {p k : ℕ} [hp : Fact p.Prime] (hk : k < p) :
    TidorApproxSymmBoundFor p k := by
  refine ⟨k.factorial, 1, fun n r α hα ↦ ?_⟩
  have hne : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact mt hp.out.dvd_factorial.mp (not_le.mpr hk)
  let c : ZMod p := (k.factorial : ZMod p)⁻¹
  let σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p :=
    c • ∑ π : Equiv.Perm (Fin k), α.domDomCongr π
  refine ⟨σ, isSymmetric_iff.mpr fun τ v ↦ ?_, ?_⟩
  · simp only [σ, smul_apply, sum_apply, domDomCongr_apply]
    exact congrArg (c * ·) (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl)
  · have hα_eq : α = c • ∑ _π : Equiv.Perm (Fin k), α := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul (ZMod p), ← mul_smul, inv_mul_cancel₀ hne, one_smul]
    have hdiff : σ - α = c • ∑ π : Equiv.Perm (Fin k), -(α - α.domDomCongr π) := by
      conv_lhs => rw [hα_eq]; dsimp only [σ]
      rw [← smul_sub, ← sum_sub_distrib]; congr 1; ext v; simp [neg_sub]
    rw [hdiff, pow_one]; exact ((HasPartitionRankLe.sum univ fun π _ ↦
      ((isApproxSymmetric_iff.mp hα) π).neg).smul c).mono (by simp [Fintype.card_perm])

private lemma exists_symm_of_linearEquiv {p k r R : ℕ} {V W : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W] (e : W ≃ₗ[ZMod p] V)
    (hW : ∀ (α : (Fin k → W) →ₘₗ[ZMod p] ZMod p), α.IsApproxSymmetric r →
      ∃ σ : (Fin k → W) →ₘₗ[ZMod p] ZMod p,
        σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe R)
    (α : (Fin k → V) →ₘₗ[ZMod p] ZMod p) (hα : α.IsApproxSymmetric r) :
    ∃ σ : (Fin k → V) →ₘₗ[ZMod p] ZMod p,
      σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe R := by
  let α' := α.compLinearMap fun _ ↦ e.toLinearMap
  have hα' : α'.IsApproxSymmetric r := isApproxSymmetric_iff.mpr fun σ ↦ by
    rw [show α' - α'.domDomCongr σ = (α - α.domDomCongr σ).compLinearMap fun _ ↦ e.toLinearMap
      from by ext v; rfl]; exact ((isApproxSymmetric_iff.mp hα) σ).compLinearMap _
  obtain ⟨σ', hσ', hpr'⟩ := hW α' hα'
  refine ⟨σ'.compLinearMap fun _ ↦ e.symm.toLinearMap, isSymmetric_iff.mpr fun τ v ↦
    by simpa [Function.comp_def] using hσ'.apply_comp τ (fun i ↦ e.symm (v i)), ?_⟩
  rw [show σ'.compLinearMap (fun _ ↦ e.symm.toLinearMap) - α =
    (σ' - α').compLinearMap fun _ ↦ e.symm.toLinearMap from by ext v; simp [α']]
  exact hpr'.compLinearMap _

/-- Coordinate-free finite-dimensional equivalence in any universe `u`. -/
theorem tidorApproxSymmUniformBoundFor_iff_finite_module.{u} {p k : ℕ} [Fact p.Prime] :
    TidorApproxSymmUniformBoundFor p k ↔ ∀ r : ℕ, ∃ R : ℕ, ∀ (V : Type u)
      [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
      (α : (Fin k → V) →ₘₗ[ZMod p] ZMod p),
      α.IsApproxSymmetric r → ∃ σ : (Fin k → V) →ₘₗ[ZMod p] ZMod p,
        σ.IsSymmetric ∧ (σ - α).HasPartitionRankLe R :=
  ⟨fun h r ↦ let ⟨R, hR⟩ := h r; ⟨R, fun V _ _ _ α hα ↦
      exists_symm_of_linearEquiv (Module.finBasis (ZMod p) V).equivFun.symm (hR _) α hα⟩,
    fun h r ↦ let ⟨R, hR⟩ := h r; ⟨R, fun n α hα ↦
      exists_symm_of_linearEquiv (ULift.moduleEquiv :
        ULift.{u} (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (hR _) α hα⟩⟩

/-- For `p` prime and `2 ≤ k`, `MultilinearMap.TidorApproxSymmBoundFor` can be stated
equivalently with `partitionRank (σ - α) ≤ C * r ^ D`. -/
theorem tidorApproxSymmBoundFor_iff_partitionRank {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    TidorApproxSymmBoundFor p k ↔ ∃ C D : ℕ, ∀ (n r : ℕ)
      (α : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p),
      α.IsApproxSymmetric r →
        ∃ σ : (Fin k → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p,
          σ.IsSymmetric ∧ (σ - α).partitionRank ≤ C * r ^ D := by
  simp only [tidorApproxSymmBoundFor_iff]; exact exists₂_congr fun _ _ ↦ forall₃_congr fun _ _ α ↦
    imp_congr_right fun _ ↦ exists_congr fun σ ↦ and_congr_right fun _ ↦
      (partitionRank_le_iff_of_finite (by simp; omega : 2 ≤ Fintype.card (Fin k)) (σ - α)).symm

end TidorApproxSymm

end MultilinearMap
