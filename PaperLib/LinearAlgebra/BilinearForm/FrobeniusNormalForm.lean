module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Frobenius Normal Form of Integral Alternating Bilinear Forms

Let `L` be a finitely generated free `ℤ`-module equipped with a nondegenerate alternating
`ℤ`-bilinear form `E : LinearMap.BilinForm ℤ L`. Frobenius's theorem states that `L` has even rank
`2 * g` and admits a `ℤ`-basis `b : Module.Basis (Fin g ⊕ Fin g) ℤ L` in which `E` has the
skew-symmetric block matrix `frobeniusBlock d`, where `d : Fin g → ℤ` satisfies `0 < d i` for
every `i` and `d i ∣ d j` whenever `i ≤ j`. Moreover, the invariant factors `d` are uniquely
determined by `E`.

## Main declarations

- `LinearMap.BilinForm.frobeniusBlock`: the `2g × 2g` alternating normal-form block matrix
  `Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0`.
- `LinearMap.BilinForm.frobeniusBlock_def`, `frobeniusBlock_inl_inl`, `frobeniusBlock_inl_inr`,
  `frobeniusBlock_inr_inl`, `frobeniusBlock_inr_inr`, `frobeniusBlock_transpose`,
  `toMatrix_eq_frobeniusBlock_iff`: evaluation and characterization API for `frobeniusBlock`.
- `LinearMap.BilinForm.frobeniusBlock_det`: determinant formula
  `(frobeniusBlock d).det = (∏ i : Fin g, d i) ^ 2`.
- `LinearMap.BilinForm.IsAlt.exists_frobenius_normal_form`: existence of a Frobenius normal-form
  basis `(e_i, f_i)` with positive divisibility chain `d : Fin g → ℤ` and `2 * g = finrank ℤ L`.
- `LinearMap.BilinForm.IsAlt.even_finrank_int`: evenness of `Module.finrank ℤ L` for any
  nondegenerate alternating `ℤ`-bilinear form on a finite free `ℤ`-module.
- `LinearMap.BilinForm.IsAlt.frobenius_normal_form_unique`: uniqueness of the invariant factors `d`
  via `GL_{2g}(ℤ)`-equivalence to Smith normal form.
- `LinearMap.BilinForm.witnessAltFormInt4`, `witnessAltBasisInt4`, `witnessAltFormInt4_isAlt`,
  `witnessAltFormInt4_nondegenerate`, `witnessAltFormInt4_toMatrix`, `witnessAltFormInt4_det`,
  `witnessAltFormInt4_invariantFactors`, `exists_nontrivial_frobenius_normal_form_witness`:
  concrete `[Nontrivial]` rank-`4` witness on `ℤ × ℤ × ℤ × ℤ` with invariant factors `![2, 6]`.

## References

* Juliana Coelho, *Type of homomorphisms of complex tori*, arXiv:2608.28655 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Matrix Module

/-! ### Part 1: Frobenius Normal Form Block Matrices -/

section FrobeniusBlock

/-- The `2g × 2g` skew-symmetric Frobenius normal-form block matrix associated with invariant
factors `d : Fin g → ℤ`, pairing `inl i` with `inr i` to `d i` and `inr i` with `inl i` to
`-d i`. -/
def frobeniusBlock {g : ℕ} (d : Fin g → ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0

/-- Definitional unfolding of `LinearMap.BilinForm.frobeniusBlock`. -/
theorem frobeniusBlock_def {g : ℕ} (d : Fin g → ℤ) :
    frobeniusBlock d = Matrix.fromBlocks 0 (Matrix.diagonal d) (-Matrix.diagonal d) 0 :=
  rfl

/-- Top-left block entries of `frobeniusBlock d` vanish. -/
@[simp, grind =]
theorem frobeniusBlock_inl_inl {g : ℕ} (d : Fin g → ℤ) (i j : Fin g) :
    frobeniusBlock d (Sum.inl i) (Sum.inl j) = 0 :=
  rfl

/-- Top-right block entries of `frobeniusBlock d` form the diagonal matrix `d`. -/
@[simp, grind =]
theorem frobeniusBlock_inl_inr {g : ℕ} (d : Fin g → ℤ) (i j : Fin g) :
    frobeniusBlock d (Sum.inl i) (Sum.inr j) = if i = j then d i else 0 := by
  simp [frobeniusBlock, Matrix.diagonal_apply]

/-- Bottom-left block entries of `frobeniusBlock d` form the negated diagonal matrix `-d`. -/
@[simp, grind =]
theorem frobeniusBlock_inr_inl {g : ℕ} (d : Fin g → ℤ) (i j : Fin g) :
    frobeniusBlock d (Sum.inr i) (Sum.inl j) = if i = j then -(d i) else 0 := by
  simp only [frobeniusBlock, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Bottom-right block entries of `frobeniusBlock d` vanish. -/
@[simp, grind =]
theorem frobeniusBlock_inr_inr {g : ℕ} (d : Fin g → ℤ) (i j : Fin g) :
    frobeniusBlock d (Sum.inr i) (Sum.inr j) = 0 :=
  rfl

/-- `frobeniusBlock d` is skew-symmetric (`(frobeniusBlock d)ᵀ = -frobeniusBlock d`). -/
@[simp, grind =]
theorem frobeniusBlock_transpose {g : ℕ} (d : Fin g → ℤ) :
    (frobeniusBlock d)ᵀ = -frobeniusBlock d := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · simp
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  · simp

/-- Entrywise characterization of `BilinForm.toMatrix b E = frobeniusBlock d`. -/
theorem toMatrix_eq_frobeniusBlock_iff {L : Type*} [AddCommGroup L] {g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ L) (E : BilinForm ℤ L) (d : Fin g → ℤ) :
    BilinForm.toMatrix b E = frobeniusBlock d ↔
      (∀ i j : Fin g, E (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then d i else 0) ∧
      (∀ i j : Fin g, E (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then -(d i) else 0) ∧
      (∀ i j : Fin g, E (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
      (∀ i j : Fin g, E (b (Sum.inr i)) (b (Sum.inr j)) = 0) := by
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      rw [← BilinForm.toMatrix_apply b E, h] <;> simp
  · rintro ⟨h12, h21, h11, h22⟩
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · rw [BilinForm.toMatrix_apply, h11, frobeniusBlock_inl_inl]
    · rw [BilinForm.toMatrix_apply, h12, frobeniusBlock_inl_inr]
    · rw [BilinForm.toMatrix_apply, h21, frobeniusBlock_inr_inl]
    · rw [BilinForm.toMatrix_apply, h22, frobeniusBlock_inr_inr]

private def blockSwapEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin 2 × Fin g where
  toFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by rcases x with i | i <;> simp
  right_inv p := by
    rcases p with ⟨j, i⟩
    fin_cases j <;> simp

/-- **Determinant of a Frobenius normal-form matrix**:
`(frobeniusBlock d).det = (∏ i : Fin g, d i) ^ 2`. -/
theorem frobeniusBlock_det {g : ℕ} (d : Fin g → ℤ) :
    (frobeniusBlock d).det = (∏ i : Fin g, d i) ^ 2 := by
  let e := blockSwapEquiv g
  have hre : Matrix.reindex e e (frobeniusBlock d) =
      Matrix.blockDiagonal (fun i : Fin g ↦ !![0, d i; -(d i), 0]) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply, e,
        blockSwapEquiv, Equiv.coe_fn_symm_mk]
    · simp [frobeniusBlock_inl_inl]
    · by_cases hi : i₁ = i₂ <;> simp [hi, eq_comm]
    · by_cases hi : i₁ = i₂ <;> simp [hi, eq_comm]
    · simp [frobeniusBlock_inr_inr]
  have hblock : ∀ i : Fin g,
      (!![(0 : ℤ), d i; -(d i), 0] : Matrix (Fin 2) (Fin 2) ℤ).det = (d i) ^ 2 := by
    intro i
    simp [Matrix.det_fin_two_of]
    ring
  rw [← Matrix.det_reindex_self e (frobeniusBlock d), hre, Matrix.det_blockDiagonal]
  simp_rw [hblock, Finset.prod_pow]

end FrobeniusBlock

/-! ### Part 2: Existence of the Frobenius Normal Form -/

section Existence

private lemma exists_min_pos_pairing {L : Type*} [AddCommGroup L] [Nontrivial L]
    {E : BilinForm ℤ L} (hAlt : E.IsAlt) (hND : E.Nondegenerate) :
    ∃ (d₀ : ℕ) (e f : L), 0 < d₀ ∧ E e f = (d₀ : ℤ) ∧
      ∀ (x y : L) (k : ℕ), 0 < k → E x y = (k : ℤ) → d₀ ≤ k := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ ∃ x y : L, E x y = (k : ℤ) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    have hy : ∃ y : L, E x y ≠ 0 := by
      by_contra! h
      exact hx (hND.1 x h)
    obtain ⟨y, hxy⟩ := hy
    rcases lt_or_gt_of_ne hxy with hneg | hpos
    · refine ⟨(-E x y).natAbs, Int.natAbs_pos.mpr (neg_ne_zero.mpr hxy), y, x, ?_⟩
      rw [← hAlt.neg_eq x y, Int.natAbs_of_nonneg (neg_nonneg.mpr hneg.le)]
    · refine ⟨(E x y).natAbs, Int.natAbs_pos.mpr hxy, x, y, ?_⟩
      rw [Int.natAbs_of_nonneg hpos.le]
  let d₀ := Nat.find hex
  obtain ⟨hd₀_pos, e, f, hef⟩ := Nat.find_spec hex
  refine ⟨d₀, e, f, hd₀_pos, hef, fun x y k hk hxy ↦ ?_⟩
  exact Nat.find_min' hex ⟨hk, x, y, hxy⟩

private lemma min_pos_dvd_of_nonneg_lt {L : Type*} [AddCommGroup L] {d₀ : ℕ}
    {E : BilinForm ℤ L} (hmin : ∀ (x y : L) (k : ℕ), 0 < k → E x y = (k : ℤ) → d₀ ≤ k)
    {x y : L} {r : ℤ} (hr0 : 0 ≤ r) (hrd : r < d₀) (hEr : E x y = r) : r = 0 := by
  by_contra hr_ne
  have hlt : r.natAbs < d₀ := by omega
  have hpos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  have hle := hmin x y r.natAbs hpos (by rw [hEr, Int.natAbs_of_nonneg hr0])
  omega

private lemma min_pos_dvd_all {L : Type*} [AddCommGroup L] {E : BilinForm ℤ L}
    (hAlt : E.IsAlt) {d₀ : ℕ} (hd₀ : 0 < d₀) {e f : L} (hef : E e f = (d₀ : ℤ))
    (hmin : ∀ (x y : L) (k : ℕ), 0 < k → E x y = (k : ℤ) → d₀ ≤ k) :
    ∀ x y : L, (d₀ : ℤ) ∣ E x y := by
  have hd₀_pos : (0 : ℤ) < (d₀ : ℤ) := Int.natCast_pos.mpr hd₀
  have hd₀_ne : (d₀ : ℤ) ≠ 0 := hd₀_pos.ne'
  have hdvd_e : ∀ y : L, (d₀ : ℤ) ∣ E e y := by
    intro y
    let q : ℤ := E e y / (d₀ : ℤ)
    let r : ℤ := E e y % (d₀ : ℤ)
    have hrem : E e (y - q • f) = r := by
      rw [map_sub, map_smul, smul_eq_mul, hef]
      change E e y - q * (d₀ : ℤ) = r
      rw [show r = E e y - (d₀ : ℤ) * q from Int.emod_def _ _]
      ring
    have hr0 : r = 0 := min_pos_dvd_of_nonneg_lt hmin
      (Int.emod_nonneg _ hd₀_ne) (Int.emod_lt_of_pos _ hd₀_pos) hrem
    exact Int.dvd_of_emod_eq_zero hr0
  have hdvd_f : ∀ x : L, (d₀ : ℤ) ∣ E x f := by
    intro x
    let q : ℤ := E x f / (d₀ : ℤ)
    let r : ℤ := E x f % (d₀ : ℤ)
    have hrem : E (x - q • e) f = r := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hef]
      rw [show r = E x f - (d₀ : ℤ) * q from Int.emod_def _ _]
      ring
    have hr0 : r = 0 := min_pos_dvd_of_nonneg_lt hmin
      (Int.emod_nonneg _ hd₀_ne) (Int.emod_lt_of_pos _ hd₀_pos) hrem
    exact Int.dvd_of_emod_eq_zero hr0
  have hdvd_orth : ∀ u v : L, E e u = 0 → E f u = 0 → E e v = 0 → E f v = 0 →
      (d₀ : ℤ) ∣ E u v := by
    intro u v heu hfu hev _hfv
    let q : ℤ := E u v / (d₀ : ℤ)
    let r : ℤ := E u v % (d₀ : ℤ)
    have huf : E u f = 0 := by rw [← hAlt.neg_eq f u, hfu, neg_zero]
    have hrem : E (e + u) (v - q • f) = r := by
      rw [map_add, LinearMap.add_apply, map_sub, map_sub, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, hev, hef, huf]
      rw [show r = E u v - (d₀ : ℤ) * q from Int.emod_def _ _]
      ring
    have hr0 : r = 0 := min_pos_dvd_of_nonneg_lt hmin
      (Int.emod_nonneg _ hd₀_ne) (Int.emod_lt_of_pos _ hd₀_pos) hrem
    exact Int.dvd_of_emod_eq_zero hr0
  intro x y
  let ax : ℤ := E x f / (d₀ : ℤ)
  let cx : ℤ := E e x / (d₀ : ℤ)
  let px : L := x - ax • e - cx • f
  let ay : ℤ := E y f / (d₀ : ℤ)
  let cy : ℤ := E e y / (d₀ : ℤ)
  let py : L := y - ay • e - cy • f
  have hax : ax * (d₀ : ℤ) = E x f := Int.ediv_mul_cancel (hdvd_f x)
  have hcx : cx * (d₀ : ℤ) = E e x := Int.ediv_mul_cancel (hdvd_e x)
  have hay : ay * (d₀ : ℤ) = E y f := Int.ediv_mul_cancel (hdvd_f y)
  have hcy : cy * (d₀ : ℤ) = E e y := Int.ediv_mul_cancel (hdvd_e y)
  have hfe : E f e = -(d₀ : ℤ) := by rw [← hAlt.neg_eq e f, hef]
  have h_orth : ∀ (v : L) (av cv : ℤ), av * (d₀ : ℤ) = E v f → cv * (d₀ : ℤ) = E e v →
      E e (v - av • e - cv • f) = 0 ∧ E f (v - av • e - cv • f) = 0 := by
    intro v av cv hav hcv
    refine ⟨?_, ?_⟩
    · simp only [map_sub, map_smul, smul_eq_mul, hAlt.self_eq_zero, hef, hcv]
      ring
    · have hfv : E f v = -(E v f) := (hAlt.neg_eq v f).symm
      simp only [map_sub, map_smul, smul_eq_mul, hAlt.self_eq_zero, hfe, hfv]
      rw [← hav]
      ring
  obtain ⟨hepx, hfpx⟩ := h_orth x ax cx hax hcx
  obtain ⟨hepy, hfpy⟩ := h_orth y ay cy hay hcy
  have hepy' : E e py = 0 := hepy
  have hfpy' : E f py = 0 := hfpy
  have hpxe : E px e = 0 := by rw [← hAlt.neg_eq e px, hepx, neg_zero]
  have hpxf : E px f = 0 := by rw [← hAlt.neg_eq f px, hfpx, neg_zero]
  have hx_eq : x = ax • e + cx • f + px := by dsimp [px]; abel
  have hy_eq : y = ay • e + cy • f + py := by dsimp [py]; abel
  have hExy : E x y = (ax * cy - cx * ay) * (d₀ : ℤ) + E px py := by
    conv_lhs => rw [hx_eq, hy_eq]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hAlt.self_eq_zero, hef, hfe, hepy', hfpy', hpxe, hpxf]
    ring
  rw [hExy]
  exact dvd_add (dvd_mul_left _ _) (hdvd_orth px py hepx hfpx hepy hfpy)

private lemma isCompl_span_pair_orthogonal {L : Type*} [AddCommGroup L] {E : BilinForm ℤ L}
    (hAlt : E.IsAlt) {d₀ : ℕ} (hd₀ : 0 < d₀) {e f : L} (hef : E e f = (d₀ : ℤ))
    (hdvd : ∀ x y : L, (d₀ : ℤ) ∣ E x y) :
    IsCompl (Submodule.span ℤ {e, f}) (E.orthogonal (Submodule.span ℤ {e, f})) := by
  have hd₀_ne : (d₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd₀.ne'
  have hfe : E f e = -(d₀ : ℤ) := by rw [← hAlt.neg_eq e f, hef]
  rw [isCompl_iff]
  refine ⟨Submodule.disjoint_def.mpr fun v hvS hvO ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hvS
    have hev : E e (s • e + t • f) = 0 :=
      (mem_orthogonal_iff.mp hvO) e (Submodule.subset_span (Set.mem_insert _ _))
    have hfv : E f (s • e + t • f) = 0 :=
      (mem_orthogonal_iff.mp hvO) f (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    simp only [map_add, map_smul, smul_eq_mul, hAlt.self_eq_zero, hef, hfe, mul_zero, zero_add,
      add_zero] at hev hfv
    have ht : t = 0 := (mul_eq_zero.mp hev).resolve_right hd₀_ne
    have hs : s = 0 := (mul_eq_zero.mp hfv).resolve_right (neg_ne_zero.mpr hd₀_ne)
    simp [hs, ht]
  · intro v _
    let a : ℤ := E v f / (d₀ : ℤ)
    let c : ℤ := E e v / (d₀ : ℤ)
    have ha : a * (d₀ : ℤ) = E v f := Int.ediv_mul_cancel (hdvd v f)
    have hc : c * (d₀ : ℤ) = E e v := Int.ediv_mul_cancel (hdvd e v)
    refine Submodule.mem_sup.mpr ⟨a • e + c • f,
      Submodule.mem_span_pair.mpr ⟨a, c, rfl⟩, v - a • e - c • f,
      mem_orthogonal_iff.mpr fun w hw ↦ ?_, by abel⟩
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hfv : E f v = -(E v f) := (hAlt.neg_eq v f).symm
    simp only [map_add, LinearMap.add_apply, map_sub, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hAlt.self_eq_zero, hef, hfe, hfv]
    rw [← ha, ← hc]
    ring

private lemma linearIndependent_pair_of_ne_zero {L : Type*} [AddCommGroup L]
    {E : BilinForm ℤ L} (hAlt : E.IsAlt) {d₀ : ℕ} (hd₀ : 0 < d₀) {e f : L}
    (hef : E e f = (d₀ : ℤ)) : LinearIndependent ℤ ![e, f] := by
  have hd₀_ne : (d₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd₀.ne'
  have hfe : E f e = -(d₀ : ℤ) := by rw [← hAlt.neg_eq e f, hef]
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (E e) hst
  have h2 := congrArg (E f) hst
  simp only [map_add, map_smul, smul_eq_mul, hAlt.self_eq_zero, hef, hfe, mul_zero, zero_add,
    add_zero, map_zero] at h1 h2
  exact ⟨(mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hd₀_ne),
    (mul_eq_zero.mp h1).resolve_right hd₀_ne⟩

private lemma nondegenerate_restrict_orthogonal_of_isCompl {L : Type*} [AddCommGroup L]
    {E : BilinForm ℤ L} (hAlt : E.IsAlt) (hND : E.Nondegenerate) {S : Submodule ℤ L}
    (hc : IsCompl S (E.orthogonal S)) : (E.restrict (E.orthogonal S)).Nondegenerate := by
  have hRefl : (E.restrict (E.orthogonal S)).IsRefl := fun x y h ↦ by
    rw [restrict_apply] at h ⊢
    exact hAlt.isRefl x y h
  refine (IsRefl.nondegenerate_iff_separatingLeft hRefl).mpr fun z hz ↦ ?_
  refine Subtype.ext (hND.1 z fun w ↦ ?_)
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := w))
  have hzs : E (z : L) s = 0 := hAlt.isRefl s z (z.property s hs)
  have hzt : E (z : L) t = 0 := hz ⟨t, ht⟩
  rw [map_add, hzs, hzt, add_zero]

private def consPairEquiv (g' : ℕ) : Fin 2 ⊕ (Fin g' ⊕ Fin g') ≃ Fin (g' + 1) ⊕ Fin (g' + 1) where
  toFun
    | Sum.inl 0 => Sum.inl 0
    | Sum.inl 1 => Sum.inr 0
    | Sum.inr (Sum.inl i) => Sum.inl i.succ
    | Sum.inr (Sum.inr i) => Sum.inr i.succ
  invFun
    | Sum.inl x => Fin.cases (Sum.inl 0) (fun i ↦ Sum.inr (Sum.inl i)) x
    | Sum.inr y => Fin.cases (Sum.inl 1) (fun i ↦ Sum.inr (Sum.inr i)) y
  left_inv x := by
    rcases x with i | (i | i)
    · fin_cases i <;> rfl
    · simp
    · simp
  right_inv x := by
    rcases x with x | y
    · induction x using Fin.cases <;> rfl
    · induction y using Fin.cases <;> rfl

private theorem exists_frobenius_normal_form_aux :
    ∀ (n : ℕ) {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      (E : BilinForm ℤ L), E.IsAlt → E.Nondegenerate → Module.finrank ℤ L = n →
      ∃ (g : ℕ) (_ : 2 * g = Module.finrank ℤ L) (b : Module.Basis (Fin g ⊕ Fin g) ℤ L)
        (d : Fin g → ℤ), (∀ i, 0 < d i) ∧ (∀ i j : Fin g, i ≤ j → d i ∣ d j) ∧
          BilinForm.toMatrix b E = frobeniusBlock d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L _ _ _ E hAlt hND hfin
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : Subsingleton L := (Module.finrank_eq_zero_iff_of_free ℤ L).mp hfin
    refine ⟨0, by simp [hfin], Module.Basis.empty L, finZeroElim,
      fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    ext x
    rcases x with i | i <;> exact i.elim0
  · have : Nontrivial L := (Module.finrank_pos_iff_of_free ℤ L).mp (hfin ▸ hn_pos)
    obtain ⟨d₀, e, f, hd₀, hef, hmin⟩ := exists_min_pos_pairing hAlt hND
    have hdvd : ∀ x y : L, (d₀ : ℤ) ∣ E x y := min_pos_dvd_all hAlt hd₀ hef hmin
    let S : Submodule ℤ L := Submodule.span ℤ {e, f}
    let S' : Submodule ℤ L := E.orthogonal S
    have hcompl : IsCompl S S' := isCompl_span_pair_orthogonal hAlt hd₀ hef hdvd
    have hli : LinearIndependent ℤ ![e, f] := linearIndependent_pair_of_ne_zero hAlt hd₀ hef
    have hspan : Submodule.span ℤ (Set.range ![e, f]) = S := by
      simp only [S, Matrix.range_cons_cons_empty, Set.pair_comm]
    let bS : Module.Basis (Fin 2) ℤ S :=
      (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
    have hbS0 : (bS 0 : L) = e := by
      simp [bS]
    have hbS1 : (bS 1 : L) = f := by
      simp [bS]
    obtain ⟨⟨ιL, bL⟩⟩ := Module.Free.exists_basis ℤ L
    have : Finite ιL := Module.Finite.finite_basis bL
    obtain ⟨m, bS'⟩ := Submodule.basisOfPid bL S'
    have : Module.Free ℤ S' := Module.Free.of_basis bS'
    have : Module.Finite ℤ S' := Module.Finite.of_basis bS'
    let eqv : (S × S') ≃ₗ[ℤ] L := Submodule.prodEquivOfIsCompl S S' hcompl
    let bProd : Module.Basis (Fin 2 ⊕ Fin m) ℤ L := (bS.prod bS').map eqv
    have hfinL : Module.finrank ℤ L = 2 + m := by
      rw [Module.finrank_eq_card_basis bProd, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hfinS' : Module.finrank ℤ S' = m := by
      rw [Module.finrank_eq_card_basis bS', Fintype.card_fin]
    have hm_lt : m < n := by omega
    have hAlt' : (E.restrict S').IsAlt := fun z ↦ hAlt z
    have hND' : (E.restrict S').Nondegenerate :=
      nondegenerate_restrict_orthogonal_of_isCompl hAlt hND hcompl
    obtain ⟨g', hg', b', d', hd'_pos, hd'_dvd, hmat'⟩ :=
      ih m hm_lt (E.restrict S') hAlt' hND' hfinS'
    let g := g' + 1
    let d : Fin g → ℤ := Fin.cons (d₀ : ℤ) d'
    let b : Module.Basis (Fin g ⊕ Fin g) ℤ L := ((bS.prod b').map eqv).reindex (consPairEquiv g')
    have hb_inl0 : b (Sum.inl 0) = e := by
      simp [b, consPairEquiv, eqv, Submodule.coe_prodEquivOfIsCompl', hbS0]
    have hb_inr0 : b (Sum.inr 0) = f := by
      simp [b, consPairEquiv, eqv, Submodule.coe_prodEquivOfIsCompl', hbS1]
    have hb_inl_succ (i : Fin g') : b (Sum.inl i.succ) = (b' (Sum.inl i) : L) := by
      simp [b, consPairEquiv, eqv, Submodule.coe_prodEquivOfIsCompl']
    have hb_inr_succ (i : Fin g') : b (Sum.inr i.succ) = (b' (Sum.inr i) : L) := by
      simp [b, consPairEquiv, eqv, Submodule.coe_prodEquivOfIsCompl']
    have hd0_dvd_d' (i : Fin g') : (d₀ : ℤ) ∣ d' i := by
      have h1 := ((toMatrix_eq_frobeniusBlock_iff b' (E.restrict S') d').mp hmat').1 i i
      simp only [↓reduceIte, restrict_apply, LinearMap.domRestrict_apply] at h1
      rw [← h1]
      exact hdvd _ _
    have hd_pos : ∀ i : Fin g, 0 < d i := fun i ↦
      Fin.cases (Int.natCast_pos.mpr hd₀) hd'_pos i
    have hd_dvd : ∀ i j : Fin g, i ≤ j → d i ∣ d j := fun i j hij ↦ by
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact dvd_rfl
      · exact hd0_dvd_d' _
      · exact ((Fin.succ_pos _).not_ge hij).elim
      · exact hd'_dvd _ _ (Fin.succ_le_succ_iff.mp hij)
    have hfe : E f e = -(d₀ : ℤ) := by rw [← hAlt.neg_eq e f, hef]
    have he_orth (z : S') : E e (z : L) = 0 :=
      (mem_orthogonal_iff.mp z.property) e (Submodule.subset_span (Set.mem_insert _ _))
    have hf_orth (z : S') : E f (z : L) = 0 :=
      (mem_orthogonal_iff.mp z.property) f (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have h_orth_e (z : S') : E (z : L) e = 0 := by rw [← hAlt.neg_eq e z, he_orth, neg_zero]
    have h_orth_f (z : S') : E (z : L) f = 0 := by rw [← hAlt.neg_eq f z, hf_orth, neg_zero]
    have hmat'_pts := (toMatrix_eq_frobeniusBlock_iff b' (E.restrict S') d').mp hmat'
    refine ⟨g, by omega, b, d, hd_pos, hd_dvd, (toMatrix_eq_frobeniusBlock_iff b E d).mpr ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp [d, hb_inl0, hb_inr0, hef]
      · simp [hb_inl0, hb_inr_succ, he_orth, (Fin.succ_ne_zero _).symm]
      · simp [hb_inl_succ, hb_inr0, h_orth_f, Fin.succ_ne_zero]
      · simpa [d, hb_inl_succ, hb_inr_succ, Fin.succ_inj] using hmat'_pts.1 _ _
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp [d, hb_inr0, hb_inl0, hfe]
      · simp [hb_inr0, hb_inl_succ, hf_orth, (Fin.succ_ne_zero _).symm]
      · simp [hb_inr_succ, hb_inl0, h_orth_e, Fin.succ_ne_zero]
      · simpa [d, hb_inr_succ, hb_inl_succ, Fin.succ_inj] using hmat'_pts.2.1 _ _
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp [hb_inl0, hAlt.self_eq_zero]
      · simp [hb_inl0, hb_inl_succ, he_orth]
      · simp [hb_inl_succ, hb_inl0, h_orth_e]
      · simpa [hb_inl_succ] using hmat'_pts.2.2.1 _ _
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp [hb_inr0, hAlt.self_eq_zero]
      · simp [hb_inr0, hb_inr_succ, hf_orth]
      · simp [hb_inr_succ, hb_inr0, h_orth_f]
      · simpa [hb_inr_succ] using hmat'_pts.2.2.2 _ _

/-- **Frobenius's normal form theorem (existence)**: every nondegenerate alternating `ℤ`-bilinear
form `E` on a finitely generated free `ℤ`-module `L` admits a `ℤ`-basis
`b : Module.Basis (Fin g ⊕ Fin g) ℤ L` with `2 * g = Module.finrank ℤ L` in which
`BilinForm.toMatrix b E = frobeniusBlock d` for positive invariant factors `d : Fin g → ℤ`
forming a divisibility chain `i ≤ j → d i ∣ d j`. -/
theorem IsAlt.exists_frobenius_normal_form {L : Type*} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] {E : BilinForm ℤ L} (hAlt : E.IsAlt) (hND : E.Nondegenerate) :
    ∃ (g : ℕ) (_ : 2 * g = Module.finrank ℤ L) (b : Module.Basis (Fin g ⊕ Fin g) ℤ L)
      (d : Fin g → ℤ), (∀ i, 0 < d i) ∧ (∀ i j : Fin g, i ≤ j → d i ∣ d j) ∧
        BilinForm.toMatrix b E = frobeniusBlock d :=
  exists_frobenius_normal_form_aux (Module.finrank ℤ L) E hAlt hND rfl

/-- Any finitely generated free `ℤ`-module carrying a nondegenerate alternating `ℤ`-bilinear form
has even rank. -/
theorem IsAlt.even_finrank_int {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    {E : BilinForm ℤ L} (hAlt : E.IsAlt) (hND : E.Nondegenerate) :
    Even (Module.finrank ℤ L) := by
  obtain ⟨g, hg, -⟩ := hAlt.exists_frobenius_normal_form hND
  exact ⟨g, by omega⟩

end Existence

/-! ### Part 3: Uniqueness via Smith Normal Form -/

section Uniqueness

private def interleaveFinEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin (g * 2) where
  toFun := Sum.elim (fun i ↦ finProdFinEquiv (i, 0)) (fun i ↦ finProdFinEquiv (i, 1))
  invFun k := if k.modNat = 0 then Sum.inl k.divNat else Sum.inr k.divNat
  left_inv x := by
    rcases x with i | i
    · have hm : (finProdFinEquiv (i, (0 : Fin 2))).modNat = 0 := by
        simp [Fin.modNat]
      have hd : (finProdFinEquiv (i, (0 : Fin 2))).divNat = i := by
        ext; simp [Fin.divNat]
      simp [hm, hd]
    · have hm : (finProdFinEquiv (i, (1 : Fin 2))).modNat ≠ 0 := by
        intro h
        have hv : ((1 : Fin 2).val + 2 * i.val) % 2 = 0 := by
          simpa [Fin.modNat] using congrArg Fin.val h
        omega
      have hd : (finProdFinEquiv (i, (1 : Fin 2))).divNat = i := by
        ext
        change (1 + 2 * i.val) / 2 = i.val
        omega
      simp [hm, hd]
  right_inv k := by
    have hk_lt : k.modNat.val < 2 := k.modNat.isLt
    have hk_eq : k.modNat.val = k.val % 2 := rfl
    have hdiv_eq : k.divNat.val = k.val / 2 := rfl
    have hsum := Nat.div_add_mod' k.val 2
    rcases (by omega : k.modNat.val = 0 ∨ k.modNat.val = 1) with h0 | h1
    · have hm : k.modNat = 0 := Fin.ext h0
      simp only [hm, ↓reduceIte, Sum.elim_inl]
      ext
      change 0 + 2 * (k.val / 2) = k.val
      omega
    · have hm : k.modNat ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h
        omega
      simp only [hm, ↓reduceIte, Sum.elim_inr]
      ext
      change 1 + 2 * (k.val / 2) = k.val
      omega

private lemma interleaveFinEquiv_symm_elim {g : ℕ} (d : Fin g → ℤ) (k : Fin (g * 2)) :
    Sum.elim d d ((interleaveFinEquiv g).symm k) = d k.divNat := by
  change Sum.elim d d (if k.modNat = 0 then Sum.inl k.divNat else Sum.inr k.divNat) = d k.divNat
  split_ifs <;> rfl

private lemma J_mul_frobeniusBlock {g : ℕ} (d : Fin g → ℤ) :
    Matrix.J (Fin g) ℤ * frobeniusBlock d = Matrix.diagonal (Sum.elim d d) := by
  rw [Matrix.J, frobeniusBlock, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, neg_neg,
    Matrix.mul_zero]
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]

private lemma jGL_eq {g : ℕ} :
    ∃ Jgl : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℤ,
      (Jgl : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = Matrix.J (Fin g) ℤ := by
  refine ⟨⟨Matrix.J (Fin g) ℤ, -Matrix.J (Fin g) ℤ, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  · rw [Matrix.neg_mul, Matrix.J_squared, neg_neg]

private lemma divChain_divNat {g : ℕ} {d : Fin g → ℤ}
    (hd : ∀ i j : Fin g, i ≤ j → d i ∣ d j) :
    ∀ ⦃k₁ k₂ : Fin (g * 2)⦄, k₁ ≤ k₂ → d k₁.divNat ∣ d k₂.divNat := by
  intro k₁ k₂ hk
  refine hd k₁.divNat k₂.divNat ?_
  change k₁.val / 2 ≤ k₂.val / 2
  exact Nat.div_le_div_right hk

/-- **Frobenius's normal form theorem (uniqueness)**: if two bases of `L` put `E` in Frobenius
normal form with positive divisibility chains `d₁, d₂ : Fin g → ℤ`, then `d₁ = d₂`. -/
theorem IsAlt.frobenius_normal_form_unique {L : Type*} [AddCommGroup L] {g : ℕ}
    {E : BilinForm ℤ L} {b₁ b₂ : Module.Basis (Fin g ⊕ Fin g) ℤ L} {d₁ d₂ : Fin g → ℤ}
    (hb₁ : BilinForm.toMatrix b₁ E = frobeniusBlock d₁)
    (hb₂ : BilinForm.toMatrix b₂ E = frobeniusBlock d₂)
    (hd₁_pos : ∀ i, 0 < d₁ i) (hd₂_pos : ∀ i, 0 < d₂ i)
    (hd₁_dvd : ∀ i j : Fin g, i ≤ j → d₁ i ∣ d₁ j)
    (hd₂_dvd : ∀ i j : Fin g, i ≤ j → d₂ i ∣ d₂ j) : d₁ = d₂ := by
  have hchange := BilinForm.toMatrix_mul_basis_toMatrix b₁ b₂ E
  rw [hb₁, hb₂] at hchange
  let Pmat := b₁.toMatrix b₂
  let Qmat := b₂.toMatrix b₁
  let P : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℤ :=
    ⟨Pmat, Qmat, Module.Basis.toMatrix_mul_toMatrix_flip b₁ b₂,
      Module.Basis.toMatrix_mul_toMatrix_flip b₂ b₁⟩
  let Pt : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℤ :=
    ⟨Pmatᵀ, Qmatᵀ, by rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip,
      Matrix.transpose_one], by rw [← Matrix.transpose_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]⟩
  obtain ⟨Jgl, hJgl⟩ := jGL_eq (g := g)
  let Lsum : Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) ℤ := Jgl * Pt * Jgl⁻¹
  have hJ_mul_d (d : Fin g → ℤ) :
      (Jgl : Matrix _ _ ℤ) * frobeniusBlock d = Matrix.diagonal (Sum.elim d d) := by
    rw [hJgl, J_mul_frobeniusBlock]
  have hsum : Lsum.val * Matrix.diagonal (Sum.elim d₁ d₁) * P.val =
      Matrix.diagonal (Sum.elim d₂ d₂) := by
    calc Lsum.val * Matrix.diagonal (Sum.elim d₁ d₁) * P.val
        = (Jgl.val * Pmatᵀ * (Jgl⁻¹).val) * (Jgl.val * frobeniusBlock d₁) * Pmat := by
          rw [← hJ_mul_d d₁]
          rfl
      _ = Jgl.val * Pmatᵀ * (((Jgl⁻¹).val * Jgl.val) * frobeniusBlock d₁) * Pmat := by
          simp only [Matrix.mul_assoc]
      _ = Jgl.val * (Pmatᵀ * frobeniusBlock d₁ * Pmat) := by
          have hinv : (Jgl⁻¹).val * Jgl.val = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [hinv, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = Jgl.val * frobeniusBlock d₂ := by rw [hchange]
      _ = Matrix.diagonal (Sum.elim d₂ d₂) := hJ_mul_d d₂
  let e := interleaveFinEquiv g
  let c₁ : Fin (g * 2) → ℤ := fun k ↦ d₁ k.divNat
  let c₂ : Fin (g * 2) → ℤ := fun k ↦ d₂ k.divNat
  have hsub (d : Fin g → ℤ) :
      Matrix.reindex e e (Matrix.diagonal (Sum.elim d d)) =
        Matrix.diagonal (fun k ↦ d k.divNat) := by
    rw [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext k
    exact interleaveFinEquiv_symm_elim d k
  have hre_mul (A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
      Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hfin : ((e.reindexGL ℤ Lsum : Matrix.GeneralLinearGroup (Fin (g * 2)) ℤ) :
      Matrix _ _ ℤ) * Matrix.diagonal c₁ *
      ((e.reindexGL ℤ P : Matrix.GeneralLinearGroup (Fin (g * 2)) ℤ) : Matrix _ _ ℤ) =
      Matrix.diagonal c₂ := by
    have hcongr := congrArg (Matrix.reindex e e) hsum
    rw [hre_mul, hre_mul, hsub d₁, hsub d₂] at hcongr
    have hL : (e.reindexGL ℤ Lsum : Matrix _ _ ℤ) = Matrix.reindex e e (Lsum : Matrix _ _ ℤ) :=
      Equiv.coe_reindexGL e ℤ Lsum
    have hP : (e.reindexGL ℤ P : Matrix _ _ ℤ) = Matrix.reindex e e (P : Matrix _ _ ℤ) :=
      Equiv.coe_reindexGL e ℤ P
    rw [← hL, ← hP] at hcongr
    exact hcongr
  have hc_eq : c₁ = c₂ :=
    Matrix.smith_normal_form_unique
      (fun k ↦ (hd₁_pos k.divNat).le)
      (fun k ↦ (hd₂_pos k.divNat).le)
      (divChain_divNat hd₁_dvd)
      (divChain_divNat hd₂_dvd)
      (e.reindexGL ℤ Lsum) (e.reindexGL ℤ P) hfin
  funext i
  have hval := congrFun hc_eq (finProdFinEquiv (i, 0))
  have hdiv : (finProdFinEquiv (i, (0 : Fin 2))).divNat = i := by
    ext; simp [Fin.divNat]
  simpa [c₁, c₂, hdiv] using hval

end Uniqueness

/-! ### Part 4: Concrete `[Nontrivial]` Rank-`4` Witness on `ℤ × ℤ × ℤ × ℤ` -/

section Witness

/-- Alternating `ℤ`-bilinear form on `ℤ × ℤ × ℤ × ℤ` pairing `(e₀, f₀)` to `2` and
`(e₁, f₁)` to `6`, giving invariant factors `![2, 6]`. -/
def witnessAltFormInt4 : BilinForm ℤ (ℤ × ℤ × ℤ × ℤ) :=
  LinearMap.mk₂ ℤ
    (fun p q ↦ 2 * (p.1 * q.2.1 - p.2.1 * q.1) + 6 * (p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1))
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)

/-- Pointwise formula for `LinearMap.BilinForm.witnessAltFormInt4`. -/
@[simp, grind =]
theorem witnessAltFormInt4_apply (p q : ℤ × ℤ × ℤ × ℤ) :
    witnessAltFormInt4 p q =
      2 * (p.1 * q.2.1 - p.2.1 * q.1) + 6 * (p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1) :=
  rfl

/-- `witnessAltFormInt4` is alternating. -/
theorem witnessAltFormInt4_isAlt : witnessAltFormInt4.IsAlt := fun p ↦ by
  rw [witnessAltFormInt4_apply]
  ring

/-- `witnessAltFormInt4` is nondegenerate on `ℤ × ℤ × ℤ × ℤ`. -/
theorem witnessAltFormInt4_nondegenerate : witnessAltFormInt4.Nondegenerate := by
  refine (IsRefl.nondegenerate_iff_separatingLeft witnessAltFormInt4_isAlt.isRefl).mpr ?_
  rintro ⟨x₀, y₀, x₁, y₁⟩ h
  have h1 := h (0, 1, 0, 0)
  have h2 := h (1, 0, 0, 0)
  have h3 := h (0, 0, 0, 1)
  have h4 := h (0, 0, 1, 0)
  simp only [witnessAltFormInt4_apply] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))

/-- Symplectic Frobenius basis `((e₀, e₁), (f₀, f₁))` of `ℤ × ℤ × ℤ × ℤ` for
`witnessAltFormInt4`. -/
noncomputable def witnessAltBasisInt4 : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (ℤ × ℤ × ℤ × ℤ) :=
  (Pi.basisFun ℤ (Fin 2 ⊕ Fin 2)).map
    { toFun := fun v ↦ (v (Sum.inl 0), v (Sum.inr 0), v (Sum.inl 1), v (Sum.inr 1))
      invFun := fun p x ↦ match x with
        | Sum.inl 0 => p.1
        | Sum.inl 1 => p.2.2.1
        | Sum.inr 0 => p.2.1
        | Sum.inr 1 => p.2.2.2
      left_inv := fun v ↦ by
        funext x
        rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun ⟨x₀, y₀, x₁, y₁⟩ ↦ rfl
      map_add' := fun u v ↦ rfl
      map_smul' := fun c v ↦ rfl }

@[simp]
theorem witnessAltBasisInt4_inl_zero : witnessAltBasisInt4 (Sum.inl 0) = (1, 0, 0, 0) := by
  simp [witnessAltBasisInt4]

@[simp]
theorem witnessAltBasisInt4_inl_one : witnessAltBasisInt4 (Sum.inl 1) = (0, 0, 1, 0) := by
  simp [witnessAltBasisInt4]

@[simp]
theorem witnessAltBasisInt4_inr_zero : witnessAltBasisInt4 (Sum.inr 0) = (0, 1, 0, 0) := by
  simp [witnessAltBasisInt4]

@[simp]
theorem witnessAltBasisInt4_inr_one : witnessAltBasisInt4 (Sum.inr 1) = (0, 0, 0, 1) := by
  simp [witnessAltBasisInt4]

/-- In `witnessAltBasisInt4`, `witnessAltFormInt4` has Frobenius normal form with `d = ![2, 6]`. -/
theorem witnessAltFormInt4_toMatrix :
    BilinForm.toMatrix witnessAltBasisInt4 witnessAltFormInt4 = frobeniusBlock ![2, 6] := by
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [BilinForm.toMatrix_apply]

/-- The Frobenius Gram matrix of `witnessAltFormInt4` has determinant `(2 * 6) ^ 2 = 144`. -/
theorem witnessAltFormInt4_det :
    (BilinForm.toMatrix witnessAltBasisInt4 witnessAltFormInt4).det = 144 := by
  rw [witnessAltFormInt4_toMatrix, frobeniusBlock_det]
  decide

/-- Any Frobenius normal form of `witnessAltFormInt4` has invariant factors `![2, 6]`. -/
theorem witnessAltFormInt4_invariantFactors
    {b : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (ℤ × ℤ × ℤ × ℤ)} {d : Fin 2 → ℤ}
    (hd_pos : ∀ i, 0 < d i) (hd_dvd : ∀ i j : Fin 2, i ≤ j → d i ∣ d j)
    (hmat : BilinForm.toMatrix b witnessAltFormInt4 = frobeniusBlock d) :
    d = ![2, 6] :=
  IsAlt.frobenius_normal_form_unique hmat witnessAltFormInt4_toMatrix hd_pos
    (by decide) hd_dvd (by decide)

/-- Explicit `[Nontrivial]` rank-`4` witness on `ℤ × ℤ × ℤ × ℤ` verifying existence,
divisibility chain `2 ∣ 6`, determinant `(2 * 6) ^ 2 = 144`, and uniqueness of `d = ![2, 6]`. -/
theorem exists_nontrivial_frobenius_normal_form_witness :
    Nontrivial (ℤ × ℤ × ℤ × ℤ) ∧
      ∃ (E : BilinForm ℤ (ℤ × ℤ × ℤ × ℤ)) (b : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (ℤ × ℤ × ℤ × ℤ)),
        E.IsAlt ∧ E.Nondegenerate ∧
          BilinForm.toMatrix b E = frobeniusBlock ![2, 6] ∧
          (∀ i : Fin 2, 0 < (![2, 6] : Fin 2 → ℤ) i) ∧
          (∀ i j : Fin 2, i ≤ j → (![2, 6] : Fin 2 → ℤ) i ∣ (![2, 6] : Fin 2 → ℤ) j) ∧
          (BilinForm.toMatrix b E).det = 144 ∧
          ∀ (b' : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (ℤ × ℤ × ℤ × ℤ)) (d' : Fin 2 → ℤ),
            (∀ i, 0 < d' i) → (∀ i j : Fin 2, i ≤ j → d' i ∣ d' j) →
            BilinForm.toMatrix b' E = frobeniusBlock d' → d' = ![2, 6] :=
  ⟨inferInstance, witnessAltFormInt4, witnessAltBasisInt4, witnessAltFormInt4_isAlt,
    witnessAltFormInt4_nondegenerate, witnessAltFormInt4_toMatrix, by decide, by decide,
    witnessAltFormInt4_det, fun _ _ hd_pos hd_dvd hmat ↦
      witnessAltFormInt4_invariantFactors hd_pos hd_dvd hmat⟩

end Witness

end LinearMap.BilinForm
