module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.TwoVariable
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Instances.Rat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.LinearAlgebra.End.RangePow
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Counting Nilpotent Matrices over Finite Fields and Block-Triangular Series

This module proves the Fine--Herstein theorem counting nilpotent $n \times n$ matrices over a
finite field $F$, extends the counting theory to arbitrary block-triangular and block-lower-
triangular matrix rings, connects the normalized nilpotent-to-invertible ratios to Euler's
infinite $q$-product (`TauCeti.qBinomialSeries` at $t = 0$), and lifts the univariate identity to
the multivariate product generating series for $k$-step block-lower-triangular matrices.

## Main declarations

- `Matrix.pow_sq_div_card_GL_eq_sum`, `Matrix.natCard_isNilpotent_field`,
  `Matrix.natCard_isNilpotent_field_fintype`:
  Fine--Herstein's formula $|\{M \in M_n(F) : M \text{ nilpotent}\}| = |F|^{n^2 - n}$ for any
  finite field $F$, proved via Fitting decomposition, ordered-basis counting for complementary
  subspace pairs, and the telescoping rational identity
  $|F|^{n^2} / |\mathrm{GL}_n(F)| = \sum_{r=0}^n |F|^{r^2 - r} / |\mathrm{GL}_r(F)|$.
- `Matrix.BlockTriangular.toSquareBlock_pow`,
  `Matrix.BlockTriangular.isUnit_iff_forall_toSquareBlock`,
  `Matrix.BlockTriangular.isNilpotent_iff_forall_toSquareBlock`: blockwise power, unit, and
  nilpotency criteria for block-triangular matrices over commutative and general rings (using
  `Matrix.BlockTriangular.toSquareBlock_mul` from `TauCeti.LinearAlgebra.Matrix.Block`).
- `Matrix.natCard_blockTriangular_isUnit`, `Matrix.natCard_blockTriangular_isNilpotent`,
  `Matrix.natCard_blockTriangular_isNilpotent_div_isUnit`: exact counts and off-diagonal
  cancellation ratio for block-triangular invertible and nilpotent matrices over finite fields.
- `Matrix.blockOf`, `Matrix.blockOf_def`, `Matrix.blockOf_finSigmaFinEquiv`,
  `Matrix.card_subtype_blockOf_eq`, `Matrix.blockTriangular_toDual_blockOf_iff`,
  `Matrix.card_filter_toDual_blockOf_lt`, `Matrix.natCard_blockLowerTriangular_isUnit`,
  `Matrix.natCard_blockLowerTriangular_isNilpotent`,
  `Matrix.natCard_blockLowerTriangular_isNilpotent_div_isUnit`: specialization to canonical
  $k$-step block-lower-triangular matrices of block sizes `dims : Fin k → ℕ`.
- `Matrix.powerSeries_card_isNilpotent_div_card_GL`, `Matrix.hasProd_rescale_qBinomialSeries_zero`,
  `Matrix.rescale_qBinomialSeries_zero_eq_tprod`, `Matrix.hasProd_card_isNilpotent_div_card_GL`,
  `Matrix.powerSeries_card_isNilpotent_div_card_GL_eq_tprod`: Euler's $q$-series identity
  identifying the generating series of $|\mathrm{Nilp}_n(F)| / |\mathrm{GL}_n(F)|$ with
  `PowerSeries.rescale q⁻¹ (TauCeti.qBinomialSeries q⁻¹ 0)` and the convergent infinite product
  `∏' i : ℕ, (1 - PowerSeries.C (q⁻¹ ^ (i + 1)) * PowerSeries.X)⁻¹`.
- `Matrix.mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_subst`,
  `Matrix.hasProd_mvPowerSeries_inv_one_sub_C_mul_X`,
  `Matrix.mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_tprod`: multivariate generating
  series for $k$-step block-lower-triangular nilpotent-to-invertible ratios.
- `Matrix.natCard_isNilpotent_field_two_zmod_two`,
  `Matrix.exists_isNilpotent_and_not_isNilpotent_fin_two_zmod_two`,
  `Matrix.natCard_blockLowerTriangular_zmod_two_two_one`,
  `Matrix.natCard_blockLowerTriangular_zmod_two_two_two`: concrete witnesses over `ZMod 2`.

## References

* Yifeng Huang, *Cokernels of random matrix products and flag Cohen--Lenstra heuristic*,
  arXiv:2403.09909 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

/-! ### 1. Fitting Decomposition and the Fine--Herstein Nilpotent Matrix Count -/

section FittingDecomposition

private lemma ker_pow_add_eq_of_ker_pow_succ_eq {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {f : Module.End R M} {k : ℕ}
    (hk : LinearMap.ker (f ^ (k + 1)) = LinearMap.ker (f ^ k)) (m : ℕ) :
    LinearMap.ker (f ^ (k + m)) = LinearMap.ker (f ^ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_antisymm (fun x hx ↦ ?_) (f.iterateKer.monotone (Nat.le_add_right k (m + 1)))
    have hfm : (f ^ m) x ∈ LinearMap.ker (f ^ (k + 1)) := by
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add, show k + 1 + m = k + (m + 1) by omega]
      exact LinearMap.mem_ker.mp hx
    rw [hk, LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add] at hfm
    rwa [← LinearMap.mem_ker, ih] at hfm

private lemma ker_pow_finrank_succ_eq {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    LinearMap.ker (f ^ (Module.finrank K V + 1)) = LinearMap.ker (f ^ Module.finrank K V) := by
  set d := Module.finrank K V
  by_contra hne
  have hlt : LinearMap.ker (f ^ d) < LinearMap.ker (f ^ (d + 1)) :=
    lt_of_le_of_ne (f.iterateKer.monotone (Nat.le_succ d)) (Ne.symm hne)
  have hstep : ∀ j ≤ d, LinearMap.ker (f ^ j) < LinearMap.ker (f ^ (j + 1)) := fun j hj ↦
    lt_of_le_of_ne (f.iterateKer.monotone (Nat.le_succ j)) fun heq ↦ by
      have h1 := ker_pow_add_eq_of_ker_pow_succ_eq heq.symm (d - j)
      have h2 := ker_pow_add_eq_of_ker_pow_succ_eq heq.symm (d - j + 1)
      rw [Nat.add_sub_cancel' hj] at h1
      rw [show j + (d - j + 1) = d + 1 by omega] at h2
      exact hlt.ne (h1.trans h2.symm)
  have hdim : ∀ j ≤ d + 1, j ≤ Module.finrank K (LinearMap.ker (f ^ j)) := by
    intro j hj; induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := Submodule.finrank_lt_finrank_of_lt (hstep j (Nat.le_of_succ_le_succ hj))
      have := ih (Nat.le_of_succ_le hj); omega
  have h1 := hdim (d + 1) le_rfl
  have h2 := Submodule.finrank_le (LinearMap.ker (f ^ (d + 1)))
  omega

private lemma range_pow_finrank_succ_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    LinearMap.range (f ^ (Module.finrank K V + 1)) =
      LinearMap.range (f ^ Module.finrank K V) := by
  have hle : LinearMap.range (f ^ (Module.finrank K V + 1)) ≤
      LinearMap.range (f ^ Module.finrank K V) := by
    rw [pow_succ, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range f (f ^ Module.finrank K V)
  have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ Module.finrank K V)
  have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ (Module.finrank K V + 1))
  rw [ker_pow_finrank_succ_eq f] at h2
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

private lemma isCompl_ker_pow_range_pow_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    IsCompl (LinearMap.ker (f ^ Module.finrank K V))
      (LinearMap.range (f ^ Module.finrank K V)) := by
  refine ⟨?_, LinearMap.codisjoint_ker_pow_range_pow_of_range_pow_succ_eq
    (range_pow_finrank_succ_eq f)⟩
  rw [Submodule.disjoint_def]
  rintro x hxk ⟨y, rfl⟩
  have hy : y ∈ LinearMap.ker (f ^ (Module.finrank K V + Module.finrank K V)) := by
    rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]; exact LinearMap.mem_ker.mp hxk
  rw [ker_pow_add_eq_of_ker_pow_succ_eq (ker_pow_finrank_succ_eq f) _] at hy
  exact LinearMap.mem_ker.mp hy

private lemma pow_finrank_eq_zero_of_isNilpotent {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {g : Module.End K W} (hg : IsNilpotent g)
    {n : ℕ} (hn : Module.finrank K W ≤ n) : g ^ n = 0 := by
  obtain ⟨m, hm⟩ := hg
  have hdim : g ^ Module.finrank K W = 0 := LinearMap.ker_eq_top.mp <| by
    rw [← ker_pow_add_eq_of_ker_pow_succ_eq (ker_pow_finrank_succ_eq g) m, pow_add,
      Module.End.mul_eq_comp, hm, LinearMap.comp_zero, LinearMap.ker_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, hdim, mul_zero]

private noncomputable def assembleFitting {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K I : Submodule F V} (hKI : IsCompl K I) (gK : Module.End F K) (gI : I ≃ₗ[F] I) :
    Module.End F V :=
  let e := Submodule.prodEquivOfIsCompl K I hKI
  e.toLinearMap ∘ₗ (LinearMap.prodMap gK gI.toLinearMap) ∘ₗ e.symm.toLinearMap

private lemma assembleFitting_apply_left {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K I : Submodule F V} (hKI : IsCompl K I) (gK : Module.End F K) (gI : I ≃ₗ[F] I) (u : K) :
    assembleFitting hKI gK gI u = gK u := by
  dsimp [assembleFitting]; rw [Submodule.prodEquivOfIsCompl_symm_apply_left]; simp

private lemma assembleFitting_apply_right {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K I : Submodule F V} (hKI : IsCompl K I) (gK : Module.End F K) (gI : I ≃ₗ[F] I) (v : I) :
    assembleFitting hKI gK gI v = gI v := by
  dsimp [assembleFitting]; rw [Submodule.prodEquivOfIsCompl_symm_apply_right]; simp

private lemma assembleFitting_pow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K I : Submodule F V} (hKI : IsCompl K I) (gK : Module.End F K) (gI : I ≃ₗ[F] I) (k : ℕ) :
    (∀ u : K, (assembleFitting hKI gK gI ^ k) u = ((gK ^ k) u : V)) ∧
      (∀ v : I, (assembleFitting hKI gK gI ^ k) v = ((gI ^ k) v : V)) := by
  induction k with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
    · rw [pow_succ', mul_apply_eq_comp, ih.1 u, assembleFitting_apply_left,
        ← mul_apply_eq_comp, ← pow_succ']
    · rw [pow_succ', mul_apply_eq_comp, ih.2 v, assembleFitting_apply_right, pow_succ']
      rfl

private lemma sigma_endFitting_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    {a b : Σ r : Fin (n + 1),
        Σ p : {p : Submodule F V × Submodule F V //
            IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val},
          {g : Module.End F p.val.1 // IsNilpotent g} × (p.val.2 ≃ₗ[F] p.val.2)}
    (hK : a.2.1.val.1 = b.2.1.val.1) (hI : a.2.1.val.2 = b.2.1.val.2)
    (hgK : ∀ (x : V) (hx1 : x ∈ a.2.1.val.1) (hx2 : x ∈ b.2.1.val.1),
      (a.2.2.1.val ⟨x, hx1⟩ : V) = b.2.2.1.val ⟨x, hx2⟩)
    (hgI : ∀ (x : V) (hx1 : x ∈ a.2.1.val.2) (hx2 : x ∈ b.2.1.val.2),
      (a.2.2.2 ⟨x, hx1⟩ : V) = b.2.2.2 ⟨x, hx2⟩) : a = b := by
  rcases a with ⟨⟨ra, hra⟩, ⟨⟨⟨K1, I1⟩, hKI1, hr1⟩, ⟨⟨gK1, hgK1⟩, gI1⟩⟩⟩
  rcases b with ⟨⟨rb, hrb⟩, ⟨⟨⟨K2, I2⟩, hKI2, hr2⟩, ⟨⟨gK2, hgK2⟩, gI2⟩⟩⟩
  dsimp only at hK hI hgK hgI; subst hK hI
  obtain rfl : ra = rb := hr1.symm.trans hr2
  have hgK_eq : gK1 = gK2 := LinearMap.ext fun u ↦ Subtype.ext (hgK u.val u.property u.property)
  have hgI_eq : gI1 = gI2 := LinearEquiv.ext fun v ↦ Subtype.ext (hgI v.val v.property v.property)
  subst hgK_eq hgI_eq; rfl

private noncomputable def endFittingForward (F : Type*) [Field F] (n : ℕ)
    (f : Module.End F (Fin n → F)) :
    Σ r : Fin (n + 1),
      Σ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
          IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val},
        {g : Module.End F p.val.1 // IsNilpotent g} × (p.val.2 ≃ₗ[F] p.val.2) :=
  have hd : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  have hr : Module.finrank F (LinearMap.ker (f ^ n)) < n + 1 := by
    have hle := Submodule.finrank_le (LinearMap.ker (f ^ n))
    rw [hd] at hle; exact Nat.lt_succ_of_le hle
  have hKI : IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) := by
    have h := isCompl_ker_pow_range_pow_finrank f; rwa [hd] at h
  have hk_st : LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ n) := by
    have h := ker_pow_finrank_succ_eq f; rwa [hd] at h
  have hr_st : LinearMap.range (f ^ (n + 1)) = LinearMap.range (f ^ n) := by
    have h := range_pow_finrank_succ_eq f; rwa [hd] at h
  ⟨⟨Module.finrank F (LinearMap.ker (f ^ n)), hr⟩,
    ⟨⟨(LinearMap.ker (f ^ n), LinearMap.range (f ^ n)), hKI, rfl⟩,
      ⟨⟨f.restrict (f.mapsTo_ker_pow n), ⟨n, f.pow_restrict_ker_pow_eq_zero n⟩⟩,
        LinearEquiv.ofBijective _ (f.bijective_restrict_range_pow_of_stable n hk_st hr_st)⟩⟩⟩

private noncomputable def endFittingInv (F : Type*) [Field F] (n : ℕ)
    (s : Σ r : Fin (n + 1),
      Σ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
          IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val},
        {g : Module.End F p.val.1 // IsNilpotent g} × (p.val.2 ≃ₗ[F] p.val.2)) :
    Module.End F (Fin n → F) :=
  assembleFitting s.2.1.property.1 s.2.2.1.val s.2.2.2

private lemma endFitting_left_inv (F : Type*) [Field F] (n : ℕ)
    (f : Module.End F (Fin n → F)) :
    endFittingInv F n (endFittingForward F n f) = f := by
  refine LinearMap.ext fun x ↦ ?_
  have hcod := LinearMap.codisjoint_ker_pow_range_pow_of_range_pow_succ_eq (f := f) (n := n)
    (by have h := range_pow_finrank_succ_eq f; rwa [Module.finrank_fin_fun F] at h)
  obtain ⟨u, v, hu, hv, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hcod x
  rw [map_add, map_add]
  have hu1 : endFittingInv F n (endFittingForward F n f) u = f u :=
    assembleFitting_apply_left (endFittingForward F n f).2.1.property.1
      (endFittingForward F n f).2.2.1.val (endFittingForward F n f).2.2.2 ⟨u, hu⟩
  have hv1 : endFittingInv F n (endFittingForward F n f) v = f v :=
    assembleFitting_apply_right (endFittingForward F n f).2.1.property.1
      (endFittingForward F n f).2.2.1.val (endFittingForward F n f).2.2.2 ⟨v, hv⟩
  rw [hu1, hv1]

private noncomputable def endFittingEquiv (F : Type*) [Field F] (n : ℕ) :
    Module.End F (Fin n → F) ≃
      Σ r : Fin (n + 1),
        Σ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
            IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val},
          {g : Module.End F p.val.1 // IsNilpotent g} × (p.val.2 ≃ₗ[F] p.val.2) where
  toFun := endFittingForward F n
  invFun := endFittingInv F n
  left_inv := endFitting_left_inv F n
  right_inv s := by
    rcases s with ⟨r, ⟨⟨⟨K, I⟩, hKI, hr⟩, ⟨⟨gK, hgK⟩, gI⟩⟩⟩
    let f := assembleFitting hKI gK gI
    let e := Submodule.prodEquivOfIsCompl K I hKI
    have hact := assembleFitting_pow hKI gK gI n
    have hdimK : Module.finrank F K ≤ n := by
      have hle := Submodule.finrank_le K
      rwa [Module.finrank_fin_fun F] at hle
    have hgKn : gK ^ n = 0 := pow_finrank_eq_zero_of_isNilpotent hgK hdimK
    have hK_eq : LinearMap.ker (f ^ n) = K := by
      ext x; obtain ⟨⟨u, v⟩, hx⟩ := e.surjective x; rw [← hx]
      have heuv : e (u, v) = (u : Fin n → F) + (v : Fin n → F) := rfl
      rw [LinearMap.mem_ker, heuv, map_add, hact.1 u, hact.2 v, hgKn, LinearMap.zero_apply,
        Submodule.coe_zero, zero_add, Submodule.coe_eq_zero, EmbeddingLike.map_eq_zero_iff]
      refine ⟨fun hv0 ↦ by subst hv0; simp, fun hxK ↦ Subtype.ext (Submodule.disjoint_def.mp
        hKI.disjoint _ ((Submodule.add_mem_iff_right K u.property).mp hxK) v.property)⟩
    have hI_eq : LinearMap.range (f ^ n) = I := by
      ext y; refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, rfl⟩; obtain ⟨⟨u, v⟩, hx⟩ := e.surjective x; rw [← hx]
        have heuv : e (u, v) = (u : Fin n → F) + (v : Fin n → F) := rfl
        rw [heuv, map_add, hact.1 u, hact.2 v, hgKn, LinearMap.zero_apply,
          Submodule.coe_zero, zero_add]; exact Submodule.coe_mem _
      · obtain ⟨v, hv⟩ := (gI ^ n).surjective ⟨y, hy⟩
        exact ⟨(v : Fin n → F), by rw [hact.2 v, hv]⟩
    refine sigma_endFitting_eq (a := endFittingForward F n f)
      (b := ⟨r, ⟨⟨⟨K, I⟩, hKI, hr⟩, ⟨⟨gK, hgK⟩, gI⟩⟩⟩) hK_eq hI_eq
      (fun x _ hx2 ↦ assembleFitting_apply_left hKI gK gI ⟨x, hx2⟩)
      (fun x _ hx2 ↦ assembleFitting_apply_right hKI gK gI ⟨x, hx2⟩)

end FittingDecomposition

section ComplementaryPairs

private noncomputable def coordIncl (F : Type*) [Field F] {m n : ℕ} (ι : Fin m ↪ Fin n) :
    (Fin m → F) →ₗ[F] (Fin n → F) where
  toFun x := Function.extend (ι : Fin m → Fin n) x 0
  map_add' x y := by
    ext k; by_cases h : ∃ i, ι i = k
    · obtain ⟨i, rfl⟩ := h
      rw [Pi.add_apply, ι.injective.extend_apply, ι.injective.extend_apply,
        ι.injective.extend_apply, Pi.add_apply]
    · rw [Pi.add_apply, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
  map_smul' c x := by
    ext k; by_cases h : ∃ i, ι i = k
    · obtain ⟨i, rfl⟩ := h
      rw [RingHom.id_apply, Pi.smul_apply, ι.injective.extend_apply, ι.injective.extend_apply,
        Pi.smul_apply]
    · rw [RingHom.id_apply, Pi.smul_apply, Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h, Pi.zero_apply, smul_zero]

private lemma coordIncl_injective (F : Type*) [Field F] {m n : ℕ} (ι : Fin m ↪ Fin n) :
    Function.Injective (coordIncl F ι) := fun x y h ↦ by
  ext i
  have hi := congrFun h (ι i)
  change Function.extend (ι : Fin m → Fin n) x 0 (ι i) =
    Function.extend (ι : Fin m → Fin n) y 0 (ι i) at hi
  rwa [ι.injective.extend_apply, ι.injective.extend_apply] at hi

private lemma isCompl_coordIncl_ranges (F : Type*) [Field F] {r n : ℕ} (hr : r ≤ n) :
    let idx := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
    let ι1 : Fin r ↪ Fin n := ⟨fun i ↦ idx (.inl i), idx.injective.comp Sum.inl_injective⟩
    let ι2 : Fin (n - r) ↪ Fin n := ⟨fun j ↦ idx (.inr j), idx.injective.comp Sum.inr_injective⟩
    IsCompl (LinearMap.range (coordIncl F ι1)) (LinearMap.range (coordIncl F ι2)) := by
  intro idx ι1 ι2
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
    have hx : x = 0 := by
      ext i
      have h1 := congrFun hxy (ι1 i)
      have hnot : ¬ ∃ j, ι2 j = ι1 i := by rintro ⟨j, hj⟩; exact absurd (idx.injective hj) (by simp)
      change Function.extend (ι2 : Fin (n - r) → Fin n) y 0 (ι1 i) =
        Function.extend (ι1 : Fin r → Fin n) x 0 (ι1 i) at h1
      rw [Function.extend_apply' _ _ _ hnot, ι1.injective.extend_apply, Pi.zero_apply] at h1
      exact h1.symm
    simp [hx]
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    refine ⟨coordIncl F ι1 (v ∘ ι1), coordIncl F ι2 (v ∘ ι2), ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
    ext k; obtain ⟨s, rfl⟩ := idx.surjective k
    rcases s with i | j
    · have hnot : ¬ ∃ j', ι2 j' = ι1 i := by
        rintro ⟨j', hj'⟩; exact absurd (idx.injective hj') (by simp)
      change Function.extend (ι1 : Fin r → Fin n) (v ∘ ι1) 0 (ι1 i) +
        Function.extend (ι2 : Fin (n - r) → Fin n) (v ∘ ι2) 0 (ι1 i) = v (ι1 i)
      rw [ι1.injective.extend_apply, Function.extend_apply' _ _ _ hnot, Pi.zero_apply, add_zero,
        Function.comp_apply]
    · have hnot : ¬ ∃ i', ι1 i' = ι2 j := by
        rintro ⟨i', hi'⟩; exact absurd (idx.injective hi') (by simp)
      change Function.extend (ι1 : Fin r → Fin n) (v ∘ ι1) 0 (ι2 j) +
        Function.extend (ι2 : Fin (n - r) → Fin n) (v ∘ ι2) 0 (ι2 j) = v (ι2 j)
      rw [Function.extend_apply' _ _ _ hnot, ι2.injective.extend_apply, Pi.zero_apply, zero_add,
        Function.comp_apply]

private lemma sigma_complPair_eq {F : Type*} [Field F] {r n : ℕ}
    {a b : Σ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r},
      ((Fin r → F) ≃ₗ[F] p.val.1) × ((Fin (n - r) → F) ≃ₗ[F] p.val.2)}
    (h1 : a.1.val.1 = b.1.val.1) (h2 : a.1.val.2 = b.1.val.2)
    (he1 : ∀ x : Fin r → F, (a.2.1 x : Fin n → F) = (b.2.1 x : Fin n → F))
    (he2 : ∀ y : Fin (n - r) → F, (a.2.2 y : Fin n → F) = (b.2.2 y : Fin n → F)) : a = b := by
  rcases a with ⟨⟨⟨K1, I1⟩, hKI1, hr1⟩, ⟨eK1, eI1⟩⟩
  rcases b with ⟨⟨⟨K2, I2⟩, hKI2, hr2⟩, ⟨eK2, eI2⟩⟩
  dsimp only at h1 h2 he1 he2; subst h1 h2
  have heK : eK1 = eK2 := LinearEquiv.ext fun x ↦ Subtype.ext (he1 x)
  have heI : eI1 = eI2 := LinearEquiv.ext fun y ↦ Subtype.ext (he2 y)
  subst heK heI; rfl

private noncomputable def complPairBasisEquiv (F : Type*) [Field F] {r n : ℕ} (hr : r ≤ n) :
    (Σ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r},
      ((Fin r → F) ≃ₗ[F] p.val.1) × ((Fin (n - r) → F) ≃ₗ[F] p.val.2)) ≃
      ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
  let idx := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let ι1 : Fin r ↪ Fin n := ⟨fun i ↦ idx (.inl i), idx.injective.comp Sum.inl_injective⟩
  let ι2 : Fin (n - r) ↪ Fin n := ⟨fun j ↦ idx (.inr j), idx.injective.comp Sum.inr_injective⟩
  let D1 := LinearMap.range (coordIncl F ι1)
  let D2 := LinearMap.range (coordIncl F ι2)
  have hD := isCompl_coordIncl_ranges F hr
  let eD1 : (Fin r → F) ≃ₗ[F] D1 :=
    LinearEquiv.ofInjective (coordIncl F ι1) (coordIncl_injective F ι1)
  let eD2 : (Fin (n - r) → F) ≃ₗ[F] D2 :=
    LinearEquiv.ofInjective (coordIncl F ι2) (coordIncl_injective F ι2)
  let splitD := Submodule.prodEquivOfIsCompl D1 D2 hD
  { toFun := fun ⟨⟨(K, I), hKI, _⟩, ⟨eK, eI⟩⟩ ↦
      (splitD.symm.trans ((eD1.symm.trans eK).prodCongr (eD2.symm.trans eI))).trans
        (Submodule.prodEquivOfIsCompl K I hKI)
    invFun := fun e ↦
      let K := D1.map e.toLinearMap
      let I := D2.map e.toLinearMap
      have hdisj : Disjoint K I := by
        rw [Submodule.disjoint_def]; rintro _ ⟨d1, hd1, rfl⟩ ⟨d2, hd2, h12⟩
        rw [Submodule.disjoint_def.mp hD.disjoint d1 hd1 (e.injective h12.symm ▸ hd2), map_zero]
      have hcod : Codisjoint K I := by
        rw [Submodule.codisjoint_iff_exists_add_eq]; intro y
        obtain ⟨d1, d2, hd1, hd2, hsum⟩ :=
          Submodule.codisjoint_iff_exists_add_eq.mp hD.codisjoint (e.symm y)
        exact ⟨e d1, e d2, ⟨d1, hd1, rfl⟩, ⟨d2, hd2, rfl⟩,
          by rw [← map_add, hsum, e.apply_symm_apply]⟩
      have hdimK : Module.finrank F K = r := by
        rw [← (e.submoduleMap D1).finrank_eq, ← eD1.finrank_eq, Module.finrank_fin_fun F]
      ⟨⟨(K, I), ⟨hdisj, hcod⟩, hdimK⟩,
        ⟨eD1.trans (e.submoduleMap D1), eD2.trans (e.submoduleMap D2)⟩⟩
    left_inv := fun ⟨⟨(K, I), hKI, _⟩, ⟨eK, eI⟩⟩ ↦ by
      let splitKI := Submodule.prodEquivOfIsCompl K I hKI
      let mid := (eD1.symm.trans eK).prodCongr (eD2.symm.trans eI)
      let e := (splitD.symm.trans mid).trans splitKI
      have he_left (d1 : D1) : (e d1 : Fin n → F) = (eK (eD1.symm d1) : Fin n → F) := by
        change (splitKI (mid (splitD.symm d1)) : Fin n → F) = _
        rw [Submodule.prodEquivOfIsCompl_symm_apply_left]; simp [mid, splitKI]
      have he_right (d2 : D2) : (e d2 : Fin n → F) = (eI (eD2.symm d2) : Fin n → F) := by
        change (splitKI (mid (splitD.symm d2)) : Fin n → F) = _
        rw [Submodule.prodEquivOfIsCompl_symm_apply_right]; simp [mid, splitKI]
      have hK : D1.map e.toLinearMap = K := by
        ext v; refine ⟨?_, fun hv ↦ ⟨(eD1 (eK.symm ⟨v, hv⟩) : Fin n → F), Submodule.coe_mem _, ?_⟩⟩
        · rintro ⟨d1, hd1, rfl⟩; change (e (⟨d1, hd1⟩ : D1) : Fin n → F) ∈ K
          rw [he_left ⟨d1, hd1⟩]; exact Submodule.coe_mem _
        · change (e (eD1 (eK.symm ⟨v, hv⟩)) : Fin n → F) = v
          rw [he_left, eD1.symm_apply_apply, eK.apply_symm_apply]
      have hI : D2.map e.toLinearMap = I := by
        ext v; refine ⟨?_, fun hv ↦ ⟨(eD2 (eI.symm ⟨v, hv⟩) : Fin n → F), Submodule.coe_mem _, ?_⟩⟩
        · rintro ⟨d2, hd2, rfl⟩; change (e (⟨d2, hd2⟩ : D2) : Fin n → F) ∈ I
          rw [he_right ⟨d2, hd2⟩]; exact Submodule.coe_mem _
        · change (e (eD2 (eI.symm ⟨v, hv⟩)) : Fin n → F) = v
          rw [he_right, eD2.symm_apply_apply, eI.apply_symm_apply]
      refine sigma_complPair_eq hK hI (fun x ↦ ?_) (fun y ↦ ?_)
      · change (e (eD1 x) : Fin n → F) = (eK x : Fin n → F); rw [he_left, eD1.symm_apply_apply]
      · change (e (eD2 y) : Fin n → F) = (eI y : Fin n → F); rw [he_right, eD2.symm_apply_apply]
    right_inv := fun e ↦ by
      apply LinearEquiv.ext; intro v
      obtain ⟨⟨d1, d2⟩, hv⟩ := splitD.surjective v; rw [← hv]
      have h1 : splitD.symm (d1 : Fin n → F) = (d1, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left D1 D2 hD d1
      have h2 : splitD.symm (d2 : Fin n → F) = (0, d2) :=
        Submodule.prodEquivOfIsCompl_symm_apply_right D1 D2 hD d2
      have hsum : (splitD (d1, d2) : Fin n → F) = (d1 : Fin n → F) + (d2 : Fin n → F) := rfl
      rw [hsum, map_add, map_add]
      exact congrArg₂ (· + ·) (by simp [h1]) (by simp [h2]) }

private noncomputable def linearEquivEndEquivGL (F : Type*) [Field F] (m : ℕ) :
    ((Fin m → F) ≃ₗ[F] (Fin m → F)) ≃ GL (Fin m) F :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin m → F)).symm.toEquiv.trans
    Matrix.GeneralLinearGroup.toLin.symm.toEquiv

private noncomputable def linearEquivSubmoduleEquivGL (F : Type*) [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {W : Submodule F V} {m : ℕ}
    (hm : Module.finrank F W = m) : ((Fin m → F) ≃ₗ[F] W) ≃ GL (Fin m) F :=
  let φ : (Fin m → F) ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ (by rw [hm, Module.finrank_fin_fun F])
  Equiv.trans
    { toFun := fun e ↦ e.trans φ.symm, invFun := fun e ↦ e.trans φ,
      left_inv := fun e ↦ by ext; simp, right_inv := fun e ↦ by ext; simp }
    (linearEquivEndEquivGL F m)

private noncomputable def selfLinearEquivSubmoduleEquivGL (F : Type*) [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {W : Submodule F V} {m : ℕ}
    (hm : Module.finrank F W = m) : (W ≃ₗ[F] W) ≃ GL (Fin m) F :=
  let φ : (Fin m → F) ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ (by rw [hm, Module.finrank_fin_fun F])
  Equiv.trans
    { toFun := fun e ↦ (φ.trans e).trans φ.symm, invFun := fun e ↦ (φ.symm.trans e).trans φ,
      left_inv := fun e ↦ by ext; simp, right_inv := fun e ↦ by ext; simp }
    (linearEquivEndEquivGL F m)

private noncomputable def nilpotentEndSubmoduleEquiv (F : Type*) [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {W : Submodule F V} {m : ℕ}
    (hm : Module.finrank F W = m) :
    {g : Module.End F W // IsNilpotent g} ≃ {M : Matrix (Fin m) (Fin m) F // IsNilpotent M} :=
  let φ : (Fin m → F) ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ (by rw [hm, Module.finrank_fin_fun F])
  let e : Module.End F W ≃+* Matrix (Fin m) (Fin m) F :=
    (LinearEquiv.conjRingEquiv φ.symm).trans LinearMap.toMatrixAlgEquiv'.toRingEquiv
  Equiv.subtypeEquiv e.toEquiv fun g ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, by change e g ^ k = 0; rw [← map_pow, hk, map_zero]⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by
        have hk' : e g ^ k = 0 := hk; rw [map_pow, hk', map_zero])⟩⟩

private lemma natCard_complPair_mul (F : Type*) [Field F] [Finite F] {r n : ℕ} (hr : r ≤ n) :
    Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r} *
      Nat.card (GL (Fin r) F) * Nat.card (GL (Fin (n - r)) F) =
      Nat.card (GL (Fin n) F) := by
  let _ : Finite (Submodule F (Fin n → F)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
      IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r} := Fintype.ofFinite _
  let _ (p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
      IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r}) :
      Finite (((Fin r → F) ≃ₗ[F] p.val.1) × ((Fin (n - r) → F) ≃ₗ[F] p.val.2)) :=
    have := Finite.of_injective (fun e : (Fin r → F) ≃ₗ[F] p.val.1 ↦ ⇑e) DFunLike.coe_injective
    have := Finite.of_injective (fun e : (Fin (n - r) → F) ≃ₗ[F] p.val.2 ↦ ⇑e)
      DFunLike.coe_injective
    inferInstance
  have h1 := Nat.card_congr ((complPairBasisEquiv F hr).trans (linearEquivEndEquivGL F n))
  rw [Nat.card_sigma] at h1
  have hterm : ∀ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
      IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r},
      Nat.card (((Fin r → F) ≃ₗ[F] p.val.1) × ((Fin (n - r) → F) ≃ₗ[F] p.val.2)) =
        Nat.card (GL (Fin r) F) * Nat.card (GL (Fin (n - r)) F) := fun p ↦ by
    have hp2 : Module.finrank F p.val.2 = n - r := by
      have hsum := Submodule.finrank_add_eq_of_isCompl p.property.1
      rw [p.property.2, Module.finrank_fin_fun F] at hsum; omega
    rw [Nat.card_prod, Nat.card_congr (linearEquivSubmoduleEquivGL F p.property.2),
      Nat.card_congr (linearEquivSubmoduleEquivGL F hp2)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h1
  linarith

end ComplementaryPairs

section FineHerstein

variable {F : Type*} [Field F] [Fintype F]

private lemma card_GL_field_succ (m : ℕ) :
    Nat.card (GL (Fin (m + 1)) F) =
      Fintype.card F ^ m * (Fintype.card F ^ (m + 1) - 1) * Nat.card (GL (Fin m) F) := by
  set q := Fintype.card F
  rw [Matrix.card_GL_field, Matrix.card_GL_field, Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  have hprod : ∏ i : Fin m, (q ^ (m + 1) - q ^ ((i : ℕ) + 1)) =
      q ^ m * ∏ i : Fin m, (q ^ m - q ^ (i : ℕ)) := by
    have hfac : ∀ i : Fin m, q ^ (m + 1) - q ^ ((i : ℕ) + 1) =
        q * (q ^ m - q ^ (i : ℕ)) := fun i ↦ by
      rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ']
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]; ring

/-- **Telescoping rational identity for $\mathrm{GL}_n(F)$.** Over any finite field $F$,
$\frac{|F|^{n^2}}{|\mathrm{GL}_n(F)|} = \sum_{r=0}^n \frac{|F|^{r^2 - r}}{|\mathrm{GL}_r(F)|}$. -/
theorem pow_sq_div_card_GL_eq_sum (n : ℕ) :
    (Fintype.card F : ℚ) ^ (n ^ 2) / Nat.card (GL (Fin n) F) =
      ∑ r ∈ Finset.range (n + 1),
        (Fintype.card F : ℚ) ^ (r ^ 2 - r) / Nat.card (GL (Fin r) F) := by
  set q : ℚ := (Fintype.card F : ℚ)
  have hq_gt : (1 : ℚ) < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq_ne : q ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hGLm : (Nat.card (GL (Fin m) F) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin m) F)).ne'
    have hcard_succ : (Nat.card (GL (Fin (m + 1)) F) : ℚ) =
        q ^ m * (q ^ (m + 1) - 1) * Nat.card (GL (Fin m) F) := by
      have h1 : 1 ≤ Fintype.card F ^ (m + 1) := Nat.one_le_pow _ _ Fintype.card_pos
      have hq := congrArg (Nat.cast (R := ℚ)) (card_GL_field_succ (F := F) m)
      push_cast [h1] at hq; exact hq
    have hsub1 : q ^ (m + 1) - 1 ≠ 0 := by
      have hp : (1 : ℚ) < q ^ (m + 1) := one_lt_pow₀ hq_gt (Nat.succ_ne_zero m); linarith
    have hqm_ne : q ^ m ≠ 0 := pow_ne_zero m hq_ne
    have hexp1 : (m + 1) ^ 2 = (m ^ 2 + m) + (m + 1) := by ring
    have hexp2 : (m + 1) ^ 2 - (m + 1) = m ^ 2 + m := by
      zify [Nat.le_self_pow (by decide : 2 ≠ 0) (m + 1)]; ring
    rw [hcard_succ, hexp2, hexp1, pow_add q (m ^ 2 + m) (m + 1), pow_add q (m ^ 2) m]
    field_simp [hGLm, hsub1, hqm_ne]
    ring

private lemma card_matrix_eq_sum_card_nilpotent_div_card_GL (n : ℕ) :
    (Fintype.card F : ℚ) ^ (n ^ 2) / Nat.card (GL (Fin n) F) =
      ∑ r ∈ Finset.range (n + 1),
        (Nat.card {M : Matrix (Fin r) (Fin r) F // IsNilpotent M} : ℚ) /
          Nat.card (GL (Fin r) F) := by
  let _ : Finite (Submodule F (Fin n → F)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ (r : Fin (n + 1)) : Fintype {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
      IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val} := Fintype.ofFinite _
  let _ (r : Fin (n + 1)) (p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
      IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val}) :
      Finite ({g : Module.End F p.val.1 // IsNilpotent g} × (p.val.2 ≃ₗ[F] p.val.2)) :=
    have := Finite.of_injective (fun g : Module.End F p.val.1 ↦ ⇑g) DFunLike.coe_injective
    have := Finite.of_injective (fun e : p.val.2 ≃ₗ[F] p.val.2 ↦ ⇑e) DFunLike.coe_injective
    inferInstance
  let _ (r : Fin (n + 1)) : Finite
      (Σ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
          IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val},
        {g : Module.End F p.val.1 // IsNilpotent g} × (p.val.2 ≃ₗ[F] p.val.2)) := Finite.instSigma
  have heq : Nat.card (Matrix (Fin n) (Fin n) F) =
      ∑ r : Fin (n + 1),
        Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
            IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val} *
          Nat.card {M : Matrix (Fin r.val) (Fin r.val) F // IsNilpotent M} *
          Nat.card (GL (Fin (n - r.val)) F) := by
    have hcard := Nat.card_congr (Matrix.toLinAlgEquiv'.toEquiv.trans (endFittingEquiv F n))
    rw [Nat.card_sigma] at hcard; rw [hcard]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.card_sigma]
    have hterm : ∀ p : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r.val},
        Nat.card ({g : Module.End F p.val.1 // IsNilpotent g} × (p.val.2 ≃ₗ[F] p.val.2)) =
          Nat.card {M : Matrix (Fin r.val) (Fin r.val) F // IsNilpotent M} *
            Nat.card (GL (Fin (n - r.val)) F) := fun p ↦ by
      have hp2 : Module.finrank F p.val.2 = n - r.val := by
        have hsum := Submodule.finrank_add_eq_of_isCompl p.property.1
        rw [p.property.2, Module.finrank_fin_fun F] at hsum; omega
      rw [Nat.card_prod, Nat.card_congr (nilpotentEndSubmoduleEquiv F p.property.2),
        Nat.card_congr (selfLinearEquivSubmoduleEquivGL F hp2)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hmat : Nat.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n ^ 2) := by
    rw [Matrix.card_matrix, Nat.card_eq_fintype_card, Nat.card_fin, ← sq]
  rw [hmat] at heq
  have hq_eq : (Fintype.card F : ℚ) ^ (n ^ 2) =
      ∑ r ∈ Finset.range (n + 1),
        (Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
            IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r} : ℚ) *
          Nat.card {M : Matrix (Fin r) (Fin r) F // IsNilpotent M} *
          Nat.card (GL (Fin (n - r)) F) := by
    have hc := congrArg (Nat.cast (R := ℚ)) heq
    push_cast at hc
    rw [hc, Fin.sum_univ_eq_sum_range (fun r ↦
      (Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
          IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r} : ℚ) *
        Nat.card {M : Matrix (Fin r) (Fin r) F // IsNilpotent M} *
        Nat.card (GL (Fin (n - r)) F))]
  have hGLn : (Nat.card (GL (Fin n) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin n) F)).ne'
  rw [hq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hcp : (Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r} : ℚ) *
      Nat.card (GL (Fin r) F) * Nat.card (GL (Fin (n - r)) F) =
      Nat.card (GL (Fin n) F) := by
    exact_mod_cast natCard_complPair_mul F (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hGLr : (Nat.card (GL (Fin r) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin r) F)).ne'
  have hGLnr : (Nat.card (GL (Fin (n - r)) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin (n - r)) F)).ne'
  calc
    (Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
          IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r} : ℚ) *
        Nat.card {M : Matrix (Fin r) (Fin r) F // IsNilpotent M} *
        Nat.card (GL (Fin (n - r)) F) / Nat.card (GL (Fin n) F)
      = ((Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
            IsCompl p.1 p.2 ∧ Module.finrank F p.1 = r} : ℚ) *
          Nat.card (GL (Fin r) F) * Nat.card (GL (Fin (n - r)) F)) *
          Nat.card {M : Matrix (Fin r) (Fin r) F // IsNilpotent M} /
          (Nat.card (GL (Fin n) F) * Nat.card (GL (Fin r) F)) := by field_simp
    _ = Nat.card {M : Matrix (Fin r) (Fin r) F // IsNilpotent M} / Nat.card (GL (Fin r) F) := by
        rw [hcp]; field_simp

/-- **Fine--Herstein theorem (1958).** Over any finite field $F$, the number of nilpotent
$n \times n$ matrices in `Matrix (Fin n) (Fin n) F` equals $|F|^{n^2 - n}$. -/
theorem natCard_isNilpotent_field (n : ℕ) :
    Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} = Fintype.card F ^ (n ^ 2 - n) := by
  let lhs : ℕ → ℚ := fun r ↦
    (Nat.card {M : Matrix (Fin r) (Fin r) F // IsNilpotent M} : ℚ) / Nat.card (GL (Fin r) F)
  let rhs : ℕ → ℚ := fun r ↦ (Fintype.card F : ℚ) ^ (r ^ 2 - r) / Nat.card (GL (Fin r) F)
  have hsum : ∑ r ∈ Finset.range (n + 1), lhs r = ∑ r ∈ Finset.range (n + 1), rhs r :=
    (card_matrix_eq_sum_card_nilpotent_div_card_GL n).symm.trans (pow_sq_div_card_GL_eq_sum n)
  have hrat : lhs n = rhs n := by
    cases n with
    | zero => simpa using hsum
    | succ m =>
      have hprev : ∑ r ∈ Finset.range (m + 1), lhs r = ∑ r ∈ Finset.range (m + 1), rhs r :=
        (card_matrix_eq_sum_card_nilpotent_div_card_GL m).symm.trans (pow_sq_div_card_GL_eq_sum m)
      rw [Finset.sum_range_succ lhs (m + 1), Finset.sum_range_succ rhs (m + 1), hprev] at hsum
      linarith
  have hGLn : (Nat.card (GL (Fin n) F) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin n) F)).ne'
  exact_mod_cast (div_left_inj₀ hGLn).mp hrat

/-- Fine--Herstein nilpotent matrix count for an arbitrary finite index type `ι`. -/
theorem natCard_isNilpotent_field_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Nat.card {M : Matrix ι ι F // IsNilpotent M} =
      Fintype.card F ^ (Fintype.card ι ^ 2 - Fintype.card ι) := by
  let re := Matrix.reindexRingEquiv F (Fintype.equivFin ι)
  have heq : Nat.card {M : Matrix ι ι F // IsNilpotent M} =
      Nat.card {M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F // IsNilpotent M} :=
    Nat.card_congr (Equiv.subtypeEquiv re.toEquiv fun M ↦
      ⟨fun ⟨k, hk⟩ ↦ ⟨k, by change re M ^ k = 0; rw [← map_pow, hk, map_zero]⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, re.injective (by
          have hk' : re M ^ k = 0 := hk; rw [map_pow, hk', map_zero])⟩⟩)
  exact heq.trans (natCard_isNilpotent_field (Fintype.card ι))

end FineHerstein

/-! ### 2. Block-Triangular Invertibility, Nilpotency, and Counting -/

section BlockTriangularCriteria

/-- Powers of a block-triangular matrix commute with `toSquareBlock`. -/
theorem BlockTriangular.toSquareBlock_pow {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [Semiring R] {b : ι → α} {M : Matrix ι ι R} (hM : M.BlockTriangular b)
    (a : α) (k : ℕ) :
    (M ^ k).toSquareBlock b a = M.toSquareBlock b a ^ k := by
  induction k with
  | zero => exact Matrix.toSquareBlock_one b a
  | succ k ih => rw [pow_succ, (hM.pow k).toSquareBlock_mul hM a, ih, pow_succ]

/-- **Block-triangular unit criterion.** Over a commutative ring `R`, a block-triangular matrix
`M` (`M ∈ blockTriangularSubsemiring R b`) is a unit if and only if every diagonal square block
`M.toSquareBlock b a` is a unit. -/
theorem BlockTriangular.isUnit_iff_forall_toSquareBlock {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [CommRing R] {b : ι → α} {M : Matrix ι ι R} (hM : M.BlockTriangular b) :
    IsUnit M ↔ ∀ a : α, IsUnit (M.toSquareBlock b a) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, hM.det, IsUnit.prod_iff]
  refine ⟨fun h a ↦ ?_, fun h a ha ↦ ?_⟩
  · by_cases ha : a ∈ Finset.univ.image b
    · exact (Matrix.isUnit_iff_isUnit_det _).mpr (h a ha)
    · have : IsEmpty {i : ι // b i = a} :=
        ⟨fun i ↦ ha (Finset.mem_image.mpr ⟨i.val, Finset.mem_univ _, i.property⟩)⟩
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_isEmpty]; exact isUnit_one)
  · exact (Matrix.isUnit_iff_isUnit_det _).mp (h a)

/-- **Block-triangular nilpotency criterion.** Over any ring `R`, a block-triangular matrix `M` is
nilpotent if and only if every diagonal square block `M.toSquareBlock b a` is nilpotent. -/
theorem BlockTriangular.isNilpotent_iff_forall_toSquareBlock {ι α R : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder α] [Ring R] {b : ι → α} {M : Matrix ι ι R}
    (hM : M.BlockTriangular b) :
    IsNilpotent M ↔ ∀ a : α, IsNilpotent (M.toSquareBlock b a) := by
  classical
  refine ⟨fun ⟨k, hk⟩ a ↦ ⟨k, ?_⟩, fun hdiag ↦ ?_⟩
  · rw [← hM.toSquareBlock_pow a k, hk]; ext i j; rfl
  · choose f hf using hdiag
    let m : ℕ := (Finset.univ.image b).sup f + 1
    have hstrict : (M ^ m).StrictBlockTriangular b := by
      rw [Matrix.strictBlockTriangular_iff_blockTriangular_and_eq_zero]
      refine ⟨hM.pow m, fun i j hij ↦ ?_⟩
      have hfm : f (b i) ≤ m :=
        Nat.le_succ_of_le (Finset.le_sup (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have hpow0 : (M ^ m).toSquareBlock b (b i) = 0 := by
        rw [hM.toSquareBlock_pow (b i) m]; exact pow_eq_zero_of_le hfm (hf (b i))
      exact congrFun (congrFun hpow0 ⟨i, rfl⟩) ⟨j, hij.symm⟩
    obtain ⟨q, hq⟩ := Matrix.isNilpotent_of_apply_eq_zero_of_le (b := b) fun _ _ h ↦ hstrict h
    exact ⟨m * q, by rw [pow_mul, hq]⟩

end BlockTriangularCriteria

section BlockTriangularCounting

private def blockTriangularEquiv {ι α F : Type*} [LinearOrder α] [Zero F]
    (b : ι → α) :
    {M : Matrix ι ι F // M.BlockTriangular b} ≃
      (∀ a : α, Matrix {i : ι // b i = a} {i : ι // b i = a} F) ×
        ({p : ι × ι // b p.1 < b p.2} → F) where
  toFun M := (fun a ↦ M.val.toSquareBlock b a, fun p ↦ M.val p.val.1 p.val.2)
  invFun D := ⟨Matrix.of fun i j ↦
      if h : b i = b j then D.1 (b i) ⟨i, rfl⟩ ⟨j, h.symm⟩
      else if hlt : b i < b j then D.2 ⟨(i, j), hlt⟩
      else 0,
    fun i j hji ↦ by
      simp only [Matrix.of_apply]
      rw [dite_eq_right (ne_of_gt hji), dite_eq_right (not_lt_of_gt hji)]⟩
  left_inv M := by
    ext i j; simp only [Matrix.of_apply]
    rcases lt_trichotomy (b i) (b j) with hlt | heq | hgt
    · rw [dite_eq_right hlt.ne, dite_eq_left hlt]
    · rw [dite_eq_left heq]; rfl
    · rw [dite_eq_right hgt.ne', dite_eq_right (not_lt_of_gt hgt), M.property hgt]
  right_inv D := by
    apply Prod.ext
    · funext a; ext ⟨i, hi⟩ ⟨j, hj⟩; subst hi
      change (if h : b i = b j then D.1 (b i) ⟨i, rfl⟩ ⟨j, h.symm⟩
        else if hlt : b i < b j then D.2 ⟨(i, j), hlt⟩ else 0) = D.1 (b i) ⟨i, rfl⟩ ⟨j, hj⟩
      rw [dite_eq_left hj.symm]
    · funext ⟨⟨i, j⟩, hij⟩
      have hij' : b i < b j := hij
      change (if h : b i = b j then D.1 (b i) ⟨i, rfl⟩ ⟨j, h.symm⟩
        else if hlt : b i < b j then D.2 ⟨(i, j), hlt⟩ else 0) = D.2 ⟨(i, j), hij⟩
      rw [dite_eq_right hij'.ne, dite_eq_left hij']

private lemma natCard_blockTriangular_of_blockwise {ι α F : Type*} [Fintype ι] [LinearOrder α]
    [Fintype α] [Field F] [Fintype F] (b : ι → α)
    (P : Matrix ι ι F → Prop) (Q : ∀ a : α, Matrix {i : ι // b i = a} {i : ι // b i = a} F → Prop)
    (hPQ : ∀ M : Matrix ι ι F, M.BlockTriangular b → (P M ↔ ∀ a, Q a (M.toSquareBlock b a))) :
    Nat.card {M : Matrix ι ι F // M.BlockTriangular b ∧ P M} =
      (∏ a : α, Nat.card {A : Matrix {i : ι // b i = a} {i : ι // b i = a} F // Q a A}) *
        Fintype.card F ^ (Finset.univ.filter fun p : ι × ι ↦ b p.1 < b p.2).card := by
  let e0 := blockTriangularEquiv (F := F) b
  have heq : {M : Matrix ι ι F // M.BlockTriangular b ∧ P M} ≃
      (∀ a : α, {A : Matrix {i : ι // b i = a} {i : ι // b i = a} F // Q a A}) ×
        ({p : ι × ι // b p.1 < b p.2} → F) :=
    { toFun := fun M ↦
        (fun a ↦ ⟨M.val.toSquareBlock b a, (hPQ M.val M.property.1).mp M.property.2 a⟩,
          (e0 ⟨M.val, M.property.1⟩).2)
      invFun := fun D ↦
        let M := e0.symm (fun a ↦ (D.1 a).val, D.2)
        ⟨M.val, M.property, (hPQ M.val M.property).mpr fun a ↦ by
          have hblk : M.val.toSquareBlock b a = (e0 M).1 a := rfl
          rw [hblk, Equiv.apply_symm_apply]; exact (D.1 a).property⟩
      left_inv := fun M ↦ by
        ext i j
        have hM : e0.symm (fun a ↦ (e0 ⟨M.val, M.property.1⟩).1 a, (e0 ⟨M.val, M.property.1⟩).2) =
            ⟨M.val, M.property.1⟩ := by convert e0.symm_apply_apply ⟨M.val, M.property.1⟩
        exact congrFun (congrFun (congrArg Subtype.val hM) i) j
      right_inv := fun D ↦ by
        apply Prod.ext
        · funext a; ext i j
          exact congrFun (congrFun (congrFun (congrArg Prod.fst (e0.apply_symm_apply
            (fun a ↦ (D.1 a).val, D.2))) a) i) j
        · funext p
          exact congrFun (congrArg Prod.snd (e0.apply_symm_apply
            (fun a ↦ (D.1 a).val, D.2))) p }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_pi, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private noncomputable def isUnitMatrixEquivGLFin {κ F : Type*} [Fintype κ] [DecidableEq κ]
    [Field F] : {A : Matrix κ κ F // IsUnit A} ≃ GL (Fin (Fintype.card κ)) F :=
  let re := Matrix.reindexRingEquiv F (Fintype.equivFin κ)
  (Equiv.subtypeEquiv re.toEquiv fun A ↦ by
    change IsUnit A ↔ IsUnit (re A)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    change IsUnit A.det ↔ IsUnit (Matrix.reindex (Fintype.equivFin κ) (Fintype.equivFin κ) A).det
    rw [Matrix.det_reindex_self]).trans
    { toFun := fun A ↦ A.property.unit, invFun := fun g ↦ ⟨g.val, g.isUnit⟩,
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl }

/-- Cardinality of invertible block-triangular matrices over a finite field `F` with respect to
`b : ι → α`. -/
theorem natCard_blockTriangular_isUnit {ι α F : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [Fintype α] [Field F] [Fintype F] (b : ι → α) :
    Nat.card {M : Matrix ι ι F // M.BlockTriangular b ∧ IsUnit M} =
      (∏ a : α, Nat.card (GL (Fin (Fintype.card {i : ι // b i = a})) F)) *
        Fintype.card F ^ (Finset.univ.filter fun p : ι × ι ↦ b p.1 < b p.2).card := by
  rw [natCard_blockTriangular_of_blockwise b IsUnit (fun _ A ↦ IsUnit A)
      (fun _ hM ↦ hM.isUnit_iff_forall_toSquareBlock)]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ Nat.card_congr isUnitMatrixEquivGLFin

/-- Cardinality of nilpotent block-triangular matrices over a finite field `F` with respect to
`b : ι → α`. -/
theorem natCard_blockTriangular_isNilpotent {ι α F : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [Fintype α] [Field F] [Fintype F] (b : ι → α) :
    Nat.card {M : Matrix ι ι F // M.BlockTriangular b ∧ IsNilpotent M} =
      (∏ a : α, Fintype.card F ^
          (Fintype.card {i : ι // b i = a} ^ 2 - Fintype.card {i : ι // b i = a})) *
        Fintype.card F ^ (Finset.univ.filter fun p : ι × ι ↦ b p.1 < b p.2).card := by
  rw [natCard_blockTriangular_of_blockwise b IsNilpotent (fun _ A ↦ IsNilpotent A)
      (fun _ hM ↦ hM.isNilpotent_iff_forall_toSquareBlock)]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ natCard_isNilpotent_field_fintype

/-- Ratio of nilpotent to invertible block-triangular matrices over a finite field `F`: the common
off-diagonal factor $|F|^{\#\{(i,j) \mid b(i) < b(j)\}}$ cancels, leaving the product of the block
ratios. -/
theorem natCard_blockTriangular_isNilpotent_div_isUnit {ι α F : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder α] [Fintype α] [Field F] [Finite F] (b : ι → α) :
    (Nat.card {M : Matrix ι ι F // M.BlockTriangular b ∧ IsNilpotent M} : ℚ) /
        Nat.card {M : Matrix ι ι F // M.BlockTriangular b ∧ IsUnit M} =
      ∏ a : α,
        (Nat.card {A : Matrix (Fin (Fintype.card {i : ι // b i = a}))
            (Fin (Fintype.card {i : ι // b i = a})) F // IsNilpotent A} : ℚ) /
          Nat.card (GL (Fin (Fintype.card {i : ι // b i = a})) F) := by
  cases nonempty_fintype F
  rw [natCard_blockTriangular_isNilpotent, natCard_blockTriangular_isUnit]
  have hq_ne : (Fintype.card F : ℚ) ^
      (Finset.univ.filter fun p : ι × ι ↦ b p.1 < b p.2).card ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  push_cast; rw [mul_div_mul_right _ _ hq_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_; rw [natCard_isNilpotent_field]; push_cast; rfl

end BlockTriangularCounting

section BlockLowerTriangular

/-- Canonical block-index map assigning each coordinate in `Fin (∑ j, dims j)` to its block
index `j : Fin k`. -/
def blockOf {k : ℕ} (dims : Fin k → ℕ) : Fin (∑ j : Fin k, dims j) → Fin k :=
  fun i ↦ (finSigmaFinEquiv (n := dims).symm i).1

/-- Definitional unfolding of `Matrix.blockOf`. -/
theorem blockOf_def {k : ℕ} (dims : Fin k → ℕ) (i : Fin (∑ j : Fin k, dims j)) :
    blockOf dims i = (finSigmaFinEquiv (n := dims).symm i).1 := rfl

/-- Evaluating `Matrix.blockOf dims` on `finSigmaFinEquiv ⟨j, t⟩` yields `j`. -/
@[simp, grind =]
theorem blockOf_finSigmaFinEquiv {k : ℕ} (dims : Fin k → ℕ) (j : Fin k) (t : Fin (dims j)) :
    blockOf dims (finSigmaFinEquiv (n := dims) ⟨j, t⟩) = j := by simp [blockOf_def]

/-- The `j`-th fiber of `Matrix.blockOf dims` has cardinality `dims j`. -/
theorem card_subtype_blockOf_eq {k : ℕ} (dims : Fin k → ℕ) (j : Fin k) :
    Fintype.card {i : Fin (∑ l : Fin k, dims l) // blockOf dims i = j} = dims j := by
  let e : {i : Fin (∑ l : Fin k, dims l) // blockOf dims i = j} ≃ Fin (dims j) :=
    (Equiv.subtypeEquiv finSigmaFinEquiv.symm fun _ ↦ Iff.rfl).trans (Equiv.sigmaSubtype j)
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Block-lower-triangularity along `OrderDual.toDual ∘ blockOf dims` means vanishing whenever
`blockOf dims i < blockOf dims j`. -/
theorem blockTriangular_toDual_blockOf_iff {k : ℕ} {R : Type*} [Zero R] (dims : Fin k → ℕ)
    (M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) R) :
    M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ↔
      ∀ ⦃i j : Fin (∑ l : Fin k, dims l)⦄, blockOf dims i < blockOf dims j → M i j = 0 := Iff.rfl

/-- Number of strictly lower-triangular off-diagonal positions for
`OrderDual.toDual ∘ blockOf dims`. -/
theorem card_filter_toDual_blockOf_lt {k : ℕ} (dims : Fin k → ℕ) :
    (Finset.univ.filter fun p : Fin (∑ j : Fin k, dims j) × Fin (∑ j : Fin k, dims j) ↦
        (OrderDual.toDual ∘ blockOf dims) p.1 < (OrderDual.toDual ∘ blockOf dims) p.2).card =
      ∑ r : Fin k, ∑ c : Fin k, if c < r then dims r * dims c else 0 := by
  let e : {p : Fin (∑ j, dims j) × Fin (∑ j, dims j) //
      (OrderDual.toDual ∘ blockOf dims) p.1 < (OrderDual.toDual ∘ blockOf dims) p.2} ≃
      {q : ((l : Fin k) × Fin (dims l)) × ((l : Fin k) × Fin (dims l)) // q.2.1 < q.1.1} :=
    Equiv.subtypeEquiv (finSigmaFinEquiv.prodCongr finSigmaFinEquiv).symm fun ⟨i, j⟩ ↦ by
      simp [blockOf_def, OrderDual.toDual_lt_toDual]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner : ∀ u : Fin (dims r),
      (∑ y : (l : Fin k) × Fin (dims l), if y.1 < (⟨r, u⟩ : (l : Fin k) × Fin (dims l)).1
        then 1 else 0) = ∑ c : Fin k, if c < r then dims c else 0 := fun _ ↦ by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (∑ _ : Fin (dims c), if c < r then 1 else 0) = if c < r then dims c else 0
    by_cases hcr : c < r <;> simp [hcr]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hcr : c < r <;> simp [hcr]

private lemma card_fiber_toDual_blockOf {k : ℕ} (dims : Fin k → ℕ) (j : (Fin k)ᵒᵈ) :
    Fintype.card {i : Fin (∑ l, dims l) // (OrderDual.toDual ∘ blockOf dims) i = j} =
      dims (OrderDual.ofDual j) :=
  (Fintype.card_congr
    { toFun := fun i ↦ ⟨i.val, congrArg OrderDual.ofDual i.property⟩,
      invFun := fun i ↦ ⟨i.val, congrArg OrderDual.toDual i.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans
    (card_subtype_blockOf_eq dims (OrderDual.ofDual j))

/-- Cardinality of invertible block-lower-triangular matrices over `F` with block sizes `dims`. -/
theorem natCard_blockLowerTriangular_isUnit {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (dims : Fin k → ℕ) :
    Nat.card {M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F //
        M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} =
      (∏ j : Fin k, Nat.card (GL (Fin (dims j)) F)) *
        Fintype.card F ^ (∑ r : Fin k, ∑ c : Fin k, if c < r then dims r * dims c else 0) := by
  rw [natCard_blockTriangular_isUnit, card_filter_toDual_blockOf_lt]
  congr 1
  exact Fintype.prod_equiv OrderDual.ofDual _ _ fun j ↦ by rw [card_fiber_toDual_blockOf dims j]

/-- Cardinality of nilpotent block-lower-triangular matrices over `F` with block sizes `dims`. -/
theorem natCard_blockLowerTriangular_isNilpotent {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (dims : Fin k → ℕ) :
    Nat.card {M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F //
        M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} =
      (∏ j : Fin k, Fintype.card F ^ (dims j ^ 2 - dims j)) *
        Fintype.card F ^ (∑ r : Fin k, ∑ c : Fin k, if c < r then dims r * dims c else 0) := by
  rw [natCard_blockTriangular_isNilpotent, card_filter_toDual_blockOf_lt]
  congr 1
  exact Fintype.prod_equiv OrderDual.ofDual _ _ fun j ↦ by rw [card_fiber_toDual_blockOf dims j]

/-- Ratio of nilpotent to invertible block-lower-triangular matrices with block sizes `dims`. -/
theorem natCard_blockLowerTriangular_isNilpotent_div_isUnit {k : ℕ} {F : Type*} [Field F]
    [Finite F] (dims : Fin k → ℕ) :
    (Nat.card {M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F //
          M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} : ℚ) /
        Nat.card {M : Matrix (Fin (∑ j : Fin k, dims j)) (Fin (∑ j : Fin k, dims j)) F //
          M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} =
      ∏ j : Fin k,
        (Nat.card {A : Matrix (Fin (dims j)) (Fin (dims j)) F // IsNilpotent A} : ℚ) /
          Nat.card (GL (Fin (dims j)) F) := by
  rw [natCard_blockTriangular_isNilpotent_div_isUnit]
  exact Fintype.prod_equiv OrderDual.ofDual _ _ fun j ↦ by rw [card_fiber_toDual_blockOf dims j]

end BlockLowerTriangular

/-! ### 3. Euler $q$-Series Identity and Multivariate Block-Triangular Series -/

section EulerQSeries

private lemma one_sub_pow_ne_zero_of_nonneg_of_lt_one {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (m : ℕ) (hm : 1 ≤ m) : 1 - u ^ m ≠ 0 := by
  have hlt : u ^ m < 1 := pow_lt_one₀ hu0 hu1 (by omega); linarith

private lemma coeff_inv_one_sub_C_mul_X {R : Type*} [Field R] (c : R) (k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.C c * PowerSeries.X : PowerSeries R)⁻¹) = c ^ k := by
  have hcc : PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X : PowerSeries R) =
      1 := by simp
  have hmul : PowerSeries.mk (fun j ↦ c ^ j) *
      (1 - PowerSeries.C c * PowerSeries.X : PowerSeries R) = 1 := by
    have hmk : (PowerSeries.mk (fun j ↦ c ^ j) : PowerSeries R) =
        PowerSeries.rescale c (PowerSeries.mk 1) := by ext j; simp
    have hX : PowerSeries.rescale c (1 - PowerSeries.X : PowerSeries R) =
        1 - PowerSeries.C c * PowerSeries.X := by
      ext j; rcases j with _ | j <;> simp
    rw [hmk, ← hX, ← map_mul, PowerSeries.mk_one_mul_one_sub_eq_one, map_one]
  have hinv := (PowerSeries.inv_eq_iff_mul_eq_one (by rw [hcc]; exact one_ne_zero)).mpr hmul
  rw [hinv, PowerSeries.coeff_mk]

private lemma coeff_nonneg_mul {f g : PowerSeries ℚ}
    (hf : ∀ k, 0 ≤ PowerSeries.coeff k f) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (f * g) := by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

private lemma coeff_nonneg_prod {ι : Type*} (s : Finset ι) (g : ι → PowerSeries ℚ)
    (hg : ∀ i k, 0 ≤ PowerSeries.coeff k (g i)) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact coeff_nonneg_mul (hg i) ih k

private lemma coeff_le_coeff_mul_of_nonneg {f g : PowerSeries ℚ}
    (hf : ∀ k, 0 ≤ PowerSeries.coeff k f) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g)
    (hg0 : PowerSeries.constantCoeff g = 1) (d : ℕ) :
    PowerSeries.coeff d f ≤ PowerSeries.coeff d (f * g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, mul_one]
  have hrem : 0 ≤ ∑ j ∈ Finset.range d, PowerSeries.coeff j f * PowerSeries.coeff (d - j) g :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hf j) (hg (d - j))
  linarith

private lemma coeff_prod_le_coeff_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (g : ι → PowerSeries ℚ) (hg : ∀ i k, 0 ≤ PowerSeries.coeff k (g i))
    (hg0 : ∀ i, PowerSeries.constantCoeff (g i) = 1) (d : ℕ) :
    PowerSeries.coeff d (∏ i ∈ s, g i) ≤ PowerSeries.coeff d (∏ i ∈ t, g i) := by
  classical
  have hmul : ∏ i ∈ t, g i = (∏ i ∈ s, g i) * ∏ i ∈ t \ s, g i := by
    rw [mul_comm, Finset.prod_sdiff hst]
  rw [hmul]
  refine coeff_le_coeff_mul_of_nonneg (coeff_nonneg_prod s g hg)
    (coeff_nonneg_prod (t \ s) g hg) ?_ d
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ hg0 i

private lemma qPochhammer_self_pos {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) (k : ℕ) :
    0 < TauCeti.qPochhammer u u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hlt : u ^ (k + 1) < 1 := pow_lt_one₀ hu0 hu1 (Nat.succ_ne_zero k)
    exact mul_pos ih (by linarith)

/-- **Euler $q$-series identity for finite-field nilpotent matrices.** Over any finite field $F$
with $q = |F|$,
$\sum_{n=0}^\infty \frac{|\{M \in M_n(F) : M \text{ nilpotent}\}|}{|\mathrm{GL}_n(F)|} X^n =
F_0(q^{-1} X)$, where $F_0(z) = \sum_{n=0}^\infty \frac{z^n}{(q^{-1}; q^{-1})_n}$. -/
theorem powerSeries_card_isNilpotent_div_card_GL (F : Type*) [Field F] [Fintype F] :
    PowerSeries.mk (fun n ↦ (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) /
        Nat.card (GL (Fin n) F)) =
      PowerSeries.rescale ((Fintype.card F : ℚ)⁻¹)
        (TauCeti.qBinomialSeries ((Fintype.card F : ℚ)⁻¹) 0) := by
  set u : ℚ := (Fintype.card F : ℚ)⁻¹
  have hq_gt : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hu0 : 0 ≤ u := inv_nonneg.mpr (by linarith)
  have hu1 : u < 1 := inv_lt_one_of_one_lt₀ hq_gt
  let A : PowerSeries ℚ := PowerSeries.mk fun n ↦
    (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) / Nat.card (GL (Fin n) F)
  let S : PowerSeries ℚ := PowerSeries.mk fun n ↦
    (Fintype.card F : ℚ) ^ (n ^ 2) / Nat.card (GL (Fin n) F)
  have hS0 : PowerSeries.constantCoeff S = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hA_eq_rescale : A = PowerSeries.rescale u S := by
    ext n; dsimp only [A, S]
    rw [PowerSeries.coeff_mk, natCard_isNilpotent_field, PowerSeries.coeff_rescale,
      PowerSeries.coeff_mk]
    have hsq : (Fintype.card F : ℚ) ^ (n ^ 2) =
        (Fintype.card F : ℚ) ^ n * (Fintype.card F : ℚ) ^ (n ^ 2 - n) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_self_pow (by decide) n)]
    have hpow : (Fintype.card F : ℚ) ^ (n ^ 2 - n) = u ^ n * (Fintype.card F : ℚ) ^ (n ^ 2) := by
      rw [hsq, ← mul_assoc, show u ^ n * (Fintype.card F : ℚ) ^ n = 1 by
        dsimp [u]; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n (by linarith))], one_mul]
    push_cast; rw [hpow]; ring
  have hS_diff : (1 - PowerSeries.X) * S = PowerSeries.rescale u S := by
    rw [← hA_eq_rescale]; ext n
    have hrhs : PowerSeries.coeff n A =
        (Fintype.card F : ℚ) ^ (n ^ 2 - n) / Nat.card (GL (Fin n) F) := by
      dsimp only [A]
      rw [PowerSeries.coeff_mk, natCard_isNilpotent_field]
      push_cast; rfl
    rw [sub_mul, one_mul, map_sub, hrhs]
    cases n with
    | zero => simp [S]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        pow_sq_div_card_GL_eq_sum (F := F) (m + 1),
        pow_sq_div_card_GL_eq_sum (F := F) m, Finset.sum_range_succ, add_sub_cancel_left]
  have hS_qbin : S = TauCeti.qBinomialSeries u 0 :=
    (TauCeti.qBinomialSeries_iff_qdiff (0 : ℚ)
      (fun m hm ↦ one_sub_pow_ne_zero_of_nonneg_of_lt_one hu0 hu1 m hm) S).mp
      ⟨hS0, by simpa using hS_diff⟩
  exact hA_eq_rescale.trans (congrArg (PowerSeries.rescale u) hS_qbin)

/-- **Euler infinite product convergence (`HasProd`).** For $0 \le u < 1$ in $\mathbb{Q}$, the
factors $(1 - u^{i+1} X)^{-1}$ converge unconditionally in `PowerSeries.WithPiTopology` to
`PowerSeries.rescale u (TauCeti.qBinomialSeries u 0)`. -/
theorem hasProd_rescale_qBinomialSeries_zero {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasProd (fun i : ℕ ↦ (1 - PowerSeries.C (u ^ (i + 1)) * PowerSeries.X : PowerSeries ℚ)⁻¹)
      (PowerSeries.rescale u (TauCeti.qBinomialSeries u 0)) := by
  let g : ℕ → PowerSeries ℚ := fun i ↦ (1 - PowerSeries.C (u ^ (i + 1)) * PowerSeries.X)⁻¹
  let G : PowerSeries ℚ := TauCeti.qBinomialSeries u 0
  let H : PowerSeries ℚ := PowerSeries.rescale u G
  have hu_pow : ∀ m : ℕ, 1 ≤ m → 1 - u ^ m ≠ 0 :=
    fun m hm ↦ one_sub_pow_ne_zero_of_nonneg_of_lt_one hu0 hu1 m hm
  have hg_nonneg : ∀ i k : ℕ, 0 ≤ PowerSeries.coeff k (g i) := fun i k ↦ by
    rw [coeff_inv_one_sub_C_mul_X]; exact pow_nonneg (pow_nonneg hu0 _) _
  have hg_const : ∀ i : ℕ, PowerSeries.constantCoeff (g i) = 1 := fun i ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_inv_one_sub_C_mul_X, pow_zero]
  have hG_qdiff : (1 - PowerSeries.X) * G = H := by
    simpa [G, H] using ((TauCeti.qBinomialSeries_iff_qdiff (0 : ℚ) hu_pow G).mpr rfl).2
  have hG_step (i : ℕ) :
      (1 - PowerSeries.C (u ^ (i + 1)) * PowerSeries.X) * PowerSeries.rescale (u ^ (i + 1)) G =
        PowerSeries.rescale (u ^ (i + 2)) G := by
    have h1 := congrArg (PowerSeries.rescale (u ^ (i + 1))) hG_qdiff
    have hX : PowerSeries.rescale (u ^ (i + 1)) (1 - PowerSeries.X : PowerSeries ℚ) =
        1 - PowerSeries.C (u ^ (i + 1)) * PowerSeries.X := by
      ext k; rcases k with _ | k <;> simp
    rw [map_mul, hX] at h1
    simpa [H, PowerSeries.rescale_rescale, mul_comm u (u ^ (i + 1)), ← pow_succ] using h1
  have hPN_eq (N : ℕ) :
      (∏ i ∈ Finset.range N, g i) * PowerSeries.rescale (u ^ (N + 1)) G = H := by
    induction N with
    | zero => simp [H]
    | succ N ih =>
      have hgN : g N * (1 - PowerSeries.C (u ^ (N + 1)) * PowerSeries.X : PowerSeries ℚ) = 1 :=
        PowerSeries.inv_mul_cancel _ (by simp)
      calc
        (∏ i ∈ Finset.range (N + 1), g i) * PowerSeries.rescale (u ^ (N + 2)) G
          = (∏ i ∈ Finset.range N, g i) * ((g N *
              (1 - PowerSeries.C (u ^ (N + 1)) * PowerSeries.X : PowerSeries ℚ)) *
                PowerSeries.rescale (u ^ (N + 1)) G) := by
            rw [Finset.prod_range_succ, mul_assoc (g N), hG_step N, mul_assoc]
        _ = (∏ i ∈ Finset.range N, g i) * PowerSeries.rescale (u ^ (N + 1)) G := by
            rw [hgN, one_mul]
        _ = H := ih
  have hG_nonneg : ∀ r k, 0 ≤ PowerSeries.coeff k (PowerSeries.rescale (u ^ r) G) := fun r k ↦ by
    rw [PowerSeries.coeff_rescale, TauCeti.coeff_qBinomialSeries, TauCeti.qPochhammer_zero_left]
    exact mul_nonneg (pow_nonneg (pow_nonneg hu0 _) _)
      (div_nonneg zero_le_one (qPochhammer_self_pos hu0 hu1 k).le)
  have hH_nonneg : ∀ k, 0 ≤ PowerSeries.coeff k H := by simpa [H] using hG_nonneg 1
  have hPN_le_H (N d : ℕ) :
      PowerSeries.coeff d (∏ i ∈ Finset.range N, g i) ≤ PowerSeries.coeff d H := by
    rw [← hPN_eq N]
    refine coeff_le_coeff_mul_of_nonneg (coeff_nonneg_prod _ g hg_nonneg) (hG_nonneg (N + 1)) ?_ d
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_qBinomialSeries]
  have hH_sub_PN (N d : ℕ) :
      PowerSeries.coeff d H - PowerSeries.coeff d (∏ i ∈ Finset.range N, g i) ≤
        (∑ j ∈ Finset.range d, PowerSeries.coeff j H / TauCeti.qPochhammer u u (d - j)) *
          u ^ (N + 1) := by
    conv_lhs => rw [← hPN_eq N]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self]
    have hG0 : PowerSeries.coeff 0 G = 1 := by simp [G]
    simp only [PowerSeries.coeff_rescale, pow_zero, hG0, mul_one, add_sub_cancel_right]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjd : j < d := Finset.mem_range.mp hj
    have hle1 := hPN_le_H N j
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d - j)
    have hpow_le : (u ^ (N + 1)) ^ (d - j) ≤ u ^ (N + 1) := by
      rw [hk', pow_add, pow_one]
      exact mul_le_of_le_one_left (pow_nonneg hu0 _)
        (pow_le_one₀ (pow_nonneg hu0 _) (pow_le_one₀ hu0 hu1.le))
    have hq_pos := qPochhammer_self_pos hu0 hu1 (d - j)
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul hle1 hpow_le (pow_nonneg (pow_nonneg hu0 _) _) (hH_nonneg j))
      (inv_nonneg.mpr hq_pos.le)
    rw [TauCeti.coeff_qBinomialSeries, TauCeti.qPochhammer_zero_left, div_eq_mul_inv, one_mul,
      div_eq_mul_inv]
    linarith
  rw [HasProd, SummationFilter.unconditional_filter,
    PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  let C : ℚ := ∑ j ∈ Finset.range d, PowerSeries.coeff j H / TauCeti.qPochhammer u u (d - j)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ C * u ^ (N + 1)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).comp (Filter.tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨Finset.range N, fun s hs ↦ ?_⟩
  let M := s.sup id + 1
  have hsM : s ⊆ Finset.range M := fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  have hlow := coeff_prod_le_coeff_prod_of_subset hs g hg_nonneg hg_const d
  have hhigh := coeff_prod_le_coeff_prod_of_subset hsM g hg_nonneg hg_const d
  have htop := hPN_le_H M d
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ ↦
    div_nonneg (hH_nonneg j) (qPochhammer_self_pos hu0 hu1 _).le
  have hCu_nonneg : (0 : ℝ) ≤ ((C * u ^ (N + 1) : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (mul_nonneg hC0 (pow_nonneg hu0 _))
  have hCu_lt : ((C * u ^ (N + 1) : ℚ) : ℝ) < ε := by
    have hdistN := hN N le_rfl
    rw [Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_nonneg hCu_nonneg] at hdistN
    exact hdistN
  have hdiff_nonneg : 0 ≤ PowerSeries.coeff d H - PowerSeries.coeff d (∏ i ∈ s, g i) := by linarith
  have hdiff_le : PowerSeries.coeff d H - PowerSeries.coeff d (∏ i ∈ s, g i) ≤
      C * u ^ (N + 1) := by linarith [hH_sub_PN N d]
  rw [Rat.dist_eq, abs_sub_comm, ← Rat.cast_sub, abs_of_nonneg (Rat.cast_nonneg.mpr hdiff_nonneg)]
  exact lt_of_le_of_lt (Rat.cast_le.mpr hdiff_le) hCu_lt

/-- Infinite product formula for `PowerSeries.rescale u (TauCeti.qBinomialSeries u 0)` when
$0 \le u < 1$ in $\mathbb{Q}$. -/
theorem rescale_qBinomialSeries_zero_eq_tprod {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    PowerSeries.rescale u (TauCeti.qBinomialSeries u 0) =
      ∏' i : ℕ, (1 - PowerSeries.C (u ^ (i + 1)) * PowerSeries.X : PowerSeries ℚ)⁻¹ :=
  (hasProd_rescale_qBinomialSeries_zero hu0 hu1).tprod_eq.symm

/-- **Euler $q$-series product convergence (`HasProd`) for finite-field nilpotent matrices.** -/
theorem hasProd_card_isNilpotent_div_card_GL (F : Type*) [Field F] [Fintype F] :
    HasProd (fun i : ℕ ↦
        (1 - PowerSeries.C ((Fintype.card F : ℚ)⁻¹ ^ (i + 1)) * PowerSeries.X :
          PowerSeries ℚ)⁻¹)
      (PowerSeries.mk fun n ↦
        (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) /
          Nat.card (GL (Fin n) F)) := by
  have hq_gt : (1 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [powerSeries_card_isNilpotent_div_card_GL F]
  exact hasProd_rescale_qBinomialSeries_zero
    (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hq_gt)

/-- **Euler $q$-series infinite product identity (Andrews Eq. 2.2.5).** Over any finite field $F$,
$\sum_{n=0}^\infty \frac{|\mathrm{Nilp}_n(F)|}{|\mathrm{GL}_n(F)|} X^n =
\prod_{i=0}^\infty (1 - |F|^{-(i+1)} X)^{-1}$. -/
theorem powerSeries_card_isNilpotent_div_card_GL_eq_tprod (F : Type*) [Field F] [Fintype F] :
    PowerSeries.mk (fun n ↦
        (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) /
          Nat.card (GL (Fin n) F)) =
      ∏' i : ℕ, (1 - PowerSeries.C ((Fintype.card F : ℚ)⁻¹ ^ (i + 1)) * PowerSeries.X :
        PowerSeries ℚ)⁻¹ :=
  (hasProd_card_isNilpotent_div_card_GL F).tprod_eq.symm

private lemma continuous_subst_mvX {k : ℕ} (j : Fin k) :
    Continuous (fun f : PowerSeries ℚ ↦
      PowerSeries.subst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) f) := by
  refine continuous_pi fun e ↦ ?_
  have hcoeff : (fun f : PowerSeries ℚ ↦
      MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X j) f)) =
      fun f : PowerSeries ℚ ↦
        if e = Finsupp.single j (e j) then PowerSeries.coeff (e j) f else 0 :=
    funext fun f ↦ PowerSeries.coeff_subst_single j f e
  change Continuous fun f : PowerSeries ℚ ↦
    MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X j) f)
  rw [hcoeff]
  by_cases he : e = Finsupp.single j (e j)
  · rw [show (fun f : PowerSeries ℚ ↦
        if e = Finsupp.single j (e j) then PowerSeries.coeff (e j) f else 0) =
        fun f ↦ PowerSeries.coeff (e j) f from funext fun _ ↦ ite_eq_left he]
    exact PowerSeries.WithPiTopology.continuous_coeff ℚ (e j)
  · rw [show (fun f : PowerSeries ℚ ↦
        if e = Finsupp.single j (e j) then PowerSeries.coeff (e j) f else 0) =
        fun _ ↦ 0 from funext fun _ ↦ ite_eq_right he]
    exact continuous_const

private lemma coeff_prod_subst_mvX {k : ℕ} (A : PowerSeries ℚ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j) A) =
      ∏ j : Fin k, PowerSeries.coeff (e j) A := by
  rw [MvPowerSeries.coeff_prod]
  let l₀ : Fin k →₀ (Fin k →₀ ℕ) := ∑ j : Fin k, Finsupp.single j (Finsupp.single j (e j))
  have hl₀_apply (j : Fin k) : l₀ j = Finsupp.single j (e j) := by
    dsimp only [l₀]
    rw [sum_apply, Finset.sum_eq_single j]
    · exact Finsupp.single_eq_same
    · intro i _ hij; exact Finsupp.single_eq_of_ne hij.symm
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hl₀_mem : l₀ ∈ Finset.univ.finsuppAntidiag e := by
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨by simp_rw [hl₀_apply]; exact Finsupp.univ_sum_single e, Finset.subset_univ _⟩
  rw [Finset.sum_eq_single l₀]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_subst_single, hl₀_apply j, Finsupp.single_eq_same, ite_eq_left rfl]
  · intro l hl hne; by_contra hprod; apply hne
    have hsum : ∑ j : Fin k, l j = e := (Finset.mem_finsuppAntidiag.mp hl).1
    have hsingle : ∀ j : Fin k, l j = Finsupp.single j ((l j) j) := fun j ↦ by
      by_contra hnot; apply hprod
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [PowerSeries.coeff_subst_single, ite_eq_right hnot]
    ext1 j
    have heval : (∑ i : Fin k, l i) j = e j := congrArg (fun f : Fin k →₀ ℕ ↦ f j) hsum
    rw [sum_apply, Finset.sum_eq_single j] at heval
    · rw [hsingle j, hl₀_apply j, ← heval]
    · intro i _ hij; rw [hsingle i, Finsupp.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro habs; exact absurd hl₀_mem habs

private lemma subst_mvX_inv_one_sub {k : ℕ} (j : Fin k) (c : ℚ) :
    PowerSeries.subst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ)
        ((1 - PowerSeries.C c * PowerSeries.X : PowerSeries ℚ)⁻¹) =
      (1 - MvPowerSeries.C c * MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ)⁻¹ := by
  have hcc : MvPowerSeries.constantCoeff
      (1 - MvPowerSeries.C c * MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) = 1 := by simp
  refine (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hcc]; exact one_ne_zero)).mpr ?_
  have ha : PowerSeries.HasSubst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) :=
    PowerSeries.HasSubst.X j
  have hsub := congrArg (PowerSeries.subst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ))
    (PowerSeries.inv_mul_cancel (1 - PowerSeries.C c * PowerSeries.X : PowerSeries ℚ) (by simp))
  rw [PowerSeries.subst_mul ha, ← PowerSeries.coe_substAlgHom ha, map_sub, map_one, map_mul,
    PowerSeries.coe_substAlgHom ha, PowerSeries.subst_C, PowerSeries.subst_X ha] at hsub
  simpa using hsub

/-- **Multivariate generating series for $k$-step block-lower-triangular matrices.** The
multivariate series whose $X_0^{e(0)} \cdots X_{k-1}^{e(k-1)}$ coefficient is the ratio of
nilpotent to invertible block-lower-triangular matrices of block sizes `e : Fin k →₀ ℕ` equals
the product of the $k$ univariate Euler series in `MvPowerSeries (Fin k) ℚ`. -/
theorem mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_subst (k : ℕ) (F : Type*)
    [Field F] [Finite F] :
    ((fun e : Fin k →₀ ℕ ↦
        (Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) F //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf e) ∧ IsNilpotent M} : ℚ) /
          Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) F //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf e) ∧ IsUnit M}) :
        MvPowerSeries (Fin k) ℚ) =
      ∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j)
        (PowerSeries.mk fun n ↦
          (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) /
            Nat.card (GL (Fin n) F)) := by
  ext e
  change _ = MvPowerSeries.coeff e
    (∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j)
      (PowerSeries.mk fun n ↦
        (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) /
          Nat.card (GL (Fin n) F)))
  rw [coeff_prod_subst_mvX]; simp only [PowerSeries.coeff_mk]
  exact natCard_blockLowerTriangular_isNilpotent_div_isUnit (F := F) e

/-- Each coordinate Euler factor converges unconditionally in `MvPowerSeries.WithPiTopology`
to the substituted univariate generating series. -/
theorem hasProd_mvPowerSeries_inv_one_sub_C_mul_X {k : ℕ} (j : Fin k) (F : Type*)
    [Field F] [Fintype F] :
    HasProd (fun i : ℕ ↦
        (1 - MvPowerSeries.C ((Fintype.card F : ℚ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
          MvPowerSeries (Fin k) ℚ)⁻¹)
      (PowerSeries.subst (MvPowerSeries.X j)
        (PowerSeries.mk fun n ↦
          (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) /
            Nat.card (GL (Fin n) F))) := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) :=
    PowerSeries.HasSubst.X j
  let φ : PowerSeries ℚ →+* MvPowerSeries (Fin k) ℚ := (PowerSeries.substAlgHom ha).toRingHom
  have hcont : Continuous φ := by
    simpa [φ, PowerSeries.coe_substAlgHom ha] using continuous_subst_mvX j
  have hp := (hasProd_card_isNilpotent_div_card_GL F).map φ hcont
  simpa [Function.comp_def, φ, PowerSeries.coe_substAlgHom ha, subst_mvX_inv_one_sub] using hp

/-- **Multivariate Euler $q$-product identity for $k$-step block-lower-triangular matrices.** Over
any finite field $F$ with $q = |F|$, the multivariate generating series of nilpotent-to-invertible
block-lower-triangular matrix ratios equals
$\prod_{j=0}^{k-1} \prod_{i=0}^\infty (1 - q^{-(i+1)} X_j)^{-1}$ in
`MvPowerSeries.WithPiTopology`. -/
theorem mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_tprod (k : ℕ) (F : Type*)
    [Field F] [Fintype F] :
    ((fun e : Fin k →₀ ℕ ↦
        (Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) F //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf e) ∧ IsNilpotent M} : ℚ) /
          Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) F //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf e) ∧ IsUnit M}) :
        MvPowerSeries (Fin k) ℚ) =
      ∏ j : Fin k, ∏' i : ℕ,
        (1 - MvPowerSeries.C ((Fintype.card F : ℚ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
          MvPowerSeries (Fin k) ℚ)⁻¹ := by
  rw [mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_subst]
  congr 1; funext j
  exact (hasProd_mvPowerSeries_inv_one_sub_C_mul_X j F).tprod_eq.symm

end EulerQSeries

/-! ### 4. Concrete `ZMod 2` and `Fin 2` Witnesses -/

section Witnesses

private lemma card_GL_fin_one_zmod_two : Nat.card (GL (Fin 1) (ZMod 2)) = 1 := by
  rw [Matrix.card_GL_field, ZMod.card]; norm_num [Fin.prod_univ_one]

private lemma card_GL_fin_two_zmod_two : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [Matrix.card_GL_field, ZMod.card]; norm_num [Fin.prod_univ_two]

/-- Over `ZMod 2`, there are exactly `4` nilpotent `2 × 2` matrices (`2 ^ (2 ^ 2 - 2) = 4`). -/
theorem natCard_isNilpotent_field_two_zmod_two :
    Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // IsNilpotent M} = 4 := by
  rw [natCard_isNilpotent_field, ZMod.card]; norm_num

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) (ZMod 2)`: `single 0 1 1` is nonzero and
nilpotent, while `1` is not nilpotent. -/
theorem exists_isNilpotent_and_not_isNilpotent_fin_two_zmod_two :
    (∃ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M ≠ 0 ∧ IsNilpotent M) ∧
      ¬ IsNilpotent (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine ⟨⟨Matrix.single 0 1 1, ?_, ⟨2, ?_⟩⟩, not_isNilpotent_one⟩
  · intro h; have h01 := congrFun (congrFun h 0) 1; simp at h01
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]

/-- Block-lower-triangular `ZMod 2` witness with block sizes `(2, 1)`: `16` nilpotent matrices,
`24` invertible matrices, and ratio `2 / 3`. -/
theorem natCard_blockLowerTriangular_zmod_two_two_one :
    let dims : Fin 2 → ℕ := fun j ↦ if j = 0 then 2 else 1
    Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
        M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} = 16 ∧
      Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
          M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} = 24 ∧
      (Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} : ℚ) /
          Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} = 2 / 3 := by
  intro dims
  have hd0 : dims 0 = 2 := rfl
  have hd1 : dims 1 = 1 := rfl
  have hnil : Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
      M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} = 16 := by
    rw [natCard_blockLowerTriangular_isNilpotent, ZMod.card, Fin.prod_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, hd0, hd1]
    norm_num
  have hunit : Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
      M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} = 24 := by
    rw [natCard_blockLowerTriangular_isUnit, ZMod.card, Fin.prod_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, hd0, hd1, card_GL_fin_two_zmod_two,
      card_GL_fin_one_zmod_two]
    norm_num
  refine ⟨hnil, hunit, ?_⟩
  rw [hnil, hunit]; norm_num

/-- Block-lower-triangular `ZMod 2` witness with block sizes `(2, 2)`: `256` nilpotent matrices,
`576` invertible matrices, and ratio `4 / 9 = (2 / 3) * (2 / 3)`. -/
theorem natCard_blockLowerTriangular_zmod_two_two_two :
    let dims : Fin 2 → ℕ := fun _ ↦ 2
    Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
        M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} = 256 ∧
      Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
          M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} = 576 ∧
      (Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} : ℚ) /
          Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
            M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} = 4 / 9 := by
  intro dims
  have hnil : Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
      M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsNilpotent M} = 256 := by
    rw [natCard_blockLowerTriangular_isNilpotent, ZMod.card, Fin.prod_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [dims]
  have hunit : Nat.card {M : Matrix (Fin (∑ j, dims j)) (Fin (∑ j, dims j)) (ZMod 2) //
      M.BlockTriangular (OrderDual.toDual ∘ blockOf dims) ∧ IsUnit M} = 576 := by
    rw [natCard_blockLowerTriangular_isUnit, ZMod.card, Fin.prod_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [dims]
    rw [card_GL_fin_two_zmod_two]; norm_num
  refine ⟨hnil, hunit, ?_⟩
  rw [hnil, hunit]; norm_num

end Witnesses

end Matrix
