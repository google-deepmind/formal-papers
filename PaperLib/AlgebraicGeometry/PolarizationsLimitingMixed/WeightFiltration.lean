module

public import PaperLib.LinearAlgebra.HodgeStructure.MonodromyWeight
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

import TauCeti.LinearAlgebra.BilinearForm.QuotientDual

/-!
# Monodromy Weight Filtration of a Nilpotent Endomorphism

Given a nilpotent endomorphism `N` of a module `V` and an integer center weight `w : ℤ`, Deligne's
monodromy weight filtration `M_k(N, w)` is the unique increasing, separated, exhaustive filtration
`W` satisfying `N(W_k) ⊆ W_{k - 2}` such that `N ^ r` induces Hard Lefschetz isomorphisms
`Gr^W_{w + r} V ≃ Gr^W_{w - r} V` for all `r : ℕ`.

This module develops the explicit kernel-image lattice formula
`Module.End.monodromyWeightFiltration` over arbitrary semirings, bridges it onto the foundational
predicate `LinearMap.IsMonodromyWeightFiltration` and graded quotients `LinearMap.filtrationGraded`
from `PaperLib.LinearAlgebra.HodgeStructure.MonodromyWeight`, proves ring-level equality
`M_•(N, w) = LinearMap.monodromyWeightFiltration N hN w` (hence existence and uniqueness of the
kernel-image filtration over arbitrary rings without field or finite-dimensionality hypotheses),
evaluates `M(N, w)` in any `Module.End.JordanChainBasis`, and derives functoriality, flat scalar
extension `S ⊗_R M_k(N, w) = M_k(1 ⊗ N, w)`, and orthogonal self-duality
`B.orthogonal (M_k(N, w)) = M_{2w - 1 - k}(N, w)` for infinitesimal isometries.

## Main declarations

* `Module.End.monodromyWeightFiltration`: kernel-image monodromy weight filtration `M_k(N, w)`.
* `Module.End.weightFiltrationGradedMap`, `Module.End.weightFiltrationGradedPow`,
  `Module.End.lefschetzGradedMap`, `Module.End.lefschetzGradedMap_eq_monodromyGradedMap`:
  induced `N ^ r` shift maps on `LinearMap.filtrationGraded W k` (`TauCeti.Hodge.weightGradedRat`
  over `ℚ`) and bridge to `LinearMap.monodromyGradedMap`.
* `LinearMap.IsMonodromyWeightFiltration.eq_kernelImage_monodromyWeightFiltration`,
  `Module.End.monodromyWeightFiltration_eq_linearMap`,
  `Module.End.isMonodromyWeightFiltration_monodromyWeightFiltration`,
  `Module.End.isMonodromyWeightFiltration_iff_eq`: ring-level bridge and equivalence between the
  explicit kernel-image formula `M(N, w)` and `LinearMap.IsMonodromyWeightFiltration`.
* `Module.End.isMonodromyWeightFiltration_zero`: ring-level zero-monodromy filtration.
* `Module.End.JordanChainBasis.monodromyWeightFiltrationBasis`,
  `Module.End.JordanChainBasis.lefschetzGradedEquiv`,
  `Module.End.JordanChainBasis.isMonodromyWeightFiltration_of_bddAbove`: Jordan-chain bases,
  unconditional Hard Lefschetz equivalence, and bounded-chain evaluation.
* `Module.End.baseChange_monodromyWeightFiltration`,
  `Module.End.bilinForm_eq_zero_of_mem_monodromyWeightFiltration`,
  `Module.End.orthogonal_monodromyWeightFiltration_eq`: flat base change and self-duality.

## References

* Mohammad Reza Rahmati, *On the mixed Hodge structure associated to hypersurface
  singularities*, arXiv:1403.1553 (2014) (source licensed under CC BY 4.0).
-/
public section
open scoped TensorProduct
namespace Module.End

/-! ### 1. Explicit kernel-image monodromy weight filtration -/
section Semiring
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
/-- The explicit kernel-image monodromy weight filtration of `N` centered at weight `w`:
`M_k(N, w) = ⨆ (p : ℕ × ℕ) (_ : (p.1 : ℤ) - (p.2 : ℤ) ≤ k - w),
  LinearMap.ker (N ^ (p.1 + 1)) ⊓ LinearMap.range (N ^ p.2)`. -/
def monodromyWeightFiltration (N : End R V) (w k : ℤ) : Submodule R V :=
  ⨆ (p : ℕ × ℕ) (_ : (p.1 : ℤ) - (p.2 : ℤ) ≤ k - w),
    LinearMap.ker (N ^ (p.1 + 1)) ⊓ LinearMap.range (N ^ p.2)

/-- Unfolded lattice formula for `Module.End.monodromyWeightFiltration`. -/
theorem monodromyWeightFiltration_def (N : End R V) (w k : ℤ) :
    N.monodromyWeightFiltration w k =
      ⨆ (p : ℕ × ℕ) (_ : (p.1 : ℤ) - (p.2 : ℤ) ≤ k - w),
        LinearMap.ker (N ^ (p.1 + 1)) ⊓ LinearMap.range (N ^ p.2) := by
  rw [monodromyWeightFiltration]

/-- Every summand `ker (N ^ (i + 1)) ⊓ range (N ^ j)` with `i - j ≤ k - w` lies in `M_k(N, w)`. -/
theorem ker_inf_range_le_monodromyWeightFiltration {N : End R V} {w k : ℤ} {i j : ℕ}
    (hij : (i : ℤ) - (j : ℤ) ≤ k - w) :
    LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j) ≤ N.monodromyWeightFiltration w k := by
  rw [monodromyWeightFiltration_def]; exact le_iSup₂_of_le (i, j) hij le_rfl

/-- `M_k(N, w) ≤ U` iff every `ker (N ^ (i + 1)) ⊓ range (N ^ j)` with `i - j ≤ k - w` lies in
`U`. -/
@[grind =] theorem monodromyWeightFiltration_le_iff {N : End R V} {w k : ℤ} {U : Submodule R V} :
    N.monodromyWeightFiltration w k ≤ U ↔
      ∀ i j : ℕ, (i : ℤ) - (j : ℤ) ≤ k - w →
        LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j) ≤ U := by
  rw [monodromyWeightFiltration_def, iSup₂_le_iff, Prod.forall]

/-- The explicit monodromy weight filtration is monotone in `k`. -/
theorem monodromyWeightFiltration_mono (N : End R V) (w : ℤ) :
    Monotone (N.monodromyWeightFiltration w) := fun _ _ _ ↦
  monodromyWeightFiltration_le_iff.2 fun _ _ hij ↦
    ker_inf_range_le_monodromyWeightFiltration (by omega)

/-- Shifting both `w` and `k` by `c` leaves `monodromyWeightFiltration` unchanged. -/
@[simp] theorem monodromyWeightFiltration_add_shift (N : End R V) (w k c : ℤ) :
    N.monodromyWeightFiltration (w + c) (k + c) = N.monodromyWeightFiltration w k := by
  apply le_antisymm <;> rw [monodromyWeightFiltration_le_iff] <;> intro i j hij <;>
    exact ker_inf_range_le_monodromyWeightFiltration (by omega)

/-- Shifting both `w` and `k` downward by `c` leaves `monodromyWeightFiltration` unchanged. -/
@[simp] theorem monodromyWeightFiltration_sub_shift (N : End R V) (w k c : ℤ) :
    N.monodromyWeightFiltration (w - c) (k - c) = N.monodromyWeightFiltration w k := by
  simpa only [sub_eq_add_neg] using N.monodromyWeightFiltration_add_shift w k (-c)

/-- Applying `N` shifts `monodromyWeightFiltration` downward by `2`. -/
theorem map_monodromyWeightFiltration_le (N : End R V) (w k : ℤ) :
    (N.monodromyWeightFiltration w k).map N ≤ N.monodromyWeightFiltration w (k - 2) := by
  rw [Submodule.map_le_iff_le_comap, monodromyWeightFiltration_le_iff]
  rintro i j hij _ ⟨hx_ker, y, rfl⟩; rw [Submodule.mem_comap]
  rcases i with _ | i'
  · rw [zero_add, pow_one, SetLike.mem_coe, LinearMap.mem_ker] at hx_ker
    rw [hx_ker]; exact zero_mem _
  · refine ker_inf_range_le_monodromyWeightFiltration (i := i') (j := j + 1)
      (by push_cast; omega) ⟨?_, y, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, ← _root_.mul_apply_eq_comp, ← pow_succ]; exact hx_ker
    · rw [pow_succ', _root_.mul_apply_eq_comp]

/-- Applying `N ^ r` shifts `monodromyWeightFiltration` downward by `2 * r`. -/
theorem map_pow_monodromyWeightFiltration_le (N : End R V) (w k : ℤ) (r : ℕ) :
    (N.monodromyWeightFiltration w k).map (N ^ r) ≤
      N.monodromyWeightFiltration w (k - 2 * (r : ℤ)) := by
  induction r generalizing k with
  | zero => rw [pow_zero, one_eq_id, Submodule.map_id]; simp
  | succ r ih =>
      rw [pow_succ', mul_eq_comp, Submodule.map_comp]
      exact (Submodule.map_mono (ih k)).trans ((N.map_monodromyWeightFiltration_le w _).trans
        (N.monodromyWeightFiltration_mono w (by omega)))

/-- For `w ≤ k`, the monodromy weight filtration of `0` centered at `w` is `⊤`. -/
@[simp] theorem monodromyWeightFiltration_zero_of_le {w k : ℤ} (h : w ≤ k) :
    (0 : End R V).monodromyWeightFiltration w k = ⊤ := by
  rw [eq_top_iff]
  refine le_trans ?_ (ker_inf_range_le_monodromyWeightFiltration (N := (0 : End R V))
    (i := 0) (j := 0) (by omega))
  rw [zero_add, pow_one, LinearMap.ker_zero, pow_zero, one_eq_id, LinearMap.range_id, top_inf_eq]

/-- For `k < w`, the monodromy weight filtration of `0` centered at `w` is `⊥`. -/
@[simp] theorem monodromyWeightFiltration_zero_of_lt {w k : ℤ} (h : k < w) :
    (0 : End R V).monodromyWeightFiltration w k = ⊥ := by
  rw [← le_bot_iff, monodromyWeightFiltration_le_iff]; intro i j hij
  rcases j with _ | j'
  · omega
  · rw [zero_pow (Nat.succ_ne_zero j'), LinearMap.range_zero, inf_bot_eq]

/-- If `N ^ m = 0`, then `M_k(N, w) = ⊥` for all `k ≤ w - m`. -/
theorem monodromyWeightFiltration_eq_bot_of_pow_eq_zero {N : End R V} {m : ℕ} (hN : N ^ m = 0)
    {w k : ℤ} (hk : k ≤ w - m) : N.monodromyWeightFiltration w k = ⊥ := by
  rw [← le_bot_iff, monodromyWeightFiltration_le_iff]; intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
  rw [pow_add N m d, hN, zero_mul, LinearMap.range_zero, inf_bot_eq]

/-- If `N ^ m = 0`, then `M_k(N, w) = ⊤` for all `w + m - 1 ≤ k`. -/
theorem monodromyWeightFiltration_eq_top_of_pow_eq_zero {N : End R V} {m : ℕ} (hN : N ^ m = 0)
    {w k : ℤ} (hk : w + m - 1 ≤ k) : N.monodromyWeightFiltration w k = ⊤ := by
  rcases m with _ | m'
  · rw [eq_top_iff]; intro x _
    have hx : x = 0 := by
      simpa only [pow_zero, one_apply_eq_self, LinearMap.zero_apply] using
        LinearMap.congr_fun hN x
    rw [hx]; exact zero_mem _
  · rw [eq_top_iff]
    refine le_trans ?_ (ker_inf_range_le_monodromyWeightFiltration (N := N) (i := m') (j := 0)
      (by push_cast at hk ⊢; omega))
    rw [hN, LinearMap.ker_zero, pow_zero, one_eq_id, LinearMap.range_id, top_inf_eq]

/-- Separatedness of `monodromyWeightFiltration` for a nilpotent endomorphism. -/
theorem exists_monodromyWeightFiltration_eq_bot {N : End R V} (hN : IsNilpotent N) (w : ℤ) :
    ∃ k, N.monodromyWeightFiltration w k = ⊥ :=
  let ⟨m, hm⟩ := hN; ⟨w - m, monodromyWeightFiltration_eq_bot_of_pow_eq_zero hm le_rfl⟩

/-- Exhaustiveness of `monodromyWeightFiltration` for a nilpotent endomorphism. -/
theorem exists_monodromyWeightFiltration_eq_top {N : End R V} (hN : IsNilpotent N) (w : ℤ) :
    ∃ k, N.monodromyWeightFiltration w k = ⊤ :=
  let ⟨m, hm⟩ := hN; ⟨w + m - 1, monodromyWeightFiltration_eq_top_of_pow_eq_zero hm le_rfl⟩
end Semiring

/-! ### 2. Functoriality and equivariance -/
section Functoriality
variable {R V V' : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid V'] [Module R V']
private lemma comp_pow_of_comm {N : End R V} {N' : End R V'} (f : V →ₗ[R] V')
    (hcomm : f ∘ₗ N = N' ∘ₗ f) (n : ℕ) : f ∘ₗ (N ^ n) = (N' ^ n) ∘ₗ f := by
  induction n with
  | zero => simp [one_eq_id]
  | succ n ih =>
      rw [pow_succ, pow_succ, mul_eq_comp, mul_eq_comp, ← LinearMap.comp_assoc, ih,
        LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc]

/-- Any `R`-linear map intertwining `N` and `N'` carries `M_k(N, w)` into `M_k(N', w)`. -/
theorem map_monodromyWeightFiltration_le_of_comm {N : End R V} {N' : End R V'} (f : V →ₗ[R] V')
    (hcomm : f ∘ₗ N = N' ∘ₗ f) (w k : ℤ) :
    (N.monodromyWeightFiltration w k).map f ≤ N'.monodromyWeightFiltration w k := by
  rw [Submodule.map_le_iff_le_comap, monodromyWeightFiltration_le_iff]
  rintro i j hij _ ⟨hx_ker, y, rfl⟩; rw [Submodule.mem_comap]
  refine ker_inf_range_le_monodromyWeightFiltration hij ⟨?_, f y, ?_⟩
  · have hc := LinearMap.congr_fun (comp_pow_of_comm f hcomm (i + 1)) ((N ^ j) y)
    simp only [LinearMap.comp_apply] at hc
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hc, LinearMap.mem_ker.1 hx_ker, map_zero]
  · simpa only [LinearMap.comp_apply] using
      (LinearMap.congr_fun (comp_pow_of_comm f hcomm j) y).symm

/-- An `R`-linear equivalence intertwining `N` and `N'` identifies `M_k(N, w)` with `M_k(N', w)`. -/
theorem map_monodromyWeightFiltration_equiv {N : End R V} {N' : End R V'} (e : V ≃ₗ[R] V')
    (hcomm : e.toLinearMap ∘ₗ N = N' ∘ₗ e.toLinearMap) (w k : ℤ) :
    (N.monodromyWeightFiltration w k).map e.toLinearMap = N'.monodromyWeightFiltration w k := by
  refine le_antisymm (map_monodromyWeightFiltration_le_of_comm e.toLinearMap hcomm w k) ?_
  have hsymm : e.symm.toLinearMap ∘ₗ N' = N ∘ₗ e.symm.toLinearMap := by
    ext x; apply e.injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply] using
      (LinearMap.congr_fun hcomm (e.symm x)).symm
  exact fun y hy ↦ ⟨e.symm y,
    map_monodromyWeightFiltration_le_of_comm e.symm.toLinearMap hsymm w k ⟨y, hy, rfl⟩, by simp⟩
end Functoriality
section CommSemiringFunctoriality
variable {R V V' : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid V'] [Module R V']

/-- Conjugating an endomorphism `N` by `e` maps `M_k(N, w)` by `e`. -/
@[simp] theorem monodromyWeightFiltration_conj_equiv (e : V ≃ₗ[R] V') (N : End R V) (w k : ℤ) :
    (e.conj N).monodromyWeightFiltration w k =
      (N.monodromyWeightFiltration w k).map e.toLinearMap := by
  symm; apply map_monodromyWeightFiltration_equiv e; ext x; simp [LinearEquiv.conj_apply]
end CommSemiringFunctoriality
section FlatBaseChange
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
private lemma ker_inf_range_pow_eq_map (N : End R V) (i j : ℕ) :
    LinearMap.ker (N ^ (i + 1)) ⊓ LinearMap.range (N ^ j) =
      (LinearMap.ker (N ^ (i + j + 1))).map (N ^ j) := by
  ext x; constructor
  · rintro ⟨hx, y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, show i + j + 1 = i + 1 + j by omega,
      pow_add, _root_.mul_apply_eq_comp]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, ← _root_.mul_apply_eq_comp, ← pow_add,
      show i + 1 + j = i + j + 1 by omega]; exact hy, y, rfl⟩

private lemma baseChange_pow_end (S : Type*) [CommRing S] [Algebra R S] (N : End R V) (n : ℕ) :
    LinearMap.baseChange S (N ^ n) = (LinearMap.baseChange S N : End S (S ⊗[R] V)) ^ n := by
  induction n with
  | zero => ext t; simp [one_eq_id]
  | succ n ih =>
      rw [pow_succ, pow_succ, mul_eq_comp, mul_eq_comp, LinearMap.baseChange_comp, ih]

private lemma baseChange_ker_flat (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
    (f : End R V) :
    (LinearMap.ker f).baseChange S = LinearMap.ker (LinearMap.baseChange S f) := by
  have hex := Module.Flat.lTensor_exact S f.exact_subtype_ker_map
  ext t; constructor
  · rintro ⟨u, rfl⟩; exact (hex _).2 ⟨u, rfl⟩
  · intro ht; obtain ⟨u, hu⟩ := (hex t).1 ht; exact ⟨u, hu⟩

private lemma baseChange_map_end (S : Type*) [CommRing S] [Algebra R S]
    (U : Submodule R V) (f : End R V) :
    (U.map f).baseChange S = (U.baseChange S).map (LinearMap.baseChange S f) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1; ext t; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨1 ⊗ₜ[R] y, ⟨y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨f y, ⟨y, hy, rfl⟩, by simp⟩

/-- **Flat scalar extension of the monodromy weight filtration**: for any flat commutative
`R`-algebra `S`, `(N.monodromyWeightFiltration w k).baseChange S` is `M_k` of `N.baseChange S`. -/
@[simp] theorem baseChange_monodromyWeightFiltration (S : Type*) [CommRing S] [Algebra R S]
    [Module.Flat R S] (N : End R V) (w k : ℤ) :
    (N.monodromyWeightFiltration w k).baseChange S =
      monodromyWeightFiltration (LinearMap.baseChange S N) w k := by
  simp only [monodromyWeightFiltration_def, Submodule.baseChange_iSup, ker_inf_range_pow_eq_map,
    baseChange_map_end, baseChange_ker_flat, baseChange_pow_end]
end FlatBaseChange

/-! ### 3. Induced shift maps on `LinearMap.filtrationGraded` -/
section Ring
universe u v
variable {R : Type u} {V : Type v} [Ring R] [AddCommGroup V] [Module R V]

/-- The `R`-linear map `Gr^W_k V →ₗ[R] Gr^W_l V` induced by `N ^ r` whenever `N ^ r` maps `W k`
into `W l` and `W (k - 1)` into `W (l - 1)`. -/
def weightFiltrationGradedMap (N : End R V) (W : ℤ → Submodule R V) (r : ℕ) (k l : ℤ)
    (hkl : (W k).map (N ^ r) ≤ W l) (hkl' : (W (k - 1)).map (N ^ r) ≤ W (l - 1)) :
    LinearMap.filtrationGraded W k →ₗ[R] LinearMap.filtrationGraded W l :=
  Submodule.mapQ ((W (k - 1)).submoduleOf (W k)) ((W (l - 1)).submoduleOf (W l))
    ((N ^ r).restrict fun _ hx ↦ Submodule.map_le_iff_le_comap.1 hkl hx)
    fun _ hx ↦ Submodule.map_le_iff_le_comap.1 hkl' hx

/-- Unfolded quotient-map definition of `weightFiltrationGradedMap`. -/
theorem weightFiltrationGradedMap_def (N : End R V) (W : ℤ → Submodule R V) (r : ℕ) (k l : ℤ)
    (hkl : (W k).map (N ^ r) ≤ W l) (hkl' : (W (k - 1)).map (N ^ r) ≤ W (l - 1)) :
    weightFiltrationGradedMap N W r k l hkl hkl' =
      Submodule.mapQ ((W (k - 1)).submoduleOf (W k)) ((W (l - 1)).submoduleOf (W l))
        ((N ^ r).restrict fun _ hx ↦ Submodule.map_le_iff_le_comap.1 hkl hx)
        (fun _ hx ↦ Submodule.map_le_iff_le_comap.1 hkl' hx) := by rw [weightFiltrationGradedMap]

/-- Evaluation of `weightFiltrationGradedMap` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp] theorem weightFiltrationGradedMap_mk (N : End R V) (W : ℤ → Submodule R V) (r : ℕ) (k l : ℤ)
    (hkl : (W k).map (N ^ r) ≤ W l) (hkl' : (W (k - 1)).map (N ^ r) ≤ W (l - 1)) (x : W k) :
    weightFiltrationGradedMap N W r k l hkl hkl' (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ r) x, Submodule.map_le_iff_le_comap.1 hkl x.property⟩ := by
  rw [weightFiltrationGradedMap_def]; rfl

/-- At exponent `0`, `weightFiltrationGradedMap` on `Gr^W_k V` is the identity map. -/
@[simp] theorem weightFiltrationGradedMap_zero (N : End R V) (W : ℤ → Submodule R V) (k : ℤ)
    (hkk : (W k).map (N ^ 0) ≤ W k) (hkk' : (W (k - 1)).map (N ^ 0) ≤ W (k - 1)) :
    weightFiltrationGradedMap N W 0 k k hkk hkk' = LinearMap.id := by
  apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp

/-- Composition law for `weightFiltrationGradedMap` under addition of exponents `r₁ + r₂`. -/
theorem weightFiltrationGradedMap_add (N : End R V) (W : ℤ → Submodule R V) (r₁ r₂ : ℕ)
    (k m l : ℤ) (hkm : (W k).map (N ^ r₂) ≤ W m) (hkm' : (W (k - 1)).map (N ^ r₂) ≤ W (m - 1))
    (hml : (W m).map (N ^ r₁) ≤ W l) (hml' : (W (m - 1)).map (N ^ r₁) ≤ W (l - 1))
    (hkl : (W k).map (N ^ (r₁ + r₂)) ≤ W l) (hkl' : (W (k - 1)).map (N ^ (r₁ + r₂)) ≤ W (l - 1)) :
    weightFiltrationGradedMap N W (r₁ + r₂) k l hkl hkl' =
      weightFiltrationGradedMap N W r₁ m l hml hml' ∘ₗ
        weightFiltrationGradedMap N W r₂ k m hkm hkm' := by
  apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [weightFiltrationGradedMap_mk, LinearMap.comp_apply, pow_add, _root_.mul_apply_eq_comp]

/-- Iterating `N(W_k) ⊆ W_{k - 2}` shows `N ^ r (W_k) ⊆ W_l` whenever `k - 2r = l`. -/
theorem map_pow_le_of_map_sub_two_le {N : End R V} {W : ℤ → Submodule R V}
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (r : ℕ) {k l : ℤ} (hkl : k - 2 * (r : ℤ) = l) :
    (W k).map (N ^ r) ≤ W l := by
  subst hkl
  induction r generalizing k with
  | zero => rw [pow_zero, one_eq_id, Submodule.map_id]; simp
  | succ r ih =>
      rw [pow_succ', mul_eq_comp, Submodule.map_comp]
      refine (Submodule.map_mono ih).trans ((hN _).trans ?_)
      have heq : k - 2 * (r : ℤ) - 2 = k - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      exact heq ▸ le_rfl

/-- The induced shift map `Gr^W_k V →ₗ[R] Gr^W_{k - 2r} V` of `N ^ r`. -/
def weightFiltrationGradedPow (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (r : ℕ) (k : ℤ) :
    LinearMap.filtrationGraded W k →ₗ[R] LinearMap.filtrationGraded W (k - 2 * (r : ℤ)) :=
  weightFiltrationGradedMap N W r k (k - 2 * (r : ℤ))
    (map_pow_le_of_map_sub_two_le hN r rfl) (map_pow_le_of_map_sub_two_le hN r (by omega))

/-- Unfolded definition of `weightFiltrationGradedPow` via `weightFiltrationGradedMap`. -/
theorem weightFiltrationGradedPow_def (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (r : ℕ) (k : ℤ) :
    weightFiltrationGradedPow N W hN r k =
      weightFiltrationGradedMap N W r k (k - 2 * (r : ℤ))
        (map_pow_le_of_map_sub_two_le hN r rfl) (map_pow_le_of_map_sub_two_le hN r (by omega)) := by
  rw [weightFiltrationGradedPow]

/-- Evaluation of `weightFiltrationGradedPow` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp] theorem weightFiltrationGradedPow_mk (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (r : ℕ) (k : ℤ) (x : W k) :
    weightFiltrationGradedPow N W hN r k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ r) x,
        Submodule.map_le_iff_le_comap.1 (map_pow_le_of_map_sub_two_le hN r rfl) x.property⟩ := by
  rw [weightFiltrationGradedPow_def, weightFiltrationGradedMap_mk]

/-- The Hard Lefschetz graded map `Gr^W_{w + r} V →ₗ[R] Gr^W_{w - r} V` induced by `N ^ r`. -/
def lefschetzGradedMap (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    LinearMap.filtrationGraded W (w + r) →ₗ[R] LinearMap.filtrationGraded W (w - r) :=
  weightFiltrationGradedMap N W r (w + r) (w - r)
    (map_pow_le_of_map_sub_two_le hN r (by omega)) (map_pow_le_of_map_sub_two_le hN r (by omega))

/-- Unfolded definition of `lefschetzGradedMap` via `weightFiltrationGradedMap`. -/
theorem lefschetzGradedMap_def (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    lefschetzGradedMap N W hN w r =
      weightFiltrationGradedMap N W r (w + r) (w - r)
        (map_pow_le_of_map_sub_two_le hN r (by omega))
        (map_pow_le_of_map_sub_two_le hN r (by omega)) := by rw [lefschetzGradedMap]

/-- Evaluation of `lefschetzGradedMap` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp] theorem lefschetzGradedMap_mk (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) (x : W (w + r)) :
    lefschetzGradedMap N W hN w r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ r) x,
        Submodule.map_le_iff_le_comap.1
          (map_pow_le_of_map_sub_two_le hN r (by omega)) x.property⟩ := by
  rw [lefschetzGradedMap_def, weightFiltrationGradedMap_mk]

/-- `lefschetzGradedMap` coincides with `LinearMap.monodromyGradedMap`. -/
theorem lefschetzGradedMap_eq_monodromyGradedMap (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    lefschetzGradedMap N W hN w r =
      LinearMap.monodromyGradedMap W N (fun k _ hx ↦ hN k ⟨_, hx, rfl⟩) w r := by
  apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [lefschetzGradedMap_mk, LinearMap.monodromyGradedMap_mk]

/-- At `r = 0`, `lefschetzGradedMap` is automatically bijective. -/
theorem bijective_lefschetzGradedMap_zero (N : End R V) (W : ℤ → Submodule R V)
    (hN : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) :
    Function.Bijective (lefschetzGradedMap N W hN w 0) := by
  rw [lefschetzGradedMap_eq_monodromyGradedMap, LinearMap.monodromyGradedMap_zero]
  exact Function.bijective_id

/-! ### 4. Ring-level bridge and equivalence with the kernel-image formula -/

/-- For any monodromy weight filtration `W` centered at `w`, `ker (N ^ (s + 1)) ⊆ W_{w + s}`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.ker_pow_succ_le
    {N : End R V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (s : ℕ) :
    LinearMap.ker (N ^ (s + 1)) ≤ W (w + s) := by
  intro y hy; rw [LinearMap.mem_ker] at hy; obtain ⟨M, hM⟩ := hW.exists_top
  suffices ∀ (n : ℕ) (m : ℤ), (m - (w + s)).toNat ≤ n → y ∈ W m → y ∈ W (w + s) from
    this (M - (w + s)).toNat M le_rfl (hM ▸ Submodule.mem_top)
  intro n; induction n with
  | zero => exact fun m hm hym ↦ hW.monotone (by omega) hym
  | succ n ih =>
      intro m hm hym
      by_cases hle : m ≤ w + s
      · exact hW.monotone hle hym
      · set r : ℕ := (m - w).toNat
        have hr_eq : w + (r : ℤ) = m := by omega
        have hyr : y ∈ W (w + r) := hr_eq.symm ▸ hym
        have hpow : (N ^ r) y = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s + 1 ≤ r by omega)
          rw [hd, add_comm, pow_add, _root_.mul_apply_eq_comp, hy, map_zero]
        have hmk : LinearMap.monodromyGradedMap W N hW.map_mem w r
              (Submodule.Quotient.mk ⟨y, hyr⟩) =
            LinearMap.monodromyGradedMap W N hW.map_mem w r 0 := by
          rw [map_zero, LinearMap.monodromyGradedMap_mk, Submodule.Quotient.mk_eq_zero]
          simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply, hpow,
            zero_mem]
        have hzero := (hW.bijective_graded r).1 hmk
        rw [Submodule.Quotient.mk_eq_zero] at hzero
        exact ih (m - 1) (by omega) (by
          simpa only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
            hr_eq] using hzero)

/-- Every monodromy weight filtration contains `M_k(N, w)` for all `k : ℤ`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.monodromyWeightFiltration_le
    {N : End R V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (k : ℤ) :
    N.monodromyWeightFiltration w k ≤ W k := by
  rw [monodromyWeightFiltration_le_iff]; rintro i j hij _ ⟨hx_ker, y, rfl⟩
  have hy_ker : y ∈ LinearMap.ker (N ^ (i + j + 1)) := by
    rw [LinearMap.mem_ker, show i + j + 1 = (i + 1) + j by omega, pow_add,
      _root_.mul_apply_eq_comp]
    exact hx_ker
  have hxW : (N ^ j) y ∈ W (w + ↑(i + j) - 2 * (j : ℤ)) :=
    map_pow_le_of_map_sub_two_le hW.map_le j rfl ⟨y, hW.ker_pow_succ_le (i + j) hy_ker, rfl⟩
  exact hW.monotone (by push_cast at hxW ⊢; omega) hxW

/-- Every monodromy weight filtration is contained in `M_k(N, w)` for all `k : ℤ`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.le_monodromyWeightFiltration
    {N : End R V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) (k : ℤ) :
    W k ≤ N.monodromyWeightFiltration w k := by
  obtain ⟨m, hm⟩ := hW.isNilpotent; obtain ⟨a, ha⟩ := hW.exists_bot
  have hge : ∀ r : ℕ, W (w + r) ≤ N.monodromyWeightFiltration w (w + r) := by
    suffices ∀ (d r : ℕ), m - d ≤ r → W (w + r) ≤ N.monodromyWeightFiltration w (w + r) from
      fun r ↦ this m r (by omega)
    intro d; induction d with
    | zero =>
        intro r hr; rw [monodromyWeightFiltration_eq_top_of_pow_eq_zero hm (by omega)]; exact le_top
    | succ d ih_r =>
        intro r hr
        by_cases hrm : m - d ≤ r
        · exact ih_r r hrm
        · set S : ℕ := (w - (r : ℤ) - 2 - a).toNat + 1
          suffices ∀ (t s : ℕ), S - t ≤ s → ∀ y ∈ W (w + r),
              (N ^ (r + 1)) y ∈ W (w - r - 2 - s) → y ∈ N.monodromyWeightFiltration w (w + r) by
            intro x hx
            have hx_pow := map_pow_le_of_map_sub_two_le hW.map_le (r + 1) rfl ⟨x, hx, rfl⟩
            exact this S 0 (by omega) x hx
              (hW.monotone (by push_cast at hx_pow ⊢; omega) hx_pow)
          intro t; induction t with
          | zero =>
              intro s hs y _ hy_pow
              have hbot : W (w - r - 2 - s) = ⊥ := le_bot_iff.1 (ha ▸ hW.monotone (by omega))
              rw [hbot, Submodule.mem_bot] at hy_pow
              exact ker_inf_range_le_monodromyWeightFiltration (i := r) (j := 0) (by omega)
                ⟨hy_pow, y, by simp⟩
          | succ t ih_s =>
              intro s hs y hyW hy_pow
              by_cases hst : S - t ≤ s
              · exact ih_s s hst y hyW hy_pow
              · have hidx : w - (r : ℤ) - 2 - (s : ℤ) = w - ↑(r + 2 + s) := by push_cast; omega
                obtain ⟨q, hq⟩ := (hW.bijective_graded (r + 2 + s)).2
                  (Submodule.Quotient.mk ⟨(N ^ (r + 1)) y, hidx ▸ hy_pow⟩)
                obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
                rw [LinearMap.monodromyGradedMap_mk, Submodule.Quotient.eq] at hq
                simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_sub,
                  Submodule.subtype_apply] at hq
                have hzM := ih_r (r + 2 + s) (by omega) z.property
                have hNzM : (N ^ (s + 1)) (z : V) ∈ N.monodromyWeightFiltration w (w + r) :=
                  N.monodromyWeightFiltration_mono w (by push_cast; omega)
                    (N.map_pow_monodromyWeightFiltration_le w (w + ↑(r + 2 + s)) (s + 1)
                      ⟨z, hzM, rfl⟩)
                have hNzW : (N ^ (s + 1)) (z : V) ∈ W (w + r) :=
                  hW.monotone (by push_cast; omega)
                    (map_pow_le_of_map_sub_two_le hW.map_le (s + 1) rfl ⟨z, z.property, rfl⟩)
                have hdiff_pow : (N ^ (r + 1)) (y - (N ^ (s + 1)) z) ∈
                    W (w - r - 2 - ↑(s + 1)) := by
                  have hpow_eq : (N ^ (r + 1)) ((N ^ (s + 1)) (z : V)) =
                      (N ^ (r + 2 + s)) (z : V) := by
                    rw [← _root_.mul_apply_eq_comp, ← pow_add,
                      show r + 1 + (s + 1) = r + 2 + s by omega]
                  rw [map_sub, hpow_eq]
                  have hneg : (N ^ (r + 1)) y - (N ^ (r + 2 + s)) (z : V) ∈
                      W (w - ↑(r + 2 + s) - 1) := by simpa only [neg_sub] using neg_mem hq
                  exact hW.monotone (by push_cast; omega) hneg
                simpa only [sub_add_cancel] using add_mem
                  (ih_s (s + 1) (by omega) _ (sub_mem hyW hNzW) hdiff_pow) hNzM
  have hstep : ∀ l : ℤ, W l ≤ N.monodromyWeightFiltration w l ⊔ W (l - 1) := by
    intro l
    by_cases hwl : w ≤ l
    · exact ((show w + ((l - w).toNat : ℤ) = l by omega) ▸ hge (l - w).toNat).trans le_sup_left
    · set r : ℕ := (w - l).toNat
      have hr : w - (r : ℤ) = l := by omega
      intro x hx
      obtain ⟨q, hq⟩ := (hW.bijective_graded r).2 (Submodule.Quotient.mk ⟨x, hr.symm ▸ hx⟩)
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.monodromyGradedMap_mk, Submodule.Quotient.eq] at hq
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_sub,
        Submodule.subtype_apply] at hq
      have hNzM : (N ^ r) (z : V) ∈ N.monodromyWeightFiltration w l :=
        N.monodromyWeightFiltration_mono w (by omega)
          (N.map_pow_monodromyWeightFiltration_le w (w + r) r ⟨z, hge r z.property, rfl⟩)
      have hneg : x - (N ^ r) (z : V) ∈ W (w - r - 1) := by simpa only [neg_sub] using neg_mem hq
      have hdiff : x - (N ^ r) (z : V) ∈ W (l - 1) := (show w - (r : ℤ) - 1 = l - 1 by omega) ▸ hneg
      simpa only [add_sub_cancel] using
        add_mem (Submodule.mem_sup_left hNzM) (Submodule.mem_sup_right hdiff)
  refine Int.inductionOn' k a (by rw [ha]; exact bot_le) (fun n _ ih ↦ ?_) (fun n hn _ ↦ ?_)
  · refine (hstep (n + 1)).trans (sup_le le_rfl ?_)
    rw [add_sub_cancel_right]; exact ih.trans (N.monodromyWeightFiltration_mono w (by omega))
  · have hbot : W (n - 1) = ⊥ := le_bot_iff.1 (ha ▸ hW.monotone (by omega))
    rw [hbot]; exact bot_le

/-- **Ring-level identification with the kernel-image formula**: any filtration `W` satisfying
Deligne's Hard Lefschetz axioms centered at `w` coincides with `N.monodromyWeightFiltration w`. -/
theorem _root_.LinearMap.IsMonodromyWeightFiltration.eq_kernelImage_monodromyWeightFiltration
    {N : End R V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : LinearMap.IsMonodromyWeightFiltration N w W) : W = N.monodromyWeightFiltration w :=
  funext fun k ↦ le_antisymm (hW.le_monodromyWeightFiltration k) (hW.monodromyWeightFiltration_le k)

/-- **Ring-level bridge**: for any nilpotent `N : End R V` over an arbitrary ring `R`, the explicit
kernel-image filtration `N.monodromyWeightFiltration w` equals
`LinearMap.monodromyWeightFiltration N hN w`. -/
theorem monodromyWeightFiltration_eq_linearMap {N : End R V} (hN : IsNilpotent N) (w : ℤ) :
    N.monodromyWeightFiltration w = LinearMap.monodromyWeightFiltration N hN w :=
  ((LinearMap.isMonodromyWeightFiltration_monodromyWeightFiltration N hN
    w).eq_kernelImage_monodromyWeightFiltration).symm

/-- **Ring-level existence for the kernel-image filtration**: for any nilpotent endomorphism `N` of
any module over an arbitrary ring `R`, `N.monodromyWeightFiltration w` satisfies Deligne's axioms
`LinearMap.IsMonodromyWeightFiltration N w`. -/
theorem isMonodromyWeightFiltration_monodromyWeightFiltration {N : End R V} (hN : IsNilpotent N)
    (w : ℤ) : LinearMap.IsMonodromyWeightFiltration N w (N.monodromyWeightFiltration w) :=
  (monodromyWeightFiltration_eq_linearMap hN w).symm ▸
    LinearMap.isMonodromyWeightFiltration_monodromyWeightFiltration N hN w

/-- Complete ring-level characterization of `LinearMap.IsMonodromyWeightFiltration` via the
explicit kernel-image formula: `W` satisfies `LinearMap.IsMonodromyWeightFiltration N w W` iff `N`
is nilpotent and `W = N.monodromyWeightFiltration w`. -/
theorem isMonodromyWeightFiltration_iff_eq {N : End R V} {w : ℤ} {W : ℤ → Submodule R V} :
    LinearMap.IsMonodromyWeightFiltration N w W ↔
      IsNilpotent N ∧ W = N.monodromyWeightFiltration w :=
  ⟨fun hW ↦ ⟨hW.isNilpotent, hW.eq_kernelImage_monodromyWeightFiltration⟩,
    fun ⟨hN, hEq⟩ ↦ hEq ▸ isMonodromyWeightFiltration_monodromyWeightFiltration hN w⟩

/-- Over any ring `R` and any `R`-module `V`, `M_•(0, w)` is a monodromy weight filtration for
`0 : End R V` centered at `w`. -/
theorem isMonodromyWeightFiltration_zero (w : ℤ) :
    LinearMap.IsMonodromyWeightFiltration (0 : End R V) w
      ((0 : End R V).monodromyWeightFiltration w) :=
  isMonodromyWeightFiltration_monodromyWeightFiltration IsNilpotent.zero w
end Ring

/-! ### 5. Jordan-chain evaluation and existence over a field -/
namespace JordanChainBasis
section Semiring
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {N : End R V} {ι : Type*}
private lemma basis_coord_comp_pow_add (c : N.JordanChainBasis ι) {α : ι} {b k : ℕ}
    (hb : b < c.len α) (hbk : b + k < c.len α) :
    c.basis.coord ⟨α, ⟨b + k, hbk⟩⟩ ∘ₗ N ^ k = c.basis.coord ⟨α, ⟨b, hb⟩⟩ := by
  refine c.basis.ext fun ⟨α', ⟨b', hb'⟩⟩ ↦ ?_
  rw [LinearMap.comp_apply, c.pow_apply_basis k α' ⟨b', hb'⟩]; dsimp only
  split_ifs with h
  · simp only [Basis.coord_apply, Basis.repr_self]
    by_cases heq : α' = α ∧ b' = b
    · rcases heq with ⟨rfl, rfl⟩; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
      · intro hp; have h1 : α' = α := (congrArg Sigma.fst hp).symm; subst h1
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Fin.ext_iff, true_and] at hp
        exact heq ⟨rfl, hp.symm⟩
      · intro hp; have h1 : α' = α := (congrArg Sigma.fst hp).symm; subst h1
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Fin.ext_iff, true_and] at hp
        exact heq ⟨rfl, by omega⟩
  · rw [map_zero, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne]
    intro hp; have h1 : α' = α := (congrArg Sigma.fst hp).symm; subst h1
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Fin.ext_iff, true_and] at hp; omega

/-- In a Jordan-chain basis `c` of `N`, the step `M_k(N, w)` is spanned by the basis vectors
`c.basis ⟨α, b⟩` of weight `w + len α - 1 - 2b ≤ k`. -/
theorem monodromyWeightFiltration_eq_span (c : N.JordanChainBasis ι) (w k : ℤ) :
    N.monodromyWeightFiltration w k =
      Submodule.span R {x | ∃ p : Σ α, Fin (c.len α),
        w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k ∧ c.basis p = x} := by
  apply le_antisymm
  · rw [monodromyWeightFiltration_le_iff]
    rintro i j hij _ ⟨hx_ker, y, rfl⟩
    have hlin := c.basis.linearCombination_repr ((N ^ j) y)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin; rw [← hlin]
    refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rcases p with ⟨α, ⟨b, hb⟩⟩
    have hrepr_ne : c.basis.repr ((N ^ j) y) ⟨α, ⟨b, hb⟩⟩ ≠ 0 := Finsupp.mem_support_iff.1 hp
    have hjb : j ≤ b := by
      by_contra! hbj
      have hz := LinearMap.congr_fun
        (c.basis_coord_comp_pow_eq_zero (p := ⟨α, ⟨b, hb⟩⟩) (k := j) hbj) y
      rw [LinearMap.comp_apply, Basis.coord_apply, LinearMap.zero_apply] at hz; exact hrepr_ne hz
    have hbi : c.len α ≤ b + (i + 1) := by
      by_contra! hlt
      have hz := LinearMap.congr_fun (c.basis_coord_comp_pow_add hb hlt) ((N ^ j) y)
      rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hx_ker, map_zero, Basis.coord_apply] at hz
      exact hrepr_ne hz.symm
    exact ⟨⟨α, ⟨b, hb⟩⟩, by dsimp only; omega, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨α, ⟨b, hb⟩⟩, hw, rfl⟩; dsimp only at hw
    refine ker_inf_range_le_monodromyWeightFiltration (i := c.len α - 1 - b) (j := b)
      (by omega) ⟨?_, c.basis ⟨α, ⟨0, c.len_pos α⟩⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, c.pow_apply_basis _ α ⟨b, hb⟩, dite_eq_right_iff]
      dsimp only; intro hlt; omega
    · have h0b : ((⟨0, c.len_pos α⟩ : Fin (c.len α)) : ℕ) + b < c.len α := by dsimp only; omega
      rw [c.pow_apply_basis b α ⟨0, c.len_pos α⟩, dite_eq_left_of_eq_true (eq_true h0b)]
      exact congrArg c.basis (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp))))

/-- Coordinate characterization of membership in `M_k(N, w)` with respect to `c`. -/
theorem mem_monodromyWeightFiltration_iff (c : N.JordanChainBasis ι) {w k : ℤ} {x : V} :
    x ∈ N.monodromyWeightFiltration w k ↔
      ∀ p : Σ α, Fin (c.len α),
        k < w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) → c.basis.repr x p = 0 := by
  constructor
  · intro hx p hp
    have hle : N.monodromyWeightFiltration w k ≤ LinearMap.ker (c.basis.coord p) := by
      rw [c.monodromyWeightFiltration_eq_span, Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne]
      rintro rfl; omega
    exact hle hx
  · intro hx
    have hlin := c.basis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [c.monodromyWeightFiltration_eq_span, ← hlin]
    refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨p, ?_, rfl⟩; by_contra! hlt; exact (Finsupp.mem_support_iff.1 hp) (hx p hlt)

/-- If `{c.len α | α : ι}` is bounded above in `ℕ`, then `N` is nilpotent. -/
theorem isNilpotent_of_bddAbove (c : N.JordanChainBasis ι) (hbdd : BddAbove (Set.range c.len)) :
    IsNilpotent N := by
  obtain ⟨m, hm⟩ := hbdd; refine ⟨m, c.basis.ext fun ⟨α, ⟨b, hb⟩⟩ ↦ ?_⟩
  rw [LinearMap.zero_apply, c.pow_apply_basis m α ⟨b, hb⟩]; dsimp only
  split_ifs with hlt; · exact absurd (hm ⟨α, rfl⟩) (by omega)
  rfl
end Semiring
section Ring
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {N : End R V} {ι : Type*}
/-- Free `R`-basis of `M_k(N, w)` consisting of Jordan-chain basis vectors of weight `≤ k`. -/
noncomputable def monodromyWeightFiltrationBasis (c : N.JordanChainBasis ι) (w k : ℤ) :
    Module.Basis {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k}
      R (N.monodromyWeightFiltration w k) :=
  let v : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k} →
      N.monodromyWeightFiltration w k := fun q ↦
    ⟨c.basis q.val, (c.monodromyWeightFiltration_eq_span w k).symm ▸
      Submodule.subset_span ⟨q.val, q.property, rfl⟩⟩
  Module.Basis.mk (v := v)
    (LinearIndependent.of_comp (N.monodromyWeightFiltration w k).subtype
      (c.basis.linearIndependent.comp Subtype.val Subtype.val_injective))
    (fun x _ ↦ by
      have hx : x.val ∈ Submodule.span R {y | ∃ p : Σ α, Fin (c.len α),
          w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k ∧ c.basis p = y} := by
        rw [← c.monodromyWeightFiltration_eq_span w k]; exact x.property
      have hmap : Submodule.map (N.monodromyWeightFiltration w k).subtype
          (Submodule.span R (Set.range v)) =
          Submodule.span R {y | ∃ p : Σ α, Fin (c.len α),
            w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k ∧ c.basis p = y} := by
        rw [Submodule.map_span]; congr 1; ext y; constructor
        · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q.val, q.property, rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨v ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
      rw [← hmap] at hx; obtain ⟨z, hz, hzx⟩ := hx; exact Subtype.ext hzx ▸ hz)

/-- Coercing a basis vector of `monodromyWeightFiltrationBasis` to `V` recovers `c.basis q.1`. -/
@[simp] theorem coe_monodromyWeightFiltrationBasis_apply (c : N.JordanChainBasis ι) (w k : ℤ)
    (q : {p : Σ α : ι, Fin (c.len α) // w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k}) :
    ((c.monodromyWeightFiltrationBasis w k q : V)) = c.basis q.val := by
  rw [monodromyWeightFiltrationBasis, Module.Basis.mk_apply]

/-- Unconditional Hard Lefschetz bijectivity of `Gr^{M(N, w)}_{w + r}(N ^ r)` for any `c`. -/
theorem bijective_lefschetzGradedMap (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ) :
    Function.Bijective (lefschetzGradedMap N (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker, lefschetzGradedMap_mk, Submodule.Quotient.mk_eq_zero] at hq
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
      rw [c.mem_monodromyWeightFiltration_iff]
      rintro ⟨α, ⟨b, hb⟩⟩ hlt; dsimp only at hlt
      by_cases hgt : w + (r : ℤ) < w + (c.len α : ℤ) - 1 - 2 * (b : ℤ)
      · exact (c.mem_monodromyWeightFiltration_iff.1 x.property) ⟨α, ⟨b, hb⟩⟩
          (by dsimp only; exact hgt)
      · have hbr : b + r < c.len α := by omega
        have hq_zero := (c.mem_monodromyWeightFiltration_iff.1 hq) ⟨α, ⟨b + r, hbr⟩⟩
          (by dsimp only; push_cast; omega)
        have hcoord := LinearMap.congr_fun (c.basis_coord_comp_pow_add hb hbr) x.val
        rw [LinearMap.comp_apply, Basis.coord_apply, Basis.coord_apply] at hcoord
        exact hcoord.symm.trans hq_zero
    · intro q; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hy_mem : y.val ∈ (N.monodromyWeightFiltration w (w + r)).map (N ^ r) ⊔
          N.monodromyWeightFiltration w (w - r - 1) := by
        have hlin := c.basis.linearCombination_repr y.val
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin; rw [← hlin]
        refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
        rcases p with ⟨α, ⟨b', hb'⟩⟩
        have hwt_le : w + (c.len α : ℤ) - 1 - 2 * (b' : ℤ) ≤ w - (r : ℤ) := by
          by_contra! hgt
          exact (Finsupp.mem_support_iff.1 hp)
            ((c.mem_monodromyWeightFiltration_iff.1 y.property) ⟨α, ⟨b', hb'⟩⟩
                (by dsimp only; exact hgt))
        by_cases hstrict : w + (c.len α : ℤ) - 1 - 2 * (b' : ℤ) ≤ w - (r : ℤ) - 1
        · refine Submodule.mem_sup_right ?_
          rw [c.monodromyWeightFiltration_eq_span]
          exact Submodule.subset_span ⟨⟨α, ⟨b', hb'⟩⟩, by dsimp only; exact hstrict, rfl⟩
        · have hb : b' - r < c.len α := by omega
          refine Submodule.mem_sup_left ⟨c.basis ⟨α, ⟨b' - r, hb⟩⟩, ?_, ?_⟩
          · rw [c.monodromyWeightFiltration_eq_span]
            exact Submodule.subset_span ⟨⟨α, ⟨b' - r, hb⟩⟩, by dsimp only; omega, rfl⟩
          · have hbr : ((⟨b' - r, hb⟩ : Fin (c.len α)) : ℕ) + r < c.len α := by dsimp only; omega
            rw [c.pow_apply_basis r α ⟨b' - r, hb⟩, dite_eq_left_of_eq_true (eq_true hbr)]
            exact congrArg c.basis (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
      obtain ⟨u, ⟨x, hx, rfl⟩, v, hv, huv⟩ := Submodule.mem_sup.1 hy_mem
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      rw [lefschetzGradedMap_mk, Submodule.Quotient.eq]
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_sub,
        Submodule.subtype_apply]
      have hsub : (N ^ r) x - y.val = -v := by rw [← huv]; abel
      rw [hsub]; exact neg_mem hv

/-- Unconditional Hard Lefschetz `R`-linear equivalence between `Gr^{M(N, w)}_{w + r} V` and
`Gr^{M(N, w)}_{w - r} V` for any (possibly infinite) Jordan-chain basis `c`. -/
noncomputable def lefschetzGradedEquiv (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ) :
    LinearMap.filtrationGraded (N.monodromyWeightFiltration w) (w + r) ≃ₗ[R]
      LinearMap.filtrationGraded (N.monodromyWeightFiltration w) (w - r) :=
  LinearEquiv.ofBijective _ (c.bijective_lefschetzGradedMap w r)

/-- Applying `lefschetzGradedEquiv` coincides with `lefschetzGradedMap`. -/
@[simp] theorem lefschetzGradedEquiv_apply (c : N.JordanChainBasis ι) (w : ℤ) (r : ℕ)
    (u : LinearMap.filtrationGraded (N.monodromyWeightFiltration w) (w + r)) :
    c.lefschetzGradedEquiv w r u = lefschetzGradedMap N (N.monodromyWeightFiltration w)
      (N.map_monodromyWeightFiltration_le w) w r u := by
  rw [lefschetzGradedEquiv, LinearEquiv.ofBijective_apply]

/-- If `{c.len α | α : ι}` is bounded above in `ℕ`, `N.monodromyWeightFiltration w` is a monodromy
weight filtration for `N` centered at `w`. -/
theorem isMonodromyWeightFiltration_of_bddAbove (c : N.JordanChainBasis ι)
    (hbdd : BddAbove (Set.range c.len)) (w : ℤ) :
    LinearMap.IsMonodromyWeightFiltration N w (N.monodromyWeightFiltration w) :=
  isMonodromyWeightFiltration_monodromyWeightFiltration (c.isNilpotent_of_bddAbove hbdd) w

/-- Specialization of `isMonodromyWeightFiltration_of_bddAbove` to `[Finite ι]`. -/
theorem isMonodromyWeightFiltration [Finite ι] (c : N.JordanChainBasis ι) (w : ℤ) :
    LinearMap.IsMonodromyWeightFiltration N w (N.monodromyWeightFiltration w) :=
  c.isMonodromyWeightFiltration_of_bddAbove (Set.toFinite _).bddAbove w
end Ring
section Rank
variable {K V : Type*} [Ring K] [StrongRankCondition K] [AddCommGroup V] [Module K V]
  {N : End K V} {ι : Type*}

/-- Complementary steps `M_k(N, w)` and `M_{2w - 1 - k}(N, w)` of a finite Jordan-chain basis have
ranks summing to `finrank K V`. -/
theorem finrank_monodromyWeightFiltration_add_dual [Finite ι] (c : N.JordanChainBasis ι)
    (w k : ℤ) :
    Module.finrank K (N.monodromyWeightFiltration w k) +
        Module.finrank K (N.monodromyWeightFiltration w (2 * w - 1 - k)) =
      Module.finrank K V := by
  classical
  cases nonempty_fintype ι
  let P : (Σ α, Fin (c.len α)) → Prop :=
    fun p ↦ w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ k
  let Q : (Σ α, Fin (c.len α)) → Prop :=
    fun p ↦ w + (c.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) ≤ 2 * w - 1 - k
  rw [Module.finrank_eq_card_basis (c.monodromyWeightFiltrationBasis w k),
    Module.finrank_eq_card_basis (c.monodromyWeightFiltrationBasis w (2 * w - 1 - k)),
    Module.finrank_eq_card_basis c.basis]
  let τ : (Σ α, Fin (c.len α)) → (Σ α, Fin (c.len α)) :=
    fun p ↦ ⟨p.1, ⟨c.len p.1 - 1 - p.2.val, by omega⟩⟩
  have hτ (p : Σ α, Fin (c.len α)) : τ (τ p) = p := by
    rcases p with ⟨α, ⟨b, hb⟩⟩; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only [τ]; omega)))
  have hQP (p : Σ α, Fin (c.len α)) : Q p ↔ ¬ P (τ p) := by
    rcases p with ⟨α, ⟨b, hb⟩⟩; dsimp only [P, Q, τ]; omega
  let e : {p // Q p} ≃ {p // ¬ P p} :=
    { toFun := fun q ↦ ⟨τ q.val, (hQP q.val).1 q.property⟩
      invFun := fun q ↦ ⟨τ q.val, (hQP (τ q.val)).2 (by rw [hτ]; exact q.property)⟩
      left_inv := fun q ↦ Subtype.ext (hτ q.val)
      right_inv := fun q ↦ Subtype.ext (hτ q.val) }
  change Fintype.card {p // P p} + Fintype.card {p // Q p} = _
  rw [Fintype.card_congr e, Fintype.card_subtype_compl]
  have hle := Fintype.card_subtype_le P; omega
end Rank
end JordanChainBasis

/-! ### 6. Infinitesimal-isometry orthogonality and self-duality -/
section BilinCommRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
private lemma bilinForm_pow_apply_left {B : LinearMap.BilinForm R V} {N : End R V}
    (hBN : ∀ x y, B (N x) y + B x (N y) = 0) (r : ℕ) (x y : V) :
    B ((N ^ r) x) y = (-1 : R) ^ r * B x ((N ^ r) y) := by
  induction r generalizing y with
  | zero => simp
  | succ r ih =>
      have hskew (u v : V) : B (N u) v = -B u (N v) := eq_neg_of_add_eq_zero_left (hBN u v)
      have hL : (N ^ (r + 1)) x = N ((N ^ r) x) := by rw [pow_succ', _root_.mul_apply_eq_comp]
      have hR : (N ^ r) (N y) = (N ^ (r + 1)) y := by rw [← _root_.mul_apply_eq_comp, ← pow_succ]
      rw [hL, hskew, ih (N y), hR]; ring

private lemma bilinForm_pow_apply_right {B : LinearMap.BilinForm R V} {N : End R V}
    (hBN : ∀ x y, B (N x) y + B x (N y) = 0) (r : ℕ) (x y : V) :
    B x ((N ^ r) y) = (-1 : R) ^ r * B ((N ^ r) x) y := by
  rw [bilinForm_pow_apply_left hBN r x y, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

/-- If `N` is an infinitesimal isometry of `B` (`B (N x) y + B x (N y) = 0`), then `M_k(N, w)` and
`M_l(N, w)` are orthogonal whenever `k + l < 2 * w`. -/
theorem bilinForm_eq_zero_of_mem_monodromyWeightFiltration {B : LinearMap.BilinForm R V}
    {N : End R V} (hBN : ∀ x y, B (N x) y + B x (N y) = 0) {w k l : ℤ} (hkl : k + l < 2 * w)
    {x y : V} (hx : x ∈ N.monodromyWeightFiltration w k)
    (hy : y ∈ N.monodromyWeightFiltration w l) : B x y = 0 := by
  have hle_left : N.monodromyWeightFiltration w k ≤ LinearMap.ker (B.flip y) := by
    rw [monodromyWeightFiltration_le_iff]; rintro i j hij _ ⟨hu_ker, z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
    have hle_right : N.monodromyWeightFiltration w l ≤ LinearMap.ker (B ((N ^ j) z)) := by
      rw [monodromyWeightFiltration_le_iff]; rintro i' j' hij' _ ⟨hv_ker, z', rfl⟩
      rw [LinearMap.mem_ker]
      by_cases hcase : i + 1 ≤ j'
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcase
        rw [pow_add N (i + 1) d, _root_.mul_apply_eq_comp, bilinForm_pow_apply_right hBN (i + 1),
          LinearMap.mem_ker.1 hu_ker, map_zero, LinearMap.zero_apply, mul_zero]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i' + 1 ≤ j by omega)
        rw [pow_add N (i' + 1) d, _root_.mul_apply_eq_comp, bilinForm_pow_apply_left hBN (i' + 1),
          LinearMap.mem_ker.1 hv_ker, map_zero, mul_zero]
    exact hle_right hy
  exact hle_left hx
end BilinCommRing
section BilinField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Orthogonal self-duality of the monodromy weight filtration**: for a nilpotent infinitesimal
isometry `N` of a nondegenerate form `B`, `B.orthogonal (M_k(N, w)) = M_{2w - 1 - k}(N, w)`. -/
theorem orthogonal_monodromyWeightFiltration_eq {B : LinearMap.BilinForm K V} {N : End K V}
    (hN : IsNilpotent N) (hB : B.Nondegenerate) (hBN : ∀ x y, B (N x) y + B x (N y) = 0)
    (w k : ℤ) :
    B.orthogonal (N.monodromyWeightFiltration w k) =
      N.monodromyWeightFiltration w (2 * w - 1 - k) := by
  have hle : N.monodromyWeightFiltration w (2 * w - 1 - k) ≤
      B.orthogonal (N.monodromyWeightFiltration w k) := fun y hy ↦
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun x hx ↦
      bilinForm_eq_zero_of_mem_monodromyWeightFiltration hBN (by omega) hx hy
  obtain ⟨ι, _, ⟨c⟩⟩ := exists_jordanChainBasis hN
  have hdim_dual := c.finrank_monodromyWeightFiltration_add_dual w k
  have hdim_quot : Module.finrank K (V ⧸ B.orthogonal (N.monodromyWeightFiltration w k)) =
      Module.finrank K (N.monodromyWeightFiltration w k) :=
    (LinearEquiv.finrank_eq
      (B.quotientOrthogonalEquivDual hB (N.monodromyWeightFiltration w k))).trans
      Subspace.dual_finrank_eq
  have hdim_orth := Submodule.finrank_quotient_add_finrank
    (B.orthogonal (N.monodromyWeightFiltration w k))
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
end BilinField

/-! ### 7. Non-vacuity and non-tautology witnesses on `Fin 2 → ℚ` -/
section Witnesses
/-- The canonical nonzero nilpotent Jordan block `(x₀, x₁) ↦ (x₁, 0)` on `Fin 2 → ℚ`. -/
def nilpotentBlockFinTwo : End ℚ (Fin 2 → ℚ) where
  toFun v i := if i = 0 then v 1 else 0
  map_add' u v := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' q v := by ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Evaluation of `nilpotentBlockFinTwo v` at coordinate `0`. -/
@[simp]
theorem nilpotentBlockFinTwo_apply_zero (v : Fin 2 → ℚ) : nilpotentBlockFinTwo v 0 = v 1 := by
  simp [nilpotentBlockFinTwo]

/-- Evaluation of `nilpotentBlockFinTwo v` at coordinate `1`. -/
@[simp] theorem nilpotentBlockFinTwo_apply_one (v : Fin 2 → ℚ) : nilpotentBlockFinTwo v 1 = 0 := by
  simp [nilpotentBlockFinTwo]

/-- `nilpotentBlockFinTwo` is nonzero. -/
theorem nilpotentBlockFinTwo_ne_zero : nilpotentBlockFinTwo ≠ 0 := by
  intro h; have h1 := congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0; norm_num at h1

/-- The square of `nilpotentBlockFinTwo` is zero. -/
@[simp] theorem nilpotentBlockFinTwo_sq : nilpotentBlockFinTwo ^ 2 = 0 := by
  ext v i; fin_cases i <;> simp [sq]

/-- Positive non-vacuity witness on `Fin 2 → ℚ`: a nonzero square-zero endomorphism `N` with
`LinearMap.IsMonodromyWeightFiltration N 1 (N.monodromyWeightFiltration 1)` and `⊥ < M_0`,
`M_1 < ⊤`. -/
theorem exists_nontrivial_isMonodromyWeightFiltration_rat :
    ∃ N : End ℚ (Fin 2 → ℚ),
      N ≠ 0 ∧ N ^ 2 = 0 ∧
        LinearMap.IsMonodromyWeightFiltration N 1 (N.monodromyWeightFiltration 1) ∧
        ⊥ < N.monodromyWeightFiltration 1 0 ∧
        N.monodromyWeightFiltration 1 1 < ⊤ := by
  refine ⟨nilpotentBlockFinTwo, nilpotentBlockFinTwo_ne_zero, nilpotentBlockFinTwo_sq,
    isMonodromyWeightFiltration_monodromyWeightFiltration ⟨2, nilpotentBlockFinTwo_sq⟩ 1, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]; push Not
    let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
    refine ⟨e₀, ker_inf_range_le_monodromyWeightFiltration (i := 0) (j := 1) (by omega)
      ⟨?_, e₁, ?_⟩, fun h0 ↦ ?_⟩
    · rw [SetLike.mem_coe, zero_add, pow_one, LinearMap.mem_ker]; ext i; fin_cases i <;> simp [e₀]
    · rw [pow_one]; ext i; fin_cases i <;> simp [e₀, e₁]
    · have h00 := congrFun h0 0; norm_num [e₀] at h00
  · rw [lt_top_iff_ne_top]; intro htop
    have hle_ker : nilpotentBlockFinTwo.monodromyWeightFiltration 1 1 ≤
        LinearMap.ker nilpotentBlockFinTwo := by
      rw [monodromyWeightFiltration_le_iff]; intro i j hij
      rcases j with _ | j'
      · rw [show i = 0 by omega, zero_add, pow_one]; exact inf_le_left
      · refine inf_le_right.trans ?_
        rintro _ ⟨y, rfl⟩
        rw [LinearMap.mem_ker, ← _root_.mul_apply_eq_comp, ← pow_succ']
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j' + 1 + 1 by omega)
        rw [hd, pow_add nilpotentBlockFinTwo 2 d, nilpotentBlockFinTwo_sq, zero_mul,
          LinearMap.zero_apply]
    have hmem : (fun _ : Fin 2 ↦ (1 : ℚ)) ∈ LinearMap.ker nilpotentBlockFinTwo :=
      hle_ker (htop ▸ Submodule.mem_top)
    have h1 := congrFun (LinearMap.mem_ker.1 hmem) 0
    norm_num at h1

/-- Negative non-tautology witness on `Fin 2 → ℚ`: `1` admits no monodromy weight filtration. -/
theorem not_exists_isMonodromyWeightFiltration_one_rat :
    ¬ ∃ W, LinearMap.IsMonodromyWeightFiltration (1 : End ℚ (Fin 2 → ℚ)) 0 W := by
  rw [LinearMap.exists_isMonodromyWeightFiltration_iff]; rintro ⟨m, hm⟩; rw [one_pow] at hm
  have h1 := congrFun (LinearMap.congr_fun hm (fun _ ↦ 1)) 0; norm_num at h1

/-- In particular, `(1 : End ℚ (Fin 2 → ℚ)).monodromyWeightFiltration 0` does not satisfy
`LinearMap.IsMonodromyWeightFiltration`. -/
theorem not_isMonodromyWeightFiltration_one_rat :
    ¬ LinearMap.IsMonodromyWeightFiltration (1 : End ℚ (Fin 2 → ℚ)) 0
      ((1 : End ℚ (Fin 2 → ℚ)).monodromyWeightFiltration 0) :=
  fun h ↦ not_exists_isMonodromyWeightFiltration_one_rat ⟨_, h⟩
end Witnesses
end Module.End
