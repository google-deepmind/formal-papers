module

public import PaperLib.RingTheory.HahnSeries.ValuationSubring
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Algebra.Category.ModuleCat.DirectedUnion
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.Projective.SequentialColimit

/-!
# Spherical Completeness, Coherent Power Series, and Torsion-Free Projective Dimension

Over a field `k` and a linearly ordered additive commutative group `Γ`, the Hahn series field
`k⟦Γ⟧` is spherically complete with respect to `V = HahnSeries.nonnegSubring Γ k`. Specializing to
`Γ = ℝ`, we prove Y. Wang's coherence theorem for `V⟦X⟧`: every `X`-saturated submodule of
`Fin n → k⟦ℝ⟧⟦X⟧` meets `Fin n → V⟦X⟧` in a free `V⟦X⟧`-module of rank `≤ n`, `V⟦X⟧` is coherent,
finitely presented `V⟦X⟧`-modules have projective dimension `≤ 2`, kernels of maps between free
`V⟦X⟧`-modules are flat, and torsion-free `V`-modules have projective dimension `≤ 1`.

## Main declarations

- `HahnSeries.exists_mem_iInter_of_antitone_cosets`,
  `HahnSeries.exists_mem_iInter_affine_submodules`: spherical completeness of `k⟦Γ⟧` and
  `Fin r → k⟦Γ⟧`.
- `HahnSeries.exists_free_basis_of_eps_closed`, `HahnSeries.isFree_of_x_saturated_inter`,
  `HahnSeries.exists_basis_ker_linearMap_powerSeries_nonnegSubring`,
  `HahnSeries.free_ker_linearMap_powerSeries_nonnegSubring`: freeness of `ε → 0`-closed
  `V`-submodules and `X`-saturated `V⟦X⟧`-kernels.
- `HahnSeries.isCoherentRing_powerSeries_nonnegSubring`,
  `HahnSeries.hasProjectiveDimensionLE_two_of_finitePresentation_powerSeries_nonnegSubring`,
  `HahnSeries.flat_ker_of_free_powerSeries_nonnegSubring`: coherence of `V⟦X⟧`, projective
  dimension `≤ 2` for finitely presented modules, and flat kernels between free `V⟦X⟧`-modules.
- `HahnSeries.hasProjectiveDimensionLE_one_submodule_hahnSeries`,
  `HahnSeries.hasProjectiveDimensionLE_one_of_isTorsionFree_nonnegSubring`,
  `HahnSeries.isCoherentRing_powerSeries_nonnegSubring_real_rat`,
  `HahnSeries.not_isNoetherianRing_nonnegSubring_real_rat`: torsion-free `pd ≤ 1` over `V` and
  concrete non-Noetherian witnesses over `ℝ`, `ℚ`.
-/

public section

universe u

namespace HahnSeries

open scoped PowerSeries

/-! ### Section 1: Spherical Completeness of `HahnSeries Γ k` -/

section SphericalCompleteness

variable {Γ k : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field k]

private lemma single_mem_of_le_of_single_mem (N : Submodule (nonnegSubring Γ k) k⟦Γ⟧)
    {g h : Γ} (hgh : g ≤ h) (hg : single g (1 : k) ∈ N) : single h (1 : k) ∈ N := by
  let t : nonnegSubring Γ k := ⟨single (h - g) 1, single_mem_nonnegSubring (sub_nonneg.mpr hgh) 1⟩
  have hsmul : t • single g (1 : k) = single h 1 := by
    change single (h - g) (1 : k) * single g 1 = single h 1
    rw [single_mul_single, sub_add_cancel, mul_one]
  exact hsmul ▸ N.smul_mem t hg

private lemma mem_submodule_iff_forall_coeff_eq_zero (N : Submodule (nonnegSubring Γ k) k⟦Γ⟧)
    {x : k⟦Γ⟧} : x ∈ N ↔ ∀ g : Γ, single g (1 : k) ∉ N → x.coeff g = 0 := by
  refine ⟨fun hx g hg ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hx0 : x ≠ 0 := fun h0 ↦ hne (by simp [h0])
    let uinv : nonnegSubring Γ k := ((unitPart x)⁻¹ : (nonnegSubring Γ k)ˣ)
    have hfac : uinv • x = single x.order (1 : k) := by
      change (uinv : k⟦Γ⟧) * x = single x.order 1
      rw [coe_unitPart_inv_of_ne_zero hx0, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    exact hg (single_mem_of_le_of_single_mem N (order_le_of_coeff_ne_zero hne)
      (hfac ▸ N.smul_mem uinv hx))
  · by_cases hx0 : x = 0
    · exact hx0 ▸ N.zero_mem
    · have hord_mem : single x.order (1 : k) ∈ N := by
        by_contra hnot; exact (coeff_order_eq_zero.not.mpr hx0) (h x.order hnot)
      have hfac : (unitPart x : nonnegSubring Γ k) • single x.order (1 : k) = x := by
        change ((unitPart x : nonnegSubring Γ k) : k⟦Γ⟧) * single x.order 1 = x
        rw [mul_comm, single_order_mul_unitPart hx0]
      exact hfac ▸ N.smul_mem (unitPart x : nonnegSubring Γ k) hord_mem

/-- **Spherical completeness of `k⟦Γ⟧`.** Over a field `k` and a linearly ordered additive
commutative group `Γ`, every antitone chain of cosets `u i + N i` of
`nonnegSubring Γ k`-submodules `N i ≤ k⟦Γ⟧` indexed by a linear order has nonempty
intersection. -/
theorem exists_mem_iInter_of_antitone_cosets {ι : Type*} [LinearOrder ι]
    (N : ι → Submodule (nonnegSubring Γ k) k⟦Γ⟧) (u : ι → k⟦Γ⟧)
    (hanti : ∀ ⦃i j : ι⦄, i ≤ j → ∀ x : k⟦Γ⟧, x - u j ∈ N j → x - u i ∈ N i) :
    ∃ z : k⟦Γ⟧, ∀ i : ι, z - u i ∈ N i := by
  classical
  have hu_diff : ∀ ⦃i j : ι⦄, i ≤ j → u j - u i ∈ N i := fun i j hij ↦ hanti hij (u j) (by simp)
  let C : ι → Set Γ := fun i ↦ {g : Γ | single g (1 : k) ∉ N i}
  have hC_lower : ∀ i {g h : Γ}, h ≤ g → g ∈ C i → h ∈ C i := fun i _ _ hle hg hmem ↦
    hg (single_mem_of_le_of_single_mem (N i) hle hmem)
  have hC_agree : ∀ {i j : ι} {g : Γ}, g ∈ C i → g ∈ C j → (u i).coeff g = (u j).coeff g := by
    intro i j g hgi hgj
    rcases le_total i j with hij | hji
    · have h0 := (mem_submodule_iff_forall_coeff_eq_zero (N i)).mp (hu_diff hij) g hgi
      rw [coeff_sub] at h0; exact (sub_eq_zero.mp h0).symm
    · have h0 := (mem_submodule_iff_forall_coeff_eq_zero (N j)).mp (hu_diff hji) g hgj
      rw [coeff_sub] at h0; exact sub_eq_zero.mp h0
  let f : Γ → k := fun g ↦ if h : ∃ i : ι, g ∈ C i then (u h.choose).coeff g else 0
  have hf_eq : ∀ {i : ι} {g : Γ}, g ∈ C i → f g = (u i).coeff g := fun {i g} hgi ↦ by
    have hex : ∃ j : ι, g ∈ C j := ⟨i, hgi⟩
    change (if h : ∃ j : ι, g ∈ C j then (u h.choose).coeff g else 0) = (u i).coeff g
    rw [dite_eq_left hex]; exact hC_agree hex.choose_spec hgi
  have hf_wf : f.support.IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro a ha_anti ha_mem
    have hex0 : ∃ i : ι, a 0 ∈ C i := by
      by_contra hno; exact (ha_mem 0) (by simp [f, hno])
    obtain ⟨i₀, hi₀⟩ := hex0
    refine (Set.isWF_iff_no_descending_seq.mp (u i₀).isWF_support) a ha_anti fun n ↦ ?_
    have hfn : f (a n) ≠ 0 := ha_mem n
    rwa [mem_support, ← hf_eq (hC_lower i₀ (ha_anti.antitone (Nat.zero_le n)) hi₀)]
  refine ⟨⟨f, hf_wf.isPWO⟩, fun i ↦
    (mem_submodule_iff_forall_coeff_eq_zero (N i)).mpr fun g hgi ↦ ?_⟩
  rw [coeff_sub]; change f g - (u i).coeff g = 0; rw [hf_eq hgi, sub_self]

/-- **Finite-dimensional affine spherical completeness of `Fin r → k⟦Γ⟧`.** Every antitone chain of
nonempty affine `nonnegSubring Γ k`-submodules `u i + N i ⊆ (Fin r → k⟦Γ⟧)` indexed by a linear
order has nonempty intersection. -/
theorem exists_mem_iInter_affine_submodules {ι : Type*} [LinearOrder ι] :
    ∀ (r : ℕ) (N : ι → Submodule (nonnegSubring Γ k) (Fin r → k⟦Γ⟧))
      (u : ι → Fin r → k⟦Γ⟧),
      (∀ ⦃i j : ι⦄, i ≤ j → ∀ x : Fin r → k⟦Γ⟧, x - u j ∈ N j → x - u i ∈ N i) →
      ∃ z : Fin r → k⟦Γ⟧, ∀ i : ι, z - u i ∈ N i
  | 0, N, u, _ => ⟨0, fun i ↦ by
      rw [Subsingleton.elim ((0 : Fin 0 → k⟦Γ⟧) - u i) 0]; exact (N i).zero_mem⟩
  | r + 1, N, u, hanti => by
    let proj0 : (Fin (r + 1) → k⟦Γ⟧) →ₗ[nonnegSubring Γ k] k⟦Γ⟧ := LinearMap.proj 0
    let M : ι → Submodule (nonnegSubring Γ k) k⟦Γ⟧ := fun i ↦ (N i).map proj0
    have hM_anti : ∀ ⦃i j : ι⦄, i ≤ j → ∀ c : k⟦Γ⟧, c - u j 0 ∈ M j → c - u i 0 ∈ M i := by
      rintro i j hij c ⟨w, hw, hwc⟩
      refine ⟨(u j + w) - u i, hanti hij (u j + w) (by simpa using hw), ?_⟩
      change u j 0 + w 0 - u i 0 = c - u i 0; rw [show w 0 = c - u j 0 from hwc]; ring
    obtain ⟨c, hc⟩ := exists_mem_iInter_of_antitone_cosets M (fun i ↦ u i 0) hM_anti
    have hw_ex : ∀ i : ι, ∃ w : Fin (r + 1) → k⟦Γ⟧, w ∈ N i ∧ (u i + w) 0 = c := fun i ↦ by
      obtain ⟨w, hw, hwc⟩ := hc i
      exact ⟨w, hw, by change u i 0 + w 0 = c; rw [show w 0 = c - u i 0 from hwc]; ring⟩
    choose w hw_mem hw0 using hw_ex
    let cons0 : (Fin r → k⟦Γ⟧) →ₗ[nonnegSubring Γ k] (Fin (r + 1) → k⟦Γ⟧) :=
      { toFun := fun a ↦ Fin.cons (0 : k⟦Γ⟧) a
        map_add' := fun a b ↦ funext fun j ↦ by refine Fin.cases ?_ ?_ j <;> simp
        map_smul' := fun s a ↦ funext fun j ↦ by refine Fin.cases ?_ ?_ j <;> simp }
    let N' : ι → Submodule (nonnegSubring Γ k) (Fin r → k⟦Γ⟧) := fun i ↦ (N i).comap cons0
    let u' : ι → Fin r → k⟦Γ⟧ := fun i ↦ Fin.tail (u i + w i)
    have h_eq : ∀ (i : ι) (y : Fin r → k⟦Γ⟧),
        Fin.cons c y - (u i + w i) = cons0 (y - u' i) := fun i y ↦ funext fun j ↦
      Fin.cases (by simp [cons0, hw0 i]) (fun l ↦ by simp [cons0, u', Fin.tail]) j
    have hanti' : ∀ ⦃i j : ι⦄, i ≤ j →
        ∀ y : Fin r → k⟦Γ⟧, y - u' j ∈ N' j → y - u' i ∈ N' i := fun i j hij y hy ↦ by
      have hj : Fin.cons c y - u j ∈ N j := by
        rw [show Fin.cons c y - u j = (Fin.cons c y - (u j + w j)) + w j by abel]
        exact (N j).add_mem (h_eq j y ▸ hy) (hw_mem j)
      change cons0 (y - u' i) ∈ N i
      rw [← h_eq i y, show Fin.cons c y - (u i + w i) = (Fin.cons c y - u i) - w i by abel]
      exact (N i).sub_mem (hanti hij (Fin.cons c y) hj) (hw_mem i)
    obtain ⟨y, hy⟩ := exists_mem_iInter_affine_submodules r N' u' hanti'
    refine ⟨Fin.cons c y, fun i ↦ ?_⟩
    rw [show Fin.cons c y - u i = (Fin.cons c y - (u i + w i)) + w i by abel]
    exact (N i).add_mem (h_eq i y ▸ hy i) (hw_mem i)

end SphericalCompleteness

/-! ### Section 2: Y. Wang's Coherence Theorem and Syzygies for `PowerSeries (nonnegSubring ℝ k)` -/

section CoherentPowerSeries

variable {k : Type*} [Field k]

private lemma mem_nonnegSubring_of_forall_pos_mul {x : k⟦ℝ⟧}
    (hx : ∀ m : ℕ, single (1 / ((m : ℝ) + 1)) (1 : k) * x ∈ nonnegSubring ℝ k) :
    x ∈ nonnegSubring ℝ k := by
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem _
  · rw [mem_nonnegSubring_iff, ← order_eq_orderTop_of_ne_zero hx0, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
    have hmem := hx m
    rw [mem_nonnegSubring_iff, orderTop_mul, orderTop_single one_ne_zero,
      ← order_eq_orderTop_of_ne_zero hx0, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe] at hmem
    linarith

private lemma exists_min_order_vec_of_eps_closed {n : ℕ}
    (M : Submodule (nonnegSubring ℝ k) (Fin (n + 1) → nonnegSubring ℝ k))
    (hclosed : ∀ c : Fin (n + 1) → nonnegSubring ℝ k,
      (∀ ε : ℝ, (hε : 0 < ε) →
        (⟨single ε 1, single_mem_nonnegSubring hε.le 1⟩ : nonnegSubring ℝ k) • c ∈ M) →
      c ∈ M)
    (v₀ : Fin (n + 1) → nonnegSubring ℝ k) (hv₀M : v₀ ∈ M) (hv₀ne : v₀ 0 ≠ 0) :
    ∃ (γ : ℝ) (w : Fin (n + 1) → nonnegSubring ℝ k),
      w ∈ M ∧ (w 0 : k⟦ℝ⟧) = single γ 1 ∧
      ∀ v ∈ M, v 0 ≠ 0 → γ ≤ (v 0 : k⟦ℝ⟧).order := by
  classical
  let V := nonnegSubring ℝ k
  let S : Set ℝ := (fun v : M ↦ ((v.val 0 : V) : k⟦ℝ⟧).order) '' {v : M | v.val 0 ≠ 0}
  have hS_ne : S.Nonempty := ⟨((v₀ 0 : V) : k⟦ℝ⟧).order, ⟨v₀, hv₀M⟩, hv₀ne, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨v, hvne, rfl⟩
    have hneK : ((v.val 0 : V) : k⟦ℝ⟧) ≠ 0 := fun h0 ↦ hvne (Subtype.ext h0)
    have hord := mem_nonnegSubring_iff.mp (v.val 0).property
    rwa [← order_eq_orderTop_of_ne_zero hneK, ← WithTop.coe_zero, WithTop.coe_le_coe] at hord⟩
  let γ : ℝ := sInf S
  have hγ_le : ∀ v ∈ M, v 0 ≠ 0 → γ ≤ ((v 0 : V) : k⟦ℝ⟧).order := fun v hv hvne ↦
    csInf_le hS_bdd ⟨⟨v, hv⟩, hvne, rfl⟩
  let ιK : (Fin (n + 1) → V) →ₗ[V] (Fin (n + 1) → k⟦ℝ⟧) :=
    { toFun := fun v i ↦ (v i : k⟦ℝ⟧)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hιK_inj : Function.Injective ιK := fun _ _ hab ↦ funext fun i ↦ Subtype.ext (congr_fun hab i)
  let MK : Submodule V (Fin (n + 1) → k⟦ℝ⟧) := M.map ιK
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let mulε : ℕ → (Fin (n + 1) → k⟦ℝ⟧) →ₗ[V] (Fin (n + 1) → k⟦ℝ⟧) := fun m ↦
    { toFun := fun z i ↦ single (ε m) (1 : k) * z i
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun s a ↦ funext fun i ↦ by
        change single (ε m) (1 : k) * ((s : k⟦ℝ⟧) * a i) = (s : k⟦ℝ⟧) * (single (ε m) 1 * a i)
        ring }
  let P : ℕ → Submodule V (Fin (n + 1) → k⟦ℝ⟧) := fun m ↦ MK.comap (mulε m)
  have hP_anti : ∀ ⦃m m' : ℕ⦄, m ≤ m' → P m' ≤ P m := fun m m' hmm' z hz ↦ by
    have hle : ε m' ≤ ε m := one_div_le_one_div_of_le (by positivity) (by gcongr)
    let t : V := ⟨single (ε m - ε m') 1, single_mem_nonnegSubring (sub_nonneg.mpr hle) 1⟩
    have hsmul : t • mulε m' z = mulε m z := funext fun i ↦ by
      change single (ε m - ε m') (1 : k) * (single (ε m') 1 * z i) = single (ε m) 1 * z i
      rw [← mul_assoc, single_mul_single, sub_add_cancel, mul_one]
    change mulε m z ∈ MK
    rw [← hsmul]; exact MK.smul_mem t hz
  let N : ℕ → Submodule V (Fin (n + 1) → k⟦ℝ⟧) :=
    fun m ↦ P m ⊓ LinearMap.ker (LinearMap.proj (R := V) (0 : Fin (n + 1)))
  have hu_ex : ∀ m : ℕ, ∃ z : Fin (n + 1) → k⟦ℝ⟧, z ∈ P m ∧ z 0 = single γ (1 : k) := fun m ↦ by
    obtain ⟨_, ⟨⟨v, hvM⟩, hvne, rfl⟩, hδlt⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right γ (by positivity : 0 < ε m))
    set δ : ℝ := ((v 0 : V) : k⟦ℝ⟧).order
    have hvneK : ((v 0 : V) : k⟦ℝ⟧) ≠ 0 := fun h0 ↦ hvne (Subtype.ext h0)
    let uinv : V := ((unitPart ((v 0 : V) : k⟦ℝ⟧))⁻¹ : Vˣ)
    let z : Fin (n + 1) → k⟦ℝ⟧ :=
      fun i ↦ single (γ - δ) (1 : k) * (uinv : k⟦ℝ⟧) * (v i : k⟦ℝ⟧)
    refine ⟨z, ?_, ?_⟩
    · let a : V := ⟨single (ε m + (γ - δ)) 1, single_mem_nonnegSubring (by linarith) 1⟩ * uinv
      refine ⟨a • v, M.smul_mem a hvM, funext fun i ↦ ?_⟩
      change (single (ε m + (γ - δ)) (1 : k) * (uinv : k⟦ℝ⟧)) * (v i : k⟦ℝ⟧) =
        single (ε m) 1 * (single (γ - δ) 1 * (uinv : k⟦ℝ⟧) * (v i : k⟦ℝ⟧))
      have hs : single (ε m + (γ - δ)) (1 : k) = single (ε m) 1 * single (γ - δ) 1 := by
        rw [single_mul_single, mul_one]
      rw [hs]; ring
    · change single (γ - δ) (1 : k) * (uinv : k⟦ℝ⟧) * ((v 0 : V) : k⟦ℝ⟧) = single γ 1
      have hinv : (uinv : k⟦ℝ⟧) * ((unitPart ((v 0 : V) : k⟦ℝ⟧) : V) : k⟦ℝ⟧) = 1 :=
        congr_arg Subtype.val (Units.inv_mul (unitPart ((v 0 : V) : k⟦ℝ⟧)))
      rw [← single_order_mul_unitPart hvneK, show single (γ - δ) (1 : k) * (uinv : k⟦ℝ⟧) *
          (single δ 1 * ((unitPart ((v 0 : V) : k⟦ℝ⟧) : V) : k⟦ℝ⟧)) =
        (single (γ - δ) (1 : k) * single δ 1) *
          ((uinv : k⟦ℝ⟧) * ((unitPart ((v 0 : V) : k⟦ℝ⟧) : V) : k⟦ℝ⟧)) by ring,
        single_mul_single, sub_add_cancel, mul_one, hinv, mul_one]
  choose u huP hu0 using hu_ex
  have hanti : ∀ ⦃m m' : ℕ⦄, m ≤ m' →
      ∀ x : Fin (n + 1) → k⟦ℝ⟧, x - u m' ∈ N m' → x - u m ∈ N m := fun m m' hmm' x hx ↦ by
    have hxP' : x ∈ P m' := by
      rw [show x = (x - u m') + u m' by abel]; exact (P m').add_mem hx.1 (huP m')
    exact ⟨(P m).sub_mem (hP_anti hmm' hxP') (huP m), by
      change x 0 - u m 0 = 0; rw [sub_eq_zero.mp hx.2, hu0 m', hu0 m, sub_self]⟩
  obtain ⟨w, hw⟩ := exists_mem_iInter_affine_submodules (n + 1) N u hanti
  have hwP : ∀ m : ℕ, w ∈ P m := fun m ↦ by
    rw [show w = (w - u m) + u m by abel]; exact (P m).add_mem (hw m).1 (huP m)
  have hwV : ∀ i : Fin (n + 1), w i ∈ nonnegSubring ℝ k := fun i ↦
    mem_nonnegSubring_of_forall_pos_mul fun m ↦ by
      obtain ⟨v, -, hvw⟩ := hwP m
      have hi : (v i : k⟦ℝ⟧) = single (ε m) 1 * w i := congr_fun hvw i
      exact hi ▸ (v i).property
  let w' : Fin (n + 1) → V := fun i ↦ ⟨w i, hwV i⟩
  have hw'M : w' ∈ M := hclosed w' fun δ hδ ↦ by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    let t : V := ⟨single (δ - ε m) 1, single_mem_nonnegSubring (sub_nonneg.mpr hm.le) 1⟩
    obtain ⟨v, hvM, hvw⟩ := hwP m
    have heq : (⟨single δ 1, single_mem_nonnegSubring hδ.le 1⟩ : V) • w' = t • v :=
      hιK_inj <| funext fun i ↦ by
        have hi : (v i : k⟦ℝ⟧) = single (ε m) 1 * w i := congr_fun hvw i
        change single δ (1 : k) * w i = single (δ - ε m) 1 * (v i : k⟦ℝ⟧)
        rw [hi, ← mul_assoc, single_mul_single, sub_add_cancel, mul_one]
    exact heq ▸ M.smul_mem t hvM
  exact ⟨γ, w', hw'M, by change w 0 = single γ 1; rw [sub_eq_zero.mp (hw 0).2, hu0 0], hγ_le⟩

/-- Over `V = nonnegSubring ℝ k`, every `V`-submodule `M ⊆ (Fin n → V)` closed under letting the
positive valuation shift `t^ε` tend to `0` is free of rank at most `n`. -/
theorem exists_free_basis_of_eps_closed :
    ∀ {n : ℕ} (M : Submodule (nonnegSubring ℝ k) (Fin n → nonnegSubring ℝ k)),
      (∀ c : Fin n → nonnegSubring ℝ k,
        (∀ ε : ℝ, (hε : 0 < ε) →
          (⟨single ε 1, single_mem_nonnegSubring hε.le 1⟩ : nonnegSubring ℝ k) • c ∈ M) →
        c ∈ M) →
      ∃ r ≤ n, Nonempty (Module.Basis (Fin r) (nonnegSubring ℝ k) M)
  | 0, M, _ =>
    ⟨0, le_rfl, ⟨Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type fun x _ ↦
      (Subsingleton.elim x 0) ▸ zero_mem _⟩⟩
  | n + 1, M, hclosed => by
    classical
    let V := nonnegSubring ℝ k
    let cons0V : (Fin n → V) →ₗ[V] (Fin (n + 1) → V) :=
      { toFun := fun a ↦ Fin.cons (0 : V) a
        map_add' := fun _ _ ↦ funext fun j ↦ by refine Fin.cases ?_ ?_ j <;> simp
        map_smul' := fun _ _ ↦ funext fun j ↦ by refine Fin.cases ?_ ?_ j <;> simp }
    let M' : Submodule V (Fin n → V) := M.comap cons0V
    have hM'_closed : ∀ c : Fin n → V,
        (∀ ε : ℝ, (hε : 0 < ε) →
          (⟨single ε 1, single_mem_nonnegSubring hε.le 1⟩ : V) • c ∈ M') → c ∈ M' :=
      fun c hc ↦ hclosed (cons0V c) fun ε hε ↦ (map_smul cons0V _ c) ▸ hc ε hε
    obtain ⟨r, hr, ⟨b'⟩⟩ := exists_free_basis_of_eps_closed M' hM'_closed
    by_cases hzero : ∀ v ∈ M, v 0 = 0
    · let e : M' ≃ₗ[V] M :=
        { toFun := fun u ↦ ⟨cons0V u.val, u.property⟩
          invFun := fun v ↦ ⟨Fin.tail v.val, by
            have hcons : cons0V (Fin.tail v.val) = v.val := funext fun j ↦ Fin.cases
              (by simp [cons0V, hzero v.val v.property]) (fun i ↦ by simp [cons0V, Fin.tail]) j
            change cons0V (Fin.tail v.val) ∈ M; rw [hcons]; exact v.property⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add cons0V _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul cons0V _ _)
          left_inv := fun u ↦ Subtype.ext (funext fun i ↦ by simp [cons0V, Fin.tail])
          right_inv := fun v ↦ Subtype.ext (funext fun j ↦ Fin.cases
            (by simp [cons0V, hzero v.val v.property]) (fun i ↦ by simp [cons0V, Fin.tail]) j) }
      exact ⟨r, hr.trans (Nat.le_succ n), ⟨b'.map e⟩⟩
    · push Not at hzero
      obtain ⟨v₀, hv₀M, hv₀ne⟩ := hzero
      obtain ⟨γ, w', hw'M, hw0, hγ_le⟩ :=
        exists_min_order_vec_of_eps_closed M hclosed v₀ hv₀M hv₀ne
      have hw'0_ne : w' 0 ≠ 0 := fun h0 ↦
        single_ne_zero one_ne_zero (hw0 ▸ congr_arg Subtype.val h0)
      have hdiv : ∀ v ∈ M, ∃ a : V, a * w' 0 = v 0 := fun v hvM ↦ by
        by_cases hv0 : v 0 = 0
        · exact ⟨0, by rw [zero_mul, hv0]⟩
        · have hv0K : ((v 0 : V) : k⟦ℝ⟧) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
          refine ⟨⟨single (((v 0 : V) : k⟦ℝ⟧).order - γ) 1,
            single_mem_nonnegSubring (sub_nonneg.mpr (hγ_le v hvM hv0)) 1⟩ *
            (unitPart ((v 0 : V) : k⟦ℝ⟧) : V), Subtype.ext ?_⟩
          change (single (((v 0 : V) : k⟦ℝ⟧).order - γ) (1 : k) *
              ((unitPart ((v 0 : V) : k⟦ℝ⟧) : V) : k⟦ℝ⟧)) * (w' 0 : k⟦ℝ⟧) = ((v 0 : V) : k⟦ℝ⟧)
          rw [hw0, show (single (((v 0 : V) : k⟦ℝ⟧).order - γ) (1 : k) *
              ((unitPart ((v 0 : V) : k⟦ℝ⟧) : V) : k⟦ℝ⟧)) * single γ 1 =
            (single (((v 0 : V) : k⟦ℝ⟧).order - γ) (1 : k) * single γ 1) *
              ((unitPart ((v 0 : V) : k⟦ℝ⟧) : V) : k⟦ℝ⟧) by ring,
            single_mul_single, sub_add_cancel, mul_one, single_order_mul_unitPart hv0K]
      let toM : V × M' →ₗ[V] M :=
        { toFun := fun p ↦ ⟨p.1 • w' + cons0V p.2.val, M.add_mem (M.smul_mem p.1 hw'M) p.2.property⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, map_add]; abel)
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [mul_smul, map_smul]) }
      have htoM_bij : Function.Bijective toM := ⟨fun p q hpq ↦ by
          have hval := congr_arg Subtype.val hpq
          have hp1 : p.1 = q.1 := mul_right_cancel₀ hw'0_ne
            (by simpa [toM, cons0V] using congr_fun hval 0)
          exact Prod.ext hp1 (Subtype.ext <| funext fun i ↦ by
            have := congr_fun hval i.succ
            simp only [toM, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, hp1,
              cons0V, Fin.cons_succ] at this
            exact add_left_cancel this),
        fun v ↦ by
          obtain ⟨a, ha⟩ := hdiv v.val v.property
          have hsubM : v.val - a • w' ∈ M := M.sub_mem v.property (M.smul_mem a hw'M)
          have hcons : cons0V (Fin.tail (v.val - a • w')) = v.val - a • w' := funext fun j ↦
            Fin.cases (by simp [cons0V, sub_eq_zero.mpr ha.symm])
              (fun i ↦ by simp [cons0V, Fin.tail]) j
          refine ⟨(a, ⟨Fin.tail (v.val - a • w'), hcons ▸ hsubM⟩), Subtype.ext ?_⟩
          change a • w' + cons0V (Fin.tail (v.val - a • w')) = v.val; rw [hcons, add_sub_cancel]⟩
      let idxEquiv : (Unit ⊕ Fin r) ≃ Fin (r + 1) :=
        { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
          invFun := Fin.cases (Sum.inl ()) Sum.inr
          left_inv := fun x ↦ by cases x <;> simp
          right_inv := fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp }
      exact ⟨r + 1, Nat.succ_le_succ hr,
        ⟨(((Module.Basis.singleton Unit V).prod b').reindex idxEquiv).map
          (LinearEquiv.ofBijective toM htoM_bij)⟩⟩

section XAdicDivision

variable {R : Type*} [CommRing R]

private noncomputable def piDivX {n : ℕ} (y : Fin n → PowerSeries R) : Fin n → PowerSeries R :=
  fun i ↦ PowerSeries.mk fun d ↦ PowerSeries.coeff (d + 1) (y i)

private lemma X_smul_piDivX {n : ℕ} {y : Fin n → PowerSeries R}
    (hy0 : ∀ i, PowerSeries.constantCoeff (y i) = 0) :
    (PowerSeries.X : PowerSeries R) • piDivX y = y := funext fun i ↦ by
  ext d
  cases d with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hy0 i]
  | succ d => simp [piDivX, PowerSeries.coeff_succ_X_mul]

private lemma X_smul_injective {n : ℕ} :
    Function.Injective (fun y : Fin n → PowerSeries R ↦ (PowerSeries.X : PowerSeries R) • y) :=
  fun _ _ hab ↦ funext fun i ↦ PowerSeries.X_mul_injective (congr_fun hab i)

private noncomputable def piConstEval (n : ℕ) :
    (Fin n → PowerSeries R) →ₗ[R] (Fin n → R) where
  toFun y i := PowerSeries.constantCoeff (y i)
  map_add' _ _ := rfl
  map_smul' r y := funext fun i ↦ by
    change PowerSeries.constantCoeff (r • y i) = r * PowerSeries.constantCoeff (y i)
    simp [PowerSeries.smul_eq_C_mul]

private lemma piConstEval_C_smul {n : ℕ} (r : R) (y : Fin n → PowerSeries R) :
    piConstEval n (PowerSeries.C r • y) = r • piConstEval n y := funext fun i ↦ by
  change PowerSeries.constantCoeff (PowerSeries.C r * y i) = r * PowerSeries.constantCoeff (y i)
  rw [map_mul, PowerSeries.constantCoeff_C]

private lemma constCoeff_sub_sum_C_eq_zero {n r : ℕ} {M₀ : Submodule R (Fin n → R)}
    (b : Module.Basis (Fin r) R M₀) (w : Fin r → Fin n → PowerSeries R)
    (hw : ∀ j, piConstEval n (w j) = (b j).val)
    {y : Fin n → PowerSeries R} (hy : piConstEval n y ∈ M₀) (i : Fin n) :
    PowerSeries.constantCoeff
      ((y - ∑ j : Fin r, PowerSeries.C (b.repr ⟨piConstEval n y, hy⟩ j) • w j) i) = 0 := by
  have h1 : piConstEval n
      (∑ j : Fin r, PowerSeries.C (b.repr ⟨piConstEval n y, hy⟩ j) • w j) =
      ∑ j : Fin r, b.repr ⟨piConstEval n y, hy⟩ j • (b j).val := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [piConstEval_C_smul, hw j]
  have h2 : ∑ j : Fin r, b.repr ⟨piConstEval n y, hy⟩ j • (b j).val = piConstEval n y := by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congr_arg Subtype.val (b.sum_repr ⟨piConstEval n y, hy⟩)
  change PowerSeries.constantCoeff
    (y i - (∑ j : Fin r, PowerSeries.C (b.repr ⟨piConstEval n y, hy⟩ j) • w j) i) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congr_fun (h1.trans h2) i).symm

private lemma eq_sum_smul_of_x_adic_step {α : Type*} {n r : ℕ}
    (val : α → Fin n → PowerSeries R) (w : Fin r → Fin n → PowerSeries R)
    (c : α → Fin r → R) (next : α → α)
    (hstep : ∀ y : α, val y =
      (∑ j : Fin r, PowerSeries.C (c y j) • w j) +
        (PowerSeries.X : PowerSeries R) • val (next y))
    (y : α) :
    val y = ∑ j : Fin r, (PowerSeries.mk fun m ↦ c (next^[m] y) j) • w j := by
  let ps : α → Fin r → PowerSeries R := fun z j ↦ PowerSeries.mk fun m ↦ c (next^[m] z) j
  have hps_step : ∀ (z : α) (j : Fin r),
      ps z j = PowerSeries.C (c z j) + PowerSeries.X * ps (next z) j := fun z j ↦ by
    ext m
    cases m with
    | zero => simp [ps]
    | succ m =>
      simp only [ps, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      rw [Function.iterate_succ_apply]
  have hcoeff : ∀ (m : ℕ) (z : α) (i : Fin n),
      PowerSeries.coeff m (val z i) =
        PowerSeries.coeff m ((∑ j : Fin r, ps z j • w j) i) := by
    intro m
    induction m with
    | zero =>
      intro z i
      have h0 := congr_arg (PowerSeries.coeff 0) (congr_fun (hstep z) i)
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum,
        PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, PowerSeries.constantCoeff_C] at h0 ⊢
      rw [h0]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ps]
    | succ m ih =>
      intro z i
      have hsum : (∑ j : Fin r, ps z j • w j) =
          (∑ j : Fin r, PowerSeries.C (c z j) • w j) +
            (PowerSeries.X : PowerSeries R) • (∑ j : Fin r, ps (next z) j • w j) :=
        funext fun l ↦ by
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hps_step z j, add_mul, mul_assoc]
      rw [hsum]
      nth_rw 1 [hstep z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, PowerSeries.coeff_succ_X_mul]
      rw [ih (next z) i]
  exact funext fun i ↦ PowerSeries.ext fun m ↦ hcoeff m y i

private lemma basis_of_x_saturated {n r : ℕ}
    (L : Submodule (PowerSeries R) (Fin n → PowerSeries R))
    (hX : ∀ y : Fin n → PowerSeries R, (PowerSeries.X : PowerSeries R) • y ∈ L → y ∈ L)
    (M₀ : Submodule R (Fin n → R))
    (hM₀ : ∀ c, c ∈ M₀ ↔ ∃ y ∈ L, piConstEval n y = c)
    (b : Module.Basis (Fin r) R M₀) (w : Fin r →
        L) (hw : ∀ j, piConstEval n (w j).val = (b j).val) :
    Nonempty (Module.Basis (Fin r) (PowerSeries R) L) := by
  classical
  let coeffStep : L → Fin r → R :=
      fun y ↦ b.repr ⟨piConstEval n y.val, (hM₀ _).mpr ⟨y.val, y.property, rfl⟩⟩
  let remStep : L → L := fun y ↦
    let diff := y.val - ∑ j : Fin r, PowerSeries.C (coeffStep y j) • (w j).val
    have hdiffM : diff ∈ L :=
      L.sub_mem y.property (L.sum_mem fun j _ ↦ L.smul_mem (PowerSeries.C (coeffStep y j))
          (w j).property)
    have hdiff0 := constCoeff_sub_sum_C_eq_zero b (fun j ↦ (w j).val) hw
      ((hM₀ _).mpr ⟨y.val, y.property, rfl⟩)
    ⟨piDivX diff, hX _ (by rw [X_smul_piDivX hdiff0]; exact hdiffM)⟩
  have hstep : ∀ y : L, y.val = (∑ j : Fin r, PowerSeries.C (coeffStep y j) • (w j).val) +
      (PowerSeries.X : PowerSeries R) • (remStep y).val := fun y ↦
    eq_add_of_sub_eq' (X_smul_piDivX (constCoeff_sub_sum_C_eq_zero b (fun j ↦ (w j).val) hw
      ((hM₀ _).mpr ⟨y.val, y.property, rfl⟩))).symm
  have hconst_li : ∀ (p : Fin r → PowerSeries R),
      (∑ j : Fin r, p j • (w j).val) = 0 → ∀ j, PowerSeries.constantCoeff (p j) = 0 :=
          fun p hp j ↦ by
    have h0 : ∑ l : Fin r, PowerSeries.constantCoeff (p l) • b l = 0 := Subtype.ext <|
      funext fun i ↦ by
        have hpi := congr_arg PowerSeries.constantCoeff (congr_fun hp i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum,
          map_mul, map_zero] at hpi
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        rw [← hpi]; exact Finset.sum_congr rfl fun l _ ↦ by rw [← hw l]; rfl
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 j
  have hli : LinearIndependent (PowerSeries R) w := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hcoeff_zero : ∀ (m : ℕ) (p : Fin r → PowerSeries R),
        (∑ j : Fin r, p j • (w j).val) = 0 → ∀ j, PowerSeries.coeff m (p j) = 0 := by
      intro m
      induction m with
      | zero => intro p hp j; rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hconst_li p hp j
      | succ m ih =>
        intro p hp j
        have hq0 : ∑ l : Fin r, piDivX p l • (w l).val = 0 := X_smul_injective <| by
          have h1 : (PowerSeries.X : PowerSeries R) • ∑ l : Fin r, piDivX p l • (w l).val =
              ∑ l : Fin r, p l • (w l).val := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hXmul : (PowerSeries.X : PowerSeries R) * piDivX p l = p l :=
              congr_fun (X_smul_piDivX (hconst_li p hp)) l
            rw [smul_smul, hXmul]
          change (PowerSeries.X : PowerSeries R) • _ = (PowerSeries.X : PowerSeries R) • 0
          rw [h1, hp, smul_zero]
        simpa [piDivX] using ih (piDivX p) hq0 j
    intro j; ext m; rw [map_zero]
    exact hcoeff_zero m g (by simpa using congr_arg Subtype.val hg) j
  refine ⟨Module.Basis.mk hli fun y _ ↦ ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun j ↦ PowerSeries.mk fun m ↦ coeffStep (remStep^[m] y) j,
    Subtype.ext (by simpa using (eq_sum_smul_of_x_adic_step Subtype.val
      (fun j ↦ (w j).val) coeffStep remStep hstep y).symm)⟩

private lemma mem_of_x_adic_approx {K : Type*} [Field K] {n : ℕ}
    (W : Submodule (PowerSeries K) (Fin n → PowerSeries K))
    (hX : ∀ y : Fin n → PowerSeries K, (PowerSeries.X : PowerSeries K) • y ∈ W → y ∈ W)
    {z : Fin n → PowerSeries K}
    (happrox : ∀ d : ℕ, ∃ f ∈ W,
      ∀ m ≤ d, ∀ i, PowerSeries.coeff m (f i) = PowerSeries.coeff m (z i)) : z ∈ W := by
  classical
  let U₀ : Submodule K (Fin n → K) :=
    { carrier := {c | ∃ y ∈ W, piConstEval n y = c}
      zero_mem' := ⟨0, W.zero_mem, map_zero _⟩
      add_mem' := fun ⟨_, hy₁, h₁⟩ ⟨_, hy₂, h₂⟩ ↦ ⟨_, W.add_mem hy₁ hy₂, by rw [map_add, h₁, h₂]⟩
      smul_mem' := fun a _ ⟨_, hy, h⟩ ↦
        ⟨PowerSeries.C a • _, W.smul_mem _ hy, by rw [piConstEval_C_smul, h]⟩ }
  let r := Module.finrank K U₀
  let b : Module.Basis (Fin r) K U₀ := Module.finBasis K U₀
  have hw_ex : ∀ j : Fin r, ∃ w : W, piConstEval n w.val = (b j).val := fun j ↦ by
    obtain ⟨w, hwW, hw0⟩ := (b j).property; exact ⟨⟨w, hwW⟩, hw0⟩
  choose w hw using hw_ex
  let Adic := { y : Fin n → PowerSeries K //
    ∀ d : ℕ, ∃ f ∈ W, ∀ m ≤ d, ∀ i, PowerSeries.coeff m (f i) = PowerSeries.coeff m (y i) }
  have hmemU₀ : ∀ y : Adic, piConstEval n y.val ∈ U₀ := fun y ↦ by
    obtain ⟨f, hfW, hf0⟩ := y.property 0
    refine ⟨f, hfW, funext fun i ↦ ?_⟩
    change PowerSeries.constantCoeff (f i) = PowerSeries.constantCoeff (y.val i)
    simp_rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf0 0 le_rfl i
  let coeffStep : Adic → Fin r → K := fun y ↦ b.repr ⟨piConstEval n y.val, hmemU₀ y⟩
  let remStep : Adic → Adic := fun y ↦
    let diff := y.val - ∑ j : Fin r, PowerSeries.C (coeffStep y j) • (w j).val
    have hdiff0 := constCoeff_sub_sum_C_eq_zero b (fun j ↦ (w j).val) hw (hmemU₀ y)
    ⟨piDivX diff, fun d ↦ by
      obtain ⟨f, hfW, hf⟩ := y.property (d + 1)
      let fdiff := f - ∑ j : Fin r, PowerSeries.C (coeffStep y j) • (w j).val
      have hfdiffW : fdiff ∈ W :=
        W.sub_mem hfW (W.sum_mem fun j _ ↦ W.smul_mem (PowerSeries.C (coeffStep y j))
            (w j).property)
      have hfdiff0 : ∀ i, PowerSeries.constantCoeff (fdiff i) = 0 := fun i ↦ by
        have h0 : PowerSeries.constantCoeff (f i) = PowerSeries.constantCoeff (y.val i) := by
          simp_rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf 0 (Nat.zero_le _) i
        change PowerSeries.constantCoeff (f i - _) = 0
        rw [map_sub, h0]; simpa [diff, map_sub] using hdiff0 i
      refine ⟨piDivX fdiff, hX _ (by rw [X_smul_piDivX hfdiff0]; exact hfdiffW), fun m hm i ↦ ?_⟩
      simp only [piDivX, PowerSeries.coeff_mk, fdiff, diff, Pi.sub_apply, map_sub]
      rw [hf (m + 1) (Nat.add_le_add_right hm 1) i]⟩
  have hstep : ∀ y : Adic, y.val = (∑ j : Fin r, PowerSeries.C (coeffStep y j) • (w j).val) +
      (PowerSeries.X : PowerSeries K) • (remStep y).val := fun y ↦
    eq_add_of_sub_eq' (X_smul_piDivX (constCoeff_sub_sum_C_eq_zero b (fun j ↦ (w j).val) hw
      (hmemU₀ y))).symm
  have hz_eq : z = _ := eq_sum_smul_of_x_adic_step Subtype.val (fun j ↦ (w j).val)
    coeffStep remStep hstep ⟨z, happrox⟩
  rw [hz_eq]; exact W.sum_mem fun j _ ↦ W.smul_mem _ (w j).property

end XAdicDivision

private def xAdicInv {n : ℕ}
    (W : Submodule (PowerSeries k⟦ℝ⟧) (Fin n → PowerSeries k⟦ℝ⟧))
    (d : ℕ) (cs : Fin (d + 1) → Fin n → nonnegSubring ℝ k) : Prop :=
  ∀ m : ℕ, ∃ f ∈ W,
    (∀ (j : Fin (d + 1)) (i : Fin n),
      PowerSeries.coeff (j : ℕ) (f i) = (cs j i : k⟦ℝ⟧)) ∧
    (∀ (j : ℕ) (i : Fin n),
      single (1 / ((m : ℝ) + 1)) (1 : k) * PowerSeries.coeff j (f i) ∈ nonnegSubring ℝ k)

private lemma xAdicInv_zero {n : ℕ}
    (W : Submodule (PowerSeries k⟦ℝ⟧) (Fin n → PowerSeries k⟦ℝ⟧))
    {c : Fin n → nonnegSubring ℝ k}
    (hc : ∀ ε : ℝ, (hε : 0 < ε) →
      ∃ y : Fin n → PowerSeries (nonnegSubring ℝ k),
        (fun i ↦ (y i).map (nonnegSubring ℝ k).subtype) ∈ W ∧
        piConstEval n y =
          (⟨single ε 1, single_mem_nonnegSubring hε.le 1⟩ : nonnegSubring ℝ k) • c) :
    xAdicInv W 0 (fun _ ↦ c) := by
  intro m
  set ε : ℝ := 1 / ((m : ℝ) + 1)
  have hpos : 0 < ε := by positivity
  obtain ⟨y, hyW, hy0⟩ := hc ε hpos
  refine ⟨PowerSeries.C (single (-ε) (1 : k)) • (fun i ↦ (y i).map (nonnegSubring ℝ k).subtype),
    W.smul_mem _ hyW, fun j i ↦ ?_, fun j i ↦ ?_⟩
  · have hj : (j : ℕ) = 0 := congr_arg Fin.val (Fin.eq_zero j)
    rw [hj, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    have hi0 : PowerSeries.constantCoeff (y i) =
        ⟨single ε 1, single_mem_nonnegSubring hpos.le 1⟩ * c i := congr_fun hy0 i
    rw [hi0]
    change single (-ε) (1 : k) * (single ε 1 * (c i : k⟦ℝ⟧)) = (c i : k⟦ℝ⟧)
    rw [← mul_assoc, single_mul_single, neg_add_cancel, mul_one, single_zero_one, one_mul]
  · rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      ← mul_assoc, single_mul_single, add_neg_cancel, mul_one, single_zero_one, one_mul]
    exact (PowerSeries.coeff j (y i)).property

private lemma xAdicInv_step {n : ℕ}
    (W : Submodule (PowerSeries k⟦ℝ⟧) (Fin n → PowerSeries k⟦ℝ⟧))
    {d : ℕ} (cs : Fin (d + 1) → Fin n → nonnegSubring ℝ k) (hcs : xAdicInv W d cs) :
    ∃ a : Fin n → nonnegSubring ℝ k, xAdicInv W (d + 1) (Fin.snoc cs a) := by
  classical
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let N : ℕ → Submodule (nonnegSubring ℝ k) (Fin n → k⟦ℝ⟧) := fun m ↦
    { carrier := {a | ∃ g ∈ W,
        (∀ (j : Fin (d + 1)) (i : Fin n), PowerSeries.coeff (j : ℕ) (g i) = 0) ∧
        (∀ i : Fin n, PowerSeries.coeff (d + 1) (g i) = a i) ∧
        (∀ (j : ℕ) (i : Fin n),
          single (ε m) (1 : k) * PowerSeries.coeff j (g i) ∈ nonnegSubring ℝ k)}
      zero_mem' := ⟨0, W.zero_mem, fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
      add_mem' := fun ⟨g₁, hg₁W, hg₁0, hg₁d, hg₁b⟩ ⟨g₂, hg₂W, hg₂0, hg₂d, hg₂b⟩ ↦
        ⟨g₁ + g₂, W.add_mem hg₁W hg₂W, fun j i ↦ by simp [hg₁0 j i, hg₂0 j i],
          fun i ↦ by simp [hg₁d i, hg₂d i], fun j i ↦ by
            simpa [Pi.add_apply, map_add, mul_add] using add_mem (hg₁b j i) (hg₂b j i)⟩
      smul_mem' := fun s _ ⟨g, hgW, hg0, hgd, hgb⟩ ↦
        ⟨PowerSeries.C (s : k⟦ℝ⟧) • g, W.smul_mem _ hgW,
          fun j i ↦ by simp [PowerSeries.coeff_C_mul, hg0 j i],
          fun i ↦ by simp [PowerSeries.coeff_C_mul, hgd i]; rfl,
          fun j i ↦ by
            rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul,
              show single (ε m) (1 : k) * ((s : k⟦ℝ⟧) * PowerSeries.coeff j (g i)) =
                (s : k⟦ℝ⟧) * (single (ε m) 1 * PowerSeries.coeff j (g i)) by ring]
            exact mul_mem s.property (hgb j i)⟩ }
  choose f₀ hf₀W hf₀eq hf₀b using hcs
  let u : ℕ → Fin n → k⟦ℝ⟧ := fun m i ↦ PowerSeries.coeff (d + 1) (f₀ m i)
  have hB_iff : ∀ (m : ℕ) (a : Fin n → k⟦ℝ⟧), a - u m ∈ N m ↔
      ∃ f ∈ W,
        (∀ (j : Fin (d + 1)) (i : Fin n), PowerSeries.coeff (j : ℕ) (f i) = (cs j i : k⟦ℝ⟧)) ∧
        (∀ i : Fin n, PowerSeries.coeff (d + 1) (f i) = a i) ∧
        (∀ (j : ℕ) (i : Fin n),
          single (ε m) (1 : k) * PowerSeries.coeff j (f i) ∈ nonnegSubring ℝ k) :=
    fun m a ↦ ⟨fun ⟨g, hgW, hg0, hgd, hgb⟩ ↦
      ⟨f₀ m + g, W.add_mem (hf₀W m) hgW, fun j i ↦ by simp [hf₀eq m j i, hg0 j i],
        fun i ↦ by simp [hgd i, u], fun j i ↦ by
          rw [Pi.add_apply, map_add, mul_add]; exact add_mem (hf₀b m j i) (hgb j i)⟩,
      fun ⟨f, hfW, hfeq, hfd, hfb⟩ ↦
      ⟨f - f₀ m, W.sub_mem hfW (hf₀W m), fun j i ↦ by simp [hfeq j i, hf₀eq m j i],
        fun i ↦ by simp [hfd i, u], fun j i ↦ by
          rw [Pi.sub_apply, map_sub, mul_sub]; exact sub_mem (hfb j i) (hf₀b m j i)⟩⟩
  have hanti : ∀ ⦃m m' : ℕ⦄, m ≤ m' →
      ∀ a : Fin n → k⟦ℝ⟧, a - u m' ∈ N m' → a - u m ∈ N m := fun m m' hmm' a ha ↦ by
    rw [hB_iff] at ha ⊢
    obtain ⟨f, hfW, hfeq, hfd, hfb⟩ := ha
    refine ⟨f, hfW, hfeq, hfd, fun j i ↦ ?_⟩
    have hle : ε m' ≤ ε m := one_div_le_one_div_of_le (by positivity) (by gcongr)
    rw [show single (ε m) (1 : k) * PowerSeries.coeff j (f i) =
        single (ε m - ε m') 1 * (single (ε m') 1 * PowerSeries.coeff j (f i)) by
      rw [← mul_assoc, single_mul_single, sub_add_cancel, mul_one]]
    exact mul_mem (single_mem_nonnegSubring (sub_nonneg.mpr hle) 1) (hfb j i)
  obtain ⟨aK, haK⟩ := exists_mem_iInter_affine_submodules n N u hanti
  have haV : ∀ i : Fin n, aK i ∈ nonnegSubring ℝ k := fun i ↦
    mem_nonnegSubring_of_forall_pos_mul fun m ↦ by
      obtain ⟨f, -, -, hfd, hfb⟩ := (hB_iff m aK).mp (haK m)
      exact hfd i ▸ hfb (d + 1) i
  refine ⟨fun i ↦ ⟨aK i, haV i⟩, fun m ↦ ?_⟩
  obtain ⟨f, hfW, hfeq, hfd, hfb⟩ := (hB_iff m aK).mp (haK m)
  refine ⟨f, hfW, fun j i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hfd i)
    (fun j' ↦ by simpa [Fin.snoc_castSucc] using hfeq j' i) j, hfb⟩

/-- **Y. Wang's freeness theorem for `X`-saturated intersections.** Let `V = nonnegSubring ℝ k`
and let `W ⊆ (Fin n → k⟦ℝ⟧⟦X⟧)` be an `X`-saturated `k⟦ℝ⟧⟦X⟧`-submodule. Then its intersection
`L = W ∩ (Fin n → V⟦X⟧)` is a free `V⟦X⟧`-module of rank at most `n`. -/
theorem isFree_of_x_saturated_inter {n : ℕ}
    (W : Submodule (PowerSeries k⟦ℝ⟧) (Fin n → PowerSeries k⟦ℝ⟧))
    (hX : ∀ y : Fin n → PowerSeries k⟦ℝ⟧, (PowerSeries.X : PowerSeries k⟦ℝ⟧) • y ∈ W → y ∈ W)
    (L : Submodule (PowerSeries (nonnegSubring ℝ k))
      (Fin n → PowerSeries (nonnegSubring ℝ k)))
    (hL : ∀ y, y ∈ L ↔ (fun i ↦ (y i).map (nonnegSubring ℝ k).subtype) ∈ W) :
    ∃ r ≤ n, Nonempty (Module.Basis (Fin r) (PowerSeries (nonnegSubring ℝ k)) L) := by
  classical
  let V := nonnegSubring ℝ k
  have hLX : ∀ y : Fin n → PowerSeries V, (PowerSeries.X : PowerSeries V) • y ∈ L → y ∈ L := by
    intro y hy
    rw [hL] at hy ⊢
    refine hX _ ?_
    have heq : (fun i ↦ (((PowerSeries.X : PowerSeries V) • y) i).map V.subtype) =
        (PowerSeries.X : PowerSeries k⟦ℝ⟧) • (fun i ↦ (y i).map V.subtype) := funext fun i ↦ by
      change PowerSeries.map V.subtype (PowerSeries.X * y i) =
        PowerSeries.X * PowerSeries.map V.subtype (y i)
      rw [map_mul, PowerSeries.map_X]
    exact heq ▸ hy
  let M₀ : Submodule V (Fin n → V) :=
    { carrier := {c | ∃ y ∈ L, piConstEval n y = c}
      zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
      add_mem' := fun ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
        ⟨y₁ + y₂, L.add_mem hy₁ hy₂, by rw [map_add, h₁, h₂]⟩
      smul_mem' := fun a _ ⟨y, hy, h⟩ ↦
        ⟨PowerSeries.C a • y, L.smul_mem (PowerSeries.C a) hy, by rw [piConstEval_C_smul, h]⟩ }
  have hM₀_closed : ∀ c : Fin n → V,
      (∀ ε : ℝ, (hε : 0 < ε) →
        (⟨single ε 1, single_mem_nonnegSubring hε.le 1⟩ : V) • c ∈ M₀) → c ∈ M₀ := by
    intro c hc
    have hbase : xAdicInv W 0 (fun _ ↦ c) := xAdicInv_zero W fun ε hε ↦ by
      obtain ⟨y, hyL, hy0⟩ := hc ε hε
      exact ⟨y, (hL y).mp hyL, hy0⟩
    let seq : (d : ℕ) → {cs : Fin (d + 1) → Fin n → V // xAdicInv W d cs} :=
      Nat.rec ⟨fun _ ↦ c, hbase⟩ fun d prev ↦
        ⟨Fin.snoc prev.val (xAdicInv_step W prev.val prev.property).choose,
          (xAdicInv_step W prev.val prev.property).choose_spec⟩
    have hseq_mono : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (j : Fin (d₁ + 1)),
        (seq d₂).val ⟨j.val, by omega⟩ = (seq d₁).val j := by
      intro d₁ d₂ h
      induction h with
      | refl => intro j; rfl
      | @step m hm ih =>
        intro j
        have hlt : j.val < m + 1 := Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hm 1)
        have hstep : (seq (m + 1)).val ⟨j.val, by omega⟩ = (seq m).val ⟨j.val, hlt⟩ := by
          dsimp only [seq]
          exact Fin.snoc_castSucc (α := fun _ ↦ Fin n → V) (p := (seq m).val)
            (x := (xAdicInv_step W (seq m).val (seq m).property).choose) (i := ⟨j.val, hlt⟩)
        exact hstep.trans (ih j)
    let y : Fin n → PowerSeries V := fun i ↦ PowerSeries.mk fun d ↦ (seq d).val (Fin.last d) i
    have hy0 : piConstEval n y = c := funext fun i ↦ by
      change PowerSeries.constantCoeff (y i) = c i
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [y, seq]
    have hyL : y ∈ L := (hL y).mpr <| mem_of_x_adic_approx W hX fun d ↦ by
      obtain ⟨f, hfW, hfeq, -⟩ := (seq d).property 0
      refine ⟨f, hfW, fun m hm i ↦ ?_⟩
      rw [hfeq ⟨m, Nat.lt_succ_of_le hm⟩ i]
      have hsame : (seq d).val ⟨m, Nat.lt_succ_of_le hm⟩ i = (seq m).val (Fin.last m) i :=
        congr_fun (hseq_mono hm (Fin.last m)) i
      rw [hsame]; simp [y, PowerSeries.coeff_map]
    exact ⟨y, hyL, hy0⟩
  obtain ⟨r, hr, ⟨b⟩⟩ := exists_free_basis_of_eps_closed M₀ hM₀_closed
  have hw_ex : ∀ j : Fin r, ∃ w : L, piConstEval n w.val = (b j).val := fun j ↦ by
    obtain ⟨w, hwL, hw0⟩ := (b j).property; exact ⟨⟨w, hwL⟩, hw0⟩
  choose w hw using hw_ex
  exact ⟨r, hr, basis_of_x_saturated L hLX M₀ (fun _ ↦ Iff.rfl) b w hw⟩

/-- Every `PowerSeries (nonnegSubring ℝ k)`-linear map between finite free modules
`(Fin n → V⟦X⟧) →ₗ[V⟦X⟧] (Fin m → V⟦X⟧)` has a free kernel of rank at most `n`. -/
theorem exists_basis_ker_linearMap_powerSeries_nonnegSubring {n m : ℕ}
    (φ : (Fin n → PowerSeries (nonnegSubring ℝ k)) →ₗ[PowerSeries (nonnegSubring ℝ k)]
      (Fin m → PowerSeries (nonnegSubring ℝ k))) :
    ∃ r ≤ n,
      Nonempty (Module.Basis (Fin r) (PowerSeries (nonnegSubring ℝ k)) (LinearMap.ker φ)) := by
  classical
  let V := nonnegSubring ℝ k
  let incl : PowerSeries V →+* PowerSeries k⟦ℝ⟧ := PowerSeries.map V.subtype
  have hincl : Function.Injective incl := PowerSeries.map_injective V.subtype Subtype.val_injective
  let φK : (Fin n → PowerSeries k⟦ℝ⟧) →ₗ[PowerSeries k⟦ℝ⟧] (Fin m → PowerSeries k⟦ℝ⟧) :=
    { toFun := fun z i ↦ ∑ j : Fin n, incl (φ (Pi.single j 1) i) * z j
      map_add' := fun a b ↦ funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hcomm : ∀ (y : Fin n → PowerSeries V) (i : Fin m),
      φK (fun j ↦ incl (y j)) i = incl (φ y i) := fun y i ↦ by
    have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : PowerSeries V) := funext fun j ↦ by
      simp [Pi.single_apply]
    conv_rhs => rw [hy]
    simp only [φK, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hW_X : ∀ z : Fin n → PowerSeries k⟦ℝ⟧,
      (PowerSeries.X : PowerSeries k⟦ℝ⟧) • z ∈ LinearMap.ker φK → z ∈ LinearMap.ker φK := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [map_smul] at hz
    exact funext fun i ↦ (mul_eq_zero.mp (congr_fun hz i)).resolve_left PowerSeries.X_ne_zero
  refine isFree_of_x_saturated_inter (LinearMap.ker φK) hW_X (LinearMap.ker φ) fun y ↦ ?_
  simp only [LinearMap.mem_ker]
  exact ⟨fun hy ↦ funext fun i ↦ by
      change φK (fun j ↦ incl (y j)) i = 0
      rw [hcomm y i, hy, Pi.zero_apply, map_zero],
    fun hy ↦ funext fun i ↦ hincl (by
      change incl (φ y i) = incl 0
      rw [← hcomm y i, hy, Pi.zero_apply, map_zero])⟩

/-- The kernel of any linear map `(Fin n → V⟦X⟧) →ₗ[V⟦X⟧] (Fin m → V⟦X⟧)` over
`V = nonnegSubring ℝ k` is free over `V⟦X⟧`. -/
theorem free_ker_linearMap_powerSeries_nonnegSubring {n m : ℕ}
    (φ : (Fin n → PowerSeries (nonnegSubring ℝ k)) →ₗ[PowerSeries (nonnegSubring ℝ k)]
      (Fin m → PowerSeries (nonnegSubring ℝ k))) :
    Module.Free (PowerSeries (nonnegSubring ℝ k)) (LinearMap.ker φ) := by
  obtain ⟨_, -, ⟨b⟩⟩ := exists_basis_ker_linearMap_powerSeries_nonnegSubring φ
  exact Module.Free.of_basis b

/-- **Y. Wang's coherence theorem.** For every field `k`, the formal power series ring
`PowerSeries (HahnSeries.nonnegSubring ℝ k)` is a coherent ring. -/
theorem isCoherentRing_powerSeries_nonnegSubring :
    TauCeti.IsCoherentRing (PowerSeries (nonnegSubring ℝ k)) := by
  let A := PowerSeries (nonnegSubring ℝ k)
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun n f ↦ ?_⟩
  let φ : (Fin n → A) →ₗ[A] (Fin 1 → A) :=
    { toFun := fun v _ ↦ f v
      map_add' := fun a b ↦ funext fun _ ↦ map_add f a b
      map_smul' := fun r a ↦ funext fun _ ↦ map_smul f r a }
  have hker : LinearMap.ker f = LinearMap.ker φ := by
    ext v
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun hv ↦ funext fun _ ↦ hv, fun hv ↦ congr_fun hv 0⟩
  obtain ⟨_, -, ⟨b⟩⟩ := exists_basis_ker_linearMap_powerSeries_nonnegSubring φ
  rw [hker]
  have : Module.Finite A (LinearMap.ker φ) := Module.Finite.of_basis b
  exact Module.Finite.iff_fg.mp inferInstance

end CoherentPowerSeries

section CoherentPowerSeriesU

/-- Every finitely presented module over `PowerSeries (HahnSeries.nonnegSubring ℝ k)` has
projective dimension at most `2`. -/
theorem hasProjectiveDimensionLE_two_of_finitePresentation_powerSeries_nonnegSubring
    {k : Type u} [Field k] (M : Type u) [AddCommGroup M]
    [Module (PowerSeries (nonnegSubring ℝ k)) M]
    [Module.FinitePresentation (PowerSeries (nonnegSubring ℝ k)) M] :
    CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of (PowerSeries (nonnegSubring ℝ k)) M) 2 := by
  let A := PowerSeries (nonnegSubring ℝ k)
  obtain ⟨n, m, f, g, hf, hgf⟩ := Module.FinitePresentation.exists_fin' A M
  rw [f.hasProjectiveDimensionLE_succ_iff_ker hf 1]
  let g' : (Fin m → A) →ₗ[A] LinearMap.ker f :=
    g.codRestrict (LinearMap.ker f) fun x ↦
      LinearMap.exact_iff.mp hgf ▸ LinearMap.mem_range_self g x
  have hg' : Function.Surjective g' := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := LinearMap.exact_iff.mp hgf ▸ hy
    exact ⟨x, rfl⟩
  rw [g'.hasProjectiveDimensionLE_succ_iff_ker hg' 0]
  have hker_eq : LinearMap.ker g' = LinearMap.ker g := by
    ext x
    simp only [LinearMap.mem_ker, g', LinearMap.codRestrict_apply, Subtype.ext_iff,
      Submodule.coe_zero]
  have : Module.Free A (LinearMap.ker g) := free_ker_linearMap_powerSeries_nonnegSubring g
  have : Module.Free A (LinearMap.ker g') := hker_eq ▸ inferInstance
  have : Module.Projective A (LinearMap.ker g') := inferInstance
  exact (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero
    (ModuleCat.of A (LinearMap.ker g'))).mp inferInstance

end CoherentPowerSeriesU

section FlatSecondSyzygy

variable {k : Type*} [Field k]

/-- The kernel of any `PowerSeries (nonnegSubring ℝ k)`-linear map between arbitrary free
`PowerSeries (nonnegSubring ℝ k)`-modules is flat. In particular, the second syzygy of every
`PowerSeries (nonnegSubring ℝ k)`-module is flat. -/
theorem flat_ker_of_free_powerSeries_nonnegSubring
    {F₁ F₀ : Type*} [AddCommGroup F₁] [Module (PowerSeries (nonnegSubring ℝ k)) F₁]
    [Module.Free (PowerSeries (nonnegSubring ℝ k)) F₁]
    [AddCommGroup F₀] [Module (PowerSeries (nonnegSubring ℝ k)) F₀]
    [Module.Free (PowerSeries (nonnegSubring ℝ k)) F₀]
    (g : F₁ →ₗ[PowerSeries (nonnegSubring ℝ k)] F₀) :
    Module.Flat (PowerSeries (nonnegSubring ℝ k)) (LinearMap.ker g) := by
  classical
  let A := PowerSeries (nonnegSubring ℝ k)
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hrel ↦ ?_
  let b₁ := Module.Free.chooseBasis A F₁
  let b₀ := Module.Free.chooseBasis A F₀
  let S₁ := Finset.univ.biUnion fun i : Fin l ↦ (b₁.repr (x i).val).support
  let S₀ := S₁.biUnion fun s ↦ (b₀.repr (g (b₁ s))).support
  let e₁ : Fin (Fintype.card S₁) ≃ S₁ := (Fintype.equivFin S₁).symm
  let e₀ : Fin (Fintype.card S₀) ≃ S₀ := (Fintype.equivFin S₀).symm
  let ι₁ : (Fin (Fintype.card S₁) → A) →ₗ[A] F₁ :=
    { toFun := fun v ↦ ∑ j : Fin (Fintype.card S₁), v j • b₁ (e₁ j).val
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hι₁_repr : ∀ (v : Fin (Fintype.card S₁) → A) s,
      b₁.repr (ι₁ v) s = if hs : s ∈ S₁ then v (e₁.symm ⟨s, hs⟩) else 0 := fun v s ↦ by
    simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, b₁.repr_self,
      sum_apply, smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with hs
    · rw [Finset.sum_eq_single (e₁.symm ⟨s, hs⟩)]
      · simp
      · intro t _ htj
        have hne : s ≠ (e₁ t).val := fun h ↦
          htj (e₁.injective (Subtype.ext (by simpa using h.symm)))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun t _ ↦ by
        have hne : s ≠ (e₁ t).val := fun h ↦ hs (h.symm ▸ (e₁ t).property)
        simp [hne]
  have hι₁_inj : Function.Injective ι₁ := fun a b hab ↦ funext fun j ↦ by
    have hj := DFunLike.congr_fun (congr_arg b₁.repr hab) (e₁ j).val
    rw [hι₁_repr, hι₁_repr, dite_eq_left (e₁ j).property] at hj; simpa using hj
  let gFin : (Fin (Fintype.card S₁) → A) →ₗ[A] (Fin (Fintype.card S₀) → A) :=
    { toFun := fun v j ↦ b₀.repr (g (ι₁ v)) (e₀ j).val
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hgFin_supp : ∀ v t, t ∉ S₀ → b₀.repr (g (ι₁ v)) t = 0 := fun v t ht ↦ by
    simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finsupp.notMem_support_iff.mp fun h ↦ ht (Finset.mem_biUnion.mpr ⟨(e₁ j).val,
        (e₁ j).property, h⟩),
      mul_zero]
  have hker_iff : ∀ v, gFin v = 0 ↔ g (ι₁ v) = 0 := fun v ↦
    ⟨fun hv ↦ b₀.repr.injective (Finsupp.ext fun t ↦ by
      rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
      by_cases ht : t ∈ S₀
      · simpa [gFin] using congr_fun hv (e₀.symm ⟨t, ht⟩)
      · exact hgFin_supp v t ht),
    fun hv ↦ funext fun _ ↦ by simp [gFin, hv]⟩
  let liftKer : LinearMap.ker gFin →ₗ[A] LinearMap.ker g :=
    (ι₁.comp (LinearMap.ker gFin).subtype).codRestrict (LinearMap.ker g) fun v ↦
      LinearMap.mem_ker.mpr ((hker_iff v.val).mp (LinearMap.mem_ker.mp v.property))
  let vOf : Fin l → Fin (Fintype.card S₁) → A := fun i j ↦ b₁.repr (x i).val (e₁ j).val
  have hvOf_eq : ∀ i, ι₁ (vOf i) = (x i).val := fun i ↦ b₁.repr.injective (Finsupp.ext fun s ↦ by
    rw [hι₁_repr]; split_ifs with hs
    · simp [vOf]
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hs (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, h⟩)).symm)
  let x' : Fin l → LinearMap.ker gFin := fun i ↦
    ⟨vOf i, LinearMap.mem_ker.mpr ((hker_iff (vOf i)).mpr
      (by rw [hvOf_eq i]; exact LinearMap.mem_ker.mp (x i).property))⟩
  have hlift_x' : ∀ i, liftKer (x' i) = x i := fun i ↦ Subtype.ext (hvOf_eq i)
  have hlift_inj : Function.Injective liftKer := fun _ _ huv ↦
    Subtype.ext (hι₁_inj (congr_arg Subtype.val huv))
  have hrel' : ∑ i : Fin l, f i • x' i = 0 := hlift_inj <| by
    rw [map_sum, map_zero]; simpa only [map_smul, hlift_x'] using hrel
  have : Module.Free A (LinearMap.ker gFin) := free_ker_linearMap_powerSeries_nonnegSubring gFin
  have : Module.Flat A (LinearMap.ker gFin) := Module.Flat.of_free
  obtain ⟨r, a, y', hy', haf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel'
  exact ⟨r, a, fun j ↦ liftKer (y' j), fun i ↦ by
    rw [← hlift_x' i, hy' i, map_sum]; simp_rw [map_smul], haf⟩

end FlatSecondSyzygy

/-! ### Section 3: Projective Dimension `≤ 1` for Torsion-Free `nonnegSubring ℝ k`-Modules -/

section TorsionFreePD

private lemma exists_antitone_coinitial_seq {S : Set ℝ} (hS : S.Nonempty) :
    ∃ γ : ℕ → ℝ, Antitone γ ∧ (∀ n, γ n ∈ S) ∧ ∀ g ∈ S, ∃ n, γ n ≤ g := by
  classical
  by_cases hmin : ∃ g₀ ∈ S, ∀ g ∈ S, g₀ ≤ g
  · obtain ⟨g₀, hg₀S, hg₀le⟩ := hmin
    exact ⟨fun _ ↦ g₀, fun _ _ _ ↦ le_rfl, fun _ ↦ hg₀S, fun g hg ↦ ⟨0, hg₀le g hg⟩⟩
  · have hstep : ∀ n : ℕ, ∃ b ∈ S,
        (BddBelow S → b < sInf S + 1 / ((n : ℝ) + 1)) ∧ (¬ BddBelow S → b < -(n : ℝ)) := by
      intro n
      by_cases hbdd : BddBelow S
      · obtain ⟨b, hbS, hblt⟩ := exists_lt_of_csInf_lt hS
          (lt_add_of_pos_right (sInf S) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        exact ⟨b, hbS, fun _ ↦ hblt, fun h ↦ (h hbdd).elim⟩
      · have hnot : -(n : ℝ) ∉ lowerBounds S := fun h ↦ hbdd ⟨-(n : ℝ), h⟩
        simp only [lowerBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnot
        obtain ⟨b, hbS, hblt⟩ := hnot
        exact ⟨b, hbS, fun h ↦ (hbdd h).elim, fun _ ↦ hblt⟩
    choose β hβS hβbdd hβunbdd using hstep
    let γ : ℕ → ℝ := Nat.rec (β 0) fun n prev ↦ min prev (β (n + 1))
    have hγ_anti : Antitone γ := antitone_nat_of_succ_le fun n ↦ min_le_left _ _
    have hγ_le_β : ∀ n : ℕ, γ n ≤ β n := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ n => exact min_le_right _ _
    have hγ_mem : ∀ n : ℕ, γ n ∈ S := fun n ↦ by
      induction n with
      | zero => exact hβS 0
      | succ n ih =>
        rcases min_cases (γ n) (β (n + 1)) with ⟨h, _⟩ | ⟨h, _⟩
        · change min (γ n) (β (n + 1)) ∈ S; rw [h]; exact ih
        · change min (γ n) (β (n + 1)) ∈ S; rw [h]; exact hβS (n + 1)
    refine ⟨γ, hγ_anti, hγ_mem, fun g hgS ↦ ?_⟩
    by_cases hbdd : BddBelow S
    · have hlt : sInf S < g := lt_of_le_of_ne (csInf_le hbdd hgS) fun heq ↦
        hmin ⟨g, hgS, fun x hx ↦ heq ▸ csInf_le hbdd hx⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, (hγ_le_β n).trans (le_of_lt ((hβbdd n hbdd).trans (by linarith)))⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (-g)
      exact ⟨n, (hγ_le_β n).trans (le_of_lt ((hβunbdd n hbdd).trans (by linarith)))⟩

/-- Over `V = nonnegSubring ℝ k`, every `V`-submodule `L ≤ k⟦ℝ⟧` has projective dimension at
most `1`. -/
theorem hasProjectiveDimensionLE_one_submodule_hahnSeries {k : Type u} [Field k]
    (L : Submodule (nonnegSubring ℝ k) k⟦ℝ⟧) :
    CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of (nonnegSubring ℝ k) L) 1 := by
  let V := nonnegSubring ℝ k
  by_cases hbot : L = ⊥
  · have : Subsingleton L := ⟨fun a b ↦ Subtype.ext <| by
      have ha : a.val = 0 := (Submodule.mem_bot V).mp (hbot ▸ a.property)
      have hb : b.val = 0 := (Submodule.mem_bot V).mp (hbot ▸ b.property)
      exact ha.trans hb.symm⟩
    have : CategoryTheory.Projective (ModuleCat.of V L) := inferInstance
    exact CategoryTheory.hasProjectiveDimensionLT_of_ge (ModuleCat.of V L) 1 2 (by omega)
  · have hS_ne : {g : ℝ | single g (1 : k) ∈ L}.Nonempty := by
      obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let uinv : V := ((unitPart x)⁻¹ : Vˣ)
      have hfac : uinv • x = single x.order (1 : k) := by
        change (uinv : k⟦ℝ⟧) * x = single x.order 1
        rw [coe_unitPart_inv_of_ne_zero hx0, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      exact ⟨x.order, by change single x.order (1 : k) ∈ L; rw [← hfac]; exact L.smul_mem uinv hxL⟩
    obtain ⟨γ, hγ_anti, hγ_mem, hγ_coinit⟩ := exists_antitone_coinitial_seq hS_ne
    let F : ℕ → Submodule V k⟦ℝ⟧ := fun n ↦ Submodule.span V {single (γ n) (1 : k)}
    have hF_mono : Monotone F := fun n m hnm ↦ by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact single_mem_of_le_of_single_mem (F m) (hγ_anti hnm) (Submodule.subset_span rfl)
    have hF_sup : ⨆ n, F n = L := by
      refine le_antisymm (iSup_le fun n ↦ by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact hγ_mem n) ?_
      intro x hxL
      by_cases hx0 : x = 0
      · exact hx0 ▸ zero_mem _
      · let uinv : V := ((unitPart x)⁻¹ : Vˣ)
        have hord_mem : single x.order (1 : k) ∈ L := by
          have hfac : uinv • x = single x.order (1 : k) := by
            change (uinv : k⟦ℝ⟧) * x = single x.order 1
            rw [coe_unitPart_inv_of_ne_zero hx0, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
          exact hfac ▸ L.smul_mem uinv hxL
        obtain ⟨n, hn⟩ := hγ_coinit x.order hord_mem
        refine Submodule.mem_iSup_of_mem n ?_
        have hsing : single x.order (1 : k) ∈ F n :=
          single_mem_of_le_of_single_mem (F n) hn (Submodule.subset_span rfl)
        have hfac : (unitPart x : V) • single x.order (1 : k) = x := by
          change ((unitPart x : V) : k⟦ℝ⟧) * single x.order 1 = x
          rw [mul_comm, single_order_mul_unitPart hx0]
        exact hfac ▸ (F n).smul_mem (unitPart x : V) hsing
    have hF_pd : ∀ n : ℕ,
        CategoryTheory.HasProjectiveDimensionLT
          ((TauCeti.ModuleCat.submoduleFunctor F hF_mono).obj n) 1 := fun n ↦ by
      rw [TauCeti.ModuleCat.submoduleFunctor_obj,
        ← CategoryTheory.projective_iff_hasProjectiveDimensionLT_one]
      let e : V ≃ₗ[V] F n := LinearEquiv.ofBijective
        { toFun := fun v ↦ ⟨v • single (γ n) (1 : k), (F n).smul_mem v (Submodule.subset_span rfl)⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
          map_smul' := fun r a ↦ Subtype.ext (mul_smul r a _) }
        ⟨fun _ _ hab ↦ Subtype.ext <| mul_right_cancel₀
          (single_ne_zero (one_ne_zero : (1 : k) ≠ 0)) (congr_arg Subtype.val hab),
         fun ⟨_, hy⟩ ↦ by
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨a, Subtype.ext ha⟩⟩
      have : Module.Free V (F n) := Module.Free.of_equiv e
      have : Module.Projective V (F n) := inferInstance
      infer_instance
    simpa only [TauCeti.ModuleCat.submoduleCocone_pt] using
      ModuleCat.hasProjectiveDimensionLT_succ_of_isColimit
        (TauCeti.ModuleCat.submoduleFunctor F hF_mono)
        (TauCeti.ModuleCat.submoduleCoconeIsColimit F hF_mono L hF_sup) 1 hF_pd

private lemma projective_directSum {R : Type u} [Ring R] {ι : Type u}
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Projective R (M i)] : Module.Projective R (DirectSum ι M) := by
  classical
  refine Module.Projective.of_lifting_property fun f g hf ↦ ?_
  choose h hh using fun i : ι ↦
    Module.projective_lifting_property f (g.comp (DirectSum.lof R ι M i)) hf
  refine ⟨DirectSum.toModule R ι _ h, ?_⟩
  apply DirectSum.linearMap_ext; intro i; ext x
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof]; exact LinearMap.congr_fun (hh i) x

private def wfFiltLt {R M K ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [LinearOrder ι] (r : M →ₗ[R] ι →₀ K) (α : ι) : Submodule R M where
  carrier := {m | ∀ β ∈ (r m).support, β < α}
  zero_mem' := by simp
  add_mem' := fun hx hy β hβ ↦
    (Finset.mem_union.mp (Finsupp.support_add (map_add r _ _ ▸ hβ))).elim (hx β) (hy β)
  smul_mem' := fun _ _ hx β hβ ↦ hx β (Finsupp.support_smul (map_smul r _ _ ▸ hβ))

private def wfFiltLe {R M K ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [LinearOrder ι] (r : M →ₗ[R] ι →₀ K) (α : ι) : Submodule R M where
  carrier := {m | ∀ β ∈ (r m).support, β ≤ α}
  zero_mem' := by simp
  add_mem' := fun hx hy β hβ ↦
    (Finset.mem_union.mp (Finsupp.support_add (map_add r _ _ ▸ hβ))).elim (hx β) (hy β)
  smul_mem' := fun _ _ hx β hβ ↦ hx β (Finsupp.support_smul (map_smul r _ _ ▸ hβ))

private lemma wfFiltLe_le_wfFiltLt {R M K ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [LinearOrder ι] (r : M →ₗ[R] ι →₀ K) {β α : ι} (hβα : β < α) :
    wfFiltLe r β ≤ wfFiltLt r α := fun _ hm γ hγ ↦ (hm γ hγ).trans_lt hβα

private lemma wfFilt_lift_le {R M K ι : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [LinearOrder ι] [WellFoundedLT ι] [DecidableEq ι]
    (r : M →ₗ[R] ι →₀ K) (hr : Function.Injective r)
    (P : ι → Type u) [∀ α, AddCommGroup (P α)] [∀ α, Module R (P α)]
    (fα : ∀ α, P α →ₗ[R] wfFiltLe r α)
    (hsurj : ∀ α (m : wfFiltLe r α), ∃ p : P α, m.val - (fα α p).val ∈ wfFiltLt r α) :
    ∀ (α : ι) (m : wfFiltLe r α),
      ∃ y : DirectSum ι P, (∀ β : ι, α < β → y β = 0) ∧
        DirectSum.toModule R ι M (fun γ ↦ (wfFiltLe r γ).subtype.comp (fα γ)) y = m.val := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro m
    obtain ⟨p, hsub_lt⟩ := hsurj α m
    let f := DirectSum.toModule R ι M (fun γ ↦ (wfFiltLe r γ).subtype.comp (fα γ))
    have hf_of : f (DirectSum.of P α p) = (fα α p).val := DirectSum.toModule_lof R α p
    by_cases hm' : m.val - (fα α p).val = 0
    · refine ⟨DirectSum.of P α p, fun β hαβ ↦ DirectSum.of_eq_of_ne α β p (ne_of_gt hαβ), ?_⟩
      exact hf_of.trans (sub_eq_zero.mp hm').symm
    · have hne : (r (m.val - (fα α p).val)).support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr fun h0 ↦ hm' (hr (by rw [h0, map_zero]))
      let β : ι := (r (m.val - (fα α p).val)).support.max' hne
      have hβα : β < α := hsub_lt β (Finset.max'_mem _ hne)
      obtain ⟨y', hy'supp, hy'f⟩ :=
          ih β hβα ⟨m.val - (fα α p).val, fun γ hγ ↦ Finset.le_max' _ γ hγ⟩
      refine ⟨DirectSum.of P α p + y', fun γ hαγ ↦ ?_, ?_⟩
      · rw [DirectSum.add_apply, DirectSum.of_eq_of_ne α γ p (ne_of_gt hαγ),
          hy'supp γ (hβα.trans hαγ), add_zero]
      · rw [map_add, hf_of, hy'f, add_sub_cancel]

private lemma wfFilt_flt_surj {R M K ι : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [LinearOrder ι] [DecidableEq ι]
    (r : M →ₗ[R] ι →₀ K) (hr : Function.Injective r)
    (P : ι → Type u) [∀ α, AddCommGroup (P α)] [∀ α, Module R (P α)]
    (fα : ∀ α, P α →ₗ[R] wfFiltLe r α)
    (hlift : ∀ (α : ι) (m : wfFiltLe r α),
      ∃ y : DirectSum ι P, (∀ β : ι, α < β → y β = 0) ∧
        DirectSum.toModule R ι M (fun γ ↦ (wfFiltLe r γ).subtype.comp (fα γ)) y = m.val)
    (α : ι) :
    Function.Surjective (DirectSum.toModule R {β : ι // β < α} (wfFiltLt r α)
      fun β ↦ (Submodule.inclusion (wfFiltLe_le_wfFiltLt r β.property)).comp (fα β.val)) := by
  classical
  let f := DirectSum.toModule R ι M fun γ ↦ (wfFiltLe r γ).subtype.comp (fα γ)
  let flt := DirectSum.toModule R {β : ι // β < α} (wfFiltLt r α) fun β ↦
    (Submodule.inclusion (wfFiltLe_le_wfFiltLt r β.property)).comp (fα β.val)
  let embLt := DirectSum.toModule R {β : ι // β < α}
      (DirectSum ι P) fun β ↦ DirectSum.lof R ι P β.val
  have hemb_of : ∀ (β : {β : ι // β < α}) (p : P β.val),
      embLt (DirectSum.of (fun t : {t // t < α} ↦ P t.val) β p) = DirectSum.of P β.val p :=
    fun β p ↦ DirectSum.toModule_lof R (M := fun t : {t // t < α} ↦ P t.val) β p
  have hemb_f : ∀ x, f (embLt x) = (flt x).val := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of β p =>
      rw [hemb_of, show f (DirectSum.of P β.val p) =
          (fα β.val p).val from DirectSum.toModule_lof R β.val p]
      have hflt_of : flt (DirectSum.of (fun t : {t // t < α} ↦ P t.val) β p) =
          Submodule.inclusion (wfFiltLe_le_wfFiltLt r β.property) (fα β.val p) :=
        DirectSum.toModule_lof R (M := fun t : {t // t < α} ↦ P t.val) β p
      rw [hflt_of]; rfl
    | add _ _ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  rintro ⟨m, hm⟩
  by_cases hm0 : m = 0
  · exact ⟨0, Subtype.ext (by simp [hm0])⟩
  · have hne : (r m).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hm0 (hr (by rw [h0, map_zero]))
    let β : ι := (r m).support.max' hne
    have hβα : β < α := hm β (Finset.max'_mem _ hne)
    obtain ⟨y, hysupp, hyf⟩ := hlift β ⟨m, fun γ hγ ↦ Finset.le_max' _ γ hγ⟩
    let ylt := ∑ γ ∈ y.support, if h : γ < α then
      DirectSum.of (fun t : {t // t < α} ↦ P t.val) ⟨γ, h⟩ (y γ) else 0
    have hemb_ylt : embLt ylt = y := by
      rw [show ylt = _ from rfl, map_sum]
      conv_rhs => rw [← DFinsupp.sum_single (f := y)]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hγα : γ < α := by
        by_contra hge
        exact (DFinsupp.mem_support_iff.mp hγ) (hysupp γ (hβα.trans_le (not_lt.mp hge)))
      rw [dite_eq_left hγα]; exact hemb_of ⟨γ, hγα⟩ (y γ)
    exact ⟨ylt, Subtype.ext (by rw [← hemb_f ylt, hemb_ylt, hyf])⟩

private lemma wfFilt_ker_bijective {R M K ι : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [LinearOrder ι] [WellFoundedLT ι] [DecidableEq ι]
    (r : M →ₗ[R] ι →₀ K)
    (P : ι → Type u) [∀ α, AddCommGroup (P α)] [∀ α, Module R (P α)]
    (fα : ∀ α, P α →ₗ[R] wfFiltLe r α)
    (Ksub : ∀ α, Submodule R (P α))
    (hK_iff : ∀ α (p : P α), p ∈ Ksub α ↔ (fα α p).val ∈ wfFiltLt r α)
    (gα : ∀ α, Ksub α →ₗ[R] DirectSum {β : ι // β < α} (fun β ↦ P β.val))
    (hgα : ∀ α (x : Ksub α),
      (DirectSum.toModule R {β : ι // β < α} (wfFiltLt r α)
        (fun β ↦ (Submodule.inclusion (wfFiltLe_le_wfFiltLt r β.property)).comp (fα β.val))
            (gα α x)).val =
        (fα α x.val).val) :
    Nonempty ((DirectSum ι fun α ↦ Ksub α) ≃ₗ[R]
      LinearMap.ker (DirectSum.toModule R ι M fun α ↦ (wfFiltLe r α).subtype.comp (fα α))) := by
  classical
  let f := DirectSum.toModule R ι M fun α ↦ (wfFiltLe r α).subtype.comp (fα α)
  let embLt : ∀ α, DirectSum {β : ι // β < α} (fun β ↦ P β.val) →ₗ[R] DirectSum ι P := fun α ↦
    DirectSum.toModule R _ _ fun β ↦ DirectSum.lof R ι P β.val
  let d : (DirectSum ι fun α ↦ Ksub α) →ₗ[R] DirectSum ι P :=
    DirectSum.toModule R ι (DirectSum ι P) fun α ↦
      (DirectSum.lof R ι P α).comp (Ksub α).subtype - (embLt α).comp (gα α)
  have hf_of : ∀ α (p : P α), f (DirectSum.of P α p) = (fα α p).val := fun α p ↦
    DirectSum.toModule_lof R α p
  have hemb_of : ∀ α (β : {β : ι // β < α}) (p : P β.val),
      embLt α (DirectSum.of (fun t : {t // t < α} ↦ P t.val) β p) = DirectSum.of P β.val p :=
    fun α β p ↦ DirectSum.toModule_lof R (M := fun t : {t // t < α} ↦ P t.val) β p
  have hd_of : ∀ α (k : Ksub α),
      d (DirectSum.of (fun t ↦ Ksub t) α k) = DirectSum.of P α k.val - embLt α (gα α k) :=
    fun α k ↦ DirectSum.toModule_lof R (M := fun t ↦ Ksub t) α k
  have hemb_zero : ∀ α x γ, α ≤ γ → embLt α x γ = 0 := fun α x γ hαγ ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of β p => rw [hemb_of]; exact DirectSum.of_eq_of_ne β.val γ p (ne_of_gt
        (β.property.trans_le hαγ))
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hfd : f.comp d = 0 := by
    apply DirectSum.linearMap_ext
    intro α; ext x
    let flt := DirectSum.toModule R {β : ι // β < α} (wfFiltLt r α)
      fun β ↦ (Submodule.inclusion (wfFiltLe_le_wfFiltLt r β.property)).comp (fα β.val)
    have hemb_f : ∀ z, f (embLt α z) = (flt z).val := fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of β p =>
        rw [hemb_of, hf_of]
        have hflt_of : flt (DirectSum.of (fun t : {t // t < α} ↦ P t.val) β p) =
            Submodule.inclusion (wfFiltLe_le_wfFiltLt r β.property) (fα β.val p) :=
          DirectSum.toModule_lof R (M := fun t : {t // t < α} ↦ P t.val) β p
        rw [hflt_of]; rfl
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    change f (d (DirectSum.of (fun t ↦ Ksub t) α x)) = 0
    rw [hd_of, map_sub, hf_of, hemb_f, hgα α x, sub_self]
  have hd_gt : ∀ α (k : Ksub α) γ, α < γ → d (DirectSum.of (fun t ↦ Ksub t) α k) γ = 0 :=
    fun α k γ hαγ ↦ by
      rw [hd_of, DirectSum.sub_apply, DirectSum.of_eq_of_ne α γ _ (ne_of_gt hαγ),
        hemb_zero α (gα α k) γ hαγ.le, sub_self]
  have hd_eq : ∀ α (k : Ksub α), d (DirectSum.of (fun t ↦ Ksub t) α k) α = k.val := fun α k ↦ by
    rw [hd_of, DirectSum.sub_apply, DirectSum.of_eq_same, hemb_zero α (gα α k) α le_rfl, sub_zero]
  have hd_inj : Function.Injective d := by
    rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
    have hne : x.support.Nonempty :=
      Finset.ne_empty_iff_nonempty.mp (DFinsupp.support_eq_empty.not.mpr hx0)
    let α₀ := x.support.max' hne
    have h0 : d x α₀ = 0 := by rw [hx]; rfl
    rw [← DFinsupp.sum_single (f := x), DFinsupp.sum, map_sum, DirectSum.sum_apply,
      Finset.sum_eq_single α₀] at h0
    · change d (DirectSum.of (fun t ↦ Ksub t) α₀ (x α₀)) α₀ = 0 at h0
      rw [hd_eq α₀ (x α₀)] at h0
      exact (DFinsupp.mem_support_iff.mp (Finset.max'_mem _ hne)) (Subtype.ext h0)
    · intro β hβ hβα
      exact hd_gt β (x β) α₀ (lt_of_le_of_ne (Finset.le_max' _ β hβ) hβα)
    · intro h; exact (h (Finset.max'_mem _ hne)).elim
  have hker_le : ∀ (α : ι) (y : DirectSum ι P),
      (∀ β, α < β → y β = 0) → f y = 0 → y ∈ LinearMap.range d := fun α ↦ by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro y hysupp hyf
      by_cases hy0 : y = 0
      · exact hy0 ▸ zero_mem _
      · have hne : y.support.Nonempty :=
          Finset.ne_empty_iff_nonempty.mp (DFinsupp.support_eq_empty.not.mpr hy0)
        let α₀ := y.support.max' hne
        have hα₀_le : α₀ ≤ α := by
          by_contra hgt
          exact (DFinsupp.mem_support_iff.mp (Finset.max'_mem _ hne)) (hysupp α₀ (not_le.mp hgt))
        let yRest := ∑ β ∈ y.support.erase α₀, DirectSum.of P β (y β)
        have hy_split : y = DirectSum.of P α₀ (y α₀) + yRest := by
          have hsum := (DFinsupp.sum_single (f := y)).symm
          rw [DFinsupp.sum] at hsum
          rwa [← Finset.add_sum_erase _ _ (Finset.max'_mem _ hne)] at hsum
        have hfRest : f yRest ∈ wfFiltLt r α₀ := by
          rw [show yRest = _ from rfl, map_sum]
          refine Submodule.sum_mem _ fun β hβ ↦ ?_
          rw [hf_of]
          exact wfFiltLe_le_wfFiltLt r (lt_of_le_of_ne
            (Finset.le_max' _ β (Finset.mem_of_mem_erase hβ)) (Finset.ne_of_mem_erase hβ))
            (fα β (y β)).property
        have hyα₀_ker : y α₀ ∈ Ksub α₀ := (hK_iff α₀ (y α₀)).mpr <| by
          have hsum0 : (fα α₀ (y α₀)).val + f yRest = 0 := by
            have := congr_arg f hy_split; rw [hyf, map_add, hf_of] at this; exact this.symm
          rw [eq_neg_of_add_eq_zero_left hsum0]; exact (wfFiltLt r α₀).neg_mem hfRest
        let k₀ : Ksub α₀ := ⟨y α₀, hyα₀_ker⟩
        let y' := y - d (DirectSum.of (fun t ↦ Ksub t) α₀ k₀)
        have hy'f : f y' = 0 := by
          rw [map_sub, hyf, ← LinearMap.comp_apply, hfd, LinearMap.zero_apply, sub_self]
        have hy'supp : ∀ γ, α₀ ≤ γ → y' γ = 0 := fun γ hα₀γ ↦ by
          change y γ - d (DirectSum.of (fun t ↦ Ksub t) α₀ k₀) γ = 0
          rcases eq_or_lt_of_le hα₀γ with rfl | hlt
          · rw [hd_eq α₀ k₀, sub_self]
          · have hyγ : y γ = 0 := by
              by_contra hneγ
              exact not_lt_of_ge (Finset.le_max' _ γ (DFinsupp.mem_support_iff.mpr hneγ)) hlt
            rw [hyγ, hd_gt α₀ k₀ γ hlt, sub_self]
        have hy'mem : y' ∈ LinearMap.range d := by
          by_cases hy'0 : y' = 0
          · exact hy'0 ▸ zero_mem _
          · have hne' : y'.support.Nonempty :=
              Finset.ne_empty_iff_nonempty.mp (DFinsupp.support_eq_empty.not.mpr hy'0)
            let β₀ := y'.support.max' hne'
            have hβ₀lt : β₀ < α₀ := by
              by_contra hge
              exact (DFinsupp.mem_support_iff.mp (Finset.max'_mem _ hne'))
                (hy'supp β₀ (not_lt.mp hge))
            exact ih β₀ (hβ₀lt.trans_le hα₀_le) y' (fun γ hβ₀γ ↦ by
              by_contra hneγ
              exact not_lt_of_ge (Finset.le_max' _ γ (DFinsupp.mem_support_iff.mpr hneγ)) hβ₀γ) hy'f
        rw [show y = y' + d (DirectSum.of (fun t ↦ Ksub t) α₀ k₀) from (sub_add_cancel _ _).symm]
        exact (LinearMap.range d).add_mem hy'mem (LinearMap.mem_range_self d _)
  let dKer := d.codRestrict (LinearMap.ker f) fun x ↦
    LinearMap.mem_ker.mpr (by rw [← LinearMap.comp_apply, hfd, LinearMap.zero_apply])
  refine ⟨LinearEquiv.ofBijective dKer
    ⟨fun _ _ hxy ↦ hd_inj (congr_arg Subtype.val hxy), fun ⟨y, hy⟩ ↦ ?_⟩⟩
  by_cases hy0 : y = 0
  · exact ⟨0, Subtype.ext (by simp [hy0])⟩
  · have hne : y.support.Nonempty :=
      Finset.ne_empty_iff_nonempty.mp (DFinsupp.support_eq_empty.not.mpr hy0)
    obtain ⟨x, hx⟩ := hker_le (y.support.max' hne) y (fun β hαβ ↦ by
      by_contra hneβ
      exact not_lt_of_ge (Finset.le_max' _ β (DFinsupp.mem_support_iff.mpr hneβ)) hαβ)
      (LinearMap.mem_ker.mp hy)
    exact ⟨x, Subtype.ext hx⟩

private lemma hasProjectiveDimensionLE_one_of_wellFounded_filt
    {R M K ι : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] [LinearOrder ι] [WellFoundedLT ι]
    (r : M →ₗ[R] ι →₀ K) (hr : Function.Injective r)
    (hQ : ∀ α : ι, CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of R (wfFiltLe r α ⧸ (wfFiltLt r α).comap (wfFiltLe r α).subtype)) 1) :
    CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  classical
  let MltSub : (α : ι) → Submodule R (wfFiltLe r α) :=
    fun α ↦ (wfFiltLt r α).comap (wfFiltLe r α).subtype
  let Q : ι → Type u := fun α ↦ wfFiltLe r α ⧸ MltSub α
  let P : ι → Type u := fun α ↦ Q α →₀ R
  let π : (α : ι) → P α →ₗ[R] Q α := fun α ↦ Finsupp.linearCombination R id
  have hπ_single : ∀ (α : ι) (q : Q α), π α (Finsupp.single q 1) = q := fun α q ↦ by
    rw [show π α = Finsupp.linearCombination R id from rfl, Finsupp.linearCombination_single,
      one_smul, id_eq]
  let Ksub : (α : ι) → Submodule R (P α) := fun α ↦ LinearMap.ker (π α)
  have hK_proj : ∀ α : ι, Module.Projective R (Ksub α) := fun α ↦ by
    have hpd0 : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R (Ksub α)) 0 :=
      ((π α).hasProjectiveDimensionLE_succ_iff_ker
        (fun q ↦ ⟨Finsupp.single q 1, hπ_single α q⟩) 0).mp (hQ α)
    have _ : CategoryTheory.Projective (ModuleCat.of R (Ksub α)) :=
      (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd0
    exact (Finsupp.linearCombination R
      (id : Ksub α → Ksub α)).moduleProjective_of_projective_of_surjective
      fun x ↦ ⟨Finsupp.single x 1, by simp⟩
  let sec : (α : ι) → Q α → wfFiltLe r α := fun α q ↦ ((MltSub α).mkQ_surjective q).choose
  have hsec : ∀ (α : ι) (q : Q α), (MltSub α).mkQ (sec α q) = q := fun α q ↦
    ((MltSub α).mkQ_surjective q).choose_spec
  let fα : (α : ι) → P α →ₗ[R] wfFiltLe r α := fun α ↦ Finsupp.linearCombination R (sec α)
  have hfα_proj : ∀ α : ι, (MltSub α).mkQ.comp (fα α) = π α := fun α ↦ by
    ext q; simp [fα, π, hsec α q]
  have hlift := wfFilt_lift_le r hr P fα fun α m ↦ by
    refine ⟨Finsupp.single ((MltSub α).mkQ m) 1, ?_⟩
    have hq : (MltSub α).mkQ (m - fα α (Finsupp.single ((MltSub α).mkQ m) 1)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hfα_proj α, hπ_single, sub_self]
    exact (Submodule.Quotient.mk_eq_zero (MltSub α)).mp hq
  let f := DirectSum.toModule R ι M fun α ↦ (wfFiltLe r α).subtype.comp (fα α)
  have hf_surj : Function.Surjective f := fun m ↦ by
    by_cases hm0 : m = 0
    · exact ⟨0, by rw [map_zero, hm0]⟩
    · have hne : (r m).support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr fun h0 ↦ hm0 (hr (by rw [h0, map_zero]))
      obtain ⟨y, -, hyf⟩ := hlift ((r m).support.max' hne) ⟨m, fun β hβ ↦ Finset.le_max' _ β hβ⟩
      exact ⟨y, hyf⟩
  have hK_iff : ∀ α (p : P α), p ∈ Ksub α ↔ (fα α p).val ∈ wfFiltLt r α := fun α p ↦ by
    change π α p = 0 ↔ fα α p ∈ MltSub α
    rw [← hfα_proj α, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  choose gα hgα using fun α ↦ Module.projective_lifting_property
    (DirectSum.toModule R {β : ι // β < α} (wfFiltLt r α)
      fun β ↦ (Submodule.inclusion (wfFiltLe_le_wfFiltLt r β.property)).comp (fα β.val))
    (((wfFiltLe r α).subtype.comp ((fα α).comp (Ksub α).subtype)).codRestrict (wfFiltLt r α)
      (fun x ↦ (hK_iff α x.val).mp x.property)) (wfFilt_flt_surj r hr P fα hlift α)
  obtain ⟨eKer⟩ := wfFilt_ker_bijective r P fα Ksub hK_iff gα
    fun α x ↦ congr_arg Subtype.val (LinearMap.congr_fun (hgα α) x)
  have : Module.Projective R (DirectSum ι P) := projective_directSum P
  have : Module.Projective R (DirectSum ι fun α ↦ Ksub α) := projective_directSum (fun α ↦ Ksub α)
  have : Module.Projective R (LinearMap.ker f) := Module.Projective.of_equiv eKer
  rw [f.hasProjectiveDimensionLE_succ_iff_ker hf_surj 0]
  exact (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero
    (ModuleCat.of R (LinearMap.ker f))).mp inferInstance

/-- Every torsion-free module over `V = nonnegSubring ℝ k` has projective dimension at most `1`. -/
theorem hasProjectiveDimensionLE_one_of_isTorsionFree_nonnegSubring
    {k : Type u} [Field k] (M : Type u) [AddCommGroup M] [Module (nonnegSubring ℝ k) M]
    [Module.IsTorsionFree (nonnegSubring ℝ k) M] :
    CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of (nonnegSubring ℝ k) M) 1 := by
  classical
  let V := nonnegSubring ℝ k
  let K := k⟦ℝ⟧
  have hflat : Module.Flat V M :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout (R := V) (M := M)).mpr
      ((Submodule.isTorsionFree_iff_torsion_eq_bot (R := V) (M := M)).mp inferInstance)
  let ιM : M →ₗ[V] TensorProduct V K M :=
    (LinearMap.rTensor M (Algebra.linearMap V K)).comp (TensorProduct.lid V M).symm.toLinearMap
  have hιM_inj : Function.Injective ιM :=
    (Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap V K)
      Subtype.val_injective).comp (TensorProduct.lid V M).symm.injective
  let b := Module.Free.chooseBasis K (TensorProduct V K M)
  let ι := Module.Free.ChooseBasisIndex K (TensorProduct V K M)
  let _ : LinearOrder ι := IsWellOrder.linearOrder (WellOrderingRel (α := ι))
  have _ : WellFoundedLT ι := IsWellOrder.wf (r := WellOrderingRel (α := ι))
  let reprM : M →ₗ[V] (ι →₀ K) := (b.repr.toLinearMap.restrictScalars V).comp ιM
  have hrepr_inj : Function.Injective reprM := b.repr.injective.comp hιM_inj
  refine hasProjectiveDimensionLE_one_of_wellFounded_filt reprM hrepr_inj fun α ↦ ?_
  let coord : wfFiltLe reprM α →ₗ[V] K :=
    { toFun := fun x ↦ reprM x.val α
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  have hker : LinearMap.ker coord = (wfFiltLt reprM α).comap (wfFiltLe reprM α).subtype := by
    ext x
    simp only [LinearMap.mem_ker, coord, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun h0 β hβ ↦ lt_of_le_of_ne (x.property β hβ) fun heq ↦
      (Finsupp.mem_support_iff.mp hβ) (heq ▸ h0),
      fun hlt ↦ Finsupp.notMem_support_iff.mp fun hmem ↦ lt_irrefl α (hlt α hmem)⟩
  let eQ := (Submodule.quotEquivOfEq _ _ hker.symm).trans coord.quotKerEquivRange
  have _ := hasProjectiveDimensionLE_one_submodule_hahnSeries (LinearMap.range coord)
  exact CategoryTheory.hasProjectiveDimensionLT_of_iso eQ.symm.toModuleIso 2

end TorsionFreePD

/-! ### Section 4: Non-Vacuity Witnesses (`Γ = ℝ`, `k = ℚ`) -/

section Witnesses

/-- Over `Γ = ℝ` and `k = ℚ`, the formal power series ring
`PowerSeries (HahnSeries.nonnegSubring ℝ ℚ)` is coherent. -/
theorem isCoherentRing_powerSeries_nonnegSubring_real_rat :
    TauCeti.IsCoherentRing (PowerSeries (nonnegSubring ℝ ℚ)) :=
  isCoherentRing_powerSeries_nonnegSubring

/-- Over `Γ = ℝ` and `k = ℚ`, the valuation ring `HahnSeries.nonnegSubring ℝ ℚ` is not
Noetherian (its maximal ideal `posOrderIdeal ℝ ℚ` is not finitely generated). -/
theorem not_isNoetherianRing_nonnegSubring_real_rat :
    ¬ IsNoetherianRing (nonnegSubring ℝ ℚ) := by
  classical
  intro hnoeth
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg (nonnegSubring ℝ ℚ)).mp hnoeth
    (posOrderIdeal ℝ ℚ)
  let sPos : Finset (nonnegSubring ℝ ℚ) := s.filter (fun x ↦ x ≠ 0)
  by_cases hne : sPos.Nonempty
  · let ords : Finset ℝ := sPos.image fun x : nonnegSubring ℝ ℚ ↦ (x : ℚ⟦ℝ⟧).order
    let δ : ℝ := ords.min' (hne.image _)
    have hδ_pos : 0 < δ := by
      obtain ⟨x, hxPos, hxδ⟩ := Finset.mem_image.mp (Finset.min'_mem ords (hne.image _))
      have hx_mem : x ∈ posOrderIdeal ℝ ℚ := hs ▸ Ideal.subset_span (Finset.mem_filter.mp hxPos).1
      have hx_ne : (x : ℚ⟦ℝ⟧) ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hxPos).2 (Subtype.ext h0)
      have hord_pos := mem_posOrderIdeal_iff_orderTop_pos.mp hx_mem
      rw [← order_eq_orderTop_of_ne_zero hx_ne, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hord_pos
      rw [show δ = (x : ℚ⟦ℝ⟧).order from hxδ.symm]; exact hord_pos
    have hle_span : ∀ y : nonnegSubring ℝ ℚ, y ∈ Ideal.span (s : Set (nonnegSubring ℝ ℚ)) →
        (δ : WithTop ℝ) ≤ (y : ℚ⟦ℝ⟧).orderTop := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hxs =>
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hx_ne : (x : ℚ⟦ℝ⟧) ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
          rw [← order_eq_orderTop_of_ne_zero hx_ne, WithTop.coe_le_coe]
          exact Finset.min'_le ords _
            (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hx0⟩, rfl⟩)
      | zero => simp
      | add _ _ _ _ ha hb => exact (le_min ha hb).trans min_orderTop_le_orderTop_add
      | smul r a _ ha =>
        calc (δ : WithTop ℝ) = 0 + δ := (zero_add _).symm
          _ ≤ (r : ℚ⟦ℝ⟧).orderTop + (a : ℚ⟦ℝ⟧).orderTop := add_le_add r.property ha
          _ ≤ ((r * a : nonnegSubring ℝ ℚ) : ℚ⟦ℝ⟧).orderTop := orderTop_add_le_mul
    let half : nonnegSubring ℝ ℚ := ⟨single (δ / 2) 1, single_mem_nonnegSubring (by linarith) 1⟩
    have hcontra := hle_span half (hs.symm ▸ single_mem_posOrderIdeal (by linarith) 1)
    change (δ : WithTop ℝ) ≤ (single (δ / 2) (1 : ℚ)).orderTop at hcontra
    rw [orderTop_single one_ne_zero, WithTop.coe_le_coe] at hcontra; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hbot : Ideal.span (s : Set (nonnegSubring ℝ ℚ)) = ⊥ :=
      Submodule.span_eq_bot.mpr fun x hxs ↦ by
        by_contra hx0
        exact Finset.notMem_empty x (hne ▸ Finset.mem_filter.mpr ⟨hxs, hx0⟩)
    have h1 : (⟨single (1 : ℝ) (1 : ℚ), single_mem_nonnegSubring zero_le_one 1⟩ :
        nonnegSubring ℝ ℚ) ∈ posOrderIdeal ℝ ℚ := single_mem_posOrderIdeal zero_lt_one 1
    rw [← hs, hbot, Ideal.mem_bot] at h1
    exact single_ne_zero one_ne_zero (congr_arg Subtype.val h1)

end Witnesses

end HahnSeries
