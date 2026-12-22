module

public import PaperLib.Algebra.VectorLattice.Completeness
public import PaperLib.Algebra.VectorLattice.Projection
public import PaperLib.Algebra.VectorLattice.RelativelyUniform

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weak Order Units, Principal Order Ideals, and Freudenthal's Spectral Theorem

This module develops foundational Riesz-space theory for weak order units (`IsWeakOrderUnit`),
principal order ideal helpers (`isRegularSublattice_principalOrderIdeal`,
`IsFragment.mem_principalOrderIdeal`), band-projection fragments (`compOf e x`), and
Freudenthal's spectral approximation theorem (`freudenthalStep`) in Dedekind complete Riesz spaces:

1. **Band-projection fragments (`compOf e x`)**: `principalBandProj`, `compOf`,
   `isFragment_compOf`, monotonicity, and `isLUB_inf_nsmul_compOf`.
2. **Weak order units**: `VectorLattice.IsWeakOrderUnit`, `isWeakOrderUnit_iff`,
   `IsWeakOrderUnit.isLUB_inf_nsmul`, `IsWeakOrderUnit.principalBand_self_eq_top`, and
   `isFragment_iff_exists_bandProj`.
3. **Principal order ideal complements**: `VectorLattice.isRegularSublattice_principalOrderIdeal`
   and `VectorLattice.IsFragment.mem_principalOrderIdeal` extending
   `VectorLattice.principalOrderIdeal`.
4. **Freudenthal's spectral theorem**: explicit dyadic step approximations
   `VectorLattice.freudenthalStep`, `freudenthalStep_mem_principalOrderIdeal`, monotonicity
   (`freudenthalStep_mono`), step decomposition over pairwise disjoint fragments of `e`
   (`freudenthalStep_isStep`), uniform error bound `abs_sub_freudenthalStep_le`, monotone supremum
   `isLUB_freudenthalStep`, and order convergence `orderTendsto_freudenthalStep` /
   `orderTendsto_freudenthal`.
5. **Non-vacuity and separation witnesses**: weak order units on `ℝ` and `ℝ × ℝ`, and a non-unit
   witness `(1, 0)` in `ℝ × ℝ`.

## Main declarations

- `VectorLattice.IsWeakOrderUnit`, `VectorLattice.isWeakOrderUnit_iff`,
  `VectorLattice.IsWeakOrderUnit.isLUB_inf_nsmul`,
  `VectorLattice.IsWeakOrderUnit.principalBand_self_eq_top`,
  `VectorLattice.IsWeakOrderUnit.principalBandProj_self`,
  `VectorLattice.IsWeakOrderUnit.isFragment_iff_exists_bandProj`
- `VectorLattice.isRegularSublattice_principalOrderIdeal`,
  `VectorLattice.IsFragment.mem_principalOrderIdeal`
- `VectorLattice.principalBandProj`, `VectorLattice.compOf`, `VectorLattice.isFragment_compOf`,
  `VectorLattice.isLUB_inf_nsmul_compOf`
- `VectorLattice.freudenthalStep`, `VectorLattice.freudenthalStep_mem_principalOrderIdeal`,
  `VectorLattice.freudenthalStep_mono`, `VectorLattice.freudenthalStep_le`,
  `VectorLattice.inf_nsmul_le_freudenthalStep_add`, `VectorLattice.freudenthalStep_isStep`,
  `VectorLattice.abs_sub_freudenthalStep_le`, `VectorLattice.isLUB_freudenthalStep`,
  `VectorLattice.orderTendsto_freudenthalStep`, `VectorLattice.orderTendsto_freudenthal`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

private lemma inf_add_le_add_inf_right {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c ⊓ (a + b) ≤ (c ⊓ a) + (c ⊓ b) := by
  simpa only [inf_comm c] using inf_add_le_add_inf ha hb hc

private lemma inf_nsmul_le_of_arch {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    {a b z : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hstep : ∀ n : ℕ, z ≤ a - (a ⊓ (n • b))) : z ⊓ b = 0 := by
  set u := z ⊓ b
  have hu0 : 0 ≤ u := le_inf hz hb
  refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hu0 ha fun n ↦ ?_
  have hz_le : z ≤ (a - n • b)⁺ := by
    have h1 := hstep n
    rwa [sub_inf, sub_self, sup_comm, ← posPart_def] at h1
  have hdisj_pos : Disjoint (a - n • b)⁺ (n • b - a)⁺ := by
    have h := disjoint_posPart_negPart (a - n • b)
    rwa [negPart_def, neg_sub] at h
  have hdisj_nu : Disjoint (n • u) (n • b - a)⁺ := by
    have h1 : Disjoint u (n • b - a)⁺ :=
      disjoint_of_abs_le_left (by
        rw [abs_of_nonneg hu0, abs_of_nonneg (posPart_nonneg _)]
        exact inf_le_left.trans hz_le) hdisj_pos
    simpa [Nat.cast_smul_eq_nsmul] using disjoint_smul_left (n : ℝ) h1
  have hnu_le : n • u ≤ a + (n • b - a)⁺ := by
    have hnb : n • b = (a ⊓ (n • b)) + (n • b - a)⁺ := by
      have hsub : n • b - (a ⊓ (n • b)) = (n • b - a)⁺ := by
        rw [sub_inf, sub_self]
        rfl
      rw [← hsub, add_sub_cancel]
    calc n • u ≤ n • b := nsmul_le_nsmul_right inf_le_right n
      _ = (a ⊓ (n • b)) + (n • b - a)⁺ := hnb
      _ ≤ a + (n • b - a)⁺ := add_le_add inf_le_left le_rfl
  have hinf0 : (n • u) ⊓ (n • b - a)⁺ = 0 :=
    (disjoint_iff_of_nonneg (nsmul_nonneg hu0 n) (posPart_nonneg _)).mp hdisj_nu
  calc n • u = (n • u) ⊓ (a + (n • b - a)⁺) := (inf_of_le_left hnu_le).symm
    _ ≤ ((n • u) ⊓ a) + ((n • u) ⊓ (n • b - a)⁺) :=
        inf_add_le_add_inf_right ha (posPart_nonneg _) (nsmul_nonneg hu0 n)
    _ = (n • u) ⊓ a := by rw [hinf0, add_zero]
    _ ≤ a := inf_le_right

/-! ### Section 1: Dedekind Complete Principal Band Projections -/

section DedekindProjection

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- Canonical band projection onto the principal band generated by `x : E`. -/
noncomputable def principalBandProj (x : E) : E →ₗ[ℝ] E :=
  bandProj (principalBand x)
    (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _ (isBand_principalBand x))

lemma principalBandProj_def (x : E) :
    principalBandProj x =
      bandProj (principalBand x)
        (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
          (isBand_principalBand x)) := rfl

/-- Component of `e` in the principal band generated by `x`. -/
noncomputable def compOf (e x : E) : E := principalBandProj x e

lemma compOf_def (e x : E) : compOf e x = principalBandProj x e := rfl

/-- `compOf e x` is a fragment of `e`. -/
theorem isFragment_compOf (e x : E) : IsFragment (compOf e x) e :=
  isFragment_bandProj (principalBand x) _ e

/-- `compOf e x` is nonnegative whenever `0 ≤ e`. -/
theorem compOf_nonneg {e : E} (he : 0 ≤ e) (x : E) : 0 ≤ compOf e x :=
  bandProj_nonneg (principalBand x) _ he

/-- `compOf e x ≤ e` whenever `0 ≤ e`. -/
theorem compOf_le {e : E} (he : 0 ≤ e) (x : E) : compOf e x ≤ e :=
  bandProj_le (principalBand x) _ he

/-- `compOf e 0 = 0`. -/
@[simp] theorem compOf_zero (e : E) : compOf e 0 = 0 := by
  rw [compOf_def, principalBandProj_def, bandProj_eq_zero_iff]
  intro y hy
  have hy' : y ∈ (⊥ : Submodule ℝ E) := principalBand_zero (E := E) ▸ hy
  rw [(Submodule.mem_bot ℝ).mp hy']
  exact disjoint_zero_right e

/-- Monotonicity of `compOf e` on nonnegative elements. -/
theorem compOf_mono {e x y : E} (he : 0 ≤ e) (hx : 0 ≤ x) (hxy : x ≤ y) :
    compOf e x ≤ compOf e y := by
  have hsub : principalBand x ≤ principalBand y :=
    (principalBand_le_iff (isBand_principalBand y)).mpr
      ((isBand_principalBand y).isOrderIdeal.mem_of_nonneg_of_le hx hxy (mem_principalBand_self y))
  have hmem : compOf e x ∈ principalBand y :=
    hsub (bandProj_mem (principalBand x) _ e)
  have hle : compOf e x ≤ e := compOf_le he x
  calc compOf e x = principalBandProj y (compOf e x) :=
        ((bandProj_eq_self_iff
          (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
            (isBand_principalBand y))).mpr hmem).symm
    _ ≤ principalBandProj y e := bandProj_mono (principalBand y) _ hle

/-- If `p` is a fragment of `e`, then `compOf e p = p`. -/
theorem compOf_eq_self_of_isFragment {e p : E} (hp : IsFragment p e) : compOf e p = p := by
  rw [compOf_def, principalBandProj_def]
  refine bandProj_eq_of_decomp _ (mem_principalBand_self p)
    (fun y hy ↦ ?_) (add_sub_cancel p e).symm
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  rw [principalBand_eq_doubleDisjointComplement] at hy
  exact (hy (e - p) fun z hz ↦ (Set.mem_singleton_iff.mp hz ▸ hp.symm)).symm

/-- For two fragments `p, q` of `e`, `principalBandProj p q = p ⊓ q`. -/
theorem principalBandProj_eq_inf_of_isFragment {e p q : E} (he : 0 ≤ e)
    (hp : IsFragment p e) (hq : IsFragment q e) : principalBandProj p q = p ⊓ q := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hp0 : 0 ≤ p := (hp.nonneg_of_nonneg he).1
  have hq0 : 0 ≤ q := (hq.nonneg_of_nonneg he).1
  have hqle : q ≤ e := (hq.nonneg_of_nonneg he).2
  have hinf_mem : p ⊓ q ∈ principalBand p :=
    (isBand_principalBand p).isOrderIdeal.mem_of_nonneg_of_le
      (le_inf hp0 hq0) inf_le_left (mem_principalBand_self p)
  have hsub_nn : 0 ≤ q - p ⊓ q := sub_nonneg.mpr inf_le_right
  have hsub_le : q - p ⊓ q ≤ e - p := by
    have h1 : q - p ⊓ q = (q - p)⁺ := by rw [sub_inf, sub_self]; rfl
    have h2 : (q - p)⁺ ≤ e - p := sup_le (sub_le_sub_right hqle p)
      (sub_nonneg.mpr (hp.nonneg_of_nonneg he).2)
    exact h1 ▸ h2
  have hsub_disj : q - p ⊓ q ∈ disjointComplement (principalBand p : Set E) := by
    intro y hy
    rw [principalBand_eq_doubleDisjointComplement] at hy
    refine (hy (q - p ⊓ q) fun z hz ↦ ?_).symm
    rw [Set.mem_singleton_iff.mp hz]
    exact disjoint_of_abs_le_left
      (by rw [abs_of_nonneg hsub_nn, abs_of_nonneg (sub_nonneg.mpr (hp.nonneg_of_nonneg he).2)]
          exact hsub_le) hp.symm
  exact bandProj_eq_of_decomp _ hinf_mem hsub_disj (add_sub_cancel (p ⊓ q) q).symm

/-- Approximation formula `compOf e y = sup_n (e ⊓ n • y)` for `0 ≤ e, y`. -/
theorem isLUB_inf_nsmul_compOf {e y : E} (he : 0 ≤ e) (hy : 0 ≤ y) :
    IsLUB (Set.range fun n : ℕ ↦ e ⊓ n • y) (compOf e y) := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hc0 : 0 ≤ compOf e y := compOf_nonneg he y
  have hce : compOf e y ≤ e := compOf_le he y
  have hsub_disj : e - compOf e y ∈ disjointComplement (principalBand y : Set E) :=
    sub_bandProj_mem_disjointComplement (principalBand y) _ e
  have hinf_ub : ∀ n : ℕ, e ⊓ (n • y) ≤ compOf e y := fun n ↦ by
    have hdisj : Disjoint (e - compOf e y) (n • y) := by
      simpa [Nat.cast_smul_eq_nsmul] using
        disjoint_smul_right (n : ℝ) (hsub_disj y (mem_principalBand_self y))
    have hinf0 : (e - compOf e y) ⊓ (n • y) = 0 :=
      (disjoint_iff_of_nonneg (sub_nonneg.mpr hce) (nsmul_nonneg hy n)).mp hdisj
    calc e ⊓ (n • y)
        = (compOf e y + (e - compOf e y)) ⊓ (n • y) := by rw [add_sub_cancel]
      _ ≤ (compOf e y ⊓ (n • y)) + ((e - compOf e y) ⊓ (n • y)) :=
          inf_add_le_add_inf hc0 (sub_nonneg.mpr hce) (nsmul_nonneg hy n)
      _ = compOf e y ⊓ (n • y) := by rw [hinf0, add_zero]
      _ ≤ compOf e y := inf_le_left
  refine ⟨by rintro _ ⟨n, rfl⟩; exact hinf_ub n, fun w hw ↦ ?_⟩
  set w' := w ⊓ compOf e y
  have hw'_le_c : w' ≤ compOf e y := inf_le_right
  have hw'_le_w : w' ≤ w := inf_le_left
  have hw'_lb : ∀ n : ℕ, e ⊓ (n • y) ≤ w' := fun n ↦ le_inf (hw ⟨n, rfl⟩) (hinf_ub n)
  set z := compOf e y - w'
  have hz0 : 0 ≤ z := sub_nonneg.mpr hw'_le_c
  have hu0_eq : z ⊓ y = 0 := inf_nsmul_le_of_arch he hy hz0 fun n ↦ by
    calc z = compOf e y - w' := rfl
      _ ≤ e - w' := sub_le_sub_right hce w'
      _ ≤ e - (e ⊓ (n • y)) := sub_le_sub_left (hw'_lb n) e
  have hz_disj : z ∈ disjointComplement (principalBand y : Set E) := by
    intro v hv
    rw [principalBand_eq_doubleDisjointComplement] at hv
    refine (hv z fun s hs ↦ ?_).symm
    rw [Set.mem_singleton_iff.mp hs]
    exact (disjoint_iff_of_nonneg hz0 hy).mpr hu0_eq
  have hw0 : 0 ≤ w := by
    have h0 := hw ⟨0, rfl⟩
    simpa [inf_eq_right.mpr he] using h0
  have hz_band : z ∈ principalBand y :=
    (isBand_principalBand y).isOrderIdeal.mem_of_nonneg_of_le hz0
      (sub_le_self _ (le_inf hw0 hc0))
      (bandProj_mem (principalBand y) _ e)
  have hz0_eq : z = 0 := disjoint_self_iff.mp (hz_disj z hz_band)
  exact (sub_eq_zero.mp hz0_eq) ▸ hw'_le_w

end DedekindProjection

/-! ### Section 2: Weak Order Units -/

section WeakOrderUnit

/-- An element `e` of a lattice-ordered abelian group `E` is a *weak order unit* if `0 ≤ e` and
no nonzero element is disjoint from `e` (`|x| ⊓ e = 0 → x = 0`). -/
class IsWeakOrderUnit {E : Type*} [AddCommGroup E] [Lattice E] (e : E) : Prop where
  /-- A weak order unit is nonnegative. -/
  nonneg : 0 ≤ e
  /-- Only `0` is disjoint from a weak order unit. -/
  eq_zero_of_inf_abs_eq_zero : ∀ ⦃x : E⦄, |x| ⊓ e = 0 → x = 0

lemma isWeakOrderUnit_def {E : Type*} [AddCommGroup E] [Lattice E] (e : E) :
    IsWeakOrderUnit e ↔ 0 ≤ e ∧ ∀ ⦃x : E⦄, |x| ⊓ e = 0 → x = 0 :=
  ⟨fun h ↦ ⟨h.nonneg, h.eq_zero_of_inf_abs_eq_zero⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =]
lemma isWeakOrderUnit_iff {E : Type*} [AddCommGroup E] [Lattice E] {e : E} :
    IsWeakOrderUnit e ↔ 0 ≤ e ∧ ∀ ⦃x : E⦄, |x| ⊓ e = 0 → x = 0 :=
  isWeakOrderUnit_def e

section WeakOrderUnitProps

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- If `e` is a weak order unit and `Disjoint x e`, then `x = 0`. -/
theorem IsWeakOrderUnit.eq_zero_of_disjoint {e : E} (he : IsWeakOrderUnit e) {x : E}
    (hx : Disjoint x e) : x = 0 :=
  he.eq_zero_of_inf_abs_eq_zero (by rwa [disjoint_iff, abs_of_nonneg he.nonneg] at hx)

/-- For nonnegative `x` and weak order unit `e`, `x ⊓ e = 0 → x = 0`. -/
theorem IsWeakOrderUnit.eq_zero_of_inf_eq_zero {e : E} (he : IsWeakOrderUnit e) {x : E}
    (hx : 0 ≤ x) (hxe : x ⊓ e = 0) : x = 0 :=
  he.eq_zero_of_inf_abs_eq_zero (by rwa [abs_of_nonneg hx])

/-- In an Archimedean Riesz space, `e ≥ 0` is a weak order unit iff `x ⊓ n • e ↑ x` for all
`x ≥ 0`. -/
theorem IsWeakOrderUnit.isLUB_inf_nsmul [Module ℝ E] [PosSMulMono ℝ E]
    [IsArchimedeanLatticeGroup E] {e : E} (he : IsWeakOrderUnit e) {x : E} (hx : 0 ≤ x) :
    IsLUB (Set.range fun n : ℕ ↦ x ⊓ n • e) x := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact inf_le_left, fun w hw ↦ ?_⟩
  set w' := w ⊓ x
  have hw'_le_x : w' ≤ x := inf_le_right
  have hw'_le_w : w' ≤ w := inf_le_left
  have hw'_lb : ∀ n : ℕ, x ⊓ (n • e) ≤ w' := fun n ↦ le_inf (hw ⟨n, rfl⟩) inf_le_left
  set z := x - w'
  have hz0 : 0 ≤ z := sub_nonneg.mpr hw'_le_x
  have hu0_eq : z ⊓ e = 0 := inf_nsmul_le_of_arch hx he.nonneg hz0 fun n ↦
    sub_le_sub_left (hw'_lb n) x
  have hz0_eq : z = 0 := he.eq_zero_of_inf_eq_zero hz0 hu0_eq
  exact (sub_eq_zero.mp hz0_eq) ▸ hw'_le_w

/-- For a weak order unit `e` in a Dedekind complete Riesz space, `principalBand e = ⊤`. -/
theorem IsWeakOrderUnit.principalBand_self_eq_top [Module ℝ E] [PosSMulMono ℝ E]
    [IsDedekindComplete E] {e : E} (he : IsWeakOrderUnit e) : principalBand e = ⊤ := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  rw [principalBand_eq_doubleDisjointComplement, eq_top_iff]
  intro x _
  rw [mem_disjointComplementSubmodule_iff]
  intro y hy
  have hy0 : y = 0 := he.eq_zero_of_disjoint (hy e (Set.mem_singleton e))
  rw [hy0]
  exact disjoint_zero_right x

/-- For a weak order unit `e` in a Dedekind complete Riesz space, `principalBandProj e x = x`. -/
@[simp] theorem IsWeakOrderUnit.principalBandProj_self [Module ℝ E] [PosSMulMono ℝ E]
    [IsDedekindComplete E] {e : E} (he : IsWeakOrderUnit e) (x : E) :
    principalBandProj e x = x := by
  rw [principalBandProj_def, bandProj_eq_self_iff]
  rw [he.principalBand_self_eq_top]
  trivial

/-- In a Dedekind complete Riesz space with weak order unit `e`, `p` is a fragment of `e` iff
`p = bandProj B hB e` for some projection band `B`. -/
theorem IsWeakOrderUnit.isFragment_iff_exists_bandProj [Module ℝ E] [PosSMulMono ℝ E]
    [IsDedekindComplete E] {e p : E} (_he : IsWeakOrderUnit e) :
    IsFragment p e ↔ ∃ (B : Submodule ℝ E) (hB : IsProjectionBand B), p = bandProj B hB e :=
  ⟨fun hp ↦ ⟨principalBand p,
      IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _ (isBand_principalBand p),
      (compOf_eq_self_of_isFragment hp).symm⟩,
   fun ⟨B, hB, hp⟩ ↦ hp ▸ isFragment_bandProj B hB e⟩

end WeakOrderUnitProps

end WeakOrderUnit

/-! ### Section 3: Principal Order Ideal Complements -/

section PrincipalOrderIdealComplements

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- `principalOrderIdeal e` is a regular sublattice of `E`. -/
theorem isRegularSublattice_principalOrderIdeal (e : E) :
    IsRegularVectorSublattice (principalOrderIdeal e).toSubmodule :=
  PaperLib.VectorLattice.IsOrderIdeal.isRegularVectorSublattice
    (isOrderIdeal_principalOrderIdeal e)

/-- Every fragment `p` of `e` (with `0 ≤ e`) belongs to `principalOrderIdeal e`. -/
theorem IsFragment.mem_principalOrderIdeal {e p : E} (he : 0 ≤ e) (hp : IsFragment p e) :
    p ∈ principalOrderIdeal e := by
  obtain ⟨hp0, hpe, _⟩ := (isFragment_iff_inf_sub_eq_zero_of_nonneg he).mp hp
  exact (mem_principalOrderIdeal_iff_of_nonneg he).mpr
    ⟨1, zero_le_one, by rwa [abs_of_nonneg hp0, one_smul]⟩

end PrincipalOrderIdealComplements

/-! ### Section 4: Freudenthal's Spectral Theorem -/

section FreudenthalSpectral

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- Dyadic Freudenthal step approximation of `x : E` at resolution `n : ℕ` relative to `e : E`:
$$\sum_{k=1}^{n \cdot 2^n} 2^{-n} \, P_{B_{(x - k 2^{-n} e)^+}}(e).$$ -/
noncomputable def freudenthalStep (e x : E) (n : ℕ) : E :=
  ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
    ((2 : ℝ)⁻¹ ^ n) • compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺

lemma freudenthalStep_def (e x : E) (n : ℕ) :
    freudenthalStep e x n = ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
      ((2 : ℝ)⁻¹ ^ n) • compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺ := rfl

/-- Each Freudenthal dyadic approximant is nonnegative when `0 ≤ e`. -/
theorem freudenthalStep_nonneg {e : E} (he : 0 ≤ e) (x : E) (n : ℕ) :
    0 ≤ freudenthalStep e x n := by
  rw [freudenthalStep_def]
  refine Finset.sum_nonneg fun k _ ↦ smul_nonneg (by positivity) (compOf_nonneg he _)

/-- Each Freudenthal dyadic approximant belongs to `principalOrderIdeal e`. -/
theorem freudenthalStep_mem_principalOrderIdeal {e : E} (he : 0 ≤ e) (x : E) (n : ℕ) :
    freudenthalStep e x n ∈ principalOrderIdeal e := by
  rw [freudenthalStep_def]
  refine Submodule.sum_mem (principalOrderIdeal e).toSubmodule fun k _ ↦ ?_
  rw [RieszSubspace.mem_toSubmodule]
  exact (principalOrderIdeal e).smul_mem _ ((isFragment_compOf e _).mem_principalOrderIdeal he)

private lemma compOf_posPart_sub_antitone {e : E} (he : 0 ≤ e) (x : E) {s t : ℝ} (hst : s ≤ t) :
    compOf e (x - t • e)⁺ ≤ compOf e (x - s • e)⁺ := by
  refine compOf_mono he (posPart_nonneg (x - t • e))
    (sup_le_sup_right (sub_le_sub_left ?_ x) (0 : E))
  have hsub : (0 : E) ≤ (t - s) • e := smul_nonneg (sub_nonneg.mpr hst) he
  rwa [sub_smul, sub_nonneg] at hsub

private lemma freudenthalStep_succ_le {e : E} (he : 0 ≤ e) (x : E) (n : ℕ) :
    freudenthalStep e x n ≤ freudenthalStep e x (n + 1) := by
  rw [freudenthalStep_def, freudenthalStep_def]
  set δ : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have h2δ : (2 : ℝ)⁻¹ ^ n = 2 * δ := by
    simp only [δ, pow_succ]
    ring
  have hterm : ∀ k ∈ Finset.Icc 1 (n * 2 ^ n),
      ((2 : ℝ)⁻¹ ^ n) • compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺ ≤
        δ • compOf e (x - (((2 * k - 1 : ℕ) : ℝ) * δ) • e)⁺ +
          δ • compOf e (x - (((2 * k : ℕ) : ℝ) * δ) • e)⁺ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ 2 * k := by omega
    have hcoeff1 : (((2 * k - 1 : ℕ) : ℝ) * δ) ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
      rw [Nat.cast_sub hk1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2δ]
      have hδ0 : 0 ≤ δ := by positivity
      nlinarith
    have hcoeff2 : (((2 * k : ℕ) : ℝ) * δ) = (k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
      rw [Nat.cast_mul, Nat.cast_ofNat, h2δ]
      ring
    have hle1 : compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺ ≤
        compOf e (x - (((2 * k - 1 : ℕ) : ℝ) * δ) • e)⁺ :=
      compOf_posPart_sub_antitone he x hcoeff1
    have hsplit : ((2 : ℝ)⁻¹ ^ n) • compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺ =
        δ • compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺ +
          δ • compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺ := by
      rw [← add_smul, ← two_mul, h2δ]
    rw [hsplit, hcoeff2]
    exact add_le_add (smul_le_smul_of_nonneg_left hle1 (by positivity)) le_rfl
  calc ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
          ((2 : ℝ)⁻¹ ^ n) • compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺
      ≤ ∑ k ∈ Finset.Icc 1 (n * 2 ^ n),
          (δ • compOf e (x - (((2 * k - 1 : ℕ) : ℝ) * δ) • e)⁺ +
            δ • compOf e (x - (((2 * k : ℕ) : ℝ) * δ) • e)⁺) :=
          Finset.sum_le_sum hterm
    _ = ∑ j ∈ (Finset.Icc 1 (n * 2 ^ n)).biUnion (fun k ↦ {2 * k - 1, 2 * k}),
          δ • compOf e (x - ((j : ℝ) * δ) • e)⁺ := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hne : 2 * k - 1 ≠ 2 * k := by omega
            rw [Finset.sum_pair hne]
          · intro k₁ hk₁ k₂ hk₂ hne
            have hk₁' : 1 ≤ k₁ ∧ k₁ ≤ n * 2 ^ n := Finset.mem_Icc.mp hk₁
            have hk₂' : 1 ≤ k₂ ∧ k₂ ≤ n * 2 ^ n := Finset.mem_Icc.mp hk₂
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
            omega
    _ ≤ ∑ j ∈ Finset.Icc 1 ((n + 1) * 2 ^ (n + 1)),
          δ • compOf e (x - ((j : ℝ) * δ) • e)⁺ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun j _ _ ↦ smul_nonneg (by positivity) (compOf_nonneg he _))
          intro j hj
          rw [Finset.mem_biUnion] at hj
          obtain ⟨k, hk, hjmem⟩ := hj
          rw [Finset.mem_Icc] at hk ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
          have hpow : 2 * (n * 2 ^ n) ≤ (n + 1) * 2 ^ (n + 1) := by
            rw [pow_succ]
            nlinarith
          omega

/-- Monotonicity of `freudenthalStep e x` in the dyadic resolution `n`. -/
theorem freudenthalStep_mono {e : E} (he : 0 ≤ e) (x : E) : Monotone (freudenthalStep e x) :=
  monotone_nat_of_le_succ (freudenthalStep_succ_le he x)

private noncomputable def freudenthalCum (e x : E) (n k : ℕ) : E :=
  if k = 0 then e
  else if k ≤ n * 2 ^ n then compOf e (x - ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • e)⁺
  else 0

private lemma freudenthalCum_isFragment (e x : E) (n k : ℕ) :
    IsFragment (freudenthalCum e x n k) e := by
  dsimp only [freudenthalCum]
  split_ifs
  · exact isFragment_self e
  · exact isFragment_compOf e _
  · exact isFragment_zero e

private lemma freudenthalCum_antitone {e : E} (he : 0 ≤ e) (x : E) (n : ℕ) :
    Antitone (freudenthalCum e x n) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  dsimp only [freudenthalCum]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte]
    split_ifs
    · exact compOf_le he _
    · exact he
  · simp only [hk0, ↓reduceIte]
    split_ifs with hk1 hk2
    · exact compOf_posPart_sub_antitone he x
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n))
    · omega
    · exact compOf_nonneg he _
    · exact le_rfl

private noncomputable def freudenthalPiece (e x : E) (n k : ℕ) : E :=
  freudenthalCum e x n k - freudenthalCum e x n (k + 1)

private lemma freudenthalPiece_isFragment {e : E} (he : 0 ≤ e) (x : E) (n k : ℕ) :
    IsFragment (freudenthalPiece e x n k) e :=
  (freudenthalCum_isFragment e x n k).sdiff_mem he
    (freudenthalCum_isFragment e x n (k + 1))
    (freudenthalCum_antitone he x n (Nat.le_succ k))

private lemma freudenthalPiece_disjoint {e : E} (he : 0 ≤ e) (x : E) (n : ℕ)
    {j k : ℕ} (hjk : j ≠ k) : Disjoint (freudenthalPiece e x n j) (freudenthalPiece e x n k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  have hjk1 : j + 1 ≤ k := hlt
  have hj_sub : freudenthalPiece e x n j ≤ e - freudenthalCum e x n (j + 1) := by
    rw [freudenthalPiece]
    exact sub_le_sub_right (freudenthalCum_isFragment e x n j |>.nonneg_of_nonneg he).2 _
  have hk_le : freudenthalPiece e x n k ≤ freudenthalCum e x n (j + 1) := by
    rw [freudenthalPiece]
    exact (sub_le_self _ (freudenthalCum_isFragment e x n (k + 1) |>.nonneg_of_nonneg he).1).trans
      (freudenthalCum_antitone he x n hjk1)
  have hj0 : 0 ≤ freudenthalPiece e x n j :=
    (freudenthalPiece_isFragment he x n j |>.nonneg_of_nonneg he).1
  have hk0 : 0 ≤ freudenthalPiece e x n k :=
    (freudenthalPiece_isFragment he x n k |>.nonneg_of_nonneg he).1
  have hcum0 : 0 ≤ freudenthalCum e x n (j + 1) :=
    (freudenthalCum_isFragment e x n (j + 1) |>.nonneg_of_nonneg he).1
  have hcumle : freudenthalCum e x n (j + 1) ≤ e :=
    (freudenthalCum_isFragment e x n (j + 1) |>.nonneg_of_nonneg he).2
  have h1 : Disjoint (e - freudenthalCum e x n (j + 1)) (freudenthalCum e x n (j + 1)) :=
    (freudenthalCum_isFragment e x n (j + 1)).symm
  refine disjoint_of_abs_le_left (x' := e - freudenthalCum e x n (j + 1))
    (by rw [abs_of_nonneg hj0, abs_of_nonneg (sub_nonneg.mpr hcumle)]; exact hj_sub) ?_
  exact disjoint_of_abs_le_right (y' := freudenthalCum e x n (j + 1))
    (by rw [abs_of_nonneg hk0, abs_of_nonneg hcum0]; exact hk_le) h1

private lemma sum_freudenthalPiece (e x : E) (n : ℕ) :
    ∑ k ∈ Finset.range (n * 2 ^ n + 1), freudenthalPiece e x n k = e := by
  have htel : ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      (freudenthalCum e x n k - freudenthalCum e x n (k + 1)) =
      freudenthalCum e x n 0 - freudenthalCum e x n (n * 2 ^ n + 1) :=
    Finset.sum_range_sub' (freudenthalCum e x n) (n * 2 ^ n + 1)
  have h0 : freudenthalCum e x n 0 = e := by simp [freudenthalCum]
  have hN : freudenthalCum e x n (n * 2 ^ n + 1) = 0 := by simp [freudenthalCum]
  dsimp only [freudenthalPiece]
  rw [htel, h0, hN, sub_zero]

private lemma freudenthalStep_eq_sum_piece (e x : E) (n : ℕ) :
    freudenthalStep e x n = ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k := by
  set N := n * 2 ^ n
  set δ : ℝ := (2 : ℝ)⁻¹ ^ n
  have hsub : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * δ) •
      (freudenthalCum e x n k - freudenthalCum e x n (k + 1)) =
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * δ) • freudenthalCum e x n k) -
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * δ) • freudenthalCum e x n (k + 1)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * δ) • freudenthalCum e x n k =
      ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * δ) • freudenthalCum e x n k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N),
      Nat.cast_zero, zero_mul, zero_smul, zero_add]
    rfl
  have h2 : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * δ) • freudenthalCum e x n (k + 1) =
      ∑ k ∈ Finset.Icc 1 N, (((k - 1 : ℕ) : ℝ) * δ) • freudenthalCum e x n k := by
    rw [Finset.sum_range_succ]
    have hN0 : freudenthalCum e x n (N + 1) = 0 := by simp [freudenthalCum, N]
    rw [hN0, smul_zero, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun k _ ↦ by simp)
  have hdiff : freudenthalStep e x n =
      ∑ k ∈ Finset.Icc 1 N,
        (((k : ℝ) * δ) - (((k - 1 : ℕ) : ℝ) * δ)) • freudenthalCum e x n k := by
    rw [freudenthalStep_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hle : k ≤ N := hk.2
    have hne : k ≠ 0 := by omega
    have hcum : freudenthalCum e x n k = compOf e (x - ((k : ℝ) * δ) • e)⁺ := by
      simp [freudenthalCum, N, δ, hne, hle]
    have hsubc : ((k : ℝ) * δ) - (((k - 1 : ℕ) : ℝ) * δ) = δ := by
      rw [Nat.cast_sub hk.1, Nat.cast_one]
      ring
    rw [hcum, hsubc]
  dsimp only [freudenthalPiece]
  rw [hsub, h1, h2, hdiff, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]

/-- Step-function decomposition of `freudenthalStep e x n` over a finite orthogonal partition of
`e`. -/
theorem freudenthalStep_isStep {e : E} (he : 0 ≤ e) (x : E) (n : ℕ) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (p : Fin m → E),
      (∀ i, 0 ≤ c i) ∧ (∀ i, IsFragment (p i) e) ∧
      (∀ i j, i ≠ j → Disjoint (p i) (p j)) ∧ (∑ i, p i = e) ∧
      freudenthalStep e x n = ∑ i, c i • p i := by
  set N := n * 2 ^ n + 1
  refine ⟨N, fun i ↦ (i : ℝ) * (2 : ℝ)⁻¹ ^ n, fun i ↦ freudenthalPiece e x n i,
    fun i ↦ by positivity, fun i ↦ freudenthalPiece_isFragment he x n i,
    fun i j hij ↦ freudenthalPiece_disjoint he x n (Fin.val_injective.ne hij), ?_, ?_⟩
  · simpa [Fin.sum_univ_eq_sum_range] using sum_freudenthalPiece e x n
  · rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ ((i : ℝ) * (2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n i)]
    exact freudenthalStep_eq_sum_piece e x n

private lemma sum_principalBandProj_piece {e : E} (he : 0 ≤ e) (x : E) (n : ℕ) (z : E) :
    ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      principalBandProj (freudenthalPiece e x n k) z = principalBandProj e z := by
  set N := n * 2 ^ n + 1
  set r := principalBandProj e z -
    ∑ k ∈ Finset.range N, principalBandProj (freudenthalPiece e x n k) z
  have hr_band : r ∈ principalBand e := by
    refine (principalBand e).sub_mem (bandProj_mem (principalBand e) _ z)
      (Submodule.sum_mem (principalBand e) fun k _ ↦ ?_)
    have hsub : principalBand (freudenthalPiece e x n k) ≤ principalBand e :=
      (principalBand_le_iff (isBand_principalBand e)).mpr
        ((isBand_principalBand e).isOrderIdeal.mem_of_nonneg_of_le
          (freudenthalPiece_isFragment he x n k |>.nonneg_of_nonneg he).1
          (freudenthalPiece_isFragment he x n k |>.nonneg_of_nonneg he).2
          (mem_principalBand_self e))
    exact hsub (bandProj_mem (principalBand (freudenthalPiece e x n k)) _ z)
  have hr_disj_piece : ∀ k ∈ Finset.range N,
      r ∈ disjointComplement (principalBand (freudenthalPiece e x n k) : Set E) := by
    intro k hk
    have hsplit : r = (principalBandProj e z - principalBandProj (freudenthalPiece e x n k) z) -
        ∑ j ∈ (Finset.range N).erase k, principalBandProj (freudenthalPiece e x n j) z := by
      have hsum := Finset.add_sum_erase (Finset.range N)
        (fun j ↦ principalBandProj (freudenthalPiece e x n j) z) hk
      dsimp only [r]
      rw [← hsum]
      abel
    rw [hsplit]
    refine (disjointComplementSubmodule
        (principalBand (freudenthalPiece e x n k) : Set E)).sub_mem ?_
      (Submodule.sum_mem _ fun j hj ↦ ?_)
    · have h1 : (z - principalBandProj (freudenthalPiece e x n k) z) -
          (z - principalBandProj e z) =
          principalBandProj e z - principalBandProj (freudenthalPiece e x n k) z := by abel
      rw [← h1]
      have hsub : principalBand (freudenthalPiece e x n k) ≤ principalBand e :=
        (principalBand_le_iff (isBand_principalBand e)).mpr
          ((isBand_principalBand e).isOrderIdeal.mem_of_nonneg_of_le
            (freudenthalPiece_isFragment he x n k |>.nonneg_of_nonneg he).1
            (freudenthalPiece_isFragment he x n k |>.nonneg_of_nonneg he).2
            (mem_principalBand_self e))
      exact (disjointComplementSubmodule _).sub_mem
        (sub_bandProj_mem_disjointComplement (principalBand (freudenthalPiece e x n k)) _ z)
        (disjointComplement_anti hsub
          (sub_bandProj_mem_disjointComplement (principalBand e) _ z))
    · have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      have hdisj : Disjoint (freudenthalPiece e x n j) (freudenthalPiece e x n k) :=
        freudenthalPiece_disjoint he x n hne
      let _ : IsArchimedeanLatticeGroup E :=
        IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
      intro y hy
      rw [principalBand_eq_doubleDisjointComplement] at hy
      have hj_mem : principalBandProj (freudenthalPiece e x n j) z ∈
          principalBand (freudenthalPiece e x n j) :=
        bandProj_mem (principalBand (freudenthalPiece e x n j)) _ z
      rw [principalBand_eq_doubleDisjointComplement] at hj_mem
      refine hj_mem y fun u hu ↦ ?_
      rw [Set.mem_singleton_iff.mp hu]
      exact hy (freudenthalPiece e x n j) fun v hv ↦
        (Set.mem_singleton_iff.mp hv ▸ hdisj)
  have hr_disj_e : r ∈ disjointComplement (principalBand e : Set E) := by
    let _ : IsArchimedeanLatticeGroup E :=
      IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
    intro y hy
    rw [principalBand_eq_doubleDisjointComplement] at hy
    refine (hy r fun u hu ↦ ?_).symm
    rw [Set.mem_singleton_iff.mp hu, ← sum_freudenthalPiece e x n]
    refine Finset.sum_induction (fun k ↦ freudenthalPiece e x n k) (fun s ↦ Disjoint r s)
      (fun _ _ h₁ h₂ ↦ disjoint_add_right h₁ h₂) (disjoint_zero_right r) fun k hk ↦ ?_
    exact hr_disj_piece k hk (freudenthalPiece e x n k) (mem_principalBand_self _)
  have hr0 : r = 0 := disjoint_self_iff.mp (hr_disj_e r hr_band)
  exact (sub_eq_zero.mp hr0).symm

/-- Upper bound: for `0 ≤ x` and `0 ≤ e`, `freudenthalStep e x n ≤ x`. -/
theorem freudenthalStep_le {e : E} (he : 0 ≤ e) {x : E} (hx : 0 ≤ x) (n : ℕ) :
    freudenthalStep e x n ≤ x := by
  rw [freudenthalStep_eq_sum_piece]
  have hterm : ∀ k ∈ Finset.range (n * 2 ^ n + 1),
      ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k ≤
        principalBandProj (freudenthalPiece e x n k) x := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [Nat.cast_zero, zero_mul, zero_smul]
      exact bandProj_nonneg (principalBand (freudenthalPiece e x n 0)) _ hx
    · set δ : ℝ := (2 : ℝ)⁻¹ ^ n
      have hpiece_le : freudenthalPiece e x n k ≤ compOf e (x - ((k : ℝ) * δ) • e)⁺ := by
        rw [freudenthalPiece]
        have hcum : freudenthalCum e x n k ≤ compOf e (x - ((k : ℝ) * δ) • e)⁺ := by
          dsimp only [freudenthalCum]
          split_ifs with h0 hle
          · omega
          · exact le_rfl
          · exact compOf_nonneg he _
        exact (sub_le_self _
          (freudenthalCum_isFragment e x n (k + 1) |>.nonneg_of_nonneg he).1).trans hcum
      have hsub_band : principalBand (freudenthalPiece e x n k) ≤
          principalBand (x - ((k : ℝ) * δ) • e)⁺ :=
        (principalBand_le_iff (isBand_principalBand _)).mpr
          ((isBand_principalBand _).isOrderIdeal.mem_of_nonneg_of_le
            (freudenthalPiece_isFragment he x n k |>.nonneg_of_nonneg he).1
            hpiece_le (bandProj_mem (principalBand _) _ e))
      have hproj_posPart : principalBandProj (freudenthalPiece e x n k)
          (x - ((k : ℝ) * δ) • e) =
          principalBandProj (freudenthalPiece e x n k) (x - ((k : ℝ) * δ) • e)⁺ := by
        conv_lhs => rw [← posPart_sub_negPart (x - ((k : ℝ) * δ) • e)]
        rw [map_sub]
        have hneg_mem : (x - ((k : ℝ) * δ) • e)⁻ ∈
            disjointComplement (principalBand (freudenthalPiece e x n k) : Set E) := by
          let _ : IsArchimedeanLatticeGroup E :=
            IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
          refine disjointComplement_anti hsub_band fun y hy ↦ ?_
          rw [principalBand_eq_doubleDisjointComplement] at hy
          exact (hy _ fun z hz ↦ (Set.mem_singleton_iff.mp hz ▸
            (disjoint_posPart_negPart _).symm)).symm
        have hneg0 : principalBandProj (freudenthalPiece e x n k)
            (x - ((k : ℝ) * δ) • e)⁻ = 0 :=
          (bandProj_eq_zero_iff
            (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
              (isBand_principalBand _))).mpr hneg_mem
        rw [hneg0, sub_zero]
      have hproj_nonneg : 0 ≤ principalBandProj (freudenthalPiece e x n k)
          (x - ((k : ℝ) * δ) • e) := by
        rw [hproj_posPart]
        exact bandProj_nonneg _ _ (posPart_nonneg _)
      rw [map_sub, map_smul, sub_nonneg] at hproj_nonneg
      have hproj_e : principalBandProj (freudenthalPiece e x n k) e = freudenthalPiece e x n k :=
        compOf_eq_self_of_isFragment (freudenthalPiece_isFragment he x n k)
      rwa [hproj_e] at hproj_nonneg
  calc ∑ k ∈ Finset.range (n * 2 ^ n + 1),
          ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k
      ≤ ∑ k ∈ Finset.range (n * 2 ^ n + 1),
          principalBandProj (freudenthalPiece e x n k) x := Finset.sum_le_sum hterm
    _ = principalBandProj e x := sum_principalBandProj_piece he x n x
    _ ≤ x := bandProj_le (principalBand e) _ hx

/-- Truncated lower bound: `x ⊓ n • e ≤ freudenthalStep e x n + (2⁻¹ ^ n) • e` for `0 ≤ e, x`. -/
theorem inf_nsmul_le_freudenthalStep_add {e : E} (he : 0 ≤ e) {x : E} (hx : 0 ≤ x) (n : ℕ) :
    x ⊓ (n • e) ≤ freudenthalStep e x n + ((2 : ℝ)⁻¹ ^ n) • e := by
  set y : E := x ⊓ (n • e)
  have hy0 : 0 ≤ y := le_inf hx (nsmul_nonneg he n)
  have hy_mem : y ∈ principalBand e :=
    (isBand_principalBand e).isOrderIdeal.mem_of_nonneg_of_le hy0 inf_le_right
      ((principalBand e).nsmul_mem (mem_principalBand_self e) n)
  have hproj_y : principalBandProj e y = y :=
    (bandProj_eq_self_iff
      (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
        (isBand_principalBand e))).mpr hy_mem
  have hterm : ∀ k ∈ Finset.range (n * 2 ^ n + 1),
      principalBandProj (freudenthalPiece e x n k) y ≤
        ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k +
          ((2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k := by
    intro k hk
    rw [Finset.mem_range] at hk
    set δ : ℝ := (2 : ℝ)⁻¹ ^ n
    have hproj_e : principalBandProj (freudenthalPiece e x n k) e = freudenthalPiece e x n k :=
      compOf_eq_self_of_isFragment (freudenthalPiece_isFragment he x n k)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | rfl
    · have hk1 : k + 1 ≤ n * 2 ^ n := hklt
      have hcum : freudenthalCum e x n (k + 1) =
          compOf e (x - (((k + 1 : ℕ) : ℝ) * δ) • e)⁺ := by
        simp [freudenthalCum, δ, hk1]
      have hpiece_compl : freudenthalPiece e x n k ≤
          e - compOf e (x - (((k + 1 : ℕ) : ℝ) * δ) • e)⁺ := by
        rw [freudenthalPiece, ← hcum]
        exact sub_le_sub_right (freudenthalCum_isFragment e x n k |>.nonneg_of_nonneg he).2 _
      have hdisj_compl : freudenthalPiece e x n k ∈
          disjointComplement (principalBand (x - (((k + 1 : ℕ) : ℝ) * δ) • e)⁺ : Set E) := by
        let _ : IsArchimedeanLatticeGroup E :=
          IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
        have hmem_d : e - compOf e (x - (((k + 1 : ℕ) : ℝ) * δ) • e)⁺ ∈
            disjointComplement (principalBand (x - (((k + 1 : ℕ) : ℝ) * δ) • e)⁺ : Set E) :=
          sub_bandProj_mem_disjointComplement (principalBand _) _ e
        exact (isBand_disjointComplementSubmodule _).isOrderIdeal.mem_of_nonneg_of_le
          (freudenthalPiece_isFragment he x n k |>.nonneg_of_nonneg he).1
          hpiece_compl hmem_d
      have hpos_disj : (x - (((k + 1 : ℕ) : ℝ) * δ) • e)⁺ ∈
          disjointComplement (principalBand (freudenthalPiece e x n k) : Set E) := by
        let _ : IsArchimedeanLatticeGroup E :=
          IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
        intro v hv
        rw [principalBand_eq_doubleDisjointComplement] at hv
        exact (hv _ fun z hz ↦ (Set.mem_singleton_iff.mp hz ▸
          (hdisj_compl _ (mem_principalBand_self _)).symm)).symm
      have hproj_pos_zero : principalBandProj (freudenthalPiece e x n k)
          (x - (((k + 1 : ℕ) : ℝ) * δ) • e)⁺ = 0 :=
        (bandProj_eq_zero_iff
          (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
            (isBand_principalBand _))).mpr hpos_disj
      have hproj_sub : principalBandProj (freudenthalPiece e x n k)
          (x - (((k + 1 : ℕ) : ℝ) * δ) • e) ≤ 0 := by
        conv_lhs => rw [← posPart_sub_negPart (x - (((k + 1 : ℕ) : ℝ) * δ) • e)]
        rw [map_sub, hproj_pos_zero, zero_sub, neg_nonpos]
        exact bandProj_nonneg _ _ (negPart_nonneg _)
      rw [map_sub, map_smul, hproj_e, sub_nonpos] at hproj_sub
      have hcoeff : (((k + 1 : ℕ) : ℝ) * δ) • freudenthalPiece e x n k =
          ((k : ℝ) * δ) • freudenthalPiece e x n k + δ • freudenthalPiece e x n k := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
      rw [← hcoeff]
      exact (bandProj_mono (principalBand (freudenthalPiece e x n k)) _ inf_le_left).trans
        hproj_sub
    · have hy_le_n : y ≤ (((n * 2 ^ n : ℕ) : ℝ) * δ) • e := by
        have hne : (n : ℝ) = ((n * 2 ^ n : ℕ) : ℝ) * δ := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          dsimp only [δ]
          rw [inv_pow, mul_assoc, mul_inv_cancel₀ h2, mul_one]
        rw [← hne, Nat.cast_smul_eq_nsmul]
        exact inf_le_right
      have hle1 : principalBandProj (freudenthalPiece e x n (n * 2 ^ n)) y ≤
          (((n * 2 ^ n : ℕ) : ℝ) * δ) • freudenthalPiece e x n (n * 2 ^ n) := by
        calc principalBandProj (freudenthalPiece e x n (n * 2 ^ n)) y
            ≤ principalBandProj (freudenthalPiece e x n (n * 2 ^ n))
                ((((n * 2 ^ n : ℕ) : ℝ) * δ) • e) :=
              bandProj_mono _ _ hy_le_n
          _ = (((n * 2 ^ n : ℕ) : ℝ) * δ) • freudenthalPiece e x n (n * 2 ^ n) := by
              rw [map_smul, hproj_e]
      exact hle1.trans (le_add_of_nonneg_right (smul_nonneg (by positivity)
        (freudenthalPiece_isFragment he x n (n * 2 ^ n) |>.nonneg_of_nonneg he).1))
  calc y = principalBandProj e y := hproj_y.symm
    _ = ∑ k ∈ Finset.range (n * 2 ^ n + 1),
          principalBandProj (freudenthalPiece e x n k) y :=
        (sum_principalBandProj_piece he x n y).symm
    _ ≤ ∑ k ∈ Finset.range (n * 2 ^ n + 1),
          (((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k +
            ((2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k) :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (n * 2 ^ n + 1),
          ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k) +
          ∑ k ∈ Finset.range (n * 2 ^ n + 1),
            ((2 : ℝ)⁻¹ ^ n) • freudenthalPiece e x n k := Finset.sum_add_distrib
    _ = freudenthalStep e x n + ((2 : ℝ)⁻¹ ^ n) • e := by
        rw [← freudenthalStep_eq_sum_piece, ← Finset.smul_sum, sum_freudenthalPiece]

/-- Uniform error bound: if `0 ≤ x ≤ M • e` and `M ≤ n`, then
`|x - freudenthalStep e x n| ≤ (2⁻¹ ^ n) • e`. -/
theorem abs_sub_freudenthalStep_le {e : E} (he : 0 ≤ e) {x : E} (hx : 0 ≤ x)
    {M n : ℕ} (hxM : x ≤ M • e) (hMn : M ≤ n) :
    |x - freudenthalStep e x n| ≤ ((2 : ℝ)⁻¹ ^ n) • e := by
  have hle : freudenthalStep e x n ≤ x := freudenthalStep_le he hx n
  have hinf : x ⊓ (n • e) = x := inf_of_le_left (hxM.trans (nsmul_le_nsmul_left he hMn))
  have hup : x ≤ freudenthalStep e x n + ((2 : ℝ)⁻¹ ^ n) • e := by
    have h := inf_nsmul_le_freudenthalStep_add he hx n
    rwa [hinf] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact sub_le_iff_le_add'.mpr hup

/-- Monotone supremum property in Freudenthal's spectral theorem: for `0 ≤ x` and weak order unit
`e`, `freudenthalStep e x n ↑ x` in `E`. -/
theorem isLUB_freudenthalStep {e : E} (he : IsWeakOrderUnit e) {x : E} (hx : 0 ≤ x) :
    IsLUB (Set.range (freudenthalStep e x)) x := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  refine ⟨by rintro _ ⟨n, rfl⟩; exact freudenthalStep_le he.nonneg hx n, fun w hw ↦ ?_⟩
  refine (he.isLUB_inf_nsmul hx).2 ?_
  rintro _ ⟨m, rfl⟩
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul he.nonneg fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  set n := max m k
  have hmn : m ≤ n := le_max_left m k
  have hkn : k ≤ n := le_max_right m k
  have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hkn
  calc x ⊓ (m • e) ≤ x ⊓ (n • e) := inf_le_inf_left x (nsmul_le_nsmul_left he.nonneg hmn)
    _ ≤ freudenthalStep e x n + ((2 : ℝ)⁻¹ ^ n) • e :=
        inf_nsmul_le_freudenthalStep_add he.nonneg hx n
    _ ≤ w + ε • e := add_le_add (hw ⟨n, rfl⟩)
        (smul_le_smul_of_nonneg_right (hpow.trans hk.le) he.nonneg)

/-- Order convergence of Freudenthal dyadic approximants on the positive cone:
`freudenthalStep e x →^o x`. -/
theorem orderTendsto_freudenthalStep {e : E} (he : IsWeakOrderUnit e) {x : E} (hx : 0 ≤ x) :
    OrderTendsto (freudenthalStep e x) x :=
  OrderTendsto.of_monotone_isLUB (freudenthalStep_mono he.nonneg x) (isLUB_freudenthalStep he hx)

/-- **Freudenthal's Spectral Theorem**: in a Dedekind complete Riesz space with weak order unit `e`,
every element `x : E` is the order limit of `freudenthalStep e x⁺ n - freudenthalStep e x⁻ n`. -/
theorem orderTendsto_freudenthal {e : E} (he : IsWeakOrderUnit e) (x : E) :
    OrderTendsto (fun n ↦ freudenthalStep e x⁺ n - freudenthalStep e x⁻ n) x := by
  have hpos := orderTendsto_freudenthalStep he (posPart_nonneg x)
  have hneg := orderTendsto_freudenthalStep he (negPart_nonneg x)
  simpa only [posPart_sub_negPart] using hpos.sub hneg

end FreudenthalSpectral

/-! ### Section 5: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `1 : ℝ` is a weak order unit in `ℝ`. -/
instance instIsWeakOrderUnitOneReal : IsWeakOrderUnit (1 : ℝ) where
  nonneg := zero_le_one
  eq_zero_of_inf_abs_eq_zero {x} hx := by
    have h : min |x| (1 : ℝ) = 0 := hx
    rcases min_choice |x| (1 : ℝ) with hmin | hmin
    · exact abs_eq_zero.mp (hmin ▸ h)
    · exact absurd (hmin ▸ h) one_ne_zero

/-- Positive witness: `(1, 1)` is a weak order unit in `ℝ × ℝ`. -/
theorem isWeakOrderUnit_one_one_real_prod : IsWeakOrderUnit ((1, 1) : ℝ × ℝ) where
  nonneg := ⟨zero_le_one, zero_le_one⟩
  eq_zero_of_inf_abs_eq_zero {_} hx := Prod.ext
    (instIsWeakOrderUnitOneReal.eq_zero_of_inf_abs_eq_zero (congrArg Prod.fst hx))
    (instIsWeakOrderUnitOneReal.eq_zero_of_inf_abs_eq_zero (congrArg Prod.snd hx))

/-- Separation witness: `(1, 0)` is nonnegative in `ℝ × ℝ` but is not a weak order unit. -/
theorem not_isWeakOrderUnit_fst_real_prod : ¬ IsWeakOrderUnit ((1, 0) : ℝ × ℝ) := by
  intro h
  have hinf : |((0, 1) : ℝ × ℝ)| ⊓ ((1, 0) : ℝ × ℝ) = 0 :=
    Prod.ext (by change min |(0 : ℝ)| (1 : ℝ) = 0; norm_num)
      (by change min |(1 : ℝ)| (0 : ℝ) = 0; norm_num)
  have heq := h.eq_zero_of_inf_abs_eq_zero hinf
  exact one_ne_zero (congrArg Prod.snd heq)

end Witnesses

end VectorLattice
