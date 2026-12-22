module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.SemigroupBody.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Analysis.Convex.Topology

/-!
# Polyhedral Slice Reduction and Canonical Newton–Okounkov Semigroup Examples

Finitely generated graded semigroups with trivial zero-degree base produce polyhedral
Newton–Okounkov bodies via height-one cone slices. Alongside the polyhedral reduction, this module
provides coordinate cast homomorphisms and two canonical witnesses: the finitely generated standard
simplex semigroup (`AddSubmonoid.stdSimplexSemigroup`) whose body is the scaled coordinate simplex,
and the round quarter-disk semigroup (`AddSubmonoid.quarterDiskSemigroup`) whose body has
infinitely many extreme points and is therefore neither polyhedral nor finitely generated.

## Main declarations

* `AddSubmonoid.slice_okounkovCone_eq_convexHull_of_closure_finset`,
  `AddSubmonoid.exists_finset_newtonOkounkovBody_eq_convexHull_of_fg`: height-one cone slice and
  polyhedral Newton–Okounkov body characterization for finitely generated graded semigroups under
  `AddSubmonoid.HasZeroDegreeBase`.
* `natPiCastAddHom`, `intPiCastAddHom`: coordinatewise additive casts `(Fin r → ℕ) →+ (Fin r → ℝ)`
  and `(Fin r → ℤ) →+ (Fin r → ℝ)`.
* `AddSubmonoid.stdSimplexSemigroup`, `AddSubmonoid.hasZeroDegreeBase_stdSimplexSemigroup`,
  `AddSubmonoid.newtonOkounkovBody_stdSimplexSemigroup`,
  `AddSubmonoid.newtonOkounkovBody_stdSimplexSemigroup_eq_convexHull`: standard degree-`d`
  exponent semigroup, half-space simplex identification, and finite-vertex convex-hull presentation.
* `AddSubmonoid.quarterDiskSemigroup`, `AddSubmonoid.hasZeroDegreeBase_quarterDiskSemigroup`,
  `AddSubmonoid.not_hasZeroDegreeBase_top_finTwoInt`,
  `AddSubmonoid.newtonOkounkovBody_quarterDiskSemigroup`,
  `AddSubmonoid.arc_mem_extremePoints_newtonOkounkovBody_quarterDiskSemigroup`,
  `AddSubmonoid.infinite_extremePoints_newtonOkounkovBody_quarterDiskSemigroup`,
  `AddSubmonoid.ne_convexHull_finset_newtonOkounkovBody_quarterDiskSemigroup`,
  `AddSubmonoid.not_fg_quarterDiskSemigroup`: quarter-disk semigroup, trivial zero-degree base vs.
  `⊤` counterexample, round body identification, infinitely many boundary extreme points,
  non-polyhedrality, and non-finite generation.

## References

* Alexey Yashunsky, Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
  fields*, arXiv:2608.00081 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped Pointwise Topology

/-! ### 1. Finitely Generated Semigroups and Polyhedral Slice Reduction -/

namespace AddSubmonoid

section FinitelyGenerated
variable {M E : Type*} [AddCommMonoid M] [AddCommGroup E] [Module ℝ E]

/-- Height-`1` slice of `S.okounkovCone ι` for finite `s` under `S.HasZeroDegreeBase`. -/
theorem slice_okounkovCone_eq_convexHull_of_closure_finset
    {S : AddSubmonoid (M × ℕ)} (ι : M →+ E) {s : Finset (M × ℕ)}
    (hs : AddSubmonoid.closure (s : Set (M × ℕ)) = S) (h0 : S.HasZeroDegreeBase) :
    ∀ t : Finset (E × ℝ),
      (t : Set (E × ℝ)) = okounkovEmbed ι '' (s : Set (M × ℕ)) →
      {v : E | (v, (1 : ℝ)) ∈ S.okounkovCone ι} =
        convexHull ℝ (Finset.positiveSliceGenerators t : Set E) := by
  intro t ht
  have hcone : S.okounkovCone ι = PointedCone.hull ℝ (t : Set (E × ℝ)) := by
    rw [← hs, okounkovCone_closure_eq_hull, ht]
  have ht_nonneg : ∀ z ∈ t, 0 ≤ z.2 := fun z hz ↦ by
    obtain ⟨q, -, rfl⟩ : z ∈ okounkovEmbed ι '' (s : Set (M × ℕ)) := ht ▸ Finset.mem_coe.mpr hz
    exact Nat.cast_nonneg q.2
  have hzero_gen : (Finset.zeroSliceGenerators t : Set E) ⊆ {0} := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_zeroSliceGenerators] at hv
    obtain ⟨z, hzt, hz0, rfl⟩ := hv
    obtain ⟨⟨x, m⟩, hxm, rfl⟩ : z ∈ okounkovEmbed ι '' (s : Set (M × ℕ)) :=
      ht ▸ Finset.mem_coe.mpr hzt
    have hm0 : m = 0 := Nat.cast_eq_zero.mp hz0
    have hx0 : x = 0 :=
      (hasZeroDegreeBase_iff.mp h0) x (hs ▸ AddSubmonoid.subset_closure (hm0 ▸ hxm))
    simp [hx0]
  have hle : PointedCone.hull ℝ (Finset.zeroSliceGenerators t : Set E) ≤ ⊥ :=
    Submodule.span_le.mpr hzero_gen
  have hhull0 : (PointedCone.hull ℝ (Finset.zeroSliceGenerators t : Set E) : Set E) = {0} :=
    Subset.antisymm (fun _ hv ↦ hle hv) (singleton_subset_iff.mpr (PointedCone.hull ℝ _).zero_mem)
  rw [hcone, Finset.setOf_prod_one_mem_hull_eq_convexHull_add t ht_nonneg, hhull0]
  exact add_zero (convexHull ℝ (Finset.positiveSliceGenerators t : Set E))

/-- Finitely generated semigroups with `HasZeroDegreeBase` have polyhedral bodies. -/
theorem exists_finset_newtonOkounkovBody_eq_convexHull_of_fg
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {S : AddSubmonoid (M × ℕ)} (ι : M →+ E) (hfg : S.FG) (h0 : S.HasZeroDegreeBase) :
    ∃ F : Finset E, S.newtonOkounkovBody ι = convexHull ℝ (F : Set E) := by
  classical
  obtain ⟨s, hs⟩ := AddSubmonoid.isAddFG_iff.mp hfg
  let t : Finset (E × ℝ) := s.image (okounkovEmbed ι)
  have hslice := S.slice_okounkovCone_eq_convexHull_of_closure_finset ι hs h0 t Finset.coe_image
  refine ⟨Finset.positiveSliceGenerators t, Subset.antisymm ?_ ?_⟩
  · rw [newtonOkounkovBody_def]
    refine closure_minimal (fun v hv ↦ ?_)
      ((Finset.positiveSliceGenerators t).finite_toSet.isClosed_convexHull ℝ)
    have hv_cone : v ∈ {w : E | (w, (1 : ℝ)) ∈ S.okounkovCone ι} :=
      mem_okounkovCone_one_of_mem_newtonOkounkovCore hv
    rwa [hslice] at hv_cone
  · rw [S.newtonOkounkovBody_eq_slice_closure_okounkovCone ι]
    intro v hv
    rw [← hslice] at hv
    exact _root_.subset_closure hv
end FinitelyGenerated
end AddSubmonoid

/-! ### 2. Coordinate Casts, Polyhedral Simplex Body, and Non-Polyhedral Quarter-Disk Semigroup -/

/-- Coordinatewise additive homomorphism casting `(Fin r → ℕ)` into `(Fin r → ℝ)`. -/
def natPiCastAddHom (r : ℕ) : (Fin r → ℕ) →+ (Fin r → ℝ) where
  toFun u i := (u i : ℝ)
  map_zero' := funext fun _ ↦ Nat.cast_zero
  map_add' u v := funext fun i ↦ Nat.cast_add (u i) (v i)

/-- Definitional unfolding of `natPiCastAddHom r u` as `fun i ↦ (u i : ℝ)`. -/
theorem natPiCastAddHom_def (r : ℕ) (u : Fin r → ℕ) :
    natPiCastAddHom r u = fun i ↦ (u i : ℝ) := rfl

/-- Evaluating `natPiCastAddHom r u` at coordinate `i` yields `(u i : ℝ)`. -/
@[simp, grind =] theorem natPiCastAddHom_apply (r : ℕ) (u : Fin r → ℕ) (i : Fin r) :
    natPiCastAddHom r u i = (u i : ℝ) := rfl

/-- Coordinatewise additive homomorphism casting `(Fin r → ℤ)` into `(Fin r → ℝ)`. -/
def intPiCastAddHom (r : ℕ) : (Fin r → ℤ) →+ (Fin r → ℝ) where
  toFun u i := (u i : ℝ)
  map_zero' := funext fun _ ↦ Int.cast_zero
  map_add' u v := funext fun i ↦ Int.cast_add (u i) (v i)

/-- Definitional unfolding of `intPiCastAddHom r u` as `fun i ↦ (u i : ℝ)`. -/
theorem intPiCastAddHom_def (r : ℕ) (u : Fin r → ℤ) :
    intPiCastAddHom r u = fun i ↦ (u i : ℝ) := rfl

/-- Evaluating `intPiCastAddHom r u` at coordinate `i` yields `(u i : ℝ)`. -/
@[simp, grind =] theorem intPiCastAddHom_apply (r : ℕ) (u : Fin r → ℤ) (i : Fin r) :
    intPiCastAddHom r u i = (u i : ℝ) := rfl

/-- Helper floor-rescaling convergence: `(k + 1)⁻¹ * ⌊(k + 1) * t⌋₊ → t` as `k → ∞` for `t ≥ 0`. -/
private theorem tendsto_inv_add_one_mul_floor {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹) * (⌊((k + 1 : ℕ) : ℝ) * t⌋₊ : ℝ))
      atTop (nhds t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun k : ℕ ↦ t - (1 : ℝ) / ((k : ℝ) + 1)) (h := fun _ ↦ t)
    (by simpa only [sub_zero] using
      (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_const_nhds ?_ ?_
  · intro k
    change t - 1 / ((k : ℝ) + 1) ≤ (((k + 1 : ℕ) : ℝ)⁻¹) * (⌊((k + 1 : ℕ) : ℝ) * t⌋₊ : ℝ)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_eq : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := (Nat.cast_add_one k).symm
    have hgt : ((k + 1 : ℕ) : ℝ) * t - 1 < (⌊((k + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * t)]
    rw [hk_eq, one_div, le_inv_mul_iff₀ hk_pos]
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk_pos.ne'
    have hmul : ((k + 1 : ℕ) : ℝ) * (t - ((k + 1 : ℕ) : ℝ)⁻¹) = ((k + 1 : ℕ) : ℝ) * t - 1 := by
      field_simp
    linarith
  · intro k
    change (((k + 1 : ℕ) : ℝ)⁻¹) * (⌊((k + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) ≤ t
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact (inv_mul_le_iff₀ hk_pos).mpr (by linarith [Nat.floor_le (mul_nonneg hk_pos.le ht)])

namespace AddSubmonoid

/-- Standard degree-`d` polynomial exponent semigroup `{(u, m) | ∑ i, u i ≤ d * m}`. -/
def stdSimplexSemigroup (r d : ℕ) : AddSubmonoid ((Fin r → ℕ) × ℕ) where
  carrier := {p | ∑ i, p.1 i ≤ d * p.2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Finset.sum_add_distrib, mul_add] at ha hb ⊢
    exact add_le_add ha hb

/-- The underlying set of `stdSimplexSemigroup r d` is `{p | ∑ i, p.1 i ≤ d * p.2}`. -/
theorem coe_stdSimplexSemigroup (r d : ℕ) :
    (stdSimplexSemigroup r d : Set ((Fin r → ℕ) × ℕ)) = {p | ∑ i, p.1 i ≤ d * p.2} := rfl

/-- Membership in `stdSimplexSemigroup r d` holds iff `∑ i, p.1 i ≤ d * p.2`. -/
@[simp, grind =] theorem mem_stdSimplexSemigroup_iff {r d : ℕ} {p : (Fin r → ℕ) × ℕ} :
    p ∈ stdSimplexSemigroup r d ↔ ∑ i, p.1 i ≤ d * p.2 := Iff.rfl

/-- `stdSimplexSemigroup r d` satisfies `HasZeroDegreeBase`. -/
theorem hasZeroDegreeBase_stdSimplexSemigroup (r d : ℕ) :
    (stdSimplexSemigroup r d).HasZeroDegreeBase := by
  rw [hasZeroDegreeBase_iff]
  intro u hu
  rw [mem_stdSimplexSemigroup_iff, mul_zero, Nat.le_zero, Finset.sum_eq_zero_iff] at hu
  exact funext fun i ↦ hu i (Finset.mem_univ i)

/-- The Newton–Okounkov body of `stdSimplexSemigroup r d` is the scaled coordinate simplex. -/
theorem newtonOkounkovBody_stdSimplexSemigroup (r d : ℕ) :
    (stdSimplexSemigroup r d).newtonOkounkovBody (natPiCastAddHom r) =
      {v : Fin r → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ (d : ℝ)} := by
  rw [(stdSimplexSemigroup r d).newtonOkounkovBody_eq_closure_rescaledPoints (natPiCastAddHom r)]
  refine Subset.antisymm ?_ ?_
  · have hclosed₁ : IsClosed {v : Fin r → ℝ | ∀ i, 0 ≤ v i} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have hclosed₂ : IsClosed {v : Fin r → ℝ | ∑ i, v i ≤ (d : ℝ)} :=
      isClosed_le (by fun_prop) continuous_const
    refine closure_minimal ?_ (hclosed₁.inter hclosed₂)
    intro v hv
    obtain ⟨m, hm, x, hx, rfl⟩ := mem_rescaledPoints_iff.mp hv
    rw [mem_gradedLevel_iff, mem_stdSimplexSemigroup_iff] at hx
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le) (Nat.cast_nonneg (x i)), ?_⟩
    change ∑ i, (((m : ℝ)⁻¹) • natPiCastAddHom r x) i ≤ (d : ℝ)
    simp only [Pi.smul_apply, natPiCastAddHom_apply, smul_eq_mul, ← Finset.mul_sum]
    have hx_r : (∑ i, (x i : ℝ)) ≤ (d : ℝ) * (m : ℝ) := by exact_mod_cast hx
    exact (inv_mul_le_iff₀ hm_pos).mpr (by linarith)
  · rintro v ⟨hv0, hvd⟩
    let u : ℕ → Fin r → ℝ := fun k ↦
      (((k + 1 : ℕ) : ℝ)⁻¹) • natPiCastAddHom r (fun i ↦ ⌊((k + 1 : ℕ) : ℝ) * v i⌋₊)
    have hu_mem : ∀ k : ℕ, u k ∈ (stdSimplexSemigroup r d).rescaledPoints (natPiCastAddHom r) :=
      fun k ↦ mem_rescaledPoints_iff.mpr ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k),
        fun i ↦ ⌊((k + 1 : ℕ) : ℝ) * v i⌋₊, by
          rw [mem_gradedLevel_iff, mem_stdSimplexSemigroup_iff]
          have hsum_r : (∑ i : Fin r, (⌊((k + 1 : ℕ) : ℝ) * v i⌋₊ : ℝ)) ≤
              (d : ℝ) * ((k + 1 : ℕ) : ℝ) :=
            calc ∑ i : Fin r, (⌊((k + 1 : ℕ) : ℝ) * v i⌋₊ : ℝ)
              _ ≤ ∑ i : Fin r, ((k + 1 : ℕ) : ℝ) * v i :=
                Finset.sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hv0 i))
              _ = ((k + 1 : ℕ) : ℝ) * ∑ i : Fin r, v i := (Finset.mul_sum _ _ _).symm
              _ ≤ ((k + 1 : ℕ) : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hvd (Nat.cast_nonneg _)
              _ = (d : ℝ) * ((k + 1 : ℕ) : ℝ) := mul_comm _ _
          exact_mod_cast hsum_r, rfl⟩
    exact mem_closure_of_tendsto
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_inv_add_one_mul_floor (hv0 i))
      (Eventually.of_forall hu_mem)

/-- Polyhedral vertex presentation of the Newton–Okounkov body of `stdSimplexSemigroup r d` as
the convex hull of `0` and the scaled coordinate basis vectors `Pi.single i (d : ℝ)`. -/
theorem newtonOkounkovBody_stdSimplexSemigroup_eq_convexHull (r d : ℕ) :
    (stdSimplexSemigroup r d).newtonOkounkovBody (natPiCastAddHom r) =
      convexHull ℝ (insert (0 : Fin r → ℝ) (Set.range fun i : Fin r ↦ Pi.single i (d : ℝ))) := by
  have hconv : Convex ℝ ((stdSimplexSemigroup r d).newtonOkounkovBody (natPiCastAddHom r)) :=
    (stdSimplexSemigroup r d).convex_newtonOkounkovBody (natPiCastAddHom r)
  rw [newtonOkounkovBody_stdSimplexSemigroup r d] at hconv ⊢
  refine Subset.antisymm ?_ (convexHull_min ?_ hconv)
  · rintro v ⟨hv0, hvd⟩
    rcases eq_or_ne d 0 with rfl | hd
    · have hv_sum : ∑ i, v i = 0 :=
        le_antisymm (by simpa using hvd) (Finset.sum_nonneg fun i _ ↦ hv0 i)
      have hv_eq : v = 0 := funext fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv0 j).mp hv_sum i (Finset.mem_univ i)
      exact hv_eq ▸ subset_convexHull ℝ _ (mem_insert _ _)
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      let w : Fin (r + 1) → ℝ := Fin.cases (1 - (∑ i, v i) / (d : ℝ)) (fun i ↦ v i / (d : ℝ))
      let z : Fin (r + 1) → Fin r → ℝ := Fin.cases 0 (fun i ↦ Pi.single i (d : ℝ))
      have hw₀ : ∀ k ∈ (Finset.univ : Finset (Fin (r + 1))), 0 ≤ w k := fun k _ ↦
        Fin.cases (sub_nonneg.mpr ((div_le_one hd_pos).mpr hvd))
          (fun i ↦ div_nonneg (hv0 i) hd_pos.le) k
      have hw₁ : ∑ k : Fin (r + 1), w k = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [w, Fin.cases_zero, Fin.cases_succ, div_eq_mul_inv, ← Finset.sum_mul,
          sub_add_cancel]
      have hz : ∀ k ∈ (Finset.univ : Finset (Fin (r + 1))),
          z k ∈ insert (0 : Fin r → ℝ) (Set.range fun i : Fin r ↦ Pi.single i (d : ℝ)) :=
        fun k _ ↦ Fin.cases (mem_insert _ _) (fun i ↦ mem_insert_of_mem _ ⟨i, rfl⟩) k
      have hcm : (Finset.univ : Finset (Fin (r + 1))).centerMass w z = v := by
        rw [Finset.univ.centerMass_eq_of_sum_1 z hw₁, Fin.sum_univ_succ]
        ext j
        simp only [w, z, Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij.symm, mul_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same,
          div_mul_cancel₀ _ hd_pos.ne']
      exact hcm ▸ Finset.univ.centerMass_mem_convexHull hw₀ (hw₁.symm ▸ zero_lt_one) hz
  · rintro v (rfl | ⟨i, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, by simp⟩
    · refine ⟨fun j ↦ ?_, by simp⟩
      by_cases hji : j = i <;> simp [hji]

/-- Quarter-disk graded semigroup `{(x, m) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ m ^ 2}`. -/
def quarterDiskSemigroup : AddSubmonoid ((Fin 2 → ℤ) × ℕ) where
  carrier := {p | 0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≤ (p.2 : ℤ) ^ 2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Nat.cast_add] at ha hb ⊢
    rcases ha, hb with ⟨⟨ha0, ha1, ha2⟩, ⟨hb0, hb1, hb2⟩⟩
    refine ⟨add_nonneg ha0 hb0, add_nonneg ha1 hb1, ?_⟩
    have hcs : (a.1 0 * b.1 0 + a.1 1 * b.1 1) ^ 2 ≤ ((a.2 : ℤ) * (b.2 : ℤ)) ^ 2 :=
      calc (a.1 0 * b.1 0 + a.1 1 * b.1 1) ^ 2
        _ ≤ (a.1 0 ^ 2 + a.1 1 ^ 2) * (b.1 0 ^ 2 + b.1 1 ^ 2) := by
          linarith [sq_nonneg (a.1 0 * b.1 1 - a.1 1 * b.1 0)]
        _ ≤ (a.2 : ℤ) ^ 2 * (b.2 : ℤ) ^ 2 :=
          _root_.mul_le_mul ha2 hb2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
        _ = ((a.2 : ℤ) * (b.2 : ℤ)) ^ 2 := by ring
    have hrhs_nn : 0 ≤ (a.2 : ℤ) * (b.2 : ℤ) := by positivity
    have hdot_le : a.1 0 * b.1 0 + a.1 1 * b.1 1 ≤ (a.2 : ℤ) * (b.2 : ℤ) := by
      by_contra! hgt
      linarith [pow_lt_pow_left₀ hgt hrhs_nn (by decide : 2 ≠ 0)]
    linarith

/-- The underlying set of `quarterDiskSemigroup` is
`{p | 0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≤ (p.2 : ℤ) ^ 2}`. -/
theorem coe_quarterDiskSemigroup :
    (quarterDiskSemigroup : Set ((Fin 2 → ℤ) × ℕ)) =
      {p | 0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≤ (p.2 : ℤ) ^ 2} := rfl

/-- Membership in `quarterDiskSemigroup` holds iff `0 ≤ p.1 0`, `0 ≤ p.1 1`, and
`p.1 0 ^ 2 + p.1 1 ^ 2 ≤ (p.2 : ℤ) ^ 2`. -/
@[simp, grind =] theorem mem_quarterDiskSemigroup_iff {p : (Fin 2 → ℤ) × ℕ} :
    p ∈ quarterDiskSemigroup ↔
      0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 ≤ (p.2 : ℤ) ^ 2 := Iff.rfl

/-- Positive non-vacuity witness: `quarterDiskSemigroup` has a trivial zero-degree base. -/
theorem hasZeroDegreeBase_quarterDiskSemigroup : quarterDiskSemigroup.HasZeroDegreeBase := by
  rw [hasZeroDegreeBase_iff]
  intro x hx
  rcases mem_quarterDiskSemigroup_iff.mp hx with ⟨-, -, hsq⟩
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact funext fun i ↦ by fin_cases i <;> assumption

/-- Negative non-tautology witness on `((Fin 2 → ℤ) × ℕ)`: `⊤` fails `HasZeroDegreeBase`. -/
theorem not_hasZeroDegreeBase_top_finTwoInt :
    ¬ (⊤ : AddSubmonoid ((Fin 2 → ℤ) × ℕ)).HasZeroDegreeBase := fun h ↦ by
  have h1 : (1 : ℤ) = 0 := congrFun ((hasZeroDegreeBase_iff.mp h) ![(1 : ℤ), 0] trivial) 0
  omega

/-- The Newton–Okounkov body of `quarterDiskSemigroup` is the closed unit quarter-disk. -/
theorem newtonOkounkovBody_quarterDiskSemigroup :
    quarterDiskSemigroup.newtonOkounkovBody (intPiCastAddHom 2) =
      {v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 ^ 2 + v 1 ^ 2 ≤ 1} := by
  rw [quarterDiskSemigroup.newtonOkounkovBody_eq_closure_rescaledPoints (intPiCastAddHom 2)]
  refine Subset.antisymm ?_ ?_
  · have hclosed : IsClosed {v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 ^ 2 + v 1 ^ 2 ≤ 1} :=
      (isClosed_le continuous_const (continuous_apply (0 : Fin 2))).inter
        ((isClosed_le continuous_const (continuous_apply (1 : Fin 2))).inter
          (isClosed_le (((continuous_apply (0 : Fin 2)).pow 2).add
            ((continuous_apply (1 : Fin 2)).pow 2)) continuous_const))
    refine closure_minimal ?_ hclosed
    intro v hv
    obtain ⟨m, hm, x, hx, rfl⟩ := mem_rescaledPoints_iff.mp hv
    rw [mem_gradedLevel_iff] at hx
    rcases mem_quarterDiskSemigroup_iff.mp hx with ⟨hx0, hx1, hx2⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hx0_r : (0 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hx0
    have hx1_r : (0 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast hx1
    have hx2_r : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by exact_mod_cast hx2
    refine ⟨mul_nonneg (inv_nonneg.mpr hm_pos.le) hx0_r,
      mul_nonneg (inv_nonneg.mpr hm_pos.le) hx1_r, ?_⟩
    change (((m : ℝ)⁻¹) • intPiCastAddHom 2 x) 0 ^ 2 +
      (((m : ℝ)⁻¹) • intPiCastAddHom 2 x) 1 ^ 2 ≤ 1
    simp only [Pi.smul_apply, intPiCastAddHom_apply, smul_eq_mul]
    have hmul : (((m : ℝ)⁻¹) * (x 0 : ℝ)) ^ 2 + (((m : ℝ)⁻¹) * (x 1 : ℝ)) ^ 2 =
        ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) / (m : ℝ) ^ 2 := by field_simp
    exact hmul ▸ (div_le_one (pow_pos hm_pos 2)).mpr hx2_r
  · rintro v ⟨hv0, hv1, hv_sq⟩
    let u : ℕ → Fin 2 → ℝ := fun k ↦
      (((k + 1 : ℕ) : ℝ)⁻¹) • intPiCastAddHom 2 (fun i ↦ (⌊((k + 1 : ℕ) : ℝ) * v i⌋₊ : ℤ))
    have hu_mem : ∀ k : ℕ, u k ∈ quarterDiskSemigroup.rescaledPoints (intPiCastAddHom 2) :=
      fun k ↦ mem_rescaledPoints_iff.mpr ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k),
        fun i ↦ (⌊((k + 1 : ℕ) : ℝ) * v i⌋₊ : ℤ), by
          rw [mem_gradedLevel_iff, mem_quarterDiskSemigroup_iff]
          refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, ?_⟩
          change (⌊((k + 1 : ℕ) : ℝ) * v 0⌋₊ : ℤ) ^ 2 +
            (⌊((k + 1 : ℕ) : ℝ) * v 1⌋₊ : ℤ) ^ 2 ≤ ((k + 1 : ℕ) : ℤ) ^ 2
          have hle0 : (⌊((k + 1 : ℕ) : ℝ) * v 0⌋₊ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * v 0 :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hv0)
          have hle1 : (⌊((k + 1 : ℕ) : ℝ) * v 1⌋₊ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * v 1 :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hv1)
          have hsq_r : (⌊((k + 1 : ℕ) : ℝ) * v 0⌋₊ : ℝ) ^ 2 +
              (⌊((k + 1 : ℕ) : ℝ) * v 1⌋₊ : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 :=
            calc (⌊((k + 1 : ℕ) : ℝ) * v 0⌋₊ : ℝ) ^ 2 + (⌊((k + 1 : ℕ) : ℝ) * v 1⌋₊ : ℝ) ^ 2
              _ ≤ (((k + 1 : ℕ) : ℝ) * v 0) ^ 2 + (((k + 1 : ℕ) : ℝ) * v 1) ^ 2 := by gcongr
              _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
              _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
              _ = ((k + 1 : ℕ) : ℝ) ^ 2 := mul_one _
          exact_mod_cast hsq_r, rfl⟩
    have hu_tendsto : Tendsto u atTop (nhds v) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        simpa only [u, Pi.smul_apply, intPiCastAddHom_apply, Int.cast_natCast, smul_eq_mul]
          using tendsto_inv_add_one_mul_floor (by fin_cases i <;> assumption)
    exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

/-- Every boundary arc point `![t, √(1 - t ^ 2)]` (`0 ≤ t ≤ 1`) is an extreme point. -/
theorem arc_mem_extremePoints_newtonOkounkovBody_quarterDiskSemigroup {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (![t, Real.sqrt (1 - t ^ 2)] : Fin 2 → ℝ) ∈
      (quarterDiskSemigroup.newtonOkounkovBody (intPiCastAddHom 2)).extremePoints ℝ := by
  rw [newtonOkounkovBody_quarterDiskSemigroup]
  let p : Fin 2 → ℝ := ![t, Real.sqrt (1 - t ^ 2)]
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by simp [p, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t ^ 2)]
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨ht0, Real.sqrt_nonneg _, hp_sq.le⟩, fun x hx y hy ⟨a, b, ha, hb, hab, hab_eq⟩ ↦ ?_⟩
  have h0 : a * x 0 + b * y 0 = p 0 := congrFun hab_eq 0
  have h1 : a * x 1 + b * y 1 = p 1 := congrFun hab_eq 1
  have hident :
      (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 +
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
      (a + b) * (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) := by ring
  rw [h0, h1, hp_sq, hab, one_mul] at hident
  have hrhs_le : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) ≤ 1 :=
    (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha.le)
      (mul_le_mul_of_nonneg_left hy.2.2 hb.le)).trans_eq (by linarith)
  have hdiff_le : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) (mul_pos ha hb)
  have hx0_eq : x 0 = y 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hx1_eq : x 1 = y 1 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  obtain rfl : x = y := funext fun i ↦ by fin_cases i <;> assumption
  exact ((one_smul ℝ x).symm.trans (hab ▸ add_smul a b x)).trans hab_eq

/-- The Newton–Okounkov body of `quarterDiskSemigroup` has infinitely many extreme points. -/
theorem infinite_extremePoints_newtonOkounkovBody_quarterDiskSemigroup :
    ((quarterDiskSemigroup.newtonOkounkovBody (intPiCastAddHom 2)).extremePoints ℝ).Infinite := by
  let f : ℕ → Fin 2 → ℝ := fun n ↦ ![1 / ((n : ℝ) + 1), Real.sqrt (1 - (1 / ((n : ℝ) + 1)) ^ 2)]
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h0 : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      simpa only [f, Matrix.cons_val_zero] using congrFun hmn 0
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp at h0
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact arc_mem_extremePoints_newtonOkounkovBody_quarterDiskSemigroup (by positivity)
    (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))

/-- The quarter-disk Newton–Okounkov body is not the convex hull of any `Finset`. -/
theorem ne_convexHull_finset_newtonOkounkovBody_quarterDiskSemigroup (F : Finset (Fin 2 → ℝ)) :
    quarterDiskSemigroup.newtonOkounkovBody (intPiCastAddHom 2) ≠
      convexHull ℝ (F : Set (Fin 2 → ℝ)) := fun heq ↦
  infinite_extremePoints_newtonOkounkovBody_quarterDiskSemigroup
    (heq ▸ F.finite_toSet.subset extremePoints_convexHull_subset)

/-- `quarterDiskSemigroup` is not finitely generated as an additive submonoid. -/
theorem not_fg_quarterDiskSemigroup : ¬ quarterDiskSemigroup.FG := fun hfg ↦ by
  obtain ⟨F, hF⟩ := exists_finset_newtonOkounkovBody_eq_convexHull_of_fg
    (intPiCastAddHom 2) hfg hasZeroDegreeBase_quarterDiskSemigroup
  exact ne_convexHull_finset_newtonOkounkovBody_quarterDiskSemigroup F hF

end AddSubmonoid
