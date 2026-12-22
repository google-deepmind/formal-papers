module

public import PaperLib.Dynamics.PeriodicPts.PermOrbit
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.ENat

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import TauCeti.GroupTheory.Perm.Basic

/-!
# Cycle Length Counting, Fixed Point Counting, and Permutation Decomposition

This module develops cycle-length and fixed-point counting for permutations `Equiv.Perm α` on
sets/types `α` of arbitrary cardinality (finite, countably infinite, or uncountable), without
truncating infinite multiplicities or infinite cycles:

1. **Extended-natural infinite sums and cardinalities**: `ENat.mul_tsum`, `ENat.tsum_mul`,
   `ENat.card_eq_tsum_one`, `Set.encard_eq_tsum_one`, `ENat.card_sigma`,
   `Set.encard_iUnion_eq_tsum`, `ENat.card_eq_tsum_fiber`, `Set.encard_eq_tsum_fiber`.
2. **Orbit lengths and cycle counting**: encoding cycle lengths in `Option ℕ+` (`some ℓ` for finite
   cycles of length `ℓ ≥ 1`, `none` for two-sided infinite `ℤ`-chains), explicit orbit bijections
   `Equiv.Perm.orbitSetEquivFin` and `Equiv.Perm.orbitSetEquivInt`, `Equiv.Perm.orbitLength`,
   `Equiv.Perm.cardinalCycleCount` (`Option ℕ+ → Cardinal`), and `Equiv.Perm.cycleEncard`
   (`Option ℕ+ → ℕ∞`), together with equivalence/conjugation invariance.
3. **Fixed-point counting and disjoint unions**: `Equiv.Perm.fixedPointSet`,
   `Equiv.Perm.fixedPointEncard`, `Equiv.Perm.zpowFixedPointSet`,
   `Equiv.Perm.zpowFixedPointEncard`, `Equiv.Perm.sigmaPerm`, and `Equiv.Perm.iUnionPerm` with
   their addition formulas for cycle counts and fixed points.
4. **Finite/infinite part decomposition and global classifications**: `Equiv.Perm.finitePart`,
   `Equiv.Perm.infinitePart`, `Equiv.Perm.IsFiniteType`, `Equiv.Perm.IsInfiniteType`,
   `Equiv.Perm.IsCycleBounded`, `Equiv.Perm.HasFiniteMultiplicity`, and characterizations of
   finite-order permutations and finite underlying types.

## Main declarations

- `ENat.mul_tsum`, `ENat.tsum_mul`, `ENat.card_eq_tsum_one`, `Set.encard_eq_tsum_one`,
  `ENat.card_sigma`, `Set.encard_iUnion_eq_tsum`, `ENat.card_eq_tsum_fiber`,
  `Set.encard_eq_tsum_fiber`: `ℕ∞` infinite-sum linearity and σ-additivity of `ENat.card` and
  `Set.encard`.
- `Equiv.Perm.orbitSetEquivFin`, `Equiv.Perm.orbitSetEquivInt`, `Equiv.Perm.orbitLength`,
  `Equiv.Perm.orbitClassSet`, `Equiv.Perm.orbitClassSetCongr`, `Equiv.Perm.cardinalCycleCount`,
  `Equiv.Perm.cycleEncard`: explicit finite and two-sided infinite orbit parameterizations and
  cycle multiplicity functions.
- `Equiv.Perm.fixedPointSet`, `Equiv.Perm.fixedPointEncard`, `Equiv.Perm.zpowFixedPointSet`,
  `Equiv.Perm.zpowFixedPointEncard`, `Equiv.Perm.sigmaPerm`, `Equiv.Perm.iUnionPerm`:
  fixed-point sets/counts for positive and integer powers and disjoint-union permutations.
- `Equiv.Perm.finitePartSet`, `Equiv.Perm.infinitePartSet`, `Equiv.Perm.finitePart`,
  `Equiv.Perm.infinitePart`, `Equiv.Perm.IsFiniteType`, `Equiv.Perm.IsInfiniteType`,
  `Equiv.Perm.IsCycleBounded`, `Equiv.Perm.HasFiniteMultiplicity`,
  `Equiv.Perm.isOfFinOrder_iff_isFiniteType_and_isCycleBounded`,
  `Equiv.Perm.finite_iff_forall_perm_finiteType_finiteMult_bounded`:
  canonical decomposition into finite and infinite parts and finite-order/finiteness criteria.

## References

* Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of permutations*,
  arXiv:2206.04021 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ENat

variable {ι α β : Type*}

/-- Left multiplication by `c : ℕ∞` distributes over arbitrary `tsum`s in `ℕ∞`. -/
theorem mul_tsum (c : ℕ∞) (f : ι → ℕ∞) : c * (∑' i, f i) = ∑' i, c * f i := by
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum, ENat.mul_iSup]
  exact iSup_congr fun s ↦ Finset.mul_sum s f c

/-- Right multiplication by `c : ℕ∞` distributes over arbitrary `tsum`s in `ℕ∞`. -/
theorem tsum_mul (f : ι → ℕ∞) (c : ℕ∞) : (∑' i, f i) * c = ∑' i, f i * c := by
  simpa only [mul_comm] using mul_tsum c f

/-- The `ENat.card` of any type `α` equals the extended sum `∑' _ : α, (1 : ℕ∞)`. -/
theorem card_eq_tsum_one (α : Type*) : ENat.card α = ∑' _ : α, (1 : ℕ∞) := by
  rcases finite_or_infinite α with _ | _
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ← tsum_comp_eq_tsum_of_equiv e.symm, tsum_fintype]
    simp
  · rw [ENat.card_eq_top_of_infinite]
    refine (ENat.eq_top_iff_forall_gt.mpr fun n ↦ ?_).symm
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (n + 1)
    calc
      (n : ℕ∞) < (n + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_self n
      _ = ∑ _ ∈ s, (1 : ℕ∞) := by simp [hs]
      _ ≤ ∑' _ : α, (1 : ℕ∞) := sum_le_tsum s

/-- `ENat.card` commutes with arbitrary dependent sigma types via `tsum`. -/
theorem card_sigma (β : ι → Type*) :
    ENat.card (Σ i, β i) = ∑' i, ENat.card (β i) := by
  classical
  rcases finite_or_infinite (Σ i, β i) with _ | hinf
  · have : ∀ i, Finite (β i) := fun i ↦ Finite.of_injective (Sigma.mk i) sigma_mk_injective
    have : Finite {i : ι // Nonempty (β i)} :=
      Finite.of_injective (fun p : {i : ι // Nonempty (β i)} ↦
          (⟨p.val, p.property.some⟩ : Σ i, β i))
        fun a b h ↦ Subtype.ext (congrArg Sigma.fst h)
    let := Fintype.ofFinite {i : ι // Nonempty (β i)}
    let F : Finset ι := (Finset.univ : Finset {i : ι // Nonempty (β i)}).map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hmem (i : ι) : i ∈ F ↔ Nonempty (β i) := by
      simp [F]
    have hsum : ∑' i, ENat.card (β i) = ∑ i ∈ F, ENat.card (β i) := by
      refine tsum_eq_sum fun i hi ↦ ?_
      rw [hmem] at hi
      exact (ENat.card_eq_zero_iff_empty (β i)).mpr (not_nonempty_iff.mp hi)
    let e : (Σ i, β i) ≃ (i : F) × β i.val :=
      { toFun := fun ⟨i, x⟩ ↦ ⟨⟨i, (hmem i).mpr ⟨x⟩⟩, x⟩
        invFun := fun ⟨i, x⟩ ↦ ⟨i.val, x⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [ENat.card_congr e, ENat.card_eq_coe_natCard, Nat.card_sigma, Nat.cast_sum, hsum,
      ← Finset.sum_coe_sort F (fun i ↦ ENat.card (β i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENat.card_eq_coe_natCard]
  · rw [ENat.card_eq_top_of_infinite]
    symm
    by_cases hinf_fiber : ∃ i, Infinite (β i)
    · obtain ⟨i, hi⟩ := hinf_fiber
      exact tsum_eq_top_of_eq_top ⟨i, @ENat.card_eq_top_of_infinite _ hi⟩
    · push Not at hinf_fiber
      have hinf_supp : Infinite {i : ι // Nonempty (β i)} := by
        by_contra hnot
        have : Finite {i : ι // Nonempty (β i)} := not_infinite_iff_finite.mp hnot
        let e : (Σ i, β i) ≃ Σ i : {i : ι // Nonempty (β i)}, β i.val :=
          ⟨fun ⟨i, x⟩ ↦ ⟨⟨i, ⟨x⟩⟩, x⟩, fun ⟨i, x⟩ ↦ ⟨i.val, x⟩,
            fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
        exact absurd (Finite.of_equiv _ e.symm) (not_finite_iff_infinite.mpr hinf)
      refine ENat.eq_top_iff_forall_gt.mpr fun n ↦ ?_
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq {i : ι // Nonempty (β i)} (n + 1)
      let t : Finset ι := s.image Subtype.val
      have ht_card : t.card = n + 1 := by
        rw [Finset.card_image_of_injective s Subtype.val_injective, hs]
      calc
        (n : ℕ∞) < (n + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_self n
        _ = ∑ _ ∈ t, (1 : ℕ∞) := by simp [ht_card]
        _ ≤ ∑ i ∈ t, ENat.card (β i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨⟨_, hi'⟩, _, rfl⟩ := Finset.mem_image.mp hi
          exact (ENat.one_le_card_iff_nonempty (β _)).mpr hi'
        _ ≤ ∑' i, ENat.card (β i) := sum_le_tsum t

/-- `ENat.card α` equals the sum of `Set.encard`s of the fibers of any map `f : α → β`. -/
theorem card_eq_tsum_fiber (f : α → β) :
    ENat.card α = ∑' b : β, (f ⁻¹' {b}).encard := by
  rw [ENat.card_congr (Equiv.sigmaFiberEquiv f).symm, card_sigma]
  rfl

end ENat

namespace Set

variable {ι α β : Type*}

/-- `s.encard` equals the extended sum `∑' _ : s, (1 : ℕ∞)`. -/
theorem encard_eq_tsum_one (s : Set α) : s.encard = ∑' _ : s, (1 : ℕ∞) :=
  ENat.card_eq_tsum_one s

/-- Arbitrary pairwise-disjoint `encard` additivity over `⋃ i, s i`. -/
theorem encard_iUnion_eq_tsum (s : ι → Set α) (hs : Pairwise fun i j ↦ Disjoint (s i) (s j)) :
    (⋃ i, s i).encard = ∑' i, (s i).encard := by
  let e : (Σ i, s i) ≃ ↥(⋃ i, s i) :=
    Equiv.ofBijective (Set.sigmaToiUnion s) (Set.sigmaToiUnion_bijective s (fun _ _ h ↦ hs h))
  rw [Set.encard, ← ENat.card_congr e, ENat.card_sigma]
  rfl

/-- `s.encard` decomposes as the sum of `encard`s of its intersections with the fibers of `f`. -/
theorem encard_eq_tsum_fiber (s : Set α) (f : α → β) :
    s.encard = ∑' b : β, (s ∩ f ⁻¹' {b}).encard := by
  rw [Set.encard, ENat.card_eq_tsum_fiber (fun x : s ↦ f x.val)]
  refine tsum_congr fun b ↦ ?_
  rw [← ENat.card_coe_set_eq]
  refine ENat.card_congr ⟨fun ⟨⟨x, hx⟩, hxb⟩ ↦ ⟨x, hx, hxb⟩, fun ⟨x, hx, hxb⟩ ↦ ⟨⟨x, hx⟩, hxb⟩,
    ?_, ?_⟩ <;> intro _ <;> rfl

end Set

namespace Equiv.Perm

section CycleCounting

variable {α : Type*}

private lemma permCongr_inv_eq {β : Type*} (e : α ≃ β) (σ : Perm α) :
    e.permCongr σ⁻¹ = (e.permCongr σ)⁻¹ :=
  map_inv e.permCongrHom σ

private lemma permCongr_pow_eq {β : Type*} (e : α ≃ β) (σ : Perm α) (n : ℕ) :
    e.permCongr (σ ^ n) = e.permCongr σ ^ n :=
  map_pow e.permCongrHom σ n

private lemma permCongr_zpow_eq {β : Type*} (e : α ≃ β) (σ : Perm α) (k : ℤ) :
    e.permCongr (σ ^ k) = e.permCongr σ ^ k :=
  map_zpow e.permCongrHom σ k

/-- An element `x` has strictly positive minimal period under `σ` if and only if some positive
power `σ ^ k` (`k : ℕ+`) fixes `x`. -/
theorem orbitMinPeriod_pos_iff (σ : Perm α) (x : α) :
    0 < Function.minimalPeriod σ x ↔ ∃ k : ℕ+, (σ ^ (k : ℕ)) x = x := by
  rw [Function.minimalPeriod_pos_iff_mem_periodicPts, Function.mem_periodicPts]
  constructor
  · rintro ⟨k, hkpos, hkx⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow] at hkx
    exact ⟨⟨k, hkpos⟩, hkx⟩
  · rintro ⟨k, hkx⟩
    refine ⟨k, k.pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow]
    exact hkx

/-- An element `x` has functional minimal period `0` under `σ` if and only if no positive power
`σ ^ k` (`k : ℕ+`) fixes `x`. -/
theorem orbitMinPeriod_eq_zero_iff (σ : Perm α) (x : α) :
    Function.minimalPeriod σ x = 0 ↔ ∀ k : ℕ+, (σ ^ (k : ℕ)) x ≠ x := by
  rw [← Nat.le_zero, ← not_lt, orbitMinPeriod_pos_iff]
  push Not
  rfl

/-- Explicit bijection between `Fin d` (`d = Function.minimalPeriod σ x > 0`) and `σ.orbitSet x`,
valid on arbitrary (possibly infinite) types `α`. -/
noncomputable def orbitSetEquivFin {σ : Perm α} {x : α} (hpos : 0 < Function.minimalPeriod σ x) :
    Fin (Function.minimalPeriod σ x) ≃ σ.orbitSet x :=
  Equiv.ofBijective (fun r ↦ ⟨(σ ^ (r.val : ℕ)) x, ⟨r.val, by simp⟩⟩) <| by
    set d := Function.minimalPeriod σ x with hd
    have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hpos
    refine ⟨fun r₁ r₂ h ↦ ?_, fun y ↦ ?_⟩
    · have hEq : (σ ^ (r₁.val : ℤ)) x = (σ ^ (r₂.val : ℤ)) x := by
        simpa using congrArg Subtype.val h
      have hdvd : (d : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) :=
        (zpow_eq_zpow_iff_minimalPeriod_dvd σ x r₁.val r₂.val).mp hEq
      have hr₁ : (r₁.val : ℤ) < (d : ℤ) := by exact_mod_cast r₁.isLt
      have hr₂ : (r₂.val : ℤ) < (d : ℤ) := by exact_mod_cast r₂.isLt
      have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      rw [Int.emod_eq_of_lt (by omega) hr₁, Int.emod_eq_of_lt (by omega) hr₂] at hmod
      exact Fin.ext (by omega)
    · obtain ⟨k, hk⟩ := y.property
      have hr_nonneg : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (ne_of_gt hd_pos)
      have hr_lt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k hd_pos
      have hdiv := Int.emod_add_mul_ediv k (d : ℤ)
      lift (k % (d : ℤ)) to ℕ using hr_nonneg with r hr
      refine ⟨⟨r, by omega⟩, Subtype.ext ?_⟩
      have hEq : (σ ^ (r : ℤ)) x = (σ ^ k) x := by
        apply (zpow_eq_zpow_iff_minimalPeriod_dvd σ x r k).mpr
        rw [← hd]
        refine ⟨-(k / (d : ℤ)), ?_⟩
        linarith
      simpa using hEq.trans hk

@[simp]
theorem orbitSetEquivFin_apply {σ : Perm α} {x : α} (hpos : 0 < Function.minimalPeriod σ x)
    (r : Fin (Function.minimalPeriod σ x)) :
    (orbitSetEquivFin hpos r : α) = (σ ^ (r : ℕ)) x :=
  rfl

/-- Applying `σ` to an element of a finite orbit corresponds via `orbitSetEquivFin` to
`finRotate`. -/
theorem apply_orbitSetEquivFin {σ : Perm α} {x : α} (hpos : 0 < Function.minimalPeriod σ x)
    (r : Fin (Function.minimalPeriod σ x)) :
    σ (orbitSetEquivFin hpos r : α) = (orbitSetEquivFin hpos (finRotate _ r) : α) := by
  simp only [orbitSetEquivFin_apply]
  suffices ∀ {d : ℕ} (hd : Function.minimalPeriod σ x = d) (hdpos : 0 < d) (s : Fin d),
      σ ((σ ^ (s : ℕ)) x) = (σ ^ ((finRotate d s : Fin d) : ℕ)) x from
    this rfl hpos r
  intro d hd hdpos s
  rcases Nat.exists_eq_succ_of_ne_zero hdpos.ne' with ⟨m, rfl⟩
  by_cases hlast : (s : ℕ) + 1 = m + 1
  · have hs : s = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.succ_inj.mp hlast)
    subst hs
    have hfin : (finRotate (m + 1) ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 0 :=
      congrArg Fin.val finRotate_last'
    rw [hfin, pow_zero, one_apply, ← mul_apply, ← pow_succ',
      show m + 1 = Function.minimalPeriod σ x from hd.symm, pow_minimalPeriod]
  · have hlt : (s : ℕ) < m := by omega
    have hfin : (finRotate (m + 1) s : ℕ) = (s : ℕ) + 1 :=
      congrArg Fin.val (finRotate_of_lt hlt)
    rw [hfin, pow_succ', mul_apply]

/-- Explicit bijection between `ℤ` and `σ.orbitSet x` when `Function.minimalPeriod σ x = 0`. -/
noncomputable def orbitSetEquivInt {σ : Perm α} {x : α} (hzero : Function.minimalPeriod σ x = 0) :
    ℤ ≃ σ.orbitSet x :=
  Equiv.ofBijective (fun k ↦ ⟨(σ ^ k) x, ⟨k, rfl⟩⟩) <| by
    refine ⟨fun k₁ k₂ h ↦ ?_, fun ⟨y, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
    have hEq : (σ ^ k₁) x = (σ ^ k₂) x := congrArg Subtype.val h
    have hdvd := (zpow_eq_zpow_iff_minimalPeriod_dvd σ x k₁ k₂).mp hEq
    rw [hzero, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hdvd
    exact hdvd

@[simp]
theorem orbitSetEquivInt_apply {σ : Perm α} {x : α} (hzero : Function.minimalPeriod σ x = 0)
    (k : ℤ) :
    (orbitSetEquivInt hzero k : α) = (σ ^ k) x :=
  rfl

/-- Applying `σ` to an element of an infinite orbit corresponds via `orbitSetEquivInt` to
`k + 1`. -/
theorem apply_orbitSetEquivInt {σ : Perm α} {x : α} (hzero : Function.minimalPeriod σ x = 0)
    (k : ℤ) :
    σ (orbitSetEquivInt hzero k : α) = (orbitSetEquivInt hzero (k + 1) : α) := by
  simp only [orbitSetEquivInt_apply]
  rw [add_comm k 1, zpow_one_add, mul_apply]

/-- The cycle length of an orbit quotient class `o : OrbitQuotient σ`, taking `some ℓ` for a finite
cycle of length `ℓ : ℕ+` and `none` for an infinite two-sided `ℤ`-orbit. -/
noncomputable def orbitLength (σ : Perm α) (o : OrbitQuotient σ) : Option ℕ+ :=
  if h : 0 < orbitMinPeriod σ o then some (⟨orbitMinPeriod σ o, h⟩ : ℕ+) else none

/-- Definitional unfolding of `Equiv.Perm.orbitLength`. -/
lemma orbitLength_def (σ : Perm α) (o : OrbitQuotient σ) :
    orbitLength σ o =
      if h : 0 < orbitMinPeriod σ o then some (⟨orbitMinPeriod σ o, h⟩ : ℕ+) else none :=
  rfl

@[simp, grind =]
lemma orbitLength_eq_some_iff {σ : Perm α} {o : OrbitQuotient σ} {ℓ : ℕ+} :
    orbitLength σ o = some ℓ ↔ orbitMinPeriod σ o = (ℓ : ℕ) := by
  rw [orbitLength_def]
  split_ifs with h
  · constructor
    · intro heq
      have hsub : (⟨σ.orbitMinPeriod o, h⟩ : ℕ+) = ℓ := Option.some.inj heq
      exact congrArg PNat.val hsub
    · intro heq
      exact congrArg some (PNat.coe_inj.mp heq)
  · simp only [false_iff]
    intro heq
    exact h (heq ▸ ℓ.pos)

@[simp, grind =]
lemma orbitLength_eq_none_iff {σ : Perm α} {o : OrbitQuotient σ} :
    orbitLength σ o = none ↔ orbitMinPeriod σ o = 0 := by
  rw [orbitLength_def]
  split_ifs with h
  · simp [h.ne']
  · exact iff_of_true rfl (Nat.eq_zero_of_not_pos h)

lemma orbitLength_mkOrbitQuotient_eq_some_iff {σ : Perm α} {x : α} {ℓ : ℕ+} :
    orbitLength σ (mkOrbitQuotient σ x) = some ℓ ↔ Function.minimalPeriod σ x = (ℓ : ℕ) := by
  simp

lemma orbitLength_mkOrbitQuotient_eq_none_iff {σ : Perm α} {x : α} :
    orbitLength σ (mkOrbitQuotient σ x) = none ↔ Function.minimalPeriod σ x = 0 := by
  simp

/-- The extended-natural cardinality of any orbit `σ.orbitSet x` equals `ℓ` when the orbit has
finite length `some ℓ` and `⊤` when the orbit has infinite length `none`. -/
theorem encard_orbitSet_eq (σ : Perm α) (x : α) :
    (σ.orbitSet x).encard =
      Option.elim (orbitLength σ (mkOrbitQuotient σ x)) ⊤ (fun ℓ ↦ (ℓ : ℕ∞)) := by
  rcases Nat.eq_zero_or_pos (Function.minimalPeriod σ x) with hzero | hpos
  · have hnone : orbitLength σ (mkOrbitQuotient σ x) = none :=
      orbitLength_mkOrbitQuotient_eq_none_iff.mpr hzero
    rw [hnone, Option.elim_none, _root_.Set.encard, ← ENat.card_congr (orbitSetEquivInt hzero)]
    exact ENat.card_eq_top_of_infinite
  · set ℓ : ℕ+ := ⟨Function.minimalPeriod σ x, hpos⟩
    have hsome : orbitLength σ (mkOrbitQuotient σ x) = some ℓ :=
      orbitLength_mkOrbitQuotient_eq_some_iff.mpr rfl
    rw [hsome, Option.elim_some, _root_.Set.encard, ← ENat.card_congr (orbitSetEquivFin hpos),
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl

/-- Set of `σ`-orbits of length `L : Option ℕ+` inside `OrbitQuotient σ`. -/
noncomputable def orbitClassSet (σ : Perm α) (L : Option ℕ+) : _root_.Set (OrbitQuotient σ) :=
  {o : OrbitQuotient σ | orbitLength σ o = L}

/-- Definitional unfolding of `Equiv.Perm.orbitClassSet`. -/
lemma orbitClassSet_def (σ : Perm α) (L : Option ℕ+) :
    orbitClassSet σ L = {o : OrbitQuotient σ | orbitLength σ o = L} :=
  rfl

@[simp, grind =]
lemma mem_orbitClassSet_iff {σ : Perm α} {L : Option ℕ+} {o : OrbitQuotient σ} :
    o ∈ σ.orbitClassSet L ↔ orbitLength σ o = L :=
  Iff.rfl

/-- Cardinal-valued cycle counting function: number of `σ`-cycles of length `L : Option ℕ+` as an
arbitrary `Cardinal`, classifying conjugacy on sets of all cardinalities. -/
noncomputable def cardinalCycleCount (σ : Perm α) (L : Option ℕ+) : Cardinal :=
  Cardinal.mk (σ.orbitClassSet L)

/-- Definitional unfolding of `Equiv.Perm.cardinalCycleCount`. -/
lemma cardinalCycleCount_def (σ : Perm α) (L : Option ℕ+) :
    cardinalCycleCount σ L = Cardinal.mk (σ.orbitClassSet L) :=
  rfl

/-- Extended-natural cycle counting function $C_\sigma(\ell) \in \mathbb{N}_0 \cup \{\infty\}$ for
$\ell \in \mathbb{N}_+ \cup \{\infty\}$, matching Nathanson's $C_\sigma$. -/
noncomputable def cycleEncard (σ : Perm α) (L : Option ℕ+) : ℕ∞ :=
  (σ.orbitClassSet L).encard

/-- Definitional unfolding of `Equiv.Perm.cycleEncard`. -/
lemma cycleEncard_def (σ : Perm α) (L : Option ℕ+) :
    cycleEncard σ L = (σ.orbitClassSet L).encard :=
  rfl

/-- Casting `cardinalCycleCount σ L` to `ℕ∞` yields `cycleEncard σ L`. -/
theorem toENat_cardinalCycleCount (σ : Perm α) (L : Option ℕ+) :
    (cardinalCycleCount σ L).toENat = cycleEncard σ L :=
  rfl

/-- Under a countable carrier `[Countable α]`, `cycleEncard` determines `cardinalCycleCount`. -/
theorem cardinalCycleCount_eq_ofENat [Countable α] (σ : Perm α) (L : Option ℕ+) :
    cardinalCycleCount σ L = ((cycleEncard σ L : ℕ∞) : Cardinal) := by
  have : Countable (OrbitQuotient σ) :=
    Function.Surjective.countable (mkOrbitQuotient_surjective σ)
  have hle : cardinalCycleCount σ L ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [← toENat_cardinalCycleCount, Cardinal.ofENat_toENat_eq_self.mpr hle]

/-- `cycleEncard` equals `ENat.card` of the fiber `{o : OrbitQuotient σ // orbitLength σ o = L}`. -/
lemma cycleEncard_eq_card_subtype (σ : Perm α) (L : Option ℕ+) :
    cycleEncard σ L = ENat.card {o : OrbitQuotient σ // orbitLength σ o = L} :=
  rfl

/-- An equivalence `e : α ≃ β` induces an equivalence between the orbit quotients of `σ` and
`e.permCongr σ`. -/
noncomputable def orbitQuotientCongr {β : Type*} (e : α ≃ β) (σ : Perm α) :
    OrbitQuotient σ ≃ OrbitQuotient (e.permCongr σ) :=
  Quotient.congr e (by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← permCongr_zpow_eq, Equiv.permCongr_apply, e.symm_apply_apply, hk]⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, e.injective ?_⟩
      rw [← hk, ← permCongr_zpow_eq, Equiv.permCongr_apply, e.symm_apply_apply])

@[simp]
lemma orbitQuotientCongr_mkOrbitQuotient {β : Type*} (e : α ≃ β) (σ : Perm α) (x : α) :
    orbitQuotientCongr e σ (mkOrbitQuotient σ x) = mkOrbitQuotient (e.permCongr σ) (e x) :=
  rfl

/-- Conjugation by `e : α ≃ β` preserves the cycle length of every orbit class. -/
@[simp]
theorem orbitLength_orbitQuotientCongr {β : Type*} (e : α ≃ β) (σ : Perm α)
    (o : OrbitQuotient σ) :
    orbitLength (e.permCongr σ) (orbitQuotientCongr e σ o) = orbitLength σ o := by
  obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective σ o
  rw [orbitQuotientCongr_mkOrbitQuotient]
  have hper : Function.minimalPeriod (e.permCongr σ) (e x) = Function.minimalPeriod σ x := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, ← permCongr_pow_eq,
      Equiv.permCongr_apply, e.symm_apply_apply, e.apply_eq_iff_eq]
  cases h : orbitLength σ (mkOrbitQuotient σ x) with
  | none =>
    rw [orbitLength_mkOrbitQuotient_eq_none_iff] at h ⊢
    exact hper.trans h
  | some ℓ =>
    rw [orbitLength_mkOrbitQuotient_eq_some_iff] at h ⊢
    exact hper.trans h

/-- Equivalence `σ.orbitClassSet L ≃ (e.permCongr σ).orbitClassSet L` induced by `e : α ≃ β`. -/
noncomputable def orbitClassSetCongr {β : Type*} (e : α ≃ β) (σ : Perm α) (L : Option ℕ+) :
    σ.orbitClassSet L ≃ (e.permCongr σ).orbitClassSet L where
  toFun o := ⟨orbitQuotientCongr e σ o.val, by
    rw [mem_orbitClassSet_iff, orbitLength_orbitQuotientCongr]
    exact o.property⟩
  invFun o := ⟨(orbitQuotientCongr e σ).symm o.val, by
    have ho : orbitLength (e.permCongr σ) o.val = L := o.property
    rw [mem_orbitClassSet_iff, ← orbitLength_orbitQuotientCongr e σ,
      (orbitQuotientCongr e σ).apply_symm_apply]
    exact ho⟩
  left_inv o := Subtype.ext ((orbitQuotientCongr e σ).symm_apply_apply o.val)
  right_inv o := Subtype.ext ((orbitQuotientCongr e σ).apply_symm_apply o.val)

@[simp]
lemma orbitClassSetCongr_apply {β : Type*} (e : α ≃ β) (σ : Perm α) (L : Option ℕ+)
    (o : σ.orbitClassSet L) :
    (orbitClassSetCongr e σ L o).val = orbitQuotientCongr e σ o.val :=
  rfl

/-- Same-universe equivalence conjugation `e.permCongr` preserves `cardinalCycleCount`. -/
@[simp]
theorem cardinalCycleCount_permCongr.{u} {α' β' : Type u} (e : α' ≃ β') (σ : Perm α')
    (L : Option ℕ+) :
    cardinalCycleCount (e.permCongr σ) L = cardinalCycleCount σ L := by
  rw [cardinalCycleCount_def, cardinalCycleCount_def]
  exact Cardinal.mk_congr (orbitClassSetCongr e σ L).symm

/-- Cross-universe equivalence conjugation `e.permCongr` preserves `cardinalCycleCount` up to
`Cardinal.lift`. -/
theorem cardinalCycleCount_lift_permCongr.{u, v} {α' : Type u} {β' : Type v} (e : α' ≃ β')
    (σ : Perm α') (L : Option ℕ+) :
    Cardinal.lift.{u, v} (cardinalCycleCount (e.permCongr σ) L) =
      Cardinal.lift.{v, u} (cardinalCycleCount σ L) := by
  rw [cardinalCycleCount_def, cardinalCycleCount_def]
  exact Cardinal.lift_mk_eq'.mpr ⟨(orbitClassSetCongr e σ L).symm⟩

/-- Equivalence conjugation `e.permCongr` preserves `cycleEncard` across arbitrary universes. -/
@[simp]
theorem cycleEncard_permCongr {β : Type*} (e : α ≃ β) (σ : Perm α) (L : Option ℕ+) :
    cycleEncard (e.permCongr σ) L = cycleEncard σ L := by
  rw [cycleEncard_eq_card_subtype, cycleEncard_eq_card_subtype]
  exact ENat.card_congr (orbitClassSetCongr e σ L).symm

/-- Conjugation by `g : Perm α` preserves `cardinalCycleCount`. -/
@[simp]
theorem cardinalCycleCount_conj (g σ : Perm α) (L : Option ℕ+) :
    cardinalCycleCount (g * σ * g⁻¹) L = cardinalCycleCount σ L := by
  have h : g * σ * g⁻¹ = g.permCongr σ := by
    ext x
    simp
  rw [h, cardinalCycleCount_def, cardinalCycleCount_def]
  exact Cardinal.mk_congr (orbitClassSetCongr g σ L).symm

/-- Conjugation by `g : Perm α` preserves `cycleEncard`. -/
@[simp]
theorem cycleEncard_conj (g σ : Perm α) (L : Option ℕ+) :
    cycleEncard (g * σ * g⁻¹) L = cycleEncard σ L := by
  rw [← toENat_cardinalCycleCount, ← toENat_cardinalCycleCount, cardinalCycleCount_conj]

/-- Inverting a permutation preserves `cycleEncard`. -/
@[simp]
theorem cycleEncard_inv (σ : Perm α) (L : Option ℕ+) :
    cycleEncard σ⁻¹ L = cycleEncard σ L := by
  let q : OrbitQuotient σ ≃ OrbitQuotient σ⁻¹ :=
    Quotient.congr (Equiv.refl α) fun _ _ ↦ sameCycle_inv.symm
  have hper : ∀ x : α, Function.minimalPeriod (⇑(σ⁻¹)) x = Function.minimalPeriod σ x := by
    intro x
    refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow,
      Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, inv_pow]
    exact (σ ^ n).symm_apply_eq.trans eq_comm
  have hlen : ∀ o : OrbitQuotient σ, orbitLength σ⁻¹ (q o) = orbitLength σ o := by
    intro o
    obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective σ o
    change orbitLength σ⁻¹ (mkOrbitQuotient σ⁻¹ x) = orbitLength σ (mkOrbitQuotient σ x)
    cases h : orbitLength σ (mkOrbitQuotient σ x) with
    | none =>
      rw [orbitLength_mkOrbitQuotient_eq_none_iff] at h ⊢
      exact (hper x).trans h
    | some ℓ =>
      rw [orbitLength_mkOrbitQuotient_eq_some_iff] at h ⊢
      exact (hper x).trans h
  rw [cycleEncard_eq_card_subtype, cycleEncard_eq_card_subtype]
  refine ENat.card_congr
    ⟨fun ⟨o, ho⟩ ↦ ⟨q.symm o, by rw [← hlen, q.apply_symm_apply]; exact ho⟩,
     fun ⟨o, ho⟩ ↦ ⟨q o, by rw [hlen]; exact ho⟩,
     fun ⟨o, _⟩ ↦ Subtype.ext (q.apply_symm_apply o),
     fun ⟨o, _⟩ ↦ Subtype.ext (q.symm_apply_apply o)⟩

/-- Every point of `α` is a 1-cycle of `1 : Perm α`, so `cycleEncard 1 (some 1) = ENat.card α`. -/
@[simp]
theorem cycleEncard_one_some_one :
    cycleEncard (1 : Perm α) (some 1) = ENat.card α := by
  have hlen : ∀ o : OrbitQuotient (1 : Perm α), orbitLength (1 : Perm α) o = some 1 := by
    intro o
    obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (1 : Perm α) o
    rw [orbitLength_mkOrbitQuotient_eq_some_iff]
    simp [Function.minimalPeriod_id]
  rw [cycleEncard_eq_card_subtype]
  refine ENat.card_congr
    ⟨fun ⟨o, _⟩ ↦ Quotient.lift id (fun a b h ↦ by rcases h with ⟨k, hk⟩; simpa using hk) o,
     fun x ↦ ⟨mkOrbitQuotient (1 : Perm α) x, hlen _⟩, ?_, fun _ ↦ rfl⟩
  rintro ⟨o, _⟩
  obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (1 : Perm α) o
  rfl

/-- The identity permutation has no cycles of length `L ≠ some 1`. -/
theorem cycleEncard_one_eq_zero {L : Option ℕ+} (hL : L ≠ some 1) :
    cycleEncard (1 : Perm α) L = 0 := by
  rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  intro o ho
  obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (1 : Perm α) o
  rw [mem_orbitClassSet_iff] at ho
  have hone : orbitLength (1 : Perm α) (mkOrbitQuotient (1 : Perm α) x) = some 1 := by
    rw [orbitLength_mkOrbitQuotient_eq_some_iff]
    simp [Function.minimalPeriod_id]
  exact hL (ho.symm.trans hone)

end CycleCounting

section FixedPointsAndDisjointUnions

variable {α β ι : Type*}

/-- Set of fixed points of the `k`-th positive power `σ ^ k` (`k : ℕ+`). -/
def fixedPointSet (σ : Perm α) (k : ℕ+) : _root_.Set α :=
  {x : α | (σ ^ (k : ℕ)) x = x}

/-- Definitional unfolding of `Equiv.Perm.fixedPointSet`. -/
lemma fixedPointSet_def (σ : Perm α) (k : ℕ+) :
    fixedPointSet σ k = {x : α | (σ ^ (k : ℕ)) x = x} :=
  rfl

@[simp, grind =]
lemma mem_fixedPointSet_iff {σ : Perm α} {k : ℕ+} {x : α} :
    x ∈ σ.fixedPointSet k ↔ (σ ^ (k : ℕ)) x = x :=
  Iff.rfl

/-- Fixed-point counting function $F_X(\sigma^k) \in \mathbb{N}_0 \cup \{\infty\}$ for positive
integer powers $k \in \mathbb{N}_+$. -/
noncomputable def fixedPointEncard (σ : Perm α) (k : ℕ+) : ℕ∞ :=
  (σ.fixedPointSet k).encard

/-- Definitional unfolding of `Equiv.Perm.fixedPointEncard`. -/
lemma fixedPointEncard_def (σ : Perm α) (k : ℕ+) :
    fixedPointEncard σ k = (σ.fixedPointSet k).encard :=
  rfl

/-- Set of fixed points of an arbitrary integer power `σ ^ k` (`k : ℤ`). -/
def zpowFixedPointSet (σ : Perm α) (k : ℤ) : _root_.Set α :=
  {x : α | (σ ^ k) x = x}

/-- Definitional unfolding of `Equiv.Perm.zpowFixedPointSet`. -/
lemma zpowFixedPointSet_def (σ : Perm α) (k : ℤ) :
    zpowFixedPointSet σ k = {x : α | (σ ^ k) x = x} :=
  rfl

@[simp, grind =]
lemma mem_zpowFixedPointSet_iff {σ : Perm α} {k : ℤ} {x : α} :
    x ∈ σ.zpowFixedPointSet k ↔ (σ ^ k) x = x :=
  Iff.rfl

/-- Extended-natural fixed-point count for arbitrary integer powers `σ ^ k` (`k : ℤ`). -/
noncomputable def zpowFixedPointEncard (σ : Perm α) (k : ℤ) : ℕ∞ :=
  (σ.zpowFixedPointSet k).encard

/-- Definitional unfolding of `Equiv.Perm.zpowFixedPointEncard`. -/
lemma zpowFixedPointEncard_def (σ : Perm α) (k : ℤ) :
    zpowFixedPointEncard σ k = (σ.zpowFixedPointSet k).encard :=
  rfl

@[simp]
theorem zpowFixedPointEncard_pnat (σ : Perm α) (k : ℕ+) :
    zpowFixedPointEncard σ (k : ℕ) = fixedPointEncard σ k := by
  simp [zpowFixedPointEncard_def, fixedPointEncard_def, zpowFixedPointSet_def, fixedPointSet_def]

@[simp]
theorem zpowFixedPointEncard_zero (σ : Perm α) :
    zpowFixedPointEncard σ 0 = ENat.card α := by
  simp [zpowFixedPointEncard_def, zpowFixedPointSet_def]

@[simp]
theorem zpowFixedPointEncard_neg (σ : Perm α) (k : ℤ) :
    zpowFixedPointEncard σ (-k) = zpowFixedPointEncard σ k := by
  simp only [zpowFixedPointEncard_def, zpowFixedPointSet_def, zpow_neg]
  congr 1
  ext x
  exact ((σ ^ k).symm_apply_eq.trans eq_comm)

@[simp]
theorem zpowFixedPointEncard_inv (σ : Perm α) (k : ℤ) :
    zpowFixedPointEncard σ⁻¹ k = zpowFixedPointEncard σ k := by
  rw [zpowFixedPointEncard_def, zpowFixedPointSet_def, inv_zpow, ← zpow_neg]
  exact zpowFixedPointEncard_neg σ k

/-- Equivalence conjugation preserves `fixedPointEncard`. -/
@[simp]
theorem fixedPointEncard_permCongr (e : α ≃ β) (σ : Perm α) (k : ℕ+) :
    fixedPointEncard (e.permCongr σ) k = fixedPointEncard σ k := by
  rw [fixedPointEncard_def, fixedPointEncard_def, _root_.Set.encard, _root_.Set.encard]
  refine ENat.card_congr
    ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
      rw [mem_fixedPointSet_iff] at hy ⊢
      have he : e ((σ ^ (k : ℕ)) (e.symm y)) = y := by
        simpa [← permCongr_pow_eq] using hy
      exact e.injective (he.trans (e.apply_symm_apply y).symm)⟩,
     fun ⟨x, hx⟩ ↦ ⟨e x, by
      rw [mem_fixedPointSet_iff] at hx ⊢
      rw [← permCongr_pow_eq, Equiv.permCongr_apply, e.symm_apply_apply]
      exact congrArg e hx⟩,
     fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y),
     fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)⟩

/-- Conjugation inside `Perm α` preserves `fixedPointEncard`. -/
@[simp]
theorem fixedPointEncard_conj (g σ : Perm α) (k : ℕ+) :
    fixedPointEncard (g * σ * g⁻¹) k = fixedPointEncard σ k := by
  have h : g * σ * g⁻¹ = g.permCongr σ := by
    ext x
    simp
  rw [h, fixedPointEncard_permCongr]

/-- Every element of `α` is fixed by `1 ^ k`. -/
@[simp]
theorem fixedPointEncard_one (k : ℕ+) :
    fixedPointEncard (1 : Perm α) k = ENat.card α := by
  simp [fixedPointEncard_def, fixedPointSet_def]

/-- Inverting a permutation preserves `fixedPointEncard`. -/
@[simp]
theorem fixedPointEncard_inv (σ : Perm α) (k : ℕ+) :
    fixedPointEncard σ⁻¹ k = fixedPointEncard σ k := by
  rw [← zpowFixedPointEncard_pnat, ← zpowFixedPointEncard_pnat]
  exact zpowFixedPointEncard_inv σ (k : ℕ)

/-- Divisibility monotonicity: if `ℓ ∣ d`, then every fixed point of `σ ^ ℓ` is fixed by `σ ^ d`,
hence `fixedPointEncard σ ℓ ≤ fixedPointEncard σ d`. -/
theorem fixedPointEncard_dvd_le (σ : Perm α) {ℓ d : ℕ+} (hdvd : ℓ ∣ d) :
    fixedPointEncard σ ℓ ≤ fixedPointEncard σ d := by
  rw [fixedPointEncard_def, fixedPointEncard_def]
  refine _root_.Set.encard_le_encard fun x hx ↦ ?_
  rw [mem_fixedPointSet_iff] at hx ⊢
  obtain ⟨m, rfl⟩ := hdvd
  rw [PNat.mul_coe, pow_mul, coe_pow]
  have hfix : Function.IsFixedPt (σ ^ (ℓ : ℕ)) x := hx
  exact hfix.iterate m

/-- Direct-sum permutation on `Σ i, β i` acting fiberwise via `σ i : Perm (β i)`. -/
def sigmaPerm {β : ι → Type*} (σ : ∀ i, Perm (β i)) : Perm (Σ i, β i) where
  toFun p := ⟨p.1, σ p.1 p.2⟩
  invFun p := ⟨p.1, (σ p.1).symm p.2⟩
  left_inv p := by simp
  right_inv p := by simp

@[simp]
lemma sigmaPerm_apply {β : ι → Type*} (σ : ∀ i, Perm (β i)) (p : Σ i, β i) :
    sigmaPerm σ p = ⟨p.1, σ p.1 p.2⟩ :=
  rfl

@[simp]
lemma sigmaPerm_symm_apply {β : ι → Type*} (σ : ∀ i, Perm (β i)) (p : Σ i, β i) :
    (sigmaPerm σ).symm p = ⟨p.1, (σ p.1).symm p.2⟩ :=
  rfl

@[simp]
lemma sigmaPerm_inv {β : ι → Type*} (σ : ∀ i, Perm (β i)) :
    (sigmaPerm σ)⁻¹ = sigmaPerm (fun i ↦ (σ i)⁻¹) :=
  Perm.ext fun _ ↦ rfl

@[simp]
lemma sigmaPerm_pow {β : ι → Type*} (σ : ∀ i, Perm (β i)) (n : ℕ) (p : Σ i, β i) :
    (sigmaPerm σ ^ n) p = ⟨p.1, (σ p.1 ^ n) p.2⟩ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [pow_succ', ih]

@[simp]
lemma sigmaPerm_zpow {β : ι → Type*} (σ : ∀ i, Perm (β i)) (n : ℤ) (p : Σ i, β i) :
    (sigmaPerm σ ^ n) p = ⟨p.1, (σ p.1 ^ n) p.2⟩ := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, sigmaPerm_inv, sigmaPerm_pow, inv_pow, ← zpow_negSucc]

/-- Addition formula for fixed-point counts of a direct-sum permutation `sigmaPerm σ`. -/
theorem fixedPointEncard_sigmaPerm {β : ι → Type*} (σ : ∀ i, Perm (β i)) (k : ℕ+) :
    fixedPointEncard (sigmaPerm σ) k = ∑' i, fixedPointEncard (σ i) k := by
  rw [fixedPointEncard_def, _root_.Set.encard]
  have e : (sigmaPerm σ).fixedPointSet k ≃ Σ i, (σ i).fixedPointSet k :=
    { toFun := fun ⟨⟨i, x⟩, hx⟩ ↦ ⟨i, ⟨x, by simpa [mem_fixedPointSet_iff] using hx⟩⟩
      invFun := fun ⟨i, ⟨x, hx⟩⟩ ↦ ⟨⟨i, x⟩, by simpa [mem_fixedPointSet_iff] using hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [ENat.card_congr e, ENat.card_sigma]
  rfl

/-- Orbit quotient of a direct-sum permutation `sigmaPerm σ` splits as the disjoint union of the
fiber orbit quotients. -/
noncomputable def orbitQuotientSigmaPerm {β : ι → Type*} (σ : ∀ i, Perm (β i)) :
    OrbitQuotient (sigmaPerm σ) ≃ Σ i, OrbitQuotient (σ i) where
  toFun := Quotient.lift (fun ⟨i, x⟩ ↦ ⟨i, mkOrbitQuotient (σ i) x⟩) (by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ ⟨k, hk⟩
    simp only [sigmaPerm_zpow, Sigma.mk.inj_iff] at hk
    rcases hk with ⟨rfl, hkx⟩
    have hx : ((σ i₁) ^ k) x₁ = x₂ := eq_of_heq hkx
    exact congrArg (Sigma.mk i₁) (Quotient.sound ⟨k, hx⟩))
  invFun := fun ⟨i, o⟩ ↦ Quotient.lift (fun x ↦ mkOrbitQuotient (sigmaPerm σ) ⟨i, x⟩) (by
    intro x y ⟨k, hk⟩
    exact Quotient.sound ⟨k, by simp [hk]⟩) o
  left_inv q := by
    obtain ⟨⟨i, x⟩, rfl⟩ := mkOrbitQuotient_surjective (sigmaPerm σ) q
    rfl
  right_inv p := by
    rcases p with ⟨i, o⟩
    obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (σ i) o
    rfl

@[simp]
lemma orbitQuotientSigmaPerm_apply_mk {β : ι → Type*} (σ : ∀ i, Perm (β i)) (i : ι) (x : β i) :
    orbitQuotientSigmaPerm σ (mkOrbitQuotient (sigmaPerm σ) ⟨i, x⟩) =
      ⟨i, mkOrbitQuotient (σ i) x⟩ :=
  rfl

@[simp]
lemma orbitQuotientSigmaPerm_symm_apply_mk {β : ι → Type*} (σ : ∀ i, Perm (β i)) (i : ι)
    (x : β i) :
    (orbitQuotientSigmaPerm σ).symm ⟨i, mkOrbitQuotient (σ i) x⟩ =
      mkOrbitQuotient (sigmaPerm σ) ⟨i, x⟩ :=
  rfl

/-- Preserving orbit length under `orbitQuotientSigmaPerm`. -/
theorem orbitLength_orbitQuotientSigmaPerm {β : ι → Type*} (σ : ∀ i, Perm (β i))
    (o : OrbitQuotient (sigmaPerm σ)) :
    orbitLength (σ (orbitQuotientSigmaPerm σ o).1) (orbitQuotientSigmaPerm σ o).2 =
      orbitLength (sigmaPerm σ) o := by
  obtain ⟨⟨i, x⟩, rfl⟩ := mkOrbitQuotient_surjective (sigmaPerm σ) o
  rw [orbitQuotientSigmaPerm_apply_mk]
  have hper : Function.minimalPeriod (sigmaPerm σ) ⟨i, x⟩ = Function.minimalPeriod (σ i) x := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow]
  cases h : orbitLength (σ i) (mkOrbitQuotient (σ i) x) with
  | none =>
    rw [eq_comm, orbitLength_mkOrbitQuotient_eq_none_iff]
    exact hper.trans (orbitLength_mkOrbitQuotient_eq_none_iff.mp h)
  | some ℓ =>
    rw [eq_comm, orbitLength_mkOrbitQuotient_eq_some_iff]
    exact hper.trans (orbitLength_mkOrbitQuotient_eq_some_iff.mp h)

private lemma orbitLength_orbitQuotientSigmaPerm_symm {β : ι → Type*} (σ : ∀ i, Perm (β i))
    (i : ι) (o : OrbitQuotient (σ i)) :
    orbitLength (sigmaPerm σ) ((orbitQuotientSigmaPerm σ).symm ⟨i, o⟩) = orbitLength (σ i) o := by
  obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (σ i) o
  rw [orbitQuotientSigmaPerm_symm_apply_mk, ← orbitLength_orbitQuotientSigmaPerm,
    orbitQuotientSigmaPerm_apply_mk]

private noncomputable def orbitClassSetSigmaPerm {β : ι → Type*} (σ : ∀ i, Perm (β i))
    (L : Option ℕ+) :
    (sigmaPerm σ).orbitClassSet L ≃ Σ i, (σ i).orbitClassSet L where
  toFun o :=
    ⟨(orbitQuotientSigmaPerm σ o.val).1,
      ⟨(orbitQuotientSigmaPerm σ o.val).2, by
        rw [mem_orbitClassSet_iff, orbitLength_orbitQuotientSigmaPerm]
        exact o.property⟩⟩
  invFun p :=
    ⟨(orbitQuotientSigmaPerm σ).symm ⟨p.1, p.2.val⟩, by
      rw [mem_orbitClassSet_iff, orbitLength_orbitQuotientSigmaPerm_symm]
      exact p.2.property⟩
  left_inv o := Subtype.ext ((orbitQuotientSigmaPerm σ).left_inv o.val)
  right_inv := fun ⟨i, ⟨o, ho⟩⟩ ↦ by
    revert ho
    obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (σ i) o
    intro _
    rfl

/-- Addition formula for `cycleEncard` under direct sums of permutations. -/
theorem cycleEncard_sigmaPerm {β : ι → Type*} (σ : ∀ i, Perm (β i)) (L : Option ℕ+) :
    cycleEncard (sigmaPerm σ) L = ∑' i, cycleEncard (σ i) L := by
  rw [cycleEncard_def, _root_.Set.encard, ENat.card_congr (orbitClassSetSigmaPerm σ L),
    ENat.card_sigma]
  rfl

/-- Addition formula for `cardinalCycleCount` under direct sums of permutations. -/
theorem cardinalCycleCount_sigmaPerm {β : ι → Type*} (σ : ∀ i, Perm (β i)) (L : Option ℕ+) :
    cardinalCycleCount (sigmaPerm σ) L = Cardinal.sum (fun i ↦ cardinalCycleCount (σ i) L) := by
  rw [cardinalCycleCount_def, Cardinal.mk_congr (orbitClassSetSigmaPerm σ L), Cardinal.mk_sigma]
  rfl

/-- Addition formula for `cycleEncard` under disjoint sum `Perm.sumCongr σ₁ σ₂`. -/
theorem cycleEncard_sumCongr.{u, v} {α' : Type u} {β' : Type v} (σ₁ : Perm α') (σ₂ : Perm β')
    (L : Option ℕ+) :
    cycleEncard (Perm.sumCongr σ₁ σ₂) L = cycleEncard σ₁ L + cycleEncard σ₂ L := by
  let S : Bool → Type max u v := fun b ↦ match b with
    | true => ULift.{v} α'
    | false => ULift.{u} β'
  let e : (Σ b : Bool, S b) ≃ α' ⊕ β' :=
    ⟨fun ⟨b, x⟩ ↦ match b, x with | true, x => .inl x.down | false, x => .inr x.down,
     fun s ↦ match s with | .inl x => ⟨true, ⟨x⟩⟩ | .inr x => ⟨false, ⟨x⟩⟩,
     fun ⟨b, x⟩ ↦ by cases b <;> rfl, fun s ↦ by cases s <;> rfl⟩
  let σb : ∀ b : Bool, Perm (S b) := fun b ↦ match b with
    | true => Equiv.ulift.symm.permCongr σ₁
    | false => Equiv.ulift.symm.permCongr σ₂
  have hperm : e.permCongr (sigmaPerm σb) = Perm.sumCongr σ₁ σ₂ := by
    ext x
    cases x <;> rfl
  rw [← hperm, cycleEncard_permCongr, cycleEncard_sigmaPerm, tsum_fintype, Fintype.sum_bool]
  simp [σb]

/-- Addition formula for `fixedPointEncard` under disjoint sum `Perm.sumCongr σ₁ σ₂`. -/
theorem fixedPointEncard_sumCongr.{u, v} {α' : Type u} {β' : Type v} (σ₁ : Perm α') (σ₂ : Perm β')
    (k : ℕ+) :
    fixedPointEncard (Perm.sumCongr σ₁ σ₂) k = fixedPointEncard σ₁ k + fixedPointEncard σ₂ k := by
  let S : Bool → Type max u v := fun b ↦ match b with
    | true => ULift.{v} α'
    | false => ULift.{u} β'
  let e : (Σ b : Bool, S b) ≃ α' ⊕ β' :=
    ⟨fun ⟨b, x⟩ ↦ match b, x with | true, x => .inl x.down | false, x => .inr x.down,
     fun s ↦ match s with | .inl x => ⟨true, ⟨x⟩⟩ | .inr x => ⟨false, ⟨x⟩⟩,
     fun ⟨b, x⟩ ↦ by cases b <;> rfl, fun s ↦ by cases s <;> rfl⟩
  let σb : ∀ b : Bool, Perm (S b) := fun b ↦ match b with
    | true => Equiv.ulift.symm.permCongr σ₁
    | false => Equiv.ulift.symm.permCongr σ₂
  have hperm : e.permCongr (sigmaPerm σb) = Perm.sumCongr σ₁ σ₂ := by
    ext x
    cases x <;> rfl
  rw [← hperm, fixedPointEncard_permCongr, fixedPointEncard_sigmaPerm, tsum_fintype,
    Fintype.sum_bool]
  simp [σb]

/-- Permutation on `⋃ i, S i` obtained by gluing permutations `σ i : Perm (S i)` along a family of
pairwise disjoint sets `S : ι → Set α`. -/
noncomputable def iUnionPerm {S : ι → _root_.Set α}
    (hS : Pairwise fun i j ↦ _root_.Disjoint (S i) (S j))
    (σ : ∀ i, Perm (S i)) : Perm ↥(⋃ i, S i) :=
  (Equiv.ofBijective (_root_.Set.sigmaToiUnion S)
    (_root_.Set.sigmaToiUnion_bijective S (fun _ _ h ↦ hS h))).permCongr (sigmaPerm σ)

/-- Explicit action of `iUnionPerm` on an element belonging to `S i`. -/
theorem iUnionPerm_apply_of_mem {S : ι → _root_.Set α}
    (hS : Pairwise fun i j ↦ _root_.Disjoint (S i) (S j))
    (σ : ∀ i, Perm (S i)) {i : ι} {x : α} (hx : x ∈ S i)
    (hxU : x ∈ ⋃ j, S j := _root_.Set.mem_iUnion_of_mem i hx) :
    (iUnionPerm hS σ ⟨x, hxU⟩ : α) = (σ i ⟨x, hx⟩ : α) := by
  let e : (Σ j, S j) ≃ ↥(⋃ j, S j) :=
    Equiv.ofBijective (_root_.Set.sigmaToiUnion S)
      (_root_.Set.sigmaToiUnion_bijective S (fun _ _ h ↦ hS h))
  have he : e ⟨i, ⟨x, hx⟩⟩ = ⟨x, hxU⟩ := Subtype.ext rfl
  change ((e.permCongr (sigmaPerm σ)) ⟨x, hxU⟩ : α) = (σ i ⟨x, hx⟩ : α)
  rw [← he, Equiv.permCongr_apply, e.symm_apply_apply]
  rfl

/-- Addition formula for fixed-point counts on a pairwise disjoint union of sets (`disjointX`). -/
theorem fixedPointEncard_iUnionPerm {S : ι → _root_.Set α}
    (hS : Pairwise fun i j ↦ _root_.Disjoint (S i) (S j))
    (σ : ∀ i, Perm (S i)) (k : ℕ+) :
    fixedPointEncard (iUnionPerm hS σ) k = ∑' i, fixedPointEncard (σ i) k := by
  rw [iUnionPerm, fixedPointEncard_permCongr, fixedPointEncard_sigmaPerm]

/-- Addition formula for `cycleEncard` on a pairwise disjoint union of sets. -/
theorem cycleEncard_iUnionPerm {S : ι → _root_.Set α}
    (hS : Pairwise fun i j ↦ _root_.Disjoint (S i) (S j))
    (σ : ∀ i, Perm (S i)) (L : Option ℕ+) :
    cycleEncard (iUnionPerm hS σ) L = ∑' i, cycleEncard (σ i) L := by
  rw [iUnionPerm, cycleEncard_permCongr, cycleEncard_sigmaPerm]

end FixedPointsAndDisjointUnions

section DecompositionAndClassifications

variable {α : Type*}

/-- Subset $\hat X_0(\sigma) \subseteq \alpha$ of elements belonging to finite cycles of
$\sigma$. -/
def finitePartSet (σ : Perm α) : _root_.Set α :=
  {x : α | 0 < Function.minimalPeriod σ x}

/-- Definitional unfolding of `Equiv.Perm.finitePartSet`. -/
lemma finitePartSet_def (σ : Perm α) :
    finitePartSet σ = {x : α | 0 < Function.minimalPeriod σ x} :=
  rfl

@[simp, grind =]
lemma mem_finitePartSet_iff {σ : Perm α} {x : α} :
    x ∈ σ.finitePartSet ↔ 0 < Function.minimalPeriod σ x :=
  Iff.rfl

/-- Subset $\hat X_\infty(\sigma) \subseteq \alpha$ of elements belonging to infinite cycles of
$\sigma$. -/
def infinitePartSet (σ : Perm α) : _root_.Set α :=
  {x : α | Function.minimalPeriod σ x = 0}

/-- Definitional unfolding of `Equiv.Perm.infinitePartSet`. -/
lemma infinitePartSet_def (σ : Perm α) :
    infinitePartSet σ = {x : α | Function.minimalPeriod σ x = 0} :=
  rfl

@[simp, grind =]
lemma mem_infinitePartSet_iff {σ : Perm α} {x : α} :
    x ∈ σ.infinitePartSet ↔ Function.minimalPeriod σ x = 0 :=
  Iff.rfl

/-- $\hat X_0(\sigma)$ and $\hat X_\infty(\sigma)$ are disjoint. -/
theorem disjoint_finitePartSet_infinitePartSet (σ : Perm α) :
    _root_.Disjoint σ.finitePartSet σ.infinitePartSet :=
  _root_.Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.ne' h2

/-- $\hat X_0(\sigma)$ and $\hat X_\infty(\sigma)$ cover the entire carrier `α`. -/
theorem union_finitePartSet_infinitePartSet (σ : Perm α) :
    σ.finitePartSet ∪ σ.infinitePartSet = _root_.Set.univ :=
  _root_.Set.eq_univ_iff_forall.mpr fun x ↦ by
    rw [_root_.Set.mem_union, mem_finitePartSet_iff, mem_infinitePartSet_iff]
    omega

/-- Both $\hat X_0(\sigma)$ and $\hat X_\infty(\sigma)$ are $\sigma$-invariant (`SameCycle`). -/
lemma apply_mem_finitePartSet_iff (σ : Perm α) (x : α) :
    σ x ∈ σ.finitePartSet ↔ x ∈ σ.finitePartSet := by
  have hsame : σ.SameCycle (σ x) x := sameCycle_apply_left.mpr (.refl σ x)
  rw [mem_finitePartSet_iff, mem_finitePartSet_iff, hsame.minimalPeriod_eq]

lemma apply_mem_infinitePartSet_iff (σ : Perm α) (x : α) :
    σ x ∈ σ.infinitePartSet ↔ x ∈ σ.infinitePartSet := by
  have hsame : σ.SameCycle (σ x) x := sameCycle_apply_left.mpr (.refl σ x)
  rw [mem_infinitePartSet_iff, mem_infinitePartSet_iff, hsame.minimalPeriod_eq]

/-- Finite part $\hat\sigma_0 \in \mathrm{Perm}(\hat X_0(\sigma))$: restriction of $\sigma$ to its
finite cycles. -/
def finitePart (σ : Perm α) : Perm σ.finitePartSet :=
  σ.subtypePerm (apply_mem_finitePartSet_iff σ)

/-- Infinite part $\hat\sigma_\infty \in \mathrm{Perm}(\hat X_\infty(\sigma))$: restriction of
$\sigma$ to its infinite cycles. -/
def infinitePart (σ : Perm α) : Perm σ.infinitePartSet :=
  σ.subtypePerm (apply_mem_infinitePartSet_iff σ)

@[simp]
lemma coe_finitePart_apply (σ : Perm α) (x : σ.finitePartSet) :
    (σ.finitePart x : α) = σ x.val :=
  rfl

@[simp]
lemma coe_infinitePart_apply (σ : Perm α) (x : σ.infinitePartSet) :
    (σ.infinitePart x : α) = σ x.val :=
  rfl

@[simp]
lemma coe_finitePart_pow_apply (σ : Perm α) (n : ℕ) (x : σ.finitePartSet) :
    ((σ.finitePart ^ n) x : α) = (σ ^ n) x.val := by
  simp [finitePart, subtypePerm_pow]

@[simp]
lemma coe_infinitePart_pow_apply (σ : Perm α) (n : ℕ) (x : σ.infinitePartSet) :
    ((σ.infinitePart ^ n) x : α) = (σ ^ n) x.val := by
  simp [infinitePart, subtypePerm_pow]

/-- Equivalence between `α` and `σ.finitePartSet ⊕ σ.infinitePartSet` conjugating `σ` to
`Equiv.Perm.sumCongr σ.finitePart σ.infinitePart`. -/
noncomputable def equivSumFiniteInfinitePart (σ : Perm α) :
    α ≃ σ.finitePartSet ⊕ σ.infinitePartSet where
  toFun x :=
    @dite _ (x ∈ σ.finitePartSet) (Classical.decPred _ x)
      (fun hx ↦ Sum.inl ⟨x, hx⟩) (fun hx ↦ Sum.inr ⟨x, Nat.eq_zero_of_not_pos hx⟩)
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by
    dsimp only
    split_ifs <;> rfl
  right_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp only [Sum.elim_inl]
      exact dite_eq_left hx
    · have hx' : x ∉ σ.finitePartSet := Nat.not_lt_of_ge hx.le
      simp only [Sum.elim_inr]
      exact dite_eq_right hx'

@[simp]
lemma equivSumFiniteInfinitePart_apply_of_mem_finitePartSet {σ : Perm α} {x : α}
    (hx : x ∈ σ.finitePartSet) :
    equivSumFiniteInfinitePart σ x = Sum.inl ⟨x, hx⟩ :=
  dite_eq_left hx

@[simp]
lemma equivSumFiniteInfinitePart_apply_of_mem_infinitePartSet {σ : Perm α} {x : α}
    (hx : x ∈ σ.infinitePartSet) :
    equivSumFiniteInfinitePart σ x = Sum.inr ⟨x, hx⟩ :=
  dite_eq_right (Nat.not_lt_of_ge hx.le)

@[simp]
lemma equivSumFiniteInfinitePart_symm_inl {σ : Perm α} (x : σ.finitePartSet) :
    (equivSumFiniteInfinitePart σ).symm (Sum.inl x) = x.val :=
  rfl

@[simp]
lemma equivSumFiniteInfinitePart_symm_inr {σ : Perm α} (x : σ.infinitePartSet) :
    (equivSumFiniteInfinitePart σ).symm (Sum.inr x) = x.val :=
  rfl

/-- Conjugating `σ` by `equivSumFiniteInfinitePart σ` yields the sum of `σ.finitePart` and
`σ.infinitePart`. -/
theorem permCongr_equivSumFiniteInfinitePart (σ : Perm α) :
    (equivSumFiniteInfinitePart σ).permCongr σ =
      Perm.sumCongr σ.finitePart σ.infinitePart := by
  ext s
  rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [Equiv.permCongr_apply, equivSumFiniteInfinitePart_symm_inl,
      equivSumFiniteInfinitePart_apply_of_mem_finitePartSet
        ((apply_mem_finitePartSet_iff σ x).mpr hx)]
    rfl
  · rw [Equiv.permCongr_apply, equivSumFiniteInfinitePart_symm_inr,
      equivSumFiniteInfinitePart_apply_of_mem_infinitePartSet
        ((apply_mem_infinitePartSet_iff σ x).mpr hx)]
    rfl

/-- The infinite part `σ.infinitePart` has zero fixed points for every positive power `k : ℕ+`. -/
theorem fixedPointEncard_infinitePart_eq_zero (σ : Perm α) (k : ℕ+) :
    fixedPointEncard σ.infinitePart k = 0 := by
  rw [fixedPointEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, hx⟩ hfix
  rw [mem_fixedPointSet_iff, ← Subtype.coe_inj, coe_infinitePart_pow_apply] at hfix
  have hx0 : Function.minimalPeriod σ x = 0 := hx
  exact (orbitMinPeriod_eq_zero_iff σ x).mp hx0 k hfix

/-- Fixed-point counting depends only on the finite part `σ.finitePart`. -/
theorem fixedPointEncard_eq_finitePart (σ : Perm α) (k : ℕ+) :
    fixedPointEncard σ k = fixedPointEncard σ.finitePart k := by
  rw [fixedPointEncard_def, fixedPointEncard_def, _root_.Set.encard, _root_.Set.encard]
  refine ENat.card_congr
    ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, (orbitMinPeriod_pos_iff σ x).mpr ⟨k, hx⟩⟩,
        Subtype.ext (by simpa [mem_fixedPointSet_iff] using hx)⟩,
     fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, by simpa [mem_fixedPointSet_iff, ← Subtype.coe_inj] using hx⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

/-- `σ.finitePart` preserves finite cycle counts. -/
theorem cycleEncard_finitePart_some (σ : Perm α) (ℓ : ℕ+) :
    cycleEncard σ.finitePart (some ℓ) = cycleEncard σ (some ℓ) := by
  have hinf0 : cycleEncard σ.infinitePart (some ℓ) = 0 := by
    rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
    rintro o ho
    obtain ⟨⟨x, hx⟩, rfl⟩ := mkOrbitQuotient_surjective σ.infinitePart o
    rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_some_iff] at ho
    have hper : Function.minimalPeriod σ.infinitePart ⟨x, hx⟩ = Function.minimalPeriod σ x := by
      refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
      simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, ← Subtype.coe_inj]
    rw [hper, mem_infinitePartSet_iff.mp hx] at ho
    exact ℓ.pos.ne ho
  rw [← cycleEncard_permCongr (equivSumFiniteInfinitePart σ),
    permCongr_equivSumFiniteInfinitePart, cycleEncard_sumCongr, hinf0, add_zero]

/-- `σ.finitePart` has zero infinite cycles. -/
theorem cycleEncard_finitePart_none (σ : Perm α) :
    cycleEncard σ.finitePart none = 0 := by
  rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  rintro o ho
  obtain ⟨⟨x, hx⟩, rfl⟩ := mkOrbitQuotient_surjective σ.finitePart o
  rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_none_iff] at ho
  have hper : Function.minimalPeriod σ.finitePart ⟨x, hx⟩ = Function.minimalPeriod σ x := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, ← Subtype.coe_inj]
  rw [hper] at ho
  exact (mem_finitePartSet_iff.mp hx).ne' ho

/-- `σ` is of finite type if it contains no infinite cycles (`C_σ(∞) = 0`). -/
def IsFiniteType (σ : Perm α) : Prop :=
  σ.cycleEncard none = 0

/-- Definitional unfolding of `Equiv.Perm.IsFiniteType`. -/
lemma isFiniteType_def (σ : Perm α) :
    IsFiniteType σ = (σ.cycleEncard none = 0) :=
  rfl

@[simp, grind =]
lemma isFiniteType_iff {σ : Perm α} :
    IsFiniteType σ ↔ σ.cycleEncard none = 0 :=
  Iff.rfl

/-- `σ` is of finite type if and only if every point of `α` has positive minimal period. -/
theorem isFiniteType_iff_forall_minimalPeriod_pos (σ : Perm α) :
    IsFiniteType σ ↔ ∀ x : α, 0 < Function.minimalPeriod σ x := by
  rw [isFiniteType_iff, cycleEncard_def, _root_.Set.encard_eq_zero,
    _root_.Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x
    by_contra hnpos
    have hx : Function.minimalPeriod σ x = 0 := Nat.eq_zero_of_not_pos hnpos
    exact h (mkOrbitQuotient σ x) (orbitLength_mkOrbitQuotient_eq_none_iff.mpr hx)
  · intro h o ho
    obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective σ o
    exact (h x).ne' (orbitLength_mkOrbitQuotient_eq_none_iff.mp (mem_orbitClassSet_iff.mp ho))

/-- The finite part `σ.finitePart` is always of finite type. -/
theorem isFiniteType_finitePart (σ : Perm α) :
    IsFiniteType σ.finitePart :=
  cycleEncard_finitePart_none σ

/-- `σ` is of infinite type if it contains at least one infinite cycle (`C_σ(∞) ≥ 1`) and no
finite cycles (`∀ ℓ, C_σ(ℓ) = 0`). -/
def IsInfiniteType (σ : Perm α) : Prop :=
  0 < σ.cycleEncard none ∧ ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) = 0

/-- Definitional unfolding of `Equiv.Perm.IsInfiniteType`. -/
lemma isInfiniteType_def (σ : Perm α) :
    IsInfiniteType σ = (0 < σ.cycleEncard none ∧ ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) = 0) :=
  rfl

@[simp, grind =]
lemma isInfiniteType_iff {σ : Perm α} :
    IsInfiniteType σ ↔ 0 < σ.cycleEncard none ∧ ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) = 0 :=
  Iff.rfl

/-- Any infinite-type permutation has zero fixed points for every positive power `k : ℕ+`. -/
theorem fixedPointEncard_eq_zero_of_isInfiniteType {σ : Perm α} (h : IsInfiniteType σ) (k : ℕ+) :
    fixedPointEncard σ k = 0 := by
  rw [fixedPointEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hpos : 0 < Function.minimalPeriod σ x := (orbitMinPeriod_pos_iff σ x).mpr ⟨k, hx⟩
  set ℓ : ℕ+ := ⟨Function.minimalPeriod σ x, hpos⟩
  have hsome : orbitLength σ (mkOrbitQuotient σ x) = some ℓ :=
    orbitLength_mkOrbitQuotient_eq_some_iff.mpr rfl
  have hmem : mkOrbitQuotient σ x ∈ σ.orbitClassSet (some ℓ) := hsome
  have hposC : 0 < σ.cycleEncard (some ℓ) := by
    rw [cycleEncard_def, _root_.Set.encard_pos]
    exact ⟨_, hmem⟩
  exact hposC.ne' (h.2 ℓ)

/-- `σ` has bounded finite cycle length if there exists `ℓ* : ℕ+` bounding the length of every
finite cycle in `σ`. -/
def IsCycleBounded (σ : Perm α) : Prop :=
  ∃ lStar : ℕ+, ∀ ℓ : ℕ+, lStar < ℓ → σ.cycleEncard (some ℓ) = 0

/-- Definitional unfolding of `Equiv.Perm.IsCycleBounded`. -/
lemma isCycleBounded_def (σ : Perm α) :
    IsCycleBounded σ = ∃ lStar : ℕ+, ∀ ℓ : ℕ+, lStar < ℓ → σ.cycleEncard (some ℓ) = 0 :=
  rfl

@[simp, grind =]
lemma isCycleBounded_iff {σ : Perm α} :
    IsCycleBounded σ ↔ ∃ lStar : ℕ+, ∀ ℓ : ℕ+, lStar < ℓ → σ.cycleEncard (some ℓ) = 0 :=
  Iff.rfl

/-- `σ` has finite multiplicity if for every `ℓ : ℕ+`, `σ` has finitely many cycles of length
`ℓ`. -/
def HasFiniteMultiplicity (σ : Perm α) : Prop :=
  ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) < ⊤

/-- Definitional unfolding of `Equiv.Perm.HasFiniteMultiplicity`. -/
lemma hasFiniteMultiplicity_def (σ : Perm α) :
    HasFiniteMultiplicity σ = ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) < ⊤ :=
  rfl

@[simp, grind =]
lemma hasFiniteMultiplicity_iff {σ : Perm α} :
    HasFiniteMultiplicity σ ↔ ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) < ⊤ :=
  Iff.rfl

/-- Equivalence transfer for `IsFiniteType` under `e.permCongr`. -/
theorem isFiniteType_permCongr {β : Type*} (e : α ≃ β) (σ : Perm α) :
    IsFiniteType (e.permCongr σ) ↔ IsFiniteType σ := by
  simp [isFiniteType_iff]

/-- Equivalence transfer for `IsInfiniteType` under `e.permCongr`. -/
theorem isInfiniteType_permCongr {β : Type*} (e : α ≃ β) (σ : Perm α) :
    IsInfiniteType (e.permCongr σ) ↔ IsInfiniteType σ := by
  simp [isInfiniteType_iff]

/-- Equivalence transfer for `IsCycleBounded` under `e.permCongr`. -/
theorem isCycleBounded_permCongr {β : Type*} (e : α ≃ β) (σ : Perm α) :
    IsCycleBounded (e.permCongr σ) ↔ IsCycleBounded σ := by
  simp [isCycleBounded_iff]

/-- Equivalence transfer for `HasFiniteMultiplicity` under `e.permCongr`. -/
theorem hasFiniteMultiplicity_permCongr {β : Type*} (e : α ≃ β) (σ : Perm α) :
    HasFiniteMultiplicity (e.permCongr σ) ↔ HasFiniteMultiplicity σ := by
  simp [hasFiniteMultiplicity_iff]

/-- A permutation `σ : Perm α` has finite order in `Perm α` if and only if it is of finite type
and has bounded finite cycle length. -/
theorem isOfFinOrder_iff_isFiniteType_and_isCycleBounded (σ : Perm α) :
    IsOfFinOrder σ ↔ IsFiniteType σ ∧ IsCycleBounded σ := by
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨m, hmpos, hm⟩
    refine ⟨(isFiniteType_iff_forall_minimalPeriod_pos σ).mpr fun x ↦ ?_, ⟨⟨m, hmpos⟩, ?_⟩⟩
    · refine Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨m, hmpos, ?_⟩
      simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, hm]
    · intro ℓ hℓ
      rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
      intro o ho
      obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective σ o
      have hx := orbitLength_mkOrbitQuotient_eq_some_iff.mp (mem_orbitClassSet_iff.mp ho)
      have hdiv : Function.minimalPeriod σ x ∣ m :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (by
          simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, hm])
      have hle : (ℓ : ℕ) ≤ m := hx ▸ Nat.le_of_dvd hmpos hdiv
      have hlt : m < (ℓ : ℕ) := hℓ
      exact hlt.not_ge hle
  · rintro ⟨hft, ⟨lStar, hlStar⟩⟩
    let M : ℕ := (Finset.Icc 1 (lStar : ℕ)).lcm id
    have hMpos : 0 < M := Nat.pos_of_ne_zero (by
      intro hzero
      rw [Finset.lcm_eq_zero_iff] at hzero
      rcases hzero with ⟨d, hd, hdz⟩
      simp only [Finset.mem_Icc, id_eq] at hd hdz
      omega)
    refine ⟨M, hMpos, ?_⟩
    ext x
    have hpos : 0 < Function.minimalPeriod σ x :=
      (isFiniteType_iff_forall_minimalPeriod_pos σ).mp hft x
    set ℓ : ℕ+ := ⟨Function.minimalPeriod σ x, hpos⟩
    have hle : ℓ ≤ lStar := by
      by_contra hlt
      push Not at hlt
      have hzero := hlStar ℓ hlt
      rw [cycleEncard_def, _root_.Set.encard_eq_zero,
        _root_.Set.eq_empty_iff_forall_notMem] at hzero
      exact hzero (mkOrbitQuotient σ x) (orbitLength_mkOrbitQuotient_eq_some_iff.mpr rfl)
    have hdvd : (ℓ : ℕ) ∣ M := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ℓ.pos, hle⟩)
    obtain ⟨q, hq⟩ := hdvd
    change (σ ^ M) x = x
    rw [hq, pow_mul, coe_pow]
    have hbase : Function.IsFixedPt (σ ^ (ℓ : ℕ)) x := pow_minimalPeriod σ x
    exact hbase.iterate q

/-- A type `α` is finite if and only if every permutation `σ : Perm α` has finite type, finite
multiplicity, and bounded finite cycle length. -/
theorem finite_iff_forall_perm_finiteType_finiteMult_bounded (α : Type*) :
    Finite α ↔ ∀ σ : Perm α, IsFiniteType σ ∧ HasFiniteMultiplicity σ ∧ IsCycleBounded σ := by
  constructor
  · intro _ σ
    refine ⟨(isFiniteType_iff_forall_minimalPeriod_pos σ).mpr fun x ↦ ?_, fun ℓ ↦ ?_, ?_⟩
    · exact Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
    · rw [cycleEncard_def, _root_.Set.encard_lt_top_iff]
      exact _root_.Set.toFinite _
    · exact (isOfFinOrder_iff_isFiniteType_and_isCycleBounded σ).mp (isOfFinOrder_of_finite σ) |>.2
  · intro h
    have h1 := (h (1 : Perm α)).2.1 1
    rw [cycleEncard_one_some_one] at h1
    exact ENat.card_lt_top.mp h1

end DecompositionAndClassifications

end Equiv.Perm
