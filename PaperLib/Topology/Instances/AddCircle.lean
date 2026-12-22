module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Instances.AddCircle.UnitInterval

import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Algebra.Module.Matrix
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Torsion Subgroups, Minimal Rotations, Endomorphisms, and Torus Automorphisms on `AddCircle`

For a real period `p : ℝ`, `AddCircle p = ℝ ⧸ ℤ ∙ p` is the additive circle of circumference `p`,
and for a finite index type `d`, `UnitAddTorus d = (d → UnitAddCircle)` is the `d`-dimensional
unit additive torus `(ℝ / ℤ)^d`. Extending `Mathlib.Topology.Instances.AddCircle.*` and
`TauCeti.Topology.Instances.AddCircle.*`, this module establishes four foundational results:

1. **Torsion classification and density**: `AddCircle.zmodAddMonoidHom p N : ZMod N →+ AddCircle p`
   embeds `ℤ/Nℤ` (`N ≠ 0`) via `(j mod N) ↦ [j * p / N]_p` (agreeing with `ZMod.toAddCircle` at
   `p = 1`). For `p > 0`, it is continuous and injective onto
   `AddSubgroup.torsionBy (AddCircle p) (N : ℤ)`, inducing `AddCircle.zmodAddEquivTorsion p N`.
   Pushing forward `TauCeti.dense_iUnion_range_dyadicPoint` proves density of dyadic and full
   torsion.
2. **Minimal rotations**: `AddCircle.minimal_rotation_tfae` equates infinite additive order,
   two-sided cyclic orbit density, forward semi-orbit density, and closed `+ α`-invariant subset
   minimality on `AddCircle p` (`p > 0`), with irrational (`√2`) and rational (`1 / 2`) witnesses.
3. **Continuous endomorphisms and loop descent**: for `p > 0`, integer scalar multiplications
   identify `ℤ ≃+ (AddCircle p →ₜ+ AddCircle p)` (`AddCircle.intAddEquivContinuousEnd`), and the
   closed quotient winding map `AddCircle.ofUnitInterval p` induces the loop equivalence
   `AddCircle.continuousMapEquivLoop p X` with `{f : C(unitInterval, X) // f 0 = f 1}`.
4. **Faithful unimodular torus automorphisms**: `ContinuousAddEquiv.instGroup` equips `M ≃ₜ+ M`
   with its composition group structure, and `UnitAddTorus.glContinuousAddAutHom d` embeds
   `Matrix.GeneralLinearGroup d ℤ` faithfully into `UnitAddTorus d ≃ₜ+ UnitAddTorus d`.

## Main declarations

* `AddCircle.zmodAddMonoidHom`, `AddCircle.zmodAddEquivTorsion`,
  `AddCircle.natCard_torsion_subtype`, `AddCircle.dense_dyadicTorsion`, `AddCircle.dense_torsion`
* `AddCircle.minimal_rotation_tfae`, `AddCircle.zsmulContinuousAddMonoidHom`,
  `AddCircle.intAddEquivContinuousEnd`, `AddCircle.continuousMapEquivLoop`
* `ContinuousAddEquiv.instGroup`, `UnitAddTorus.glContinuousAddEquiv`,
  `UnitAddTorus.glContinuousAddAutHom`, `UnitAddTorus.glContinuousAddEquiv_injective`

## References

* Juliusz Banecki, Tomasz Szarek, *Distortion in the group of circle homeomorphisms*,
  arXiv:2104.11973 (2021) (source licensed under CC0 1.0).
-/

public noncomputable section

open Set Function
open scoped Pointwise Topology unitInterval

/-! ### Group structure on topological additive automorphisms -/

namespace ContinuousAddEquiv

section Group

variable {M : Type*} [TopologicalSpace M] [Add M]

/-- Topological additive automorphisms `M ≃ₜ+ M` form a multiplicative group under composition
(`(f * g) x = f (g x)`), matching `Homeomorph.instGroup`. -/
instance instGroup : Group (M ≃ₜ+ M) where
  mul f g := g.trans f
  mul_assoc _ _ _ := rfl
  one := .refl M
  one_mul _ := rfl
  mul_one _ := rfl
  inv := .symm
  inv_mul_cancel := self_trans_symm

/-- The identity continuous additive isomorphism fixes every point. -/
@[simp, grind =]
theorem one_apply (x : M) : (1 : M ≃ₜ+ M) x = x := by rfl

/-- The inverse continuous additive isomorphism evaluates as `symm`. -/
@[simp, grind =]
theorem inv_apply (f : M ≃ₜ+ M) (x : M) : f⁻¹ x = f.symm x := by rfl

/-- Multiplication of continuous additive automorphisms acts by composition. -/
@[simp, grind =]
theorem mul_apply (f g : M ≃ₜ+ M) (x : M) : (f * g) x = f (g x) := by rfl


end Group

end ContinuousAddEquiv

namespace AddCircle

/-! ### Canonical cyclic embedding, `N`-torsion classification, and torsion density -/

section Torsion

/-- For any real period `p : ℝ` and nonzero modulus `N : ℕ`, the canonical additive homomorphism
`ℤ/Nℤ →+ AddCircle p` sending `(j mod N)` to `((j * p / N : ℝ) : AddCircle p)`. -/
def zmodAddMonoidHom (p : ℝ) (N : ℕ) [NeZero N] : ZMod N →+ AddCircle p :=
  ZMod.lift N
    ⟨AddMonoidHom.mk' (fun j : ℤ ↦ ((j * p / N : ℝ) : AddCircle p)) fun a b ↦ by
        push_cast
        rw [add_mul, add_div, coe_add],
      by
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        simp [mul_div_cancel_left₀ p hN, coe_period]⟩

/-- Definitional unfolding of `AddCircle.zmodAddMonoidHom`. -/
theorem zmodAddMonoidHom_def (p : ℝ) (N : ℕ) [NeZero N] :
    zmodAddMonoidHom p N = ZMod.lift N
      ⟨AddMonoidHom.mk' (fun j : ℤ ↦ ((j * p / N : ℝ) : AddCircle p)) fun a b ↦ by
          push_cast
          rw [add_mul, add_div, coe_add],
        by
          have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
          simp [mul_div_cancel_left₀ p hN, coe_period]⟩ := by rfl

/-- Evaluating `AddCircle.zmodAddMonoidHom p N` on an integer cast `(j : ZMod N)`. -/
@[simp, grind =]
theorem zmodAddMonoidHom_intCast (p : ℝ) (N : ℕ) [NeZero N] (j : ℤ) :
    zmodAddMonoidHom p N (j : ZMod N) = ((j * p / N : ℝ) : AddCircle p) := by
  simp [zmodAddMonoidHom]

/-- Evaluating `AddCircle.zmodAddMonoidHom p N` on a natural-number cast `(j : ZMod N)`. -/
@[simp, grind =]
theorem zmodAddMonoidHom_natCast (p : ℝ) (N : ℕ) [NeZero N] (j : ℕ) :
    zmodAddMonoidHom p N (j : ZMod N) = ((j * p / N : ℝ) : AddCircle p) := by
  simpa using zmodAddMonoidHom_intCast p N (j : ℤ)

/-- Formula for `AddCircle.zmodAddMonoidHom` in terms of the canonical representative `ZMod.val`. -/
theorem zmodAddMonoidHom_apply_val (p : ℝ) (N : ℕ) [NeZero N] (u : ZMod N) :
    zmodAddMonoidHom p N u = ((u.val * p / N : ℝ) : AddCircle p) := by
  rw [← zmodAddMonoidHom_natCast, ZMod.natCast_zmod_val]

/-- At unit period `p = 1`, `AddCircle.zmodAddMonoidHom 1 N` coincides with `ZMod.toAddCircle`. -/
theorem zmodAddMonoidHom_one_period (N : ℕ) [NeZero N] :
    zmodAddMonoidHom 1 N = ZMod.toAddCircle := by
  ext u
  rw [zmodAddMonoidHom_apply_val, ZMod.toAddCircle_apply, mul_one]

/-- Because `ZMod N` carries the discrete topology, `AddCircle.zmodAddMonoidHom p N` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_zmodAddMonoidHom (p : ℝ) (N : ℕ) [NeZero N] :
    Continuous (zmodAddMonoidHom p N) :=
  continuous_of_discreteTopology

/-- For `p > 0` and `N ≠ 0`, `AddCircle.zmodAddMonoidHom p N` is injective. -/
theorem zmodAddMonoidHom_injective {p : ℝ} [hp : Fact (0 < p)] (N : ℕ) [NeZero N] :
    Function.Injective (zmodAddMonoidHom p N) := by
  intro x y hxy
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp0 : 0 < p := hp.out
  rw [zmodAddMonoidHom_apply_val, zmodAddMonoidHom_apply_val] at hxy
  have hx : (x.val * p / N : ℝ) ∈ Ico (0 : ℝ) (0 + p) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_iff₀ hN, mul_comm p]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr x.val_lt) hp0
  have hy : (y.val * p / N : ℝ) ∈ Ico (0 : ℝ) (0 + p) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_iff₀ hN, mul_comm p]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr y.val_lt) hp0
  have hval := injOn_coe_Ico p 0 hx hy hxy
  rw [div_left_inj₀ hN.ne', mul_left_inj' hp0.ne', Nat.cast_inj] at hval
  exact ZMod.val_injective N hval

/-- Equality of images under `AddCircle.zmodAddMonoidHom p N` (`p > 0`). -/
@[simp]
theorem zmodAddMonoidHom_inj {p : ℝ} [Fact (0 < p)] {N : ℕ} [NeZero N] {u v : ZMod N} :
    zmodAddMonoidHom p N u = zmodAddMonoidHom p N v ↔ u = v :=
  (zmodAddMonoidHom_injective N).eq_iff

/-- `AddCircle.zmodAddMonoidHom p N u` vanishes (`p > 0`) iff `u = 0`. -/
@[simp]
theorem zmodAddMonoidHom_eq_zero_iff {p : ℝ} [Fact (0 < p)] {N : ℕ} [NeZero N] {u : ZMod N} :
    zmodAddMonoidHom p N u = 0 ↔ u = 0 :=
  map_eq_zero_iff (zmodAddMonoidHom p N) (zmodAddMonoidHom_injective N)

/-- For `N ≠ 0`, the image of `AddCircle.zmodAddMonoidHom p N` is precisely the `N`-torsion
subgroup `AddSubgroup.torsionBy (AddCircle p) (N : ℤ)`. -/
theorem range_zmodAddMonoidHom (p : ℝ) (N : ℕ) [NeZero N] :
    (zmodAddMonoidHom p N).range = AddSubgroup.torsionBy (AddCircle p) (N : ℤ) := by
  ext x
  rw [AddMonoidHom.mem_range, AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup,
    Submodule.mem_torsionBy_iff, natCast_zsmul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · rintro ⟨u, rfl⟩
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero (ZMod N) N, zero_mul, map_zero]
  · intro hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← coe_nsmul, coe_eq_zero_iff] at hx
    obtain ⟨j, hj⟩ := hx
    refine ⟨(j : ZMod N), ?_⟩
    rw [zmodAddMonoidHom_intCast]
    have ht : t = j * p / N := by
      rw [nsmul_eq_mul, zsmul_eq_mul] at hj
      rw [hj, mul_div_cancel_left₀ t hN]
    rw [ht]

/-- For `p > 0` and `N ≠ 0`, `AddCircle.zmodAddMonoidHom p N` induces an explicit additive group
isomorphism `ZMod N ≃+ AddSubgroup.torsionBy (AddCircle p) (N : ℤ)`. -/
def zmodAddEquivTorsion (p : ℝ) [Fact (0 < p)] (N : ℕ) [NeZero N] :
    ZMod N ≃+ AddSubgroup.torsionBy (AddCircle p) (N : ℤ) :=
  AddEquiv.ofBijective
    ((zmodAddMonoidHom p N).codRestrict (AddSubgroup.torsionBy (AddCircle p) (N : ℤ)) fun u ↦
      range_zmodAddMonoidHom p N ▸ ⟨u, rfl⟩)
    ⟨fun _ _ huv ↦ zmodAddMonoidHom_injective N (congrArg Subtype.val huv),
      fun ⟨_, hx⟩ ↦ by
        obtain ⟨u, rfl⟩ := (range_zmodAddMonoidHom p N).symm ▸ hx
        exact ⟨u, rfl⟩⟩

/-- Coercing `AddCircle.zmodAddEquivTorsion p N u` to `AddCircle p` gives `zmodAddMonoidHom`. -/
@[simp, grind =]
theorem coe_zmodAddEquivTorsion_apply (p : ℝ) [Fact (0 < p)] (N : ℕ) [NeZero N] (u : ZMod N) :
    (zmodAddEquivTorsion p N u : AddCircle p) = zmodAddMonoidHom p N u := by rfl

/-- Left-inverse evaluation of `(AddCircle.zmodAddEquivTorsion p N).symm`. -/
@[simp]
theorem zmodAddEquivTorsion_symm_zmodAddMonoidHom (p : ℝ) [Fact (0 < p)] (N : ℕ) [NeZero N]
    (u : ZMod N) :
    (zmodAddEquivTorsion p N).symm
      ⟨zmodAddMonoidHom p N u, range_zmodAddMonoidHom p N ▸ ⟨u, rfl⟩⟩ = u :=
  (zmodAddEquivTorsion p N).symm_apply_apply u

/-- Subtype cardinality form of `AddCircle.natCard_torsionBy`. -/
@[simp]
theorem natCard_torsion_subtype (p : ℝ) [hp : Fact (0 < p)] (N : ℕ) :
    Nat.card {x : AddCircle p // N • x = 0} = N := by
  have : NeZero p := ⟨hp.out.ne'⟩
  have e : {x : AddCircle p // N • x = 0} ≃ AddSubgroup.torsionBy (AddCircle p) (N : ℤ) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff,
        natCast_zsmul]
  rw [Nat.card_congr e, natCard_torsionBy p]

/-- For `p > 0`, the dyadic torsion subset `{x : AddCircle p | ∃ n : ℕ, (2 ^ n) • x = 0}` is dense
in `AddCircle p`. -/
theorem dense_dyadicTorsion {p : ℝ} [hp : Fact (0 < p)] :
    Dense {x : AddCircle p | ∃ n : ℕ, (2 ^ n) • x = 0} := by
  have hp0 : (0 : ℝ) ≤ p := hp.out.le
  let q : Icc (0 : ℝ) p → AddCircle p := fun t ↦ (t.val : AddCircle p)
  have hq_cont : Continuous q := (AddCircle.continuous_mk' p).comp continuous_subtypeVal
  have hq_surj : Function.Surjective q := fun x ↦ by
    obtain ⟨b, hb, rfl⟩ := eq_coe_Ico x
    exact ⟨⟨b, Ico_subset_Icc_self hb⟩, rfl⟩
  have hdense_grid : Dense (q '' (⋃ n, range (TauCeti.dyadicPoint hp0 n))) :=
    hq_surj.denseRange.dense_image hq_cont (TauCeti.dense_iUnion_range_dyadicPoint hp0)
  refine hdense_grid.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨n, k, rfl⟩ := by simpa only [mem_iUnion, mem_range] using ht
  refine ⟨n, ?_⟩
  change (2 ^ n) • ((TauCeti.dyadicPoint hp0 n k : ℝ) : AddCircle p) = 0
  rw [TauCeti.coe_dyadicPoint, TauCeti.dyadicNode_def, zero_add, sub_zero, ← coe_nsmul,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hmul : (2 : ℝ) ^ n * (↑k * p / 2 ^ n) = (k : ℤ) • p := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    field_simp
  rw [hmul, coe_zsmul, coe_period, smul_zero]

/-- For `p > 0`, the full torsion subset `{x : AddCircle p | ∃ N : ℕ, 1 ≤ N ∧ N • x = 0}` is dense
in `AddCircle p`. -/
theorem dense_torsion {p : ℝ} [Fact (0 < p)] :
    Dense {x : AddCircle p | ∃ N : ℕ, 1 ≤ N ∧ N • x = 0} := by
  refine dense_dyadicTorsion.mono fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := hx
  exact ⟨2 ^ n, Nat.one_le_two_pow, hn⟩

/-- For `p > 0`, the torsion subgroup `AddCommGroup.torsion (AddCircle p)` is dense in
`AddCircle p`. -/
theorem dense_addCommGroupTorsion {p : ℝ} [Fact (0 < p)] :
    Dense (AddCommGroup.torsion (AddCircle p) : Set (AddCircle p)) := by
  refine dense_torsion.mono fun x hx ↦ ?_
  obtain ⟨N, hN, hNx⟩ := hx
  rw [SetLike.mem_coe, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨N, hN, hNx⟩

end Torsion

/-! ### Four-way minimality characterization for rotations of `AddCircle p` -/

section MinimalRotation

private theorem dense_range_add_nsmul_of_forall_nsmul_ne_zero {p : ℝ} [hp : Fact (0 < p)]
    {α : AddCircle p} (hα : ∀ n : ℕ, 1 ≤ n → n • α ≠ 0) (x : AddCircle p) :
    Dense (range fun n : ℕ ↦ x + n • α) := by
  have hp0 : 0 < p := hp.out
  rw [dense_iff_inter_open]
  intro U hU ⟨y₀, hy₀⟩
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (y₀ - x)
  have hcont : Continuous (fun t : ℝ ↦ x + (t : AddCircle p)) :=
    continuous_const.add (AddCircle.continuous_mk' p)
  have ht₀U : (fun t : ℝ ↦ x + (t : AddCircle p)) t₀ ∈ U := by
    dsimp only; rwa [ht₀, add_sub_cancel]
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) t₀ ht₀U
  let ε : ℝ := min ε₀ p
  have hε : 0 < ε := lt_min hε₀ hp0
  obtain ⟨M, hM_lt⟩ := exists_nat_gt (p / ε)
  have hM_real_pos : (0 : ℝ) < M := lt_trans (div_pos hp0 hε) hM_lt
  have hpM_lt : p / M < ε := (div_lt_iff₀' hM_real_pos).mpr ((div_lt_iff₀ hε).mp hM_lt)
  let r : Fin (M + 1) → ℝ := fun j ↦ (equivIco p 0 ((j.val : ℕ) • α)).val
  have hr_mem (j : Fin (M + 1)) : r j ∈ Ico 0 p := by
    simpa only [zero_add] using (equivIco p 0 ((j.val : ℕ) • α)).property
  have hr_coe (j : Fin (M + 1)) : (r j : AddCircle p) = (j.val : ℕ) • α :=
    coe_equivIco
  let bin : Fin (M + 1) → Fin M := fun j ↦
    ⟨⌊r j * M / p⌋₊, by
      have hr_nonneg : 0 ≤ r j * M / p :=
        div_nonneg (mul_nonneg (hr_mem j).1 hM_real_pos.le) hp0.le
      have hr_lt : r j * M / p < M := by
        rw [div_lt_iff₀ hp0, mul_comm (M : ℝ) p]
        exact mul_lt_mul_of_pos_right (hr_mem j).2 hM_real_pos
      exact (Nat.floor_lt hr_nonneg).mpr hr_lt⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i₀, j₀, hij_ne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  obtain ⟨i, j, hij, hbin_eq⟩ : ∃ i j : Fin (M + 1), i < j ∧ bin i = bin j := by
    rcases lt_trichotomy i₀ j₀ with hlt | rfl | hgt
    · exact ⟨i₀, j₀, hlt, hbin⟩
    · exact (hij_ne rfl).elim
    · exact ⟨j₀, i₀, hgt, hbin.symm⟩
  have hbin_val : ⌊r i * M / p⌋₊ = ⌊r j * M / p⌋₊ := congrArg Fin.val hbin_eq
  set b : ℕ := ⌊r i * M / p⌋₊
  have hri_lo : (b : ℝ) ≤ r i * M / p :=
    Nat.floor_le (div_nonneg (mul_nonneg (hr_mem i).1 hM_real_pos.le) hp0.le)
  have hri_hi : r i * M / p < b + 1 := Nat.lt_floor_add_one _
  have hrj_lo : (b : ℝ) ≤ r j * M / p :=
    hbin_val ▸ Nat.floor_le (div_nonneg (mul_nonneg (hr_mem j).1 hM_real_pos.le) hp0.le)
  have hrj_hi : r j * M / p < b + 1 := hbin_val ▸ Nat.lt_floor_add_one _
  set d : ℕ := j.val - i.val
  have hij_val : i.val < j.val := hij
  have hd_pos : 1 ≤ d := by omega
  set δ : ℝ := r j - r i
  have hδ_abs_lt : |δ| < ε := by
    refine lt_trans ?_ hpM_lt
    rw [abs_lt]
    have hdiff_hi : δ * M / p < 1 := by
      have : r j * M / p - r i * M / p < 1 := by linarith
      simpa only [δ, sub_mul, sub_div] using this
    have hdiff_lo : -1 < δ * M / p := by
      have : -1 < r j * M / p - r i * M / p := by linarith
      simpa only [δ, sub_mul, sub_div] using this
    constructor
    · rw [← neg_div, div_lt_iff₀ hM_real_pos]
      have := (lt_div_iff₀ hp0).mp hdiff_lo
      linarith
    · rw [lt_div_iff₀ hM_real_pos]
      have := (div_lt_iff₀ hp0).mp hdiff_hi
      linarith
  have hδ_coe : (δ : AddCircle p) = d • α := by
    rw [coe_sub, hr_coe, hr_coe]
    have hij_le : i.val ≤ j.val := le_of_lt hij_val
    have hj_eq : j.val = d + i.val := (Nat.sub_add_cancel hij_le).symm
    rw [hj_eq, add_nsmul, add_sub_cancel_right]
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hα d hd_pos
    rw [← hδ_coe, h0, coe_zero]
  have hε_le : ε ≤ ε₀ := min_le_left ε₀ p
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  · obtain ⟨q, hq⟩ := exists_nat_gt (t₀ / p)
    have htq_neg : t₀ - (q : ℝ) * p < 0 := by
      have := (div_lt_iff₀ hp0).mp hq
      linarith
    have hquot_nonneg : 0 ≤ (t₀ - (q : ℝ) * p) / δ := div_nonneg_of_nonpos htq_neg.le hδ_neg.le
    set m : ℕ := ⌊(t₀ - (q : ℝ) * p) / δ⌋₊
    have hm_lo : (m : ℝ) ≤ (t₀ - (q : ℝ) * p) / δ := Nat.floor_le hquot_nonneg
    have hm_hi : (t₀ - (q : ℝ) * p) / δ < m + 1 := Nat.lt_floor_add_one _
    have hmδ_le : t₀ - (q : ℝ) * p ≤ m * δ := by
      have := mul_le_mul_of_nonpos_right hm_lo hδ_neg.le
      rwa [div_mul_cancel₀ _ hδ_ne] at this
    have hmδ_lt : m * δ < (t₀ - (q : ℝ) * p) - δ := by
      have := mul_lt_mul_of_neg_right hm_hi hδ_neg
      rw [div_mul_cancel₀ _ hδ_ne] at this
      linarith
    have hdist : dist (m * δ + (q : ℝ) * p) t₀ < ε₀ := by
      rw [Real.dist_eq, abs_lt]
      have hnegδ : -δ < ε := by rwa [abs_of_neg hδ_neg] at hδ_abs_lt
      constructor <;> linarith
    have hmemU : x + ((m * δ + (q : ℝ) * p : ℝ) : AddCircle p) ∈ U :=
      hball (Metric.mem_ball.mpr hdist)
    have hqp_zero : (((q : ℝ) * p : ℝ) : AddCircle p) = 0 := by
      rw [← nsmul_eq_mul, coe_nsmul, coe_period, smul_zero]
    have hmδ_eq : (((m : ℝ) * δ : ℝ) : AddCircle p) = (m * d) • α := by
      rw [← nsmul_eq_mul, coe_nsmul, hδ_coe, mul_smul]
    have heq_pt : x + ((m * δ + (q : ℝ) * p : ℝ) : AddCircle p) = x + (m * d) • α := by
      rw [coe_add, hqp_zero, add_zero, hmδ_eq]
    exact ⟨x + (m * d) • α, heq_pt ▸ hmemU, ⟨m * d, rfl⟩⟩
  · obtain ⟨q, hq⟩ := exists_nat_gt (-t₀ / p)
    have htq_pos : 0 < t₀ + (q : ℝ) * p := by
      have := (div_lt_iff₀ hp0).mp hq
      linarith
    have hquot_nonneg : 0 ≤ (t₀ + (q : ℝ) * p) / δ := div_nonneg htq_pos.le hδ_pos.le
    set m : ℕ := ⌊(t₀ + (q : ℝ) * p) / δ⌋₊
    have hm_lo : (m : ℝ) ≤ (t₀ + (q : ℝ) * p) / δ := Nat.floor_le hquot_nonneg
    have hm_hi : (t₀ + (q : ℝ) * p) / δ < m + 1 := Nat.lt_floor_add_one _
    have hmδ_le : m * δ ≤ t₀ + (q : ℝ) * p := by
      have := mul_le_mul_of_nonneg_right hm_lo hδ_pos.le
      rwa [div_mul_cancel₀ _ hδ_ne] at this
    have hmδ_gt : t₀ + (q : ℝ) * p - δ < m * δ := by
      have := mul_lt_mul_of_pos_right hm_hi hδ_pos
      rw [div_mul_cancel₀ _ hδ_ne] at this
      linarith
    have hdist : dist (m * δ - (q : ℝ) * p) t₀ < ε₀ := by
      rw [Real.dist_eq, abs_lt]
      have hposδ : δ < ε := by rwa [abs_of_pos hδ_pos] at hδ_abs_lt
      constructor <;> linarith
    have hmemU : x + ((m * δ - (q : ℝ) * p : ℝ) : AddCircle p) ∈ U :=
      hball (Metric.mem_ball.mpr hdist)
    have hqp_zero : (((q : ℝ) * p : ℝ) : AddCircle p) = 0 := by
      rw [← nsmul_eq_mul, coe_nsmul, coe_period, smul_zero]
    have hmδ_eq : (((m : ℝ) * δ : ℝ) : AddCircle p) = (m * d) • α := by
      rw [← nsmul_eq_mul, coe_nsmul, hδ_coe, mul_smul]
    have heq_pt : x + ((m * δ - (q : ℝ) * p : ℝ) : AddCircle p) = x + (m * d) • α := by
      rw [coe_sub, hqp_zero, sub_zero, hmδ_eq]
    exact ⟨x + (m * d) • α, heq_pt ▸ hmemU, ⟨m * d, rfl⟩⟩

/-- **Minimality characterization for rotations of `AddCircle p`.** For `p > 0` and
`α : AddCircle p`, the following four conditions are equivalent:
1. `α` has infinite additive order (`∀ n : ℕ, 1 ≤ n → n • α ≠ 0`);
2. the cyclic subgroup `{k • α | k : ℤ}` is dense in `AddCircle p`;
3. every forward semi-orbit `{x + n • α | n : ℕ}` is dense in `AddCircle p`;
4. every nonempty closed `+ α`-invariant subset `K ⊆ AddCircle p` equals `Set.univ`. -/
theorem minimal_rotation_tfae {p : ℝ} [Fact (0 < p)] (α : AddCircle p) :
    List.TFAE
      [∀ n : ℕ, 1 ≤ n → n • α ≠ 0,
       Dense (range fun k : ℤ ↦ k • α),
       ∀ x : AddCircle p, Dense (range fun n : ℕ ↦ x + n • α),
       ∀ K : Set (AddCircle p), K.Nonempty → IsClosed K → (∀ x ∈ K, x + α ∈ K) → K = univ] := by
  tfae_have 1 ↔ 2 := by
    rw [← DenseRange, denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
    rfl
  tfae_have 1 → 3 := fun h1 x ↦ dense_range_add_nsmul_of_forall_nsmul_ne_zero h1 x
  tfae_have 3 → 4 := by
    intro h3 K ⟨x, hx⟩ hK hinv
    have horb : range (fun n : ℕ ↦ x + n • α) ⊆ K := by
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        dsimp only at ih ⊢
        rw [succ_nsmul, ← add_assoc]
        exact hinv (x + n • α) ih
    rw [← univ_subset_iff, ← (h3 x).closure_eq]
    exact closure_minimal horb hK
  tfae_have 4 → 2 := by
    intro h4
    rw [dense_iff_closure_eq]
    refine h4 (closure (range fun k : ℤ ↦ k • α)) ⟨0, subset_closure ⟨0, zero_zsmul α⟩⟩
      isClosed_closure fun x hx ↦ ?_
    have hcont : Continuous (fun z : AddCircle p ↦ z + α) := continuous_id.add continuous_const
    have himg : (fun z : AddCircle p ↦ z + α) '' closure (range fun k : ℤ ↦ k • α) ⊆
        closure ((fun z : AddCircle p ↦ z + α) '' range (fun k : ℤ ↦ k • α)) :=
      image_closure_subset_closure_image hcont
    refine Set.mem_of_subset_of_mem (himg.trans (closure_mono ?_)) ⟨x, hx, rfl⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k + 1, by dsimp only; rw [add_zsmul, one_zsmul]⟩
  tfae_finish

/-- Forward semi-orbits of `x ↦ x + α` on `AddCircle p` (`p > 0`) are dense for every `x` if and
only if `addOrderOf α = 0`. -/
theorem denseRange_add_nsmul_iff_addOrderOf_eq_zero {p : ℝ} [Fact (0 < p)] {α : AddCircle p} :
    (∀ x : AddCircle p, Dense (range fun n : ℕ ↦ x + n • α)) ↔ addOrderOf α = 0 :=
  ((minimal_rotation_tfae α).out 3 1).trans addOrderOf_eq_zero_iff'.symm

/-- Every nonempty closed `+ α`-invariant subset of `AddCircle p` (`p > 0`) is `Set.univ` if and
only if `addOrderOf α = 0`. -/
theorem forall_isClosed_invariant_eq_univ_iff_addOrderOf_eq_zero {p : ℝ} [Fact (0 < p)]
    {α : AddCircle p} :
    (∀ K : Set (AddCircle p), K.Nonempty → IsClosed K → (∀ x ∈ K, x + α ∈ K) → K = univ) ↔
      addOrderOf α = 0 :=
  ((minimal_rotation_tfae α).out 4 1).trans addOrderOf_eq_zero_iff'.symm

/-- Pointwise-set form of `AddCircle.forall_isClosed_invariant_eq_univ_iff_addOrderOf_eq_zero`
using `K + {α} ⊆ K`. -/
theorem forall_isClosed_add_singleton_subset_eq_univ_iff_addOrderOf_eq_zero {p : ℝ} [Fact (0 < p)]
    {α : AddCircle p} :
    (∀ K : Set (AddCircle p), K.Nonempty → IsClosed K → K + ({α} : Set (AddCircle p)) ⊆ K →
        K = univ) ↔
      addOrderOf α = 0 := by
  simp_rw [Set.add_singleton, Set.image_subset_iff, Set.subset_def, Set.mem_preimage]
  exact forall_isClosed_invariant_eq_univ_iff_addOrderOf_eq_zero

/-- The irrational rotation by `√2` on `UnitAddCircle` has infinite additive order. -/
theorem addOrderOf_sqrt_two_unitAddCircle :
    addOrderOf ((Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by
  rw [← denseRange_zsmul_iff, denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two

/-- The rational half-turn `[1 / 2]_1` on `UnitAddCircle` has additive order `2`. -/
theorem addOrderOf_one_half_unitAddCircle :
    addOrderOf ((1 / 2 : ℝ) : UnitAddCircle) = 2 := by
  simpa using addOrderOf_period_div (p := (1 : ℝ)) (n := 2) (by decide)

/-- Non-vacuity witness on `UnitAddCircle`: the irrational rotation `((√2 : ℝ) : UnitAddCircle)`
satisfies all four minimal-rotation conditions of `AddCircle.minimal_rotation_tfae`. -/
theorem exists_minimal_rotation_unitAddCircle :
    ∃ α : UnitAddCircle,
      (∀ n : ℕ, 1 ≤ n → n • α ≠ 0) ∧
      Dense (range fun k : ℤ ↦ k • α) ∧
      (∀ x : UnitAddCircle, Dense (range fun n : ℕ ↦ x + n • α)) ∧
      (∀ K : Set UnitAddCircle, K.Nonempty → IsClosed K → (∀ x ∈ K, x + α ∈ K) → K = univ) := by
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  have h0 : ∀ n : ℕ, 1 ≤ n → n • α ≠ 0 :=
    addOrderOf_eq_zero_iff'.mp addOrderOf_sqrt_two_unitAddCircle
  exact ⟨α, h0, ((minimal_rotation_tfae α).out 1 2).mp h0,
    ((minimal_rotation_tfae α).out 1 3).mp h0,
    ((minimal_rotation_tfae α).out 1 4).mp h0⟩

/-- Negative witness on `UnitAddCircle`: the rational half-turn `((1 / 2 : ℝ) : UnitAddCircle)` is
nonzero yet fails every minimal-rotation condition of `AddCircle.minimal_rotation_tfae`. -/
theorem exists_not_minimal_rotation_unitAddCircle :
    ∃ α : UnitAddCircle, α ≠ 0 ∧
      ¬ (∀ n : ℕ, 1 ≤ n → n • α ≠ 0) ∧
      ¬ Dense (range fun k : ℤ ↦ k • α) ∧
      ¬ (∀ x : UnitAddCircle, Dense (range fun n : ℕ ↦ x + n • α)) ∧
      ¬ (∀ K : Set UnitAddCircle, K.Nonempty → IsClosed K → (∀ x ∈ K, x + α ∈ K) → K = univ) := by
  let α : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have hord : addOrderOf α = 2 := addOrderOf_one_half_unitAddCircle
  have hne0 : α ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hord
    omega
  have hnot0 : ¬ (∀ n : ℕ, 1 ≤ n → n • α ≠ 0) :=
    mt addOrderOf_eq_zero_iff'.mpr (by omega)
  exact ⟨α, hne0, hnot0,
    mt ((minimal_rotation_tfae α).out 2 1).mp hnot0,
    mt ((minimal_rotation_tfae α).out 3 1).mp hnot0,
    mt ((minimal_rotation_tfae α).out 4 1).mp hnot0⟩

end MinimalRotation

/-! ### Continuous additive endomorphisms and closed-quotient universal loop property -/

section EndomorphismsAndLoops

/-- Scalar multiplication `x ↦ k • x` by `k : ℤ` on `AddCircle p` as a continuous additive
endomorphism. -/
def zsmulContinuousAddMonoidHom (p : ℝ) (k : ℤ) : AddCircle p →ₜ+ AddCircle p where
  toFun x := k • x
  map_zero' := smul_zero k
  map_add' := smul_add k
  continuous_toFun := continuous_const_smul k

/-- Definitional unfolding of `AddCircle.zsmulContinuousAddMonoidHom`. -/
theorem zsmulContinuousAddMonoidHom_def (p : ℝ) (k : ℤ) :
    zsmulContinuousAddMonoidHom p k =
      ⟨⟨⟨fun x ↦ k • x, smul_zero k⟩, smul_add k⟩, continuous_const_smul k⟩ := by rfl

/-- `AddCircle.zsmulContinuousAddMonoidHom p k` acts as `k • x`. -/
@[simp, grind =]
theorem zsmulContinuousAddMonoidHom_apply (p : ℝ) (k : ℤ) (x : AddCircle p) :
    zsmulContinuousAddMonoidHom p k x = k • x := by rfl

/-- Scalar multiplication by `0` gives the zero continuous endomorphism. -/
@[simp]
theorem zsmulContinuousAddMonoidHom_zero (p : ℝ) :
    zsmulContinuousAddMonoidHom p 0 = 0 := by ext; simp

/-- Scalar multiplication by `1` gives the identity continuous endomorphism. -/
@[simp]
theorem zsmulContinuousAddMonoidHom_one (p : ℝ) :
    zsmulContinuousAddMonoidHom p 1 = ContinuousAddMonoidHom.id (AddCircle p) := by ext; simp

/-- `k ↦ zsmulContinuousAddMonoidHom p k` is additive in `k`. -/
theorem zsmulContinuousAddMonoidHom_add (p : ℝ) (k l : ℤ) :
    zsmulContinuousAddMonoidHom p (k + l) =
      zsmulContinuousAddMonoidHom p k + zsmulContinuousAddMonoidHom p l := by ext; simp [add_zsmul]

/-- Composition of integer scalar endomorphisms multiplies their integer weights. -/
theorem zsmulContinuousAddMonoidHom_comp (p : ℝ) (k l : ℤ) :
    (zsmulContinuousAddMonoidHom p k).comp (zsmulContinuousAddMonoidHom p l) =
      zsmulContinuousAddMonoidHom p (k * l) := by ext; simp [mul_zsmul]

/-- For `p > 0`, distinct integers induce distinct continuous additive endomorphisms of
`AddCircle p`. -/
theorem zsmulContinuousAddMonoidHom_injective {p : ℝ} [hp : Fact (0 < p)] :
    Function.Injective (zsmulContinuousAddMonoidHom p) := by
  intro k l hkl
  by_contra hne
  set m : ℤ := k - l
  have hm : m ≠ 0 := sub_ne_zero.mpr hne
  have hp0 : 0 < p := hp.out
  let t : ℝ := p / (2 * (m.natAbs : ℝ))
  have ht_eq : k • (t : AddCircle p) = l • (t : AddCircle p) :=
    DFunLike.congr_fun hkl (t : AddCircle p)
  have ht_eval : m • (t : AddCircle p) = 0 := by
    dsimp only [m]; rw [sub_eq_add_neg, add_zsmul, neg_zsmul, ht_eq, add_neg_cancel]
  have hnat_eval : (m.natAbs : ℕ) • (t : AddCircle p) = 0 := by
    rcases Int.natAbs_eq m with hm_eq | hm_eq
    · rw [← natCast_zsmul, ← hm_eq, ht_eval]
    · have hneg : (-m) • (t : AddCircle p) = 0 := by rw [neg_zsmul, ht_eval, neg_zero]
      have hmn : (-m : ℤ) = (m.natAbs : ℤ) := by omega
      rw [← natCast_zsmul, ← hmn, hneg]
  rw [← coe_nsmul, nsmul_eq_mul] at hnat_eval
  have hmul_eq : (m.natAbs : ℝ) * t = p / 2 := by
    dsimp [t]
    have hne0 : (m.natAbs : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.mpr hm
    field_simp
  rw [hmul_eq] at hnat_eval
  have hp2_mem : p / 2 ∈ Ico (0 : ℝ) (0 + p) := ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + p) := ⟨le_rfl, by linarith⟩
  have hp2_zero : p / 2 = 0 :=
    injOn_coe_Ico p 0 hp2_mem h0_mem (hnat_eval.trans (coe_zero p).symm)
  linarith

/-- Equality of integer scalar endomorphisms on `AddCircle p` (`p > 0`). -/
@[simp]
theorem zsmulContinuousAddMonoidHom_inj {p : ℝ} [Fact (0 < p)] {k l : ℤ} :
    zsmulContinuousAddMonoidHom p k = zsmulContinuousAddMonoidHom p l ↔ k = l :=
  zsmulContinuousAddMonoidHom_injective.eq_iff

/-- Every continuous additive endomorphism of `AddCircle p` (`p > 0`) is integer scalar
multiplication `x ↦ k • x` for some `k : ℤ`. -/
theorem zsmulContinuousAddMonoidHom_surjective {p : ℝ} [hp : Fact (0 < p)] :
    Function.Surjective (zsmulContinuousAddMonoidHom p) := by
  intro φ
  have hp0 : 0 < p := hp.out
  obtain ⟨F₀, hF₀_cont, hF₀_lift⟩ := exists_continuous_lift (φ := ⇑φ) (map_continuous φ)
  let F : ℝ → ℝ := fun t ↦ F₀ t - F₀ 0
  have hF_cont : Continuous F := hF₀_cont.sub continuous_const
  have hF0_coe : (F₀ 0 : AddCircle p) = 0 := by
    rw [← hF₀_lift 0, coe_zero, map_zero]
  have hF_lift (t : ℝ) : φ (t : AddCircle p) = (F t : AddCircle p) := by
    change φ (t : AddCircle p) = ((F₀ t - F₀ 0 : ℝ) : AddCircle p)
    rw [coe_sub, hF0_coe, sub_zero, hF₀_lift t]
  have hF_zero : F 0 = 0 := sub_self (F₀ 0)
  have hF_add (s t : ℝ) : F (s + t) = F s + F t := by
    obtain ⟨k, hk⟩ := exists_int_forall_eq_add_mul_of_lift (T := p)
      (F₁ := fun u ↦ F (s + u)) (F₂ := fun u ↦ F s + F u)
      (hF_cont.comp (continuous_const.add continuous_id))
      (continuous_const.add hF_cont) fun u ↦ by
        rw [← hF_lift (s + u), coe_add, map_add, hF_lift s, hF_lift u, coe_add]
    have h0 := hk 0
    rw [add_zero, hF_zero, add_zero] at h0
    have hkt := hk t
    linarith
  let Φ : ℝ →+ ℝ := ⟨⟨F, hF_zero⟩, hF_add⟩
  let L : ℝ →L[ℝ] ℝ := Φ.toRealLinearMap hF_cont
  have hL (t : ℝ) : F t = F 1 * t := by
    have ht := L.map_smul t 1
    change F (t • (1 : ℝ)) = t • F 1 at ht
    rw [smul_eq_mul, mul_one, smul_eq_mul] at ht
    linarith
  have hFp_coe : ((F 1 * p : ℝ) : AddCircle p) = 0 := by
    rw [← hL p, ← hF_lift p, coe_period, map_zero]
  obtain ⟨k, hk⟩ := (coe_eq_zero_iff p).mp hFp_coe
  rw [zsmul_eq_mul] at hk
  have hF1 : F 1 = k := (mul_left_inj' hp0.ne').mp hk.symm
  refine ⟨k, ?_⟩
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [zsmulContinuousAddMonoidHom_apply, hF_lift t, hL t, hF1, ← zsmul_eq_mul, coe_zsmul]

/-- For `p > 0`, `k ↦ (x ↦ k • x)` is an additive group isomorphism between `ℤ` and the group of
continuous additive endomorphisms `AddCircle p →ₜ+ AddCircle p`. -/
def intAddEquivContinuousEnd (p : ℝ) [Fact (0 < p)] :
    ℤ ≃+ (AddCircle p →ₜ+ AddCircle p) :=
  AddEquiv.ofBijective
    ({ toFun := zsmulContinuousAddMonoidHom p
       map_zero' := zsmulContinuousAddMonoidHom_zero p
       map_add' := zsmulContinuousAddMonoidHom_add p } : ℤ →+ (AddCircle p →ₜ+ AddCircle p))
    ⟨zsmulContinuousAddMonoidHom_injective, zsmulContinuousAddMonoidHom_surjective⟩

/-- Forward evaluation of `AddCircle.intAddEquivContinuousEnd`. -/
@[simp, grind =]
theorem intAddEquivContinuousEnd_apply (p : ℝ) [Fact (0 < p)] (k : ℤ) :
    intAddEquivContinuousEnd p k = zsmulContinuousAddMonoidHom p k := by rfl

/-- Inverse evaluation of `AddCircle.intAddEquivContinuousEnd` on `zsmulContinuousAddMonoidHom`. -/
@[simp]
theorem intAddEquivContinuousEnd_symm_zsmul (p : ℝ) [Fact (0 < p)] (k : ℤ) :
    (intAddEquivContinuousEnd p).symm (zsmulContinuousAddMonoidHom p k) = k :=
  (intAddEquivContinuousEnd p).symm_apply_apply k

/-- Every continuous additive endomorphism `φ` of `AddCircle p` (`p > 0`) acts as scalar
multiplication by `(intAddEquivContinuousEnd p).symm φ`. -/
theorem intAddEquivContinuousEnd_symm_spec (p : ℝ) [Fact (0 < p)]
    (φ : AddCircle p →ₜ+ AddCircle p) (x : AddCircle p) :
    ((intAddEquivContinuousEnd p).symm φ) • x = φ x := by
  have h := DFunLike.congr_fun ((intAddEquivContinuousEnd p).apply_symm_apply φ) x
  simpa only [intAddEquivContinuousEnd_apply, zsmulContinuousAddMonoidHom_apply] using h

/-- For any real period `p : ℝ`, the unit-interval winding map `AddCircle.ofUnitInterval p` is a
closed map because `unitInterval` is compact and `AddCircle p` is Hausdorff. -/
theorem isClosedMap_ofUnitInterval (p : ℝ) :
    IsClosedMap (ofUnitInterval p) :=
  (ofUnitInterval p).continuous.isClosedMap

/-- For `p > 0`, the unit-interval winding map `AddCircle.ofUnitInterval p` is a quotient map. -/
theorem isQuotientMap_ofUnitInterval {p : ℝ} [Fact (0 < p)] :
    Topology.IsQuotientMap (ofUnitInterval p) :=
  (isClosedMap_ofUnitInterval p).isQuotientMap (ofUnitInterval p).continuous
    surjective_ofUnitInterval

/-- **Closed-quotient universal loop property for `AddCircle p`.** For `p > 0` and any topological
space `X`, precomposition with `AddCircle.ofUnitInterval p` defines a bijection between
`C(AddCircle p, X)` and `{f : C(unitInterval, X) // f 0 = f 1}`. -/
def continuousMapEquivLoop (p : ℝ) [Fact (0 < p)] (X : Type*) [TopologicalSpace X] :
    C(AddCircle p, X) ≃ {f : C(unitInterval, X) // f 0 = f 1} :=
  (isQuotientMap_ofUnitInterval (p := p)).liftEquiv.symm.trans
    { toFun := fun f ↦ ⟨f.val, f.property (by rw [ofUnitInterval_zero, ofUnitInterval_one])⟩
      invFun := fun f ↦ ⟨f.val, fun s t hst ↦ by
        rcases (ofUnitInterval_eq_ofUnitInterval_iff (p := p)).mp hst with
          rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact f.property
        · exact f.property.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Underlying continuous map of `AddCircle.continuousMapEquivLoop p X g`. -/
@[simp, grind =]
theorem coe_continuousMapEquivLoop_apply (p : ℝ) [Fact (0 < p)] {X : Type*} [TopologicalSpace X]
    (g : C(AddCircle p, X)) :
    (continuousMapEquivLoop p X g : C(unitInterval, X)) = g.comp (ofUnitInterval p) := by rfl

/-- Precomposing `(continuousMapEquivLoop p X).symm f` with `ofUnitInterval p` recovers `f`. -/
@[simp]
theorem continuousMapEquivLoop_symm_comp_ofUnitInterval (p : ℝ) [Fact (0 < p)] {X : Type*}
    [TopologicalSpace X] (f : {f : C(unitInterval, X) // f 0 = f 1}) :
    ((continuousMapEquivLoop p X).symm f).comp (ofUnitInterval p) = f.val :=
  congrArg Subtype.val ((continuousMapEquivLoop p X).apply_symm_apply f)

/-- Pointwise evaluation of `(continuousMapEquivLoop p X).symm f` on `ofUnitInterval p t`. -/
theorem continuousMapEquivLoop_symm_ofUnitInterval_apply (p : ℝ) [Fact (0 < p)] {X : Type*}
    [TopologicalSpace X] (f : {f : C(unitInterval, X) // f 0 = f 1}) (t : unitInterval) :
    (continuousMapEquivLoop p X).symm f (ofUnitInterval p t) = f.val t :=
  DFunLike.congr_fun (continuousMapEquivLoop_symm_comp_ofUnitInterval p f) t

/-- Evaluation of `(continuousMapEquivLoop p X).symm f` on `((t * p : ℝ) : AddCircle p)`. -/
@[simp, grind =]
theorem continuousMapEquivLoop_symm_coe_mul_period (p : ℝ) [Fact (0 < p)] {X : Type*}
    [TopologicalSpace X] (f : {f : C(unitInterval, X) // f 0 = f 1}) (t : unitInterval) :
    (continuousMapEquivLoop p X).symm f ((t * p : ℝ) : AddCircle p) = f.val t := by
  rw [← ofUnitInterval_apply, continuousMapEquivLoop_symm_ofUnitInterval_apply]

end EndomorphismsAndLoops

end AddCircle

/-! ### Faithful unimodular automorphisms of `UnitAddTorus d` -/

namespace UnitAddTorus

section UnimodularAction

variable (d : Type*) [Fintype d] [DecidableEq d]

/-- Topological additive group automorphism of the `d`-dimensional unit additive torus
`UnitAddTorus d = (ℝ / ℤ)^d` induced by a unimodular integer matrix
`A : Matrix.GeneralLinearGroup d ℤ`, acting coordinatewise by `x ↦ (i ↦ ∑ j, A i j • x j)`. -/
def glContinuousAddEquiv (A : Matrix.GeneralLinearGroup d ℤ) :
    UnitAddTorus d ≃ₜ+ UnitAddTorus d where
  toFun := Matrix.smulVecHom A.val UnitAddCircle
  invFun := Matrix.smulVecHom (↑A⁻¹ : Matrix d d ℤ) UnitAddCircle
  left_inv x := by
    have hcomp := Matrix.smulVecHom_mul (M := UnitAddCircle) A.val (↑A⁻¹ : Matrix d d ℤ)
    have hmul : (↑A⁻¹ : Matrix d d ℤ) * A.val = 1 := A.inv_mul
    rw [hmul, Matrix.smulVecHom_one] at hcomp
    exact (DFunLike.congr_fun hcomp x).symm
  right_inv x := by
    have hcomp := Matrix.smulVecHom_mul (M := UnitAddCircle) (↑A⁻¹ : Matrix d d ℤ) A.val
    have hmul : A.val * (↑A⁻¹ : Matrix d d ℤ) = 1 := A.mul_inv
    rw [hmul, Matrix.smulVecHom_one] at hcomp
    exact (DFunLike.congr_fun hcomp x).symm
  map_add' := map_add (Matrix.smulVecHom A.val UnitAddCircle)
  continuous_toFun := map_continuous (Matrix.smulVecHom A.val UnitAddCircle)
  continuous_invFun := map_continuous (Matrix.smulVecHom (↑A⁻¹ : Matrix d d ℤ) UnitAddCircle)

/-- Coordinate evaluation of `UnitAddTorus.glContinuousAddEquiv d A`. -/
@[simp, grind =]
theorem glContinuousAddEquiv_apply (A : Matrix.GeneralLinearGroup d ℤ) (x : UnitAddTorus d)
    (i : d) :
    glContinuousAddEquiv d A x i = ∑ j, A.val i j • x j :=
  Matrix.smulVecHom_apply A.val UnitAddCircle x i

/-- Coordinate evaluation of `(UnitAddTorus.glContinuousAddEquiv d A).symm`. -/
theorem glContinuousAddEquiv_symm_apply (A : Matrix.GeneralLinearGroup d ℤ) (x : UnitAddTorus d)
    (i : d) :
    (glContinuousAddEquiv d A).symm x i = ∑ j, (↑A⁻¹ : Matrix d d ℤ) i j • x j :=
  Matrix.smulVecHom_apply (↑A⁻¹ : Matrix d d ℤ) UnitAddCircle x i

/-- The identity matrix in `GL_d(ℤ)` acts trivially on `UnitAddTorus d`. -/
@[simp]
theorem glContinuousAddEquiv_one :
    glContinuousAddEquiv d 1 = 1 := by ext x i; simp [Matrix.one_apply, ite_smul]

/-- Matrix multiplication corresponds to composition of torus automorphisms:
`Θ_{A * B} = Θ_A * Θ_B` (`Θ_{A * B} x = Θ_A (Θ_B x)`). -/
theorem glContinuousAddEquiv_mul (A B : Matrix.GeneralLinearGroup d ℤ) :
    glContinuousAddEquiv d (A * B) = glContinuousAddEquiv d A * glContinuousAddEquiv d B := by
  apply ContinuousAddEquiv.ext
  intro x
  exact DFunLike.congr_fun (Matrix.smulVecHom_mul (M := UnitAddCircle) B.val A.val) x

/-- Pointwise form of `UnitAddTorus.glContinuousAddEquiv_mul`: `Θ_{A * B} x = Θ_A (Θ_B x)`. -/
theorem glContinuousAddEquiv_mul_apply (A B : Matrix.GeneralLinearGroup d ℤ)
    (x : UnitAddTorus d) :
    glContinuousAddEquiv d (A * B) x = glContinuousAddEquiv d A (glContinuousAddEquiv d B x) := by
  rw [glContinuousAddEquiv_mul, ContinuousAddEquiv.mul_apply]

/-- Matrix inversion in `GL_d(ℤ)` corresponds to group inversion of torus automorphisms. -/
@[simp]
theorem glContinuousAddEquiv_inv (A : Matrix.GeneralLinearGroup d ℤ) :
    glContinuousAddEquiv d A⁻¹ = (glContinuousAddEquiv d A)⁻¹ := by rfl

/-- The inverse equivalence of `Θ_A` is `Θ_{A⁻¹}`. -/
@[simp]
theorem glContinuousAddEquiv_symm (A : Matrix.GeneralLinearGroup d ℤ) :
    (glContinuousAddEquiv d A).symm = glContinuousAddEquiv d A⁻¹ := by rfl

/-- Bundled group homomorphism `GL_d(ℤ) →* (UnitAddTorus d ≃ₜ+ UnitAddTorus d)` sending a
unimodular integer matrix `A` to its topological additive group automorphism `Θ_A`. -/
def glContinuousAddAutHom :
    Matrix.GeneralLinearGroup d ℤ →* (UnitAddTorus d ≃ₜ+ UnitAddTorus d) where
  toFun := glContinuousAddEquiv d
  map_one' := glContinuousAddEquiv_one d
  map_mul' := glContinuousAddEquiv_mul d

/-- Evaluation of `UnitAddTorus.glContinuousAddAutHom d` on `A`. -/
@[simp, grind =]
theorem glContinuousAddAutHom_apply (A : Matrix.GeneralLinearGroup d ℤ) :
    glContinuousAddAutHom d A = glContinuousAddEquiv d A := by rfl

/-- The unimodular torus action `A ↦ Θ_A` is faithful: if `Θ_A = Θ_B`, then `A = B`. -/
theorem glContinuousAddEquiv_injective :
    Function.Injective (glContinuousAddEquiv d) := by
  intro A B hAB
  suffices hC : ∀ C : Matrix.GeneralLinearGroup d ℤ, glContinuousAddEquiv d C = 1 → C = 1 by
    have hmul : glContinuousAddEquiv d (A * B⁻¹) = 1 := by
      rw [glContinuousAddEquiv_mul, glContinuousAddEquiv_inv, hAB, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hC (A * B⁻¹) hmul)
  intro C hC
  apply Units.ext
  ext i j
  let δij : ℤ := if i = j then 1 else 0
  let N : ℕ := (C.val i j - δij).natAbs + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let x : UnitAddTorus d := fun k ↦ if k = j then ((1 / (N : ℝ) : ℝ) : UnitAddCircle) else 0
  have heval : glContinuousAddEquiv d C x i = x i := by
    rw [hC, ContinuousAddEquiv.one_apply]
  rw [glContinuousAddEquiv_apply] at heval
  have hsum : (∑ k, C.val i k • x k) = C.val i j • ((1 / (N : ℝ) : ℝ) : UnitAddCircle) := by
    simp [x]
  rw [hsum] at heval
  have hxi : x i = δij • ((1 / (N : ℝ) : ℝ) : UnitAddCircle) := by
    dsimp [x, δij]
    split_ifs <;> simp
  rw [hxi] at heval
  have hsub_zsmul : (C.val i j - δij) • ((1 / (N : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    have heval' : C.val i j • ((1 / (N : ℝ) : ℝ) : UnitAddCircle) =
        δij • ((1 / (N : ℝ) : ℝ) : UnitAddCircle) := heval
    rw [sub_eq_add_neg, add_zsmul, neg_zsmul, heval', add_neg_cancel]
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hsub_zsmul
  obtain ⟨m, hm⟩ := hsub_zsmul
  rw [zsmul_eq_mul, mul_one, mul_one_div, eq_div_iff hN_ne] at hm
  have habs_lt : |((C.val i j - δij : ℤ) : ℝ)| < N := by
    have hnat : (C.val i j - δij).natAbs < N := Nat.lt_succ_self _
    have hcast : ((C.val i j - δij).natAbs : ℝ) < N := Nat.cast_lt.mpr hnat
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [← hm, abs_mul, abs_of_pos hN_pos] at habs_lt
  have hm_lt : |(m : ℝ)| < 1 := by
    have h1 : |(m : ℝ)| * N < 1 * N := by simpa using habs_lt
    exact lt_of_mul_lt_mul_right h1 hN_pos.le
  have hm_nat : m.natAbs < 1 := by
    have hcast : ((m.natAbs : ℕ) : ℝ) < 1 := by
      rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact_mod_cast hcast
  have hm0 : m = 0 := Int.natAbs_eq_zero.mp (by omega)
  rw [hm0, Int.cast_zero, zero_mul] at hm
  have hsub0 : C.val i j - δij = 0 := by exact_mod_cast hm.symm
  have hMij : C.val i j = δij := sub_eq_zero.mp hsub0
  simpa only [δij, Units.val_one, Matrix.one_apply] using hMij

/-- `UnitAddTorus.glContinuousAddAutHom d` is an injective group homomorphism. -/
theorem glContinuousAddAutHom_injective :
    Function.Injective (glContinuousAddAutHom d) :=
  glContinuousAddEquiv_injective d

/-- Equality of unimodular torus automorphisms is equivalent to matrix equality. -/
@[simp]
theorem glContinuousAddEquiv_inj {A B : Matrix.GeneralLinearGroup d ℤ} :
    glContinuousAddEquiv d A = glContinuousAddEquiv d B ↔ A = B :=
  (glContinuousAddEquiv_injective d).eq_iff

/-- A unimodular torus automorphism is the identity iff the matrix is `1`. -/
@[simp]
theorem glContinuousAddEquiv_eq_one_iff {A : Matrix.GeneralLinearGroup d ℤ} :
    glContinuousAddEquiv d A = 1 ↔ A = 1 :=
  map_eq_one_iff (glContinuousAddAutHom d) (glContinuousAddAutHom_injective d)

end UnimodularAction

end UnitAddTorus
