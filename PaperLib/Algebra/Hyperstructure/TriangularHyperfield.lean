module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs

/-!
# Triangular Hyperfields

Viro's one-parameter family of triangular hyperfields `T_q` (`q > 0`) on `ℝ≥0`: carrier
`TriangularHyperfield q hq`, `KrasnerHyperfield` instance via the radial bijection `a ↦ a^{1/q}`,
`powerKrasnerEquiv : KrasnerEquiv (T_1) (T_q)`, three/four-term hypersums, and concrete witnesses.

## References

* Eren Ercan, *Ptolemaic negative type and the values q(6) and q(7)*, arXiv:2608.20606 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

/-- The carrier of Viro's triangular hyperfield `T_q` (`q > 0`), given by `ℝ≥0`. -/
@[ext]
structure TriangularHyperfield (q : ℝ) (hq : 0 < q) where
  /-- Underlying nonnegative real number. -/
  toNNReal : ℝ≥0

namespace TriangularHyperfield

section Basic
variable {q : ℝ} {hq : 0 < q}

/-- Canonical embedding of `ℝ≥0` into `TriangularHyperfield q hq`. -/
@[coe] def ofNNReal (x : ℝ≥0) : TriangularHyperfield q hq := ⟨x⟩

/-- Coercion from `ℝ≥0` to `TriangularHyperfield q hq`. -/
instance instCoeNNReal : Coe ℝ≥0 (TriangularHyperfield q hq) := ⟨ofNNReal⟩

@[simp] theorem toNNReal_mk (x : ℝ≥0) : (⟨x⟩ : TriangularHyperfield q hq).toNNReal = x := by rfl

@[simp, grind =] theorem toNNReal_ofNNReal (x : ℝ≥0) :
    (ofNNReal x : TriangularHyperfield q hq).toNNReal = x := by rfl

@[simp, grind =] theorem mk_toNNReal (a : TriangularHyperfield q hq) :
    (⟨a.toNNReal⟩ : TriangularHyperfield q hq) = a := by rfl

/-- Injectivity of `TriangularHyperfield.toNNReal`. -/
theorem toNNReal_injective : Function.Injective (toNNReal (q := q) (hq := hq)) :=
  fun _ _ h ↦ TriangularHyperfield.ext h

@[simp] theorem toNNReal_inj {a b : TriangularHyperfield q hq} :
    a.toNNReal = b.toNNReal ↔ a = b := toNNReal_injective.eq_iff

/-- Canonical bijection between `TriangularHyperfield q hq` and `ℝ≥0`. -/
def equiv : TriangularHyperfield q hq ≃ ℝ≥0 := ⟨toNNReal, ofNNReal, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (a : TriangularHyperfield q hq) :
    equiv a = a.toNNReal := by rfl

@[simp, grind =] theorem equiv_symm_apply (x : ℝ≥0) :
    (equiv (q := q) (hq := hq)).symm x = ofNNReal x := by rfl

/-- Additive and multiplicative zero element of `TriangularHyperfield q hq`. -/
instance instZero : Zero (TriangularHyperfield q hq) := ⟨⟨0⟩⟩

/-- Multiplicative identity element of `TriangularHyperfield q hq`. -/
instance instOne : One (TriangularHyperfield q hq) := ⟨⟨1⟩⟩

/-- Self-negation `-a = a` on `TriangularHyperfield q hq`. -/
instance instNeg : Neg (TriangularHyperfield q hq) := ⟨fun a ↦ a⟩

/-- Single-valued multiplication inherited from `ℝ≥0`. -/
instance instMul : Mul (TriangularHyperfield q hq) := ⟨fun a b ↦ ⟨a.toNNReal * b.toNNReal⟩⟩

/-- Multiplicative inversion inherited from `ℝ≥0`. -/
noncomputable instance instInv : Inv (TriangularHyperfield q hq) := ⟨fun a ↦ ⟨a.toNNReal⁻¹⟩⟩

/-- Division inherited from `ℝ≥0`. -/
noncomputable instance instDiv : Div (TriangularHyperfield q hq) :=
  ⟨fun a b ↦ ⟨a.toNNReal / b.toNNReal⟩⟩

/-- Triangular hyperaddition on `TriangularHyperfield q hq`. -/
noncomputable instance instHyperAdd : HyperAdd (TriangularHyperfield q hq) :=
  ⟨fun a b ↦ { c |
    |(a.toNNReal : ℝ) ^ (1 / q) - (b.toNNReal : ℝ) ^ (1 / q)| ≤ (c.toNNReal : ℝ) ^ (1 / q) ∧
      (c.toNNReal : ℝ) ^ (1 / q) ≤ (a.toNNReal : ℝ) ^ (1 / q) + (b.toNNReal : ℝ) ^ (1 / q) }⟩

/-- Every triangular hyperfield `T_q` is nontrivial. -/
instance instNontrivial : Nontrivial (TriangularHyperfield q hq) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg toNNReal h)⟩⟩

lemma zero_def : (0 : TriangularHyperfield q hq) = ⟨0⟩ := by rfl

lemma one_def : (1 : TriangularHyperfield q hq) = ⟨1⟩ := by rfl

lemma hadd_def (a b : TriangularHyperfield q hq) :
    HyperAdd.hadd a b = { c |
      |(a.toNNReal : ℝ) ^ (1 / q) - (b.toNNReal : ℝ) ^ (1 / q)| ≤ (c.toNNReal : ℝ) ^ (1 / q) ∧
      (c.toNNReal : ℝ) ^ (1 / q) ≤ (a.toNNReal : ℝ) ^ (1 / q) + (b.toNNReal : ℝ) ^ (1 / q) } :=
  by rfl

@[simp, grind =] theorem toNNReal_zero : (0 : TriangularHyperfield q hq).toNNReal = 0 := by rfl

@[simp, grind =] theorem toNNReal_one : (1 : TriangularHyperfield q hq).toNNReal = 1 := by rfl

@[simp, grind =] theorem neg_eq_self (a : TriangularHyperfield q hq) : -a = a := by rfl

/-- Additive inverse of `1` in `TriangularHyperfield q hq` is `1`. -/
theorem neg_one_eq_one : -(1 : TriangularHyperfield q hq) = 1 := by rfl

@[simp, grind =] theorem toNNReal_mul (a b : TriangularHyperfield q hq) :
    (a * b).toNNReal = a.toNNReal * b.toNNReal := by rfl

@[simp, grind =] theorem toNNReal_inv (a : TriangularHyperfield q hq) :
    a⁻¹.toNNReal = a.toNNReal⁻¹ := by rfl

@[simp, grind =] theorem ofNNReal_zero : (ofNNReal 0 : TriangularHyperfield q hq) = 0 := by rfl

@[simp, grind =] theorem ofNNReal_one : (ofNNReal 1 : TriangularHyperfield q hq) = 1 := by rfl

@[simp, grind =] theorem mem_hadd_iff {a b c : TriangularHyperfield q hq} :
    c ∈ HyperAdd.hadd a b ↔
      |(a.toNNReal : ℝ) ^ (1 / q) - (b.toNNReal : ℝ) ^ (1 / q)| ≤ (c.toNNReal : ℝ) ^ (1 / q) ∧
      (c.toNNReal : ℝ) ^ (1 / q) ≤ (a.toNNReal : ℝ) ^ (1 / q) + (b.toNNReal : ℝ) ^ (1 / q) :=
  by rfl

/-- Membership characterization for hyperaddition in `TriangularHyperfield 1 zero_lt_one`. -/
theorem mem_hadd_one_iff {a b c : TriangularHyperfield 1 zero_lt_one} :
    c ∈ HyperAdd.hadd a b ↔
      |(a.toNNReal : ℝ) - (b.toNNReal : ℝ)| ≤ (c.toNNReal : ℝ) ∧
        (c.toNNReal : ℝ) ≤ (a.toNNReal : ℝ) + (b.toNNReal : ℝ) := by simp

/-- Multiplicative `CommGroupWithZero` structure on `TriangularHyperfield q hq`. -/
noncomputable instance instCommGroupWithZero :
    CommGroupWithZero (TriangularHyperfield q hq) where
  mul_assoc a b c := TriangularHyperfield.ext (mul_assoc a.toNNReal b.toNNReal c.toNNReal)
  one_mul a := TriangularHyperfield.ext (one_mul a.toNNReal)
  mul_one a := TriangularHyperfield.ext (mul_one a.toNNReal)
  npow n a := ⟨a.toNNReal ^ n⟩
  npow_zero a := TriangularHyperfield.ext (pow_zero a.toNNReal)
  npow_succ n a := TriangularHyperfield.ext (pow_succ a.toNNReal n)
  zero_mul a := TriangularHyperfield.ext (zero_mul a.toNNReal)
  mul_zero a := TriangularHyperfield.ext (mul_zero a.toNNReal)
  mul_comm a b := TriangularHyperfield.ext (mul_comm a.toNNReal b.toNNReal)
  div_eq_mul_inv a b := TriangularHyperfield.ext (div_eq_mul_inv a.toNNReal b.toNNReal)
  zpow n a := ⟨a.toNNReal ^ n⟩
  zpow_zero' a := TriangularHyperfield.ext (DivInvMonoid.zpow_zero' a.toNNReal)
  zpow_succ' n a := TriangularHyperfield.ext (DivInvMonoid.zpow_succ' n a.toNNReal)
  zpow_neg' n a := TriangularHyperfield.ext (DivInvMonoid.zpow_neg' n a.toNNReal)
  exists_pair_ne := exists_pair_ne (TriangularHyperfield q hq)
  inv_zero := TriangularHyperfield.ext inv_zero
  mul_inv_cancel _ ha :=
    TriangularHyperfield.ext (mul_inv_cancel₀ (fun h ↦ ha (TriangularHyperfield.ext h)))

end Basic

/-! ### Krasner Hyperfield Structure via Radial Power Transport -/

section KrasnerHyperfieldStructure

private def triInterval (x y z : ℝ) : Prop := |x - y| ≤ z ∧ z ≤ x + y

private lemma triInterval_comm {x y z : ℝ} : triInterval x y z ↔ triInterval y x z := by
  simp only [triInterval, abs_sub_comm, add_comm]

private lemma triInterval_zero_iff {x y : ℝ≥0} : triInterval 0 x y ↔ y = x := by
  simp only [triInterval, zero_sub, abs_neg, NNReal.abs_eq, zero_add, ← NNReal.coe_inj]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma triInterval_iff_three {x y z : ℝ} :
    triInterval x y z ↔ x ≤ y + z ∧ y ≤ x + z ∧ z ≤ x + y := by
  simp only [triInterval, abs_le]
  exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩

private noncomputable def rpowEquiv (q : ℝ) (hq : 0 < q) :
    TriangularHyperfield q hq ≃ ℝ≥0 where
  toFun a := a.toNNReal ^ (1 / q)
  invFun x := ⟨x ^ q⟩
  left_inv a := TriangularHyperfield.ext (NNReal.rpow_self_rpow_inv hq.ne' a.toNNReal)
  right_inv x := NNReal.rpow_inv_rpow_self hq.ne' x

private lemma rpowEquiv_coe {q : ℝ} {hq : 0 < q} (a : TriangularHyperfield q hq) :
    (rpowEquiv q hq a : ℝ) = (a.toNNReal : ℝ) ^ (1 / q) := NNReal.coe_rpow _ _

private lemma rpowEquiv_zero {q : ℝ} {hq : 0 < q} : rpowEquiv q hq 0 = 0 :=
  NNReal.zero_rpow (one_div_ne_zero hq.ne')

private lemma rpowEquiv_mul {q : ℝ} {hq : 0 < q} (a b : TriangularHyperfield q hq) :
    rpowEquiv q hq (a * b) = rpowEquiv q hq a * rpowEquiv q hq b := NNReal.mul_rpow

private lemma mem_hadd_tri {q : ℝ} {hq : 0 < q} {a b c : TriangularHyperfield q hq} :
    c ∈ HyperAdd.hadd a b ↔
      triInterval (rpowEquiv q hq a) (rpowEquiv q hq b) (rpowEquiv q hq c) := by
  rw [mem_hadd_iff, rpowEquiv_coe, rpowEquiv_coe, rpowEquiv_coe]; rfl

private lemma exists_triInterval_rpow {q : ℝ} {hq : 0 < q} {a b c d : TriangularHyperfield q hq} :
    (∃ u : TriangularHyperfield q hq,
      triInterval (rpowEquiv q hq a) (rpowEquiv q hq b) (rpowEquiv q hq u) ∧
        triInterval (rpowEquiv q hq u) (rpowEquiv q hq c) (rpowEquiv q hq d)) ↔
      (rpowEquiv q hq a : ℝ) ≤ (rpowEquiv q hq b : ℝ) + rpowEquiv q hq c + rpowEquiv q hq d ∧
      (rpowEquiv q hq b : ℝ) ≤ (rpowEquiv q hq a : ℝ) + rpowEquiv q hq c + rpowEquiv q hq d ∧
      (rpowEquiv q hq c : ℝ) ≤ (rpowEquiv q hq a : ℝ) + rpowEquiv q hq b + rpowEquiv q hq d ∧
      (rpowEquiv q hq d : ℝ) ≤ (rpowEquiv q hq a : ℝ) + rpowEquiv q hq b + rpowEquiv q hq c := by
  let r := rpowEquiv q hq
  constructor
  · rintro ⟨u, hu₁, hu₂⟩
    obtain ⟨_, _, _⟩ := triInterval_iff_three.mp hu₁
    obtain ⟨_, _, _⟩ := triInterval_iff_three.mp hu₂
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have ha := (r a).coe_nonneg; have hb := (r b).coe_nonneg
    have hc := (r c).coe_nonneg; have hd := (r d).coe_nonneg
    refine ⟨r.symm (min (r a + r b) (r c + r d)), ?_, ?_⟩ <;>
      ( rw [r.apply_symm_apply, triInterval_iff_three]
        rcases le_total (r a + r b) (r c + r d) with h | h <;>
          ( first | rw [min_eq_left h] | rw [min_eq_right h]
            rw [NNReal.coe_add]
            rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add] at h
            exact ⟨by linarith, by linarith, by linarith⟩ ) )

private lemma hadd_nonempty_aux {q : ℝ} {hq : 0 < q} (a b : TriangularHyperfield q hq) :
    (HyperAdd.hadd a b).Nonempty := by
  refine ⟨(rpowEquiv q hq).symm (rpowEquiv q hq a + rpowEquiv q hq b), mem_hadd_tri.mpr ?_⟩
  rw [(rpowEquiv q hq).apply_symm_apply, triInterval_iff_three]; simp only [NNReal.coe_add]
  exact ⟨by linarith [(rpowEquiv q hq b).coe_nonneg],
    by linarith [(rpowEquiv q hq a).coe_nonneg], le_rfl⟩

/-- Every `TriangularHyperfield q hq` (`q > 0`) forms an `AddCanonicalHypergroup`. -/
noncomputable instance instAddCanonicalHypergroup {q : ℝ} {hq : 0 < q} :
    AddCanonicalHypergroup (TriangularHyperfield q hq) where
  hadd_nonempty a b := by exact hadd_nonempty_aux a b
  hadd_assoc a b c := by
    ext w; simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_tri]
    simp_rw [triInterval_comm (x := (rpowEquiv q hq a : ℝ)), exists_triInterval_rpow]
    exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  zero_hadd a := by
    ext w; rw [mem_hadd_tri, rpowEquiv_zero, NNReal.coe_zero, triInterval_zero_iff]
    simp only [Set.mem_singleton_iff, (rpowEquiv q hq).injective.eq_iff]
  hadd_zero a := by
    ext w; rw [mem_hadd_tri, rpowEquiv_zero, NNReal.coe_zero, triInterval_comm,
      triInterval_zero_iff]
    simp only [Set.mem_singleton_iff, (rpowEquiv q hq).injective.eq_iff]
  mem_hadd_rev hc := by
    obtain ⟨_, _, _⟩ := triInterval_iff_three.mp (mem_hadd_tri.mp hc)
    simp only [neg_eq_self, mem_hadd_tri, triInterval_iff_three]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  hadd_comm a b := by ext c; simp only [mem_hadd_iff, abs_sub_comm, add_comm]

private theorem mul_hadd_aux {q : ℝ} {hq : 0 < q} (a b c : TriangularHyperfield q hq) :
    (a * ·) '' HyperAdd.hadd b c = HyperAdd.hadd (a * b) (a * c) := by
  by_cases ha : a = 0
  · subst ha; ext w
    simp only [Set.mem_image, zero_mul, mem_hadd_tri, rpowEquiv_zero, triInterval,
      NNReal.coe_zero, sub_zero, abs_zero, zero_add]
    refine ⟨fun ⟨_, _, hw⟩ ↦ hw ▸ by rw [rpowEquiv_zero]; simp, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    obtain ⟨u, hu⟩ := hadd_nonempty_aux b c
    exact ⟨u, hu, (rpowEquiv q hq).injective
      (rpowEquiv_zero.trans (NNReal.coe_eq_zero.mp (le_antisymm h₂ h₁)).symm)⟩
  · have ha0 : rpowEquiv q hq a ≠ 0 :=
      fun h ↦ ha ((rpowEquiv q hq).injective (h.trans rpowEquiv_zero.symm))
    have ha_pos : (0 : ℝ) < rpowEquiv q hq a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
    ext w; refine ⟨?_, fun hw ↦ ⟨(rpowEquiv q hq).symm ((rpowEquiv q hq a)⁻¹ * rpowEquiv q hq w),
      ?_, (rpowEquiv q hq).injective ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨_, _, _⟩ := triInterval_iff_three.mp (mem_hadd_tri.mp hu)
      rw [mem_hadd_tri, triInterval_iff_three]; simp only [rpowEquiv_mul, NNReal.coe_mul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · obtain ⟨h₁, h₂, h₃⟩ := triInterval_iff_three.mp (mem_hadd_tri.mp hw)
      rw [mem_hadd_tri, triInterval_iff_three, (rpowEquiv q hq).apply_symm_apply]
      simp only [rpowEquiv_mul, NNReal.coe_mul, NNReal.coe_inv] at h₁ h₂ h₃ ⊢
      refine ⟨?_, ?_, ?_⟩ <;>
        ( rw [← mul_le_mul_iff_right₀ ha_pos, mul_add, mul_inv_cancel_left₀ ha_pos.ne']
          linarith )
    · dsimp only; simp only [rpowEquiv_mul, Equiv.apply_symm_apply, mul_inv_cancel_left₀ ha0]

/-- For every `q > 0`, `TriangularHyperfield q hq` is a `KrasnerHyperfield`. -/
noncomputable instance instKrasnerHyperfield {q : ℝ} {hq : 0 < q} :
    KrasnerHyperfield (TriangularHyperfield q hq) where
  __ := instAddCanonicalHypergroup
  __ := instCommGroupWithZero
  mul_hadd a b c := by exact mul_hadd_aux a b c
  hadd_mul a b c := by
    have hmul : (· * c : TriangularHyperfield q hq → TriangularHyperfield q hq) = (c * ·) :=
      funext (mul_comm · c)
    rw [hmul, mul_hadd_aux, mul_comm a c, mul_comm b c]

/-- Radial power bijection `x ↦ x ^ q` from `TriangularHyperfield 1 zero_lt_one` onto
`TriangularHyperfield q hq`. -/
noncomputable def powerEquiv (q : ℝ) (hq : 0 < q) :
    TriangularHyperfield 1 zero_lt_one ≃ TriangularHyperfield q hq where
  toFun x := ⟨x.toNNReal ^ q⟩
  invFun y := ⟨y.toNNReal ^ (1 / q)⟩
  left_inv x := TriangularHyperfield.ext (NNReal.rpow_inv_rpow_self hq.ne' x.toNNReal)
  right_inv y := TriangularHyperfield.ext (NNReal.rpow_self_rpow_inv hq.ne' y.toNNReal)

lemma powerEquiv_def (q : ℝ) (hq : 0 < q) : powerEquiv q hq =
    ⟨fun x ↦ ⟨x.toNNReal ^ q⟩, fun y ↦ ⟨y.toNNReal ^ (1 / q)⟩,
      fun x ↦ TriangularHyperfield.ext (NNReal.rpow_inv_rpow_self hq.ne' x.toNNReal),
      fun y ↦ TriangularHyperfield.ext (NNReal.rpow_self_rpow_inv hq.ne' y.toNNReal)⟩ := by rfl

@[simp, grind =] theorem powerEquiv_apply (q : ℝ) (hq : 0 < q)
    (x : TriangularHyperfield 1 zero_lt_one) : (powerEquiv q hq x).toNNReal = x.toNNReal ^ q := by
  rfl

@[simp, grind =] theorem powerEquiv_symm_apply (q : ℝ) (hq : 0 < q)
    (y : TriangularHyperfield q hq) :
    ((powerEquiv q hq).symm y).toNNReal = y.toNNReal ^ (1 / q) := by rfl

private theorem powerEquiv_mem_hadd_iff (q : ℝ) (hq : 0 < q)
    {a b c : TriangularHyperfield 1 zero_lt_one} :
    powerEquiv q hq c ∈ HyperAdd.hadd (powerEquiv q hq a) (powerEquiv q hq b) ↔
      c ∈ HyperAdd.hadd a b := by
  rw [mem_hadd_iff, mem_hadd_one_iff]; simp only [powerEquiv_apply, NNReal.coe_rpow]
  rw [← Real.rpow_mul a.toNNReal.coe_nonneg, ← Real.rpow_mul b.toNNReal.coe_nonneg,
    ← Real.rpow_mul c.toNNReal.coe_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one,
    Real.rpow_one, Real.rpow_one]

/-- Bundled Krasner hyperfield isomorphism
`TriangularHyperfield 1 zero_lt_one ≃ TriangularHyperfield q hq` induced by `x ↦ x ^ q`. -/
noncomputable def powerKrasnerEquiv (q : ℝ) (hq : 0 < q) :
    KrasnerEquiv (TriangularHyperfield 1 zero_lt_one) (TriangularHyperfield q hq) where
  toEquiv := powerEquiv q hq
  map_zero' := TriangularHyperfield.ext (NNReal.zero_rpow hq.ne')
  image_hadd' a b := by
    ext z; rw [← (powerEquiv q hq).apply_symm_apply z]
    simp only [Set.mem_image, Equiv.toFun_as_coe, Equiv.apply_eq_iff_eq, exists_eq_right,
      powerEquiv_mem_hadd_iff]
  map_mul' _ _ := TriangularHyperfield.ext NNReal.mul_rpow

lemma powerKrasnerEquiv_toEquiv (q : ℝ) (hq : 0 < q) :
    (powerKrasnerEquiv q hq).toEquiv = powerEquiv q hq := by rfl

@[simp, grind =] theorem powerKrasnerEquiv_apply (q : ℝ) (hq : 0 < q)
    (x : TriangularHyperfield 1 zero_lt_one) :
    powerKrasnerEquiv q hq x = powerEquiv q hq x := by rfl

@[simp, grind =] theorem powerKrasnerEquiv_symm_apply (q : ℝ) (hq : 0 < q)
    (y : TriangularHyperfield q hq) :
    (powerKrasnerEquiv q hq).symm y = (powerEquiv q hq).symm y := by rfl

end KrasnerHyperfieldStructure

/-! ### Three-Term and Four-Term Hypersum Characterizations -/

section ThreeTermHypersum
variable {q : ℝ} {hq : 0 < q}

/-- In `TriangularHyperfield q hq`, `0 ∈ haddList [a, b, c]` iff `a ∈ HyperAdd.hadd b c`. -/
theorem zero_mem_haddList_three_iff_mem_hadd (a b c : TriangularHyperfield q hq) :
    (0 : TriangularHyperfield q hq) ∈ haddList [a, b, c] ↔ a ∈ HyperAdd.hadd b c := by
  simp only [haddList_cons_cons, haddList_singleton, haddLeft_singleton, mem_haddLeft_iff,
    Polygroup.zero_mem_hadd_iff, neg_eq_self]
  exact ⟨fun ⟨_, hu, hua⟩ ↦ hua ▸ hu, fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- Symmetric four-term polygon characterization of `d ∈ haddList [a, b, c]` in
`TriangularHyperfield q hq`. -/
theorem mem_haddList_three_iff {a b c d : TriangularHyperfield q hq} :
    d ∈ haddList [a, b, c] ↔
      (a.toNNReal : ℝ) ^ (1 / q) ≤
          (b.toNNReal : ℝ) ^ (1 / q) + (c.toNNReal : ℝ) ^ (1 / q) + (d.toNNReal : ℝ) ^ (1 / q) ∧
        (b.toNNReal : ℝ) ^ (1 / q) ≤
          (a.toNNReal : ℝ) ^ (1 / q) + (c.toNNReal : ℝ) ^ (1 / q) + (d.toNNReal : ℝ) ^ (1 / q) ∧
        (c.toNNReal : ℝ) ^ (1 / q) ≤
          (a.toNNReal : ℝ) ^ (1 / q) + (b.toNNReal : ℝ) ^ (1 / q) + (d.toNNReal : ℝ) ^ (1 / q) ∧
        (d.toNNReal : ℝ) ^ (1 / q) ≤
          (a.toNNReal : ℝ) ^ (1 / q) + (b.toNNReal : ℝ) ^ (1 / q) +
            (c.toNNReal : ℝ) ^ (1 / q) := by
  rw [haddList_cons_cons, haddList_cons_cons, haddList_singleton, haddLeft_singleton,
    mem_haddLeft_iff]
  simp only [mem_hadd_tri]
  simp_rw [triInterval_comm (x := (rpowEquiv q hq a : ℝ)), exists_triInterval_rpow, rpowEquiv_coe]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Three-term zero-hypersum characterization in `TriangularHyperfield q hq`: `0` lies in
`haddList [a, b, c]` iff each of `a^{1/q}`, `b^{1/q}`, `c^{1/q}` is at most the sum of the
other two. -/
theorem zero_mem_haddList_three_iff {a b c : TriangularHyperfield q hq} :
    (0 : TriangularHyperfield q hq) ∈ haddList [a, b, c] ↔
      (a.toNNReal : ℝ) ^ (1 / q) ≤ (b.toNNReal : ℝ) ^ (1 / q) + (c.toNNReal : ℝ) ^ (1 / q) ∧
        (b.toNNReal : ℝ) ^ (1 / q) ≤ (a.toNNReal : ℝ) ^ (1 / q) + (c.toNNReal : ℝ) ^ (1 / q) ∧
        (c.toNNReal : ℝ) ^ (1 / q) ≤ (a.toNNReal : ℝ) ^ (1 / q) + (b.toNNReal : ℝ) ^ (1 / q) := by
  rw [zero_mem_haddList_three_iff_mem_hadd, mem_hadd_iff]; change triInterval _ _ _ ↔ _
  rw [triInterval_iff_three]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Specialization of `zero_mem_haddList_three_iff` at `q = 1`. -/
theorem zero_mem_haddList_three_one_iff {a b c : TriangularHyperfield 1 zero_lt_one} :
    (0 : TriangularHyperfield 1 zero_lt_one) ∈ haddList [a, b, c] ↔
      (a.toNNReal : ℝ) ≤ (b.toNNReal : ℝ) + (c.toNNReal : ℝ) ∧
        (b.toNNReal : ℝ) ≤ (a.toNNReal : ℝ) + (c.toNNReal : ℝ) ∧
        (c.toNNReal : ℝ) ≤ (a.toNNReal : ℝ) + (b.toNNReal : ℝ) := by
  rw [zero_mem_haddList_three_iff]; simp
end ThreeTermHypersum

/-! ### Concrete Witnesses at `q = 1` and `q = 2` -/

section Witnesses
private lemma rpow_half_of_sq {a b : ℝ} (ha : 0 ≤ a) (hab : b = a ^ (2 : ℝ)) :
    b ^ (1 / (2 : ℝ)) = a := by rw [hab, one_div, Real.rpow_rpow_inv ha (by norm_num)]

private lemma not_rpow_half_five_le_two : ¬ (5 : ℝ) ^ (1 / (2 : ℝ)) ≤ 2 := by
  intro hle
  have hsq : ((5 : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle (by norm_num)
  rw [one_div, Real.rpow_inv_rpow (by norm_num) (by norm_num), Real.rpow_two] at hsq
  norm_num at hsq

private lemma mem_hadd_two_one_one_iff (n : ℝ≥0) :
    (ofNNReal n : TriangularHyperfield 2 two_pos) ∈ HyperAdd.hadd 1 1 ↔
      (n : ℝ) ^ (1 / (2 : ℝ)) ≤ 2 := by
  rw [mem_hadd_iff]; simp [Real.rpow_nonneg n.coe_nonneg]; norm_num

/-- Positive triangle witness in `T_1`: `5 ∈ 3 + 4`. -/
theorem mem_hadd_one_three_four_five :
    (ofNNReal 5 : TriangularHyperfield 1 zero_lt_one) ∈
      HyperAdd.hadd (ofNNReal 3) (ofNNReal 4) := by rw [mem_hadd_one_iff]; norm_num

/-- Positive three-term zero-sum witness in `T_1`: `0 ∈ haddList [3, 4, 5]`. -/
theorem zero_mem_haddList_three_one_three_four_five :
    (0 : TriangularHyperfield 1 zero_lt_one) ∈
      haddList [ofNNReal 3, ofNNReal 4, ofNNReal 5] := by
  rw [zero_mem_haddList_three_one_iff]; norm_num

/-- Negative binary witness in `T_1`: `100 ∉ 1 + 1`. -/
theorem notMem_hadd_one_one_one_hundred :
    (ofNNReal 100 : TriangularHyperfield 1 zero_lt_one) ∉ HyperAdd.hadd 1 1 := by
  rw [mem_hadd_one_iff]; norm_num

/-- Positive boundary witness in `T_2`: `4 ∈ 1 + 1` since `4^{1/2} = 2 ≤ 1^{1/2} + 1^{1/2}`. -/
theorem mem_hadd_two_one_one_four :
    (ofNNReal 4 : TriangularHyperfield 2 two_pos) ∈ HyperAdd.hadd 1 1 := by
  rw [mem_hadd_two_one_one_iff]
  exact (rpow_half_of_sq (a := 2) (b := 4) (by norm_num) (by norm_num)).le

/-- Negative witness in `T_2`: `5 ∉ 1 + 1` since `5^{1/2} > 2`. -/
theorem notMem_hadd_two_one_one_five :
    (ofNNReal 5 : TriangularHyperfield 2 two_pos) ∉ HyperAdd.hadd 1 1 := by
  rw [mem_hadd_two_one_one_iff]; exact not_rpow_half_five_le_two

/-- Positive three-term zero-sum witness in `T_2`: `0 ∈ haddList [9, 16, 25]`. -/
theorem zero_mem_haddList_three_two_nine_sixteen_twentyfive :
    (0 : TriangularHyperfield 2 two_pos) ∈ haddList [ofNNReal 9, ofNNReal 16, ofNNReal 25] := by
  rw [zero_mem_haddList_three_iff]; simp only [toNNReal_ofNNReal, NNReal.coe_ofNat,
    rpow_half_of_sq (a := 3) (b := 9) (by norm_num) (by norm_num),
    rpow_half_of_sq (a := 4) (b := 16) (by norm_num) (by norm_num),
    rpow_half_of_sq (a := 5) (b := 25) (by norm_num) (by norm_num)]; norm_num

/-- Negative three-term zero-sum witness in `T_2`: `0 ∉ haddList [1, 1, 5]`. -/
theorem notMem_zero_haddList_three_two_one_one_five :
    (0 : TriangularHyperfield 2 two_pos) ∉ haddList [1, 1, ofNNReal 5] := by
  rw [zero_mem_haddList_three_iff]
  simp only [toNNReal_one, toNNReal_ofNNReal, NNReal.coe_one, NNReal.coe_ofNat, Real.one_rpow]
  rintro ⟨_, _, h5⟩; exact not_rpow_half_five_le_two (by linarith)

/-- Nontrivial multivalued Krasner hyperfield witness via `TriangularHyperfield 1 zero_lt_one`. -/
theorem exists_triangularHyperfield_multivalued :
    ∃ (q : ℝ) (hq : 0 < q) (hK : KrasnerHyperfield (TriangularHyperfield q hq)),
      Nontrivial (TriangularHyperfield q hq) ∧
        ∃ x y : TriangularHyperfield q hq, (@HyperAdd.hadd _ hK.toHyperAdd x y).Nontrivial :=
  ⟨1, zero_lt_one, instKrasnerHyperfield, inferInstance, 1, 1, 0,
    by rw [mem_hadd_one_iff]; norm_num, ofNNReal 2, by rw [mem_hadd_one_iff]; norm_num,
    fun h ↦ absurd (congrArg toNNReal h) (by norm_num)⟩
end Witnesses
end TriangularHyperfield
end
