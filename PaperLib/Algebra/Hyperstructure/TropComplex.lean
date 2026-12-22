module

public import PaperLib.Algebra.Hyperstructure.FinsetSum
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Complex Phase Hyperfield and Viro's Tropical Complex Hyperfield

This module constructs the complex phase hyperfield `ℙ = S¹ ∪ {0}` (`Hyperstructure.PhaseHyper`)
and Viro's tropical complex hyperfield `𝕋ℂ` (`Hyperstructure.TropComplex`) (Viro 2011; Anderson and
Delucchi 2012; Baker and Bowler 2019; Anderson and Davis 2019; Bowler and Su 2021), proving their
`KrasnerHyperfield` structures, geometric case laws, finite-hypersum dominance and closed-disk
absorption on `𝕋ℂ`, and failure of Bowler–Su double distributivity on both.

## Main declarations

- `Hyperstructure.PhaseHyper`, `Hyperstructure.PhaseHyper.ofAngle`,
  `Hyperstructure.PhaseHyper.phase`, `Hyperstructure.PhaseHyper.posRealUnits`,
  `Hyperstructure.PhaseHyper.equivKrasnerQuotient`,
  `Hyperstructure.PhaseHyper.krasnerEquivQuotient`,
  `Hyperstructure.PhaseHyper.instKrasnerHyperfield`, `Hyperstructure.PhaseHyper.ofComplex`,
  `Hyperstructure.PhaseHyper.not_isDoublyDistributive`.
- `Hyperstructure.TropComplex`, `Hyperstructure.TropComplex.equiv`,
  `Hyperstructure.TropComplex.norm`, `Hyperstructure.TropComplex.instNorm`,
  `Hyperstructure.TropComplex.instHyperAdd`,
  `Hyperstructure.TropComplex.instKrasnerHyperfield`,
  `Hyperstructure.TropComplex.norm_le_of_mem_haddFinset`,
  `Hyperstructure.TropComplex.haddFinset_eq_of_lt_norm`,
  `Hyperstructure.TropComplex.haddFinset_eq_closedBall_of_neg_mem`,
  `Hyperstructure.TropComplex.not_isDoublyDistributive`.

## References

* James Maxwell, *Generalising Kapranov's Theorem For Tropical Geometry Over Hyperfields*,
  arXiv:2108.01524 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Hyperstructure

private lemma zero_notMem_image2_mul_hadd {K : Type*} [KrasnerHyperfield K] {x y z w : K}
    (hxy : y ≠ -x) (hzw : w ≠ -z) :
    (0 : K) ∉ Set.image2 (· * ·) (HyperAdd.hadd x y) (HyperAdd.hadd z w) := fun ⟨_, ha, _, hb, h⟩ ↦
  (mul_eq_zero.mp h).elim (fun h0 ↦ hxy (Polygroup.zero_mem_hadd_iff.mp (h0 ▸ ha)))
    (fun h0 ↦ hzw (Polygroup.zero_mem_hadd_iff.mp (h0 ▸ hb)))

/-! ### Section 1: The Complex Phase Hyperfield `PhaseHyper` (`ℙ = S¹ ∪ {0}`) -/

/-- The complex phase hyperfield carrier `ℙ = S¹ ∪ {0}`. -/
@[ext] structure PhaseHyper : Type where
  /-- Underlying complex value in `{0} ∪ S¹`. -/
  val : ℂ
  /-- Every element of `PhaseHyper` is `0` or has complex norm `1`. -/
  zero_or_norm_eq_one : val = 0 ∨ ‖val‖ = 1

namespace PhaseHyper

/-- Scalar zero `0` in `PhaseHyper`. -/
instance instZero : Zero PhaseHyper := ⟨⟨0, Or.inl rfl⟩⟩

/-- Multiplicative identity `1` in `PhaseHyper`. -/
instance instOne : One PhaseHyper := ⟨⟨1, Or.inr norm_one⟩⟩

/-- Unary negation in `PhaseHyper`. -/
instance instNeg : Neg PhaseHyper :=
  ⟨fun u ↦ ⟨-u.val, u.zero_or_norm_eq_one.imp (by simp +contextual) (by simp +contextual)⟩⟩

/-- Multiplication in `PhaseHyper` inherited from `ℂ`. -/
instance instMul : Mul PhaseHyper := ⟨fun u v ↦ ⟨u.val * v.val, by
  rcases u.zero_or_norm_eq_one with h | h <;> rcases v.zero_or_norm_eq_one with g | g <;>
    simp [h, g]⟩⟩

/-- Multiplicative inversion in `PhaseHyper` with `0⁻¹ = 0`. -/
noncomputable instance instInv : Inv PhaseHyper :=
  ⟨fun u ↦ ⟨u.val⁻¹, u.zero_or_norm_eq_one.imp (by simp +contextual) (by simp +contextual)⟩⟩

/-- Division in `PhaseHyper` inherited from `ℂ`. -/
noncomputable instance instDiv : Div PhaseHyper := ⟨fun u v ↦ ⟨u.val / v.val, by
  rcases u.zero_or_norm_eq_one with h | h <;> rcases v.zero_or_norm_eq_one with g | g <;>
    simp [h, g]⟩⟩

@[simp, grind =] theorem val_zero : (0 : PhaseHyper).val = 0 := by rfl

@[simp, grind =] theorem val_one : (1 : PhaseHyper).val = 1 := by rfl

@[simp, grind =] theorem val_neg (u : PhaseHyper) : (-u).val = -u.val := by rfl

@[simp, grind =] theorem val_mul (u v : PhaseHyper) : (u * v).val = u.val * v.val := by rfl

@[simp, grind =] theorem val_inv (u : PhaseHyper) : u⁻¹.val = u.val⁻¹ := by rfl

@[simp, grind =] theorem val_div (u v : PhaseHyper) : (u / v).val = u.val / v.val := by rfl

@[simp, grind =] theorem val_eq_zero_iff {u : PhaseHyper} : u.val = 0 ↔ u = 0 :=
  ⟨fun h ↦ PhaseHyper.ext h, fun h ↦ h ▸ rfl⟩

/-- Every nonzero element of `PhaseHyper` has complex norm `1`. -/
theorem norm_val_eq_one {u : PhaseHyper} (hu : u ≠ 0) : ‖u.val‖ = 1 :=
  u.zero_or_norm_eq_one.resolve_left (mt val_eq_zero_iff.mp hu)

/-- Commutative group-with-zero structure on `PhaseHyper`. -/
noncomputable instance instCommGroupWithZero : CommGroupWithZero PhaseHyper :=
  { mul_assoc := fun a b c ↦ PhaseHyper.ext (mul_assoc a.val b.val c.val),
    one_mul := fun a ↦ PhaseHyper.ext (one_mul a.val),
    mul_one := fun a ↦ PhaseHyper.ext (mul_one a.val),
    zero_mul := fun a ↦ PhaseHyper.ext (zero_mul a.val),
    mul_zero := fun a ↦ PhaseHyper.ext (mul_zero a.val),
    mul_comm := fun a b ↦ PhaseHyper.ext (mul_comm a.val b.val),
    div_eq_mul_inv := fun a b ↦ PhaseHyper.ext (div_eq_mul_inv a.val b.val),
    exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩,
    inv_zero := PhaseHyper.ext inv_zero,
    mul_inv_cancel := fun _ ha ↦ PhaseHyper.ext (mul_inv_cancel₀ (mt val_eq_zero_iff.mp ha)) }

/-- Unit-circle element `exp(i θ)` of `PhaseHyper` associated to a real angle `θ`. -/
noncomputable def ofAngle (θ : ℝ) : PhaseHyper :=
  ⟨Complex.exp (θ * Complex.I), Or.inr (Complex.norm_exp_ofReal_mul_I θ)⟩

@[simp, grind =] theorem val_ofAngle (θ : ℝ) :
    (ofAngle θ).val = Complex.exp (θ * Complex.I) := by rfl

@[simp] theorem ofAngle_ne_zero (θ : ℝ) : ofAngle θ ≠ 0 :=
  fun h ↦ Complex.exp_ne_zero (θ * Complex.I) (congrArg val h)

@[simp, grind =] theorem ofAngle_zero : ofAngle 0 = 1 := by ext; simp

@[simp, grind =] theorem ofAngle_pi : ofAngle Real.pi = -1 := PhaseHyper.ext Complex.exp_pi_mul_I

@[simp] theorem ofAngle_add (θ₁ θ₂ : ℝ) : ofAngle (θ₁ + θ₂) = ofAngle θ₁ * ofAngle θ₂ := by
  ext; simp [add_mul, Complex.exp_add]

/-- Radial phase projection `ℂ → PhaseHyper`, sending `0` to `0` and `z ≠ 0` to `z / ‖z‖`. -/
noncomputable def phase (z : ℂ) : PhaseHyper :=
  if hz : z = 0 then 0 else ⟨z / ‖z‖, Or.inr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz))⟩

@[simp, grind =] theorem phase_zero : phase 0 = 0 := by simp [phase]

/-- Underlying complex value of `PhaseHyper.phase z` for `z ≠ 0`. -/
theorem val_phase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : (phase z).val = z / ‖z‖ := by simp [phase, hz]

/-- On the unit circle `‖z‖ = 1`, `PhaseHyper.phase z` is `z` itself. -/
theorem phase_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : phase z = ⟨z, Or.inr hz⟩ :=
  PhaseHyper.ext <| by
    rw [val_phase_of_ne_zero (fun h ↦ by simp [h] at hz)]
    change z / ↑‖z‖ = z
    rw [hz, Complex.ofReal_one, div_one]

@[simp, grind =] theorem phase_val (u : PhaseHyper) : phase u.val = u :=
  u.zero_or_norm_eq_one.elim (fun h ↦ by rw [val_eq_zero_iff.mp h]; exact phase_zero)
    phase_of_norm_eq_one

@[simp, grind =] theorem phase_one : phase 1 = 1 := phase_val 1

@[simp, grind =] theorem phase_eq_zero_iff {z : ℂ} : phase z = 0 ↔ z = 0 := by
  by_cases hz : z = 0; · simp [hz]
  refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h hz⟩
  have hv := congrArg val h
  rw [val_phase_of_ne_zero hz, val_zero, div_eq_zero_iff, Complex.ofReal_eq_zero, norm_eq_zero]
    at hv
  exact hz (hv.elim id id)

/-- `PhaseHyper.phase` commutes with complex multiplication. -/
theorem phase_mul (z w : ℂ) : phase (z * w) = phase z * phase w := by
  by_cases hz : z = 0; · simp [hz]
  by_cases hw : w = 0; · simp [hw]
  ext; rw [val_phase_of_ne_zero (mul_ne_zero hz hw), val_mul, val_phase_of_ne_zero hz,
    val_phase_of_ne_zero hw, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

/-- Positive real scaling leaves `PhaseHyper.phase` invariant. -/
theorem phase_smul_pos {r : ℝ} {z : ℂ} (hr : 0 < r) : phase (r • z) = phase z := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr1 : phase (r : ℂ) = 1 := PhaseHyper.ext <| by
    rw [val_phase_of_ne_zero hr0, val_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_self hr0]
  rw [Complex.real_smul, phase_mul, hr1, one_mul]

/-- Multiplicative subgroup `ℝ_{>0} ≤ ℂˣ` of positive real units in `ℂ`. -/
def posRealUnits : Subgroup ℂˣ where
  carrier := {u : ℂˣ | ∃ r : ℝ, 0 < r ∧ (u : ℂ) = r}
  mul_mem' := fun ⟨r₁, hr₁, hu⟩ ⟨r₂, hr₂, hv⟩ ↦
    ⟨r₁ * r₂, mul_pos hr₁ hr₂, by rw [Units.val_mul, hu, hv, Complex.ofReal_mul]⟩
  one_mem' := ⟨1, zero_lt_one, by simp⟩
  inv_mem' := fun ⟨r, hr, hu⟩ ↦
    ⟨r⁻¹, inv_pos.mpr hr, by rw [Units.val_inv_eq_inv_val, hu, Complex.ofReal_inv]⟩

/-- Membership characterization of the positive real unit subgroup `ℝ_{>0} ≤ ℂˣ`. -/
theorem mem_posRealUnits_iff {u : ℂˣ} :
    u ∈ posRealUnits ↔ ∃ r : ℝ, 0 < r ∧ (u : ℂ) = r := by rfl

private noncomputable def unitOfPos {r : ℝ} (hr : 0 < r) : ℂˣ :=
  Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')

private lemma unitOfPos_mem {r : ℝ} (hr : 0 < r) : unitOfPos hr ∈ posRealUnits := ⟨r, hr, rfl⟩

/-- Canonical bijection between `PhaseHyper` and Krasner's quotient `ℂ / ℝ_{>0}`. -/
noncomputable def equivKrasnerQuotient : PhaseHyper ≃ KrasnerQuotient posRealUnits where
  toFun u := KrasnerQuotient.mk posRealUnits u.val
  invFun := Quotient.lift phase fun z w ⟨_, ⟨r, hr, hru⟩, hw⟩ ↦ by
    rw [hw, hru, mul_comm, ← Complex.real_smul, phase_smul_pos hr]
  left_inv := phase_val
  right_inv := KrasnerQuotient.ind fun z ↦ by
    change KrasnerQuotient.mk posRealUnits (phase z).val = KrasnerQuotient.mk posRealUnits z
    by_cases hz : z = 0; · simp [hz]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine KrasnerQuotient.mk_eq_mk_iff.mpr ⟨unitOfPos hn, unitOfPos_mem hn, ?_⟩
    change z = (phase z).val * (‖z‖ : ℂ)
    rw [val_phase_of_ne_zero hz, div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hn.ne')]

@[simp, grind =] theorem equivKrasnerQuotient_apply (u : PhaseHyper) :
    equivKrasnerQuotient u = KrasnerQuotient.mk posRealUnits u.val := by rfl

@[simp, grind =] theorem equivKrasnerQuotient_symm_mk (z : ℂ) :
    equivKrasnerQuotient.symm (KrasnerQuotient.mk posRealUnits z) = phase z := by rfl

private lemma mk_phase_val (w : ℂ) :
    KrasnerQuotient.mk posRealUnits (phase w).val = KrasnerQuotient.mk posRealUnits w :=
  equivKrasnerQuotient.apply_symm_apply (KrasnerQuotient.mk posRealUnits w)

/-- Positive-ray hyperaddition on `PhaseHyper`. -/
instance instHyperAdd : HyperAdd PhaseHyper where
  hadd u v := {w | ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), w = phase (r₁ • u.val + r₂ • v.val)}

/-- Membership characterization of positive-ray hyperaddition on `PhaseHyper`. -/
theorem mem_hadd_iff {u v w : PhaseHyper} :
    w ∈ HyperAdd.hadd u v ↔
      ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), w = phase (r₁ • u.val + r₂ • v.val) := by rfl

/-- Canonical Krasner hyperfield isomorphism `PhaseHyper ≃ KrasnerQuotient posRealUnits`. -/
noncomputable def krasnerEquivQuotient :
    KrasnerEquiv PhaseHyper (KrasnerQuotient posRealUnits) where
  toEquiv := equivKrasnerQuotient
  map_zero' := by rfl
  image_hadd' u v := by
    change ⇑equivKrasnerQuotient '' HyperAdd.hadd u v =
      HyperAdd.hadd (equivKrasnerQuotient u) (equivKrasnerQuotient v)
    ext q; refine KrasnerQuotient.ind (fun z ↦ ?_) q
    simp only [Set.mem_image, equivKrasnerQuotient_apply, KrasnerQuotient.mem_hadd_mk_iff,
      mem_hadd_iff]; constructor
    · rintro ⟨_, ⟨r₁, hr₁, r₂, hr₂, rfl⟩, hmk⟩
      rcases KrasnerQuotient.mk_eq_mk_iff.mp (mk_phase_val _ ▸ hmk) with ⟨t, ⟨s, hs, ht⟩, rfl⟩
      refine ⟨unitOfPos (mul_pos hr₁ hs), unitOfPos_mem (mul_pos hr₁ hs),
        unitOfPos (mul_pos hr₂ hs), unitOfPos_mem (mul_pos hr₂ hs), ?_⟩
      change (r₁ • u.val + r₂ • v.val) * t = u.val * ↑(r₁ * s) + v.val * ↑(r₂ * s)
      rw [ht]; simp [Complex.real_smul]; ring
    · rintro ⟨a, ⟨r₁, hr₁, ha⟩, b, ⟨r₂, hr₂, hb⟩, rfl⟩
      refine ⟨phase (r₁ • u.val + r₂ • v.val), ⟨r₁, hr₁, r₂, hr₂, rfl⟩, ?_⟩
      rw [mk_phase_val, ha, hb]; congr 1; simp [Complex.real_smul, mul_comm]
  map_mul' u v := (KrasnerQuotient.mk_mul posRealUnits u.val v.val).symm

@[simp, grind =] theorem krasnerEquivQuotient_apply (u : PhaseHyper) :
    krasnerEquivQuotient u = KrasnerQuotient.mk posRealUnits u.val := by rfl

@[simp, grind =] theorem krasnerEquivQuotient_symm_mk (z : ℂ) :
    krasnerEquivQuotient.symm (KrasnerQuotient.mk posRealUnits z) = phase z := by rfl

private lemma eq_of_image_krasner {A B : Set PhaseHyper}
    (h : ⇑krasnerEquivQuotient '' A = ⇑krasnerEquivQuotient '' B) : A = B := by
  have hinj : Function.Injective krasnerEquivQuotient := EquivLike.injective krasnerEquivQuotient
  rw [← Set.preimage_image_eq A hinj, ← Set.preimage_image_eq B hinj, h]

private lemma phase_mul_hadd (x y z : PhaseHyper) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  apply eq_of_image_krasner; rw [krasnerEquivQuotient.image_hadd, Set.image_image]
  simp_rw [krasnerEquivQuotient.map_mul]
  rw [← Set.image_image, krasnerEquivQuotient.image_hadd, NonUnitalKrasnerHyperring.mul_hadd]

/-- Krasner hyperfield structure on `PhaseHyper`, via `KrasnerQuotient posRealUnits`. -/
noncomputable instance instKrasnerHyperfield : KrasnerHyperfield PhaseHyper where
  hadd_nonempty u v := ⟨phase (u.val + v.val), ⟨1, zero_lt_one, 1, zero_lt_one, by simp⟩⟩
  hadd_assoc a b c := by
    apply eq_of_image_krasner; rw [← haddSet_singleton_right, ← haddSet_singleton_left,
      ← krasnerEquivQuotient.coe_toKrasnerHom, krasnerEquivQuotient.toKrasnerHom.image_haddSet,
      krasnerEquivQuotient.toKrasnerHom.image_haddSet, krasnerEquivQuotient.coe_toKrasnerHom,
      Set.image_singleton, Set.image_singleton, krasnerEquivQuotient.image_hadd,
      krasnerEquivQuotient.image_hadd, haddSet_singleton_right, haddSet_singleton_left,
      Polygroup.hadd_assoc]
  zero_hadd x := by exact eq_of_image_krasner (by rw [krasnerEquivQuotient.image_hadd,
    krasnerEquivQuotient.map_zero, Polygroup.zero_hadd, Set.image_singleton])
  hadd_zero x := by exact eq_of_image_krasner (by rw [krasnerEquivQuotient.image_hadd,
    krasnerEquivQuotient.map_zero, Polygroup.hadd_zero, Set.image_singleton])
  mem_hadd_rev {x y z} hz := by
    let e := krasnerEquivQuotient
    have he_neg : ∀ a : PhaseHyper, e (-a) = -e a := fun _ ↦ rfl
    have hz' : e z ∈ HyperAdd.hadd (e x) (e y) := e.image_hadd x y ▸ ⟨z, hz, rfl⟩
    rcases Polygroup.mem_hadd_rev hz' with ⟨h1, h2⟩; rw [← he_neg, ← e.image_hadd] at h1 h2
    rcases h1 with ⟨a, ha, hax⟩; rcases h2 with ⟨b, hb, hby⟩
    cases EquivLike.injective e hax; cases EquivLike.injective e hby; exact ⟨ha, hb⟩
  hadd_comm x y := by exact eq_of_image_krasner (by rw [krasnerEquivQuotient.image_hadd,
    krasnerEquivQuotient.image_hadd, AddCanonicalHypergroup.hadd_comm])
  mul_hadd x y z := by exact phase_mul_hadd x y z
  hadd_mul x y z := by simp_rw [mul_comm _ z]; exact phase_mul_hadd z x y

private lemma phase_pos_smul_of_ne_zero {u : PhaseHyper} (hu : u ≠ 0) {c : ℝ} (hc : 0 < c) :
    phase (c • u.val) = u := PhaseHyper.ext <| by
  rw [val_phase_of_ne_zero (smul_ne_zero hc.ne' (mt val_eq_zero_iff.mp hu)), norm_smul,
    Real.norm_of_nonneg hc.le, norm_val_eq_one hu, mul_one, Complex.real_smul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne')]

/-- Diagonal idempotence `u + u = {u}` for nonzero elements of `PhaseHyper`. -/
theorem hadd_self_of_ne_zero {u : PhaseHyper} (hu : u ≠ 0) : HyperAdd.hadd u u = {u} := by
  ext w; rw [mem_hadd_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨r₁, hr₁, r₂, hr₂, rfl⟩; rw [← add_smul, phase_pos_smul_of_ne_zero hu (add_pos hr₁ hr₂)]
  · rintro rfl; exact ⟨1, zero_lt_one, 1, zero_lt_one,
      by rw [← add_smul, phase_pos_smul_of_ne_zero hu (by norm_num)]⟩

/-- Diagonal idempotence `u + u = {u}` for every element of `PhaseHyper`. -/
theorem hadd_self (u : PhaseHyper) : HyperAdd.hadd u u = {u} := by
  by_cases hu : u = 0; · exact hu ▸ Polygroup.zero_hadd 0
  exact hadd_self_of_ne_zero hu

/-- Opposite-phase sum `u + (-u) = {0, u, -u}` for every nonzero `u : PhaseHyper`. -/
theorem hadd_neg_self_of_ne_zero {u : PhaseHyper} (hu : u ≠ 0) :
    HyperAdd.hadd u (-u) = {0, u, -u} := by
  have hnu : -u ≠ 0 := fun h ↦ hu (PhaseHyper.ext (neg_eq_zero.mp (congrArg val h)))
  have hd : ∀ r₁ r₂ : ℝ, r₁ • u.val + r₂ • (-u).val = (r₁ - r₂) • u.val := fun _ _ ↦ by
    simp [Complex.real_smul]; ring
  ext w; rw [mem_hadd_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r₁, -, r₂, -, rfl⟩; rw [hd]; rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · right; right; rw [show (r₁ - r₂) • u.val = (r₂ - r₁) • (-u).val by
        simp [Complex.real_smul]; ring, phase_pos_smul_of_ne_zero hnu (sub_pos.mpr hlt)]
    · left; simp
    · right; left; exact phase_pos_smul_of_ne_zero hu (sub_pos.mpr hgt)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, by simp⟩
    · exact ⟨2, by norm_num, 1, zero_lt_one,
        by rw [hd, phase_pos_smul_of_ne_zero hu (by norm_num)]⟩
    · exact ⟨1, zero_lt_one, 2, by norm_num, by rw [hd, show (1 - 2 : ℝ) • u.val =
        (1 : ℝ) • (-u).val by simp [Complex.real_smul]; ring,
        phase_pos_smul_of_ne_zero hnu zero_lt_one]⟩

/-- Open minor-arc membership `ofAngle θ ∈ ofAngle θ₁ + ofAngle θ₂` for `θ₁ < θ < θ₂ < θ₁ + π`. -/
theorem ofAngle_mem_hadd_ofAngle_of_lt {θ₁ θ θ₂ : ℝ} (h₁ : θ₁ < θ) (h₂ : θ < θ₂)
    (hπ : θ₂ < θ₁ + Real.pi) : ofAngle θ ∈ HyperAdd.hadd (ofAngle θ₁) (ofAngle θ₂) := by
  have hs : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine mem_hadd_iff.mpr ⟨Real.sin (θ₂ - θ),
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₂) (by linarith), Real.sin (θ - θ₁),
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₁) (by linarith), ?_⟩
  have htrig : Real.sin (θ₂ - θ) • (ofAngle θ₁).val + Real.sin (θ - θ₁) • (ofAngle θ₂).val =
      Real.sin (θ₂ - θ₁) • (ofAngle θ).val := by
    simp only [val_ofAngle, Complex.real_smul, Complex.exp_mul_I, Real.sin_sub]; push_cast; ring
  rw [htrig, phase_smul_pos hs, phase_val]

/-- Surjective unital hyperfield homomorphism `DiscreteHyper ℂ → PhaseHyper` given by `phase`. -/
noncomputable def ofComplex : HyperringHom (DiscreteHyper ℂ) PhaseHyper where
  toFun x := phase x.val
  map_zero' := phase_zero; map_one' := phase_one; map_mul' x y := phase_mul x.val y.val
  image_hadd_subset' := by
    rintro ⟨z⟩ ⟨w⟩ _ ⟨_, rfl, rfl⟩
    have himg : krasnerEquivQuotient.symm (KrasnerQuotient.mk posRealUnits (z + w)) ∈
        krasnerEquivQuotient.symm '' HyperAdd.hadd (KrasnerQuotient.mk posRealUnits z)
          (KrasnerQuotient.mk posRealUnits w) :=
      ⟨_, KrasnerQuotient.mk_add_mem_hadd posRealUnits z w, rfl⟩
    rwa [krasnerEquivQuotient.symm.image_hadd, krasnerEquivQuotient_symm_mk,
      krasnerEquivQuotient_symm_mk, krasnerEquivQuotient_symm_mk] at himg

@[simp, grind =] theorem ofComplex_apply (x : DiscreteHyper ℂ) :
    ofComplex x = phase x.val := by rfl

/-- `PhaseHyper.ofComplex` is surjective. -/
theorem ofComplex_surjective : Function.Surjective ofComplex := fun u ↦ ⟨⟨u.val⟩, phase_val u⟩

/-- The complex phase hyperfield `PhaseHyper` is not doubly distributive. -/
theorem not_isDoublyDistributive : ¬ CommKrasnerHyperring.IsDoublyDistributive PhaseHyper := by
  intro hdd
  have hne : ∀ c : ℂ, c.im ≠ 0 → phase c ≠ -1 := fun c hc h ↦ by
    have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
    have hv := congrArg (Complex.im ∘ val) h
    simp [val_phase_of_ne_zero hc0, div_eq_zero_iff] at hv; exact hc (hv.resolve_right hc0)
  let a : DiscreteHyper ℂ := ⟨-1 + Complex.I⟩; let b : DiscreteHyper ℂ := ⟨-1 - Complex.I⟩
  have hab : ofComplex (a * b) = 1 := by
    have hmul : a.val * b.val = (2 : ℝ) • (1 : ℂ) := by
      apply Complex.ext <;> simp [a, b, Complex.real_smul]; norm_num
    change phase (a.val * b.val) = 1
    rw [hmul, phase_smul_pos (by norm_num : (0 : ℝ) < 2), phase_one]
  have hu₁ : ofComplex ⟨-Complex.I⟩ ∈ HyperAdd.hadd (1 * 1) (1 * ofComplex b) := by
    rw [one_mul, one_mul, ← ofComplex.map_one]
    exact ofComplex.mem_hadd_map (x := 1) (y := b) (DiscreteHyper.ext (by simp [b]; ring))
  have hu₂ : ofComplex ⟨Complex.I⟩ ∈ HyperAdd.hadd (ofComplex a * 1) (ofComplex a * ofComplex b) :=
    by rw [mul_one, ← ofComplex.map_mul, hab, ← ofComplex.map_one]
       exact ofComplex.mem_hadd_map (x := a) (y := 1) (DiscreteHyper.ext (by simp [a]))
  have h0mem : (0 : PhaseHyper) ∈ haddSet (HyperAdd.hadd (1 * 1) (1 * ofComplex b))
      (HyperAdd.hadd (ofComplex a * 1) (ofComplex a * ofComplex b)) :=
    mem_haddSet_iff.mpr ⟨_, hu₁, _, hu₂,
      (ofComplex.map_neg ⟨Complex.I⟩) ▸ Polygroup.zero_mem_neg_hadd _⟩
  exact zero_notMem_image2_mul_hadd (hne _ (by simp [a])) (hne _ (by simp [b]))
    ((CommKrasnerHyperring.isDoublyDistributive_iff.mp hdd 1 (ofComplex a) 1 (ofComplex b)).symm ▸
      h0mem)

end PhaseHyper

/-! ### Section 2: Viro's Tropical Complex Hyperfield `TropComplex` (`𝕋ℂ`) -/

/-- Viro's tropical complex hyperfield `𝕋ℂ` on `ℂ`. -/
@[ext] structure TropComplex : Type where
  /-- Underlying complex number of an element of `TropComplex`. -/
  val : ℂ

namespace TropComplex

/-- Canonical carrier bijection `ℂ ≃ TropComplex`. -/
def equiv : ℂ ≃ TropComplex := ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (z : ℂ) : equiv z = ⟨z⟩ := by rfl

@[simp, grind =] theorem equiv_symm_apply (z : TropComplex) : equiv.symm z = z.val := by rfl

/-- Scalar zero `0` in `TropComplex`. -/
instance instZero : Zero TropComplex := ⟨⟨0⟩⟩

/-- Multiplicative identity `1` in `TropComplex`. -/
instance instOne : One TropComplex := ⟨⟨1⟩⟩

/-- Unary negation in `TropComplex`. -/
instance instNeg : Neg TropComplex := ⟨fun z ↦ ⟨-z.val⟩⟩

/-- Complex multiplication on `TropComplex`. -/
instance instMul : Mul TropComplex := ⟨fun z w ↦ ⟨z.val * w.val⟩⟩

/-- Multiplicative inversion on `TropComplex` with `0⁻¹ = 0`. -/
noncomputable instance instInv : Inv TropComplex := ⟨fun z ↦ ⟨z.val⁻¹⟩⟩

/-- Division on `TropComplex`. -/
noncomputable instance instDiv : Div TropComplex := ⟨fun z w ↦ ⟨z.val / w.val⟩⟩

@[simp, grind =] theorem val_zero : (0 : TropComplex).val = 0 := by rfl

@[simp, grind =] theorem val_one : (1 : TropComplex).val = 1 := by rfl

@[simp, grind =] theorem val_neg (z : TropComplex) : (-z).val = -z.val := by rfl

@[simp, grind =] theorem val_mul (z w : TropComplex) : (z * w).val = z.val * w.val := by rfl

@[simp, grind =] theorem val_inv (z : TropComplex) : z⁻¹.val = z.val⁻¹ := by rfl

@[simp, grind =] theorem val_div (z w : TropComplex) : (z / w).val = z.val / w.val := by rfl

@[simp, grind =] theorem val_eq_zero_iff {z : TropComplex} : z.val = 0 ↔ z = 0 :=
  ⟨fun h ↦ TropComplex.ext h, fun h ↦ h ▸ rfl⟩

/-- Commutative group-with-zero structure on `TropComplex`. -/
noncomputable instance instCommGroupWithZero : CommGroupWithZero TropComplex where
  mul_assoc a b c := TropComplex.ext (mul_assoc a.val b.val c.val)
  one_mul a := TropComplex.ext (one_mul a.val)
  mul_one a := TropComplex.ext (mul_one a.val)
  zero_mul a := TropComplex.ext (zero_mul a.val)
  mul_zero a := TropComplex.ext (mul_zero a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := TropComplex.ext (pow_zero a.val)
  npow_succ n a := TropComplex.ext (pow_succ a.val n)
  mul_comm a b := TropComplex.ext (mul_comm a.val b.val)
  div_eq_mul_inv a b := TropComplex.ext (div_eq_mul_inv a.val b.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩
  inv_zero := TropComplex.ext inv_zero
  mul_inv_cancel _ ha := TropComplex.ext (mul_inv_cancel₀ (mt val_eq_zero_iff.mp ha))

@[simp, grind =] theorem val_pow (z : TropComplex) (n : ℕ) : (z ^ n).val = z.val ^ n := by rfl

/-- Euclidean complex modulus on `TropComplex`. -/
noncomputable def norm (z : TropComplex) : ℝ := ‖z.val‖

lemma norm_def (z : TropComplex) : norm z = ‖z.val‖ := by rfl

@[simp, grind =] theorem norm_zero : norm 0 = 0 := by simp [norm_def]

@[simp, grind =] theorem norm_one : norm 1 = 1 := by simp [norm_def]

@[simp, grind =] theorem norm_neg (z : TropComplex) : norm (-z) = norm z := by simp [norm_def]

@[simp, grind =] theorem norm_mul (z w : TropComplex) : norm (z * w) = norm z * norm w := by
  simp [norm_def]

@[simp, grind =] theorem norm_inv (z : TropComplex) : norm z⁻¹ = (norm z)⁻¹ := by simp [norm_def]

@[simp, grind =] theorem norm_pow (z : TropComplex) (n : ℕ) : norm (z ^ n) = norm z ^ n := by
  simp [norm_def]

@[simp] theorem norm_nonneg (z : TropComplex) : 0 ≤ norm z := _root_.norm_nonneg z.val

@[simp, grind =] theorem norm_eq_zero_iff {z : TropComplex} : norm z = 0 ↔ z = 0 := by
  rw [norm_def, _root_.norm_eq_zero, val_eq_zero_iff]

/-- `Norm` instance on `TropComplex` given by `TropComplex.norm`. -/
noncomputable instance instNorm : Norm TropComplex where
  norm := TropComplex.norm

@[simp, grind =] theorem norm_eq (z : TropComplex) : ‖z‖ = norm z := by rfl

/-- Viro's tropical complex hyperaddition on `TropComplex`. -/
noncomputable instance instHyperAdd : HyperAdd TropComplex where
  hadd z w := by
    classical
    exact if w = -z then {u : TropComplex | ‖u.val‖ ≤ ‖z.val‖}
      else if ‖w.val‖ < ‖z.val‖ then {z} else if ‖z.val‖ < ‖w.val‖ then {w}
      else {u : TropComplex |
        ‖u.val‖ = ‖z.val‖ ∧ ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), u.val = α • z.val + β • w.val}

/-- Opposite-pair hyperaddition `z + (-z)` in `TropComplex` is `{u | ‖u‖ ≤ ‖z‖}`. -/
theorem hadd_neg_self (z : TropComplex) :
    HyperAdd.hadd z (-z) = {u : TropComplex | ‖u.val‖ ≤ ‖z.val‖} := by
  classical
  change (if (-z) = -z then _ else _) = _; simp

/-- Strict left dominance `‖w‖ < ‖z‖` yields `z + w = {z}` in `TropComplex`. -/
theorem hadd_of_norm_gt {z w : TropComplex} (h : ‖w.val‖ < ‖z.val‖) : HyperAdd.hadd z w = {z} := by
  classical
  have hne : w ≠ -z := fun hw ↦ by simp [hw] at h
  change (if w = -z then _ else if ‖w.val‖ < ‖z.val‖ then _ else _) = _; simp [hne, h]

/-- Strict right dominance `‖z‖ < ‖w‖` yields `z + w = {w}` in `TropComplex`. -/
theorem hadd_of_norm_lt {z w : TropComplex} (h : ‖z.val‖ < ‖w.val‖) : HyperAdd.hadd z w = {w} := by
  classical
  have hne : w ≠ -z := fun hw ↦ by simp [hw] at h
  change (if w = -z then _ else if ‖w.val‖ < ‖z.val‖ then _ else if ‖z.val‖ < ‖w.val‖ then _
    else _) = _; simp [hne, not_lt_of_gt h, h]

/-- Equal-norm non-opposite hyperaddition in `TropComplex` is the closed arc of radius `‖z‖`. -/
theorem hadd_of_norm_eq {z w : TropComplex} (hn : ‖z.val‖ = ‖w.val‖) (hne : w ≠ -z) :
    HyperAdd.hadd z w = {u : TropComplex |
      ‖u.val‖ = ‖z.val‖ ∧ ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), u.val = α • z.val + β • w.val} := by
  classical
  change (if w = -z then _ else if ‖w.val‖ < ‖z.val‖ then _ else
    if ‖z.val‖ < ‖w.val‖ then _ else _) = _; simp [hne, hn]

/-- Diagonal idempotence `z + z = {z}` in `TropComplex`. -/
theorem hadd_self (z : TropComplex) : HyperAdd.hadd z z = {z} := by
  by_cases hz : z = 0
  · subst hz; simpa [show -(0 : TropComplex) = 0 by ext; simp, val_eq_zero_iff] using
      hadd_neg_self 0
  · have hne : z ≠ -z := fun h ↦
      hz (val_eq_zero_iff.mp (CharZero.eq_neg_self_iff.mp (congrArg val h)))
    rw [hadd_of_norm_eq rfl hne]; ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu, α, hα, β, hβ, huv⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, 1, zero_le_one, 0, le_rfl, by simp⟩⟩
    rw [← add_smul] at huv; rw [huv, norm_smul, Real.norm_of_nonneg (add_nonneg hα hβ)] at hu
    exact TropComplex.ext (by rw [huv, mul_right_cancel₀
      (norm_ne_zero_iff.mpr (mt val_eq_zero_iff.mp hz)) (hu.trans (one_mul _).symm), one_smul])

/-- Left endpoint membership `z ∈ z + w` whenever `‖z‖ = ‖w‖` in `TropComplex`. -/
theorem left_mem_hadd_of_norm_eq {z w : TropComplex} (hn : ‖z.val‖ = ‖w.val‖) :
    z ∈ HyperAdd.hadd z w := by
  by_cases hne : w = -z; · subst hne; rw [hadd_neg_self]; exact Set.mem_ofPred_eq.mpr le_rfl
  rw [hadd_of_norm_eq hn hne]; exact ⟨rfl, 1, zero_le_one, 0, le_rfl, by simp⟩

/-- Right endpoint membership `w ∈ z + w` whenever `‖z‖ = ‖w‖` in `TropComplex`. -/
theorem right_mem_hadd_of_norm_eq {z w : TropComplex} (hn : ‖z.val‖ = ‖w.val‖) :
    w ∈ HyperAdd.hadd z w := by
  by_cases hne : w = -z; · subst hne; rw [hadd_neg_self]; simp
  rw [hadd_of_norm_eq hn hne]; exact ⟨hn.symm, 0, le_rfl, 1, zero_le_one, by simp⟩

/-- Ultrametric modulus bound `‖u‖ ≤ max ‖z‖ ‖w‖` for all `u ∈ z + w` in `TropComplex`. -/
theorem norm_le_max_of_mem_hadd {u z w : TropComplex} (hu : u ∈ HyperAdd.hadd z w) :
    ‖u.val‖ ≤ max ‖z.val‖ ‖w.val‖ := by
  by_cases hne : w = -z; · subst hne; exact (hadd_neg_self z ▸ hu).trans (le_max_left _ _)
  rcases lt_trichotomy ‖z.val‖ ‖w.val‖ with hlt | heq | hgt
  · rw [hadd_of_norm_lt hlt, Set.mem_singleton_iff] at hu; exact hu ▸ le_max_right _ _
  · exact ((hadd_of_norm_eq heq hne ▸ hu).1.le).trans (le_max_left _ _)
  · rw [hadd_of_norm_gt hgt, Set.mem_singleton_iff] at hu; exact hu ▸ le_max_left _ _

/-! ### Section 3: Symmetric Convex-Weight Characterizations and `KrasnerHyperfield TropComplex` -/

private lemma eq_zero_of_norm_le_zero {a : TropComplex} (h : ‖a.val‖ ≤ 0) : a = 0 :=
  val_eq_zero_iff.mp (_root_.norm_eq_zero.mp (le_antisymm h (_root_.norm_nonneg _)))

private def ZeroSum3At (R : ℝ) (a b c : ℂ) : Prop :=
  0 ≤ R ∧ ‖a‖ ≤ R ∧ ‖b‖ ≤ R ∧ ‖c‖ ≤ R ∧ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 < α + β + γ ∧
    (α ≠ 0 → ‖a‖ = R) ∧ (β ≠ 0 → ‖b‖ = R) ∧ (γ ≠ 0 → ‖c‖ = R) ∧ α • a + β • b + γ • c = 0

private def ZeroSumMax3 (a b c : ℂ) : Prop := ∃ R, ZeroSum3At R a b c

private lemma not_single_pos_eq_zero {x : ℂ} {R α : ℝ} (hR : 0 < R) (hα : α ≠ 0)
    (hx : ‖x‖ = R) (h0 : α • x = 0) : False :=
  hR.ne' (hx.symm.trans (_root_.norm_eq_zero.mpr ((smul_eq_zero.mp h0).resolve_left hα)))

private lemma eq_neg_of_pos_comb_eq_zero {x y : ℂ} {R α β : ℝ} (hR : 0 < R)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hne : α ≠ 0 ∨ β ≠ 0) (hx : α ≠ 0 → ‖x‖ = R)
    (hy : β ≠ 0 → ‖y‖ = R) (hsum : α • x + β • y = 0) : y = -x ∧ α = β := by
  have hα0 : α ≠ 0 := fun h0 ↦ hne.elim (fun h ↦ h h0) fun h ↦
    not_single_pos_eq_zero hR h (hy h) (by simpa [h0] using hsum)
  have hβ0 : β ≠ 0 := fun h0 ↦
    not_single_pos_eq_zero hR hα0 (hx hα0) (by simpa [h0] using hsum)
  have hnorm := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hsum ▸ (neg_smul β y).symm)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, _root_.norm_neg, Real.norm_of_nonneg hβ,
    hx hα0, hy hβ0] at hnorm
  have hαβ : α = β := mul_right_cancel₀ hR.ne' hnorm
  subst hαβ; rw [← smul_add, smul_eq_zero] at hsum
  exact ⟨eq_neg_of_add_eq_zero_right (hsum.resolve_left hα0), rfl⟩

private lemma zeroSumMax3_symm {a b c : ℂ} : ZeroSumMax3 a b c → ZeroSumMax3 b a c :=
  fun ⟨R, hR, haR, hbR, hcR, α, β, γ, hα, hβ, hγ, hp, ha, hb, hc, hs⟩ ↦
    ⟨R, hR, hbR, haR, hcR, β, α, γ, hβ, hα, hγ, by linarith, hb, ha, hc,
      by rw [add_comm (β • b), hs]⟩

private lemma zeroSumMax3_comm {a b c : ℂ} : ZeroSumMax3 a b c ↔ ZeroSumMax3 b a c :=
  ⟨zeroSumMax3_symm, zeroSumMax3_symm⟩

private lemma zeroSumMax3_rot {a b c : ℂ} : ZeroSumMax3 a b c → ZeroSumMax3 b c a :=
  fun ⟨R, hR, haR, hbR, hcR, α, β, γ, hα, hβ, hγ, hp, ha, hb, hc, hs⟩ ↦
    ⟨R, hR, hbR, hcR, haR, β, γ, α, hβ, hγ, hα, by linarith, hb, hc, ha, by rw [← hs]; abel⟩

private lemma neg_mem_hadd_iff_zeroSumMax3 {a b c : TropComplex} :
    -c ∈ HyperAdd.hadd a b ↔ ZeroSumMax3 a.val b.val c.val := by
  have hlt_case : ∀ {x y : TropComplex}, ‖x.val‖ < ‖y.val‖ →
      (-c ∈ HyperAdd.hadd x y ↔ ZeroSumMax3 x.val y.val c.val) := fun {x y} hlt ↦ by
    rw [hadd_of_norm_lt hlt, Set.mem_singleton_iff]
    refine ⟨fun hc ↦ ?_, fun ⟨R, _, _, hyR, _, α, β, γ, _, hβ, hγ, hp, hx, hy, hc, hs⟩ ↦ ?_⟩
    · have hcb : c.val = -y.val := neg_eq_iff_eq_neg.mp (congrArg val hc)
      exact ⟨‖y.val‖, _root_.norm_nonneg _, hlt.le, le_rfl, by simp [hcb], 0, 1, 1, le_rfl,
        zero_le_one, zero_le_one, by norm_num, fun h ↦ absurd rfl h, fun _ ↦ rfl,
        fun _ ↦ by simp [hcb], by simp [hcb]⟩
    · have hRpos : 0 < R := (_root_.norm_nonneg x.val).trans_lt (hlt.trans_le hyR)
      have hα0 : α = 0 := by
        by_contra h0; exact lt_irrefl R (((hx h0).symm.trans_lt hlt).trans_le hyR)
      have hbc : β ≠ 0 ∨ γ ≠ 0 := by by_contra! h0; linarith [h0.1, h0.2]
      exact TropComplex.ext (by simp [(eq_neg_of_pos_comb_eq_zero hRpos hβ hγ hbc hy hc
        (by simpa [hα0] using hs)).1])
  rcases lt_trichotomy ‖a.val‖ ‖b.val‖ with hlt | heq | hgt
  · exact hlt_case hlt
  · by_cases hba : b = -a
    · subst hba; rw [hadd_neg_self, Set.mem_ofPred_eq]
      refine ⟨fun hc ↦ ⟨‖a.val‖, _root_.norm_nonneg _, le_rfl, by simp, by simpa using hc,
        1, 1, 0, zero_le_one, zero_le_one, le_rfl, by norm_num, fun _ ↦ rfl, fun _ ↦ by simp,
        fun h ↦ absurd rfl h, by simp⟩,
        fun ⟨R, hR, haR, _, hcR, α, β, γ, _, _, _, hp, ha, hb, hc, hs⟩ ↦ ?_⟩
      rcases hR.eq_or_lt with rfl | hRpos
      · rw [eq_zero_of_norm_le_zero haR, eq_zero_of_norm_le_zero hcR]; simp
      · have hab : α ≠ 0 ∨ β ≠ 0 := by
          by_contra! h0; have hγ0 : γ ≠ 0 := by linarith [h0.1, h0.2]
          exact not_single_pos_eq_zero hRpos hγ0 (hc hγ0) (by simpa [h0.1, h0.2] using hs)
        rw [val_neg, _root_.norm_neg]
        exact hab.elim (fun h ↦ hcR.trans (ha h).symm.le)
          (fun h ↦ hcR.trans ((_root_.norm_neg a.val ▸ hb h).symm.le))
    · rw [hadd_of_norm_eq heq hba]; constructor
      · rintro ⟨hcn, α₀, hα₀, β₀, hβ₀, hc'⟩
        have hcn' : ‖c.val‖ = ‖a.val‖ := _root_.norm_neg c.val ▸ hcn
        exact ⟨‖a.val‖, _root_.norm_nonneg _, le_rfl, heq.symm.le, hcn'.le, α₀, β₀, 1,
          hα₀, hβ₀, zero_le_one, by positivity, fun _ ↦ rfl, fun _ ↦ heq.symm, fun _ ↦ hcn',
          by rw [one_smul, ← hc', val_neg, neg_add_cancel]⟩
      · rintro ⟨R, hR, haR, hbR, _, α, β, γ, hα, hβ, hγ, hp, ha, hb, hc, hs⟩
        rcases hR.eq_or_lt with rfl | hRpos
        · exact absurd (by rw [eq_zero_of_norm_le_zero haR, eq_zero_of_norm_le_zero hbR]
                           ext; simp) hba
        · have hab : α ≠ 0 ∨ β ≠ 0 := by
            by_contra! h0; have hγ0 : γ ≠ 0 := by linarith [h0.1, h0.2]
            exact not_single_pos_eq_zero hRpos hγ0 (hc hγ0) (by simpa [h0.1, h0.2] using hs)
          have hγ0 : γ ≠ 0 := fun h0 ↦ hba <| TropComplex.ext
            (eq_neg_of_pos_comb_eq_zero hRpos hα hβ hab ha hb (by simpa [h0] using hs)).1
          refine ⟨by rw [val_neg, _root_.norm_neg, hc hγ0, hab.elim ha fun h ↦ heq.trans (hb h)],
            α / γ, div_nonneg hα hγ, β / γ, div_nonneg hβ hγ, ?_⟩
          have hc_eq : γ • (-c.val) = α • a.val + β • b.val := by
            rw [smul_neg]; exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm, hs])
          calc (-c).val = γ⁻¹ • (γ • (-c.val)) := by rw [val_neg, inv_smul_smul₀ hγ0]
            _ = (α / γ) • a.val + (β / γ) • b.val := by
              rw [hc_eq, smul_add, smul_smul, smul_smul]; simp [div_eq_inv_mul]
  · rw [hadd_of_norm_gt hgt, ← hadd_of_norm_lt hgt, hlt_case hgt, zeroSumMax3_comm]

private lemma mem_hadd_iff_zeroSumMax3_neg {a b u : TropComplex} :
    u ∈ HyperAdd.hadd a b ↔ ZeroSumMax3 a.val b.val (-u.val) := by
  conv_lhs => rw [← show -(-u) = u by ext; simp]
  exact neg_mem_hadd_iff_zeroSumMax3

private def ZeroSumMax4 (a b c d : ℂ) : Prop :=
  ∃ R α β γ δ : ℝ, 0 ≤ R ∧ ‖a‖ ≤ R ∧ ‖b‖ ≤ R ∧ ‖c‖ ≤ R ∧ ‖d‖ ≤ R ∧
    0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ 0 < α + β + γ + δ ∧
    (α ≠ 0 → ‖a‖ = R) ∧ (β ≠ 0 → ‖b‖ = R) ∧ (γ ≠ 0 → ‖c‖ = R) ∧ (δ ≠ 0 → ‖d‖ = R) ∧
    α • a + β • b + γ • c + δ • d = 0

private lemma zeroSumMax4_swap {a b c d : ℂ} : ZeroSumMax4 a b c d → ZeroSumMax4 c d a b :=
  fun ⟨R, α, β, γ, δ, hR, ha, hb, hc, hd, hα, hβ, hγ, hδ, hp, pa, pb, pc, pd, hs⟩ ↦
    ⟨R, γ, δ, α, β, hR, hc, hd, ha, hb, hγ, hδ, hα, hβ, by linarith, pc, pd, pa, pb,
      by rw [← hs]; abel⟩

private lemma hadd_nonempty_aux (z w : TropComplex) : (HyperAdd.hadd z w).Nonempty := by
  by_cases hne : w = -z; · subst hne; exact ⟨0, by rw [hadd_neg_self]; simp⟩
  rcases lt_trichotomy ‖z.val‖ ‖w.val‖ with hlt | heq | hgt
  · rw [hadd_of_norm_lt hlt]; exact ⟨w, rfl⟩
  · exact ⟨z, left_mem_hadd_of_norm_eq heq⟩
  · rw [hadd_of_norm_gt hgt]; exact ⟨z, rfl⟩

private lemma zeroSumMax4_of_le {R₁ R₂ : ℝ} {a b c d u : ℂ} (h₁ : ZeroSum3At R₁ a b (-u))
    (h₂ : ZeroSum3At R₂ c d u) (hle : R₂ ≤ R₁) : ZeroSumMax4 a b c d := by
  have hleft : ∀ {R α β : ℝ}, 0 ≤ R → ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R → ‖d‖ ≤ R →
      0 ≤ α → 0 ≤ β → 0 < α + β → (α ≠ 0 → ‖a‖ = R) → (β ≠ 0 → ‖b‖ = R) →
      α • a + β • b = 0 → ZeroSumMax4 a b c d :=
    fun {R α β} hR haR hbR hcR hdR hα hβ hp ha hb hs ↦
      ⟨R, α, β, 0, 0, hR, haR, hbR, hcR, hdR, hα, hβ, le_rfl, le_rfl, by linarith, ha, hb,
        fun h ↦ absurd rfl h, fun h ↦ absurd rfl h, by simpa using hs⟩
  rcases h₁ with ⟨hR₁, haR₁, hbR₁, _, α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hp₁, ha₁, hb₁, hγu₁, heq₁⟩
  rcases h₂ with ⟨_, hcR₂, hdR₂, huR₂, α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hp₂, hc₂, hd₂, hγu₂, heq₂⟩
  by_cases h10 : γ₁ = 0
  · exact hleft hR₁ haR₁ hbR₁ (hcR₂.trans hle) (hdR₂.trans hle) hα₁ hβ₁ (by linarith) ha₁ hb₁
      (by simpa [h10] using heq₁)
  · have hReq : R₂ = R₁ :=
      le_antisymm hle (((_root_.norm_neg u).symm.trans (hγu₁ h10)).symm.le.trans huR₂)
    rcases hReq.symm with rfl; rcases hR₁.eq_or_lt with rfl | hRpos
    · have ha0 := _root_.norm_eq_zero.mp (le_antisymm haR₁ (_root_.norm_nonneg _))
      exact hleft le_rfl haR₁ hbR₁ hcR₂ hdR₂ zero_le_one le_rfl (by norm_num)
        (fun _ ↦ by simp [ha0]) (fun h ↦ absurd rfl h) (by simp [ha0])
    · have hαβ₂ : 0 < α₂ + β₂ := by
        by_contra! hh; have h20 : γ₂ ≠ 0 := by linarith
        exact not_single_pos_eq_zero hRpos h20 (hγu₂ h20)
          (by simpa [show α₂ = 0 by linarith, show β₂ = 0 by linarith] using heq₂)
      have hS : 0 < γ₂ * α₁ + γ₂ * β₁ + γ₁ * α₂ + γ₁ * β₂ :=
        (show γ₂ * α₁ + γ₂ * β₁ + γ₁ * α₂ + γ₁ * β₂ = γ₂ * (α₁ + β₁) + γ₁ * (α₂ + β₂) by ring) ▸
          add_pos_of_nonneg_of_pos (mul_nonneg hγ₂ (add_nonneg hα₁ hβ₁))
            (mul_pos (lt_of_le_of_ne hγ₁ (Ne.symm h10)) hαβ₂)
      refine ⟨R₁, γ₂ * α₁, γ₂ * β₁, γ₁ * α₂, γ₁ * β₂, hR₁, haR₁, hbR₁, hcR₂, hdR₂,
        mul_nonneg hγ₂ hα₁, mul_nonneg hγ₂ hβ₁, mul_nonneg hγ₁ hα₂, mul_nonneg hγ₁ hβ₂, hS,
        fun h ↦ ha₁ fun h' ↦ h (by simp [h']), fun h ↦ hb₁ fun h' ↦ h (by simp [h']),
        fun h ↦ hc₂ fun h' ↦ h (by simp [h']), fun h ↦ hd₂ fun h' ↦ h (by simp [h']), ?_⟩
      simp only [Complex.real_smul] at heq₁ heq₂ ⊢
      calc ↑(γ₂ * α₁) * a + ↑(γ₂ * β₁) * b + ↑(γ₁ * α₂) * c + ↑(γ₁ * β₂) * d
          = ↑γ₂ * (↑α₁ * a + ↑β₁ * b + ↑γ₁ * -u) +
              ↑γ₁ * (↑α₂ * c + ↑β₂ * d + ↑γ₂ * u) := by push_cast; ring
        _ = 0 := by rw [heq₁, heq₂]; simp

private lemma exists_mem_hadd_neg_mem_iff_zeroSumMax4 {a b c d : TropComplex} :
    (∃ u : TropComplex, u ∈ HyperAdd.hadd a b ∧ -u ∈ HyperAdd.hadd c d) ↔
      ZeroSumMax4 a.val b.val c.val d.val := by
  have hdeg : ∀ {x y z w : TropComplex} {R γ δ : ℝ}, 0 < R → ‖x.val‖ ≤ R → ‖y.val‖ ≤ R →
      0 ≤ γ → 0 ≤ δ → (γ ≠ 0 ∨ δ ≠ 0) → (γ ≠ 0 → ‖z.val‖ = R) → (δ ≠ 0 → ‖w.val‖ = R) →
      γ • z.val + δ • w.val = 0 → ∃ u, u ∈ HyperAdd.hadd x y ∧ -u ∈ HyperAdd.hadd z w := by
    intro x y z w R γ δ hRpos hxR hyR hγ hδ hzw hz hw hs
    have hwz := eq_neg_of_pos_comb_eq_zero hRpos hγ hδ hzw hz hw hs
    have hzM : ‖z.val‖ = R := hz (by intro h0; rw [← hwz.2, h0] at hzw; simp at hzw)
    rcases hadd_nonempty_aux x y with ⟨u, hu⟩; refine ⟨u, hu, ?_⟩
    rw [show w = -z from TropComplex.ext hwz.1, hadd_neg_self, Set.mem_ofPred_eq, val_neg,
      _root_.norm_neg, hzM]
    exact (norm_le_max_of_mem_hadd hu).trans (max_le hxR hyR)
  have hray : ∀ {x y : TropComplex} {v : ℂ} {R k α β : ℝ}, 0 ≤ R → ‖x.val‖ ≤ R → ‖y.val‖ ≤ R →
      0 < k → ‖k • v‖ = R → 0 ≤ α → 0 ≤ β → (α ≠ 0 → ‖x.val‖ = R) → (β ≠ 0 → ‖y.val‖ = R) →
      α • x.val + β • y.val = v → (⟨k • v⟩ : TropComplex) ∈ HyperAdd.hadd x y := by
    intro x y v R k α β hR hxR hyR hk hkv hα hβ hx hy hv
    refine mem_hadd_iff_zeroSumMax3_neg.mpr ⟨R, hR, hxR, hyR, by simpa using hkv.le,
      k * α, k * β, 1, mul_nonneg hk.le hα, mul_nonneg hk.le hβ, zero_le_one, by positivity,
      fun h ↦ hx fun h' ↦ h (by simp [h']), fun h ↦ hy fun h' ↦ h (by simp [h']),
      fun _ ↦ by simpa using hkv, ?_⟩
    rw [one_smul, mul_smul, mul_smul, ← smul_add, hv, add_neg_cancel]
  constructor
  · rintro ⟨u, hu₁, hu₂⟩
    rcases mem_hadd_iff_zeroSumMax3_neg.mp hu₁ with ⟨R₁, h₁⟩
    rcases neg_mem_hadd_iff_zeroSumMax3.mp hu₂ with ⟨R₂, h₂⟩
    rcases le_total R₂ R₁ with hle | hle
    · exact zeroSumMax4_of_le h₁ h₂ hle
    · have h₂' : ZeroSum3At R₂ c.val d.val (- -u.val) := by simpa using h₂
      exact zeroSumMax4_swap (zeroSumMax4_of_le h₂' h₁ hle)
  · rintro ⟨R, α, β, γ, δ, hR, haR, hbR, hcR, hdR, hα, hβ, hγ, hδ, hpos, ha, hb, hc, hd, hs⟩
    set v := α • a.val + β • b.val
    have hv_cd : γ • c.val + δ • d.val = -v := eq_neg_of_add_eq_zero_left (by
      rw [show (γ • c.val + δ • d.val) + v = α • a.val + β • b.val + γ • c.val + δ • d.val by
            dsimp [v]; abel, hs])
    by_cases hv0 : v = 0
    · rcases hR.eq_or_lt with rfl | hRpos
      · rw [eq_zero_of_norm_le_zero haR, eq_zero_of_norm_le_zero hbR, eq_zero_of_norm_le_zero hcR,
          eq_zero_of_norm_le_zero hdR]
        exact ⟨0, by rw [hadd_self]; rfl, by rw [hadd_self]; ext; simp⟩
      · by_cases hab0 : α + β = 0
        · exact hdeg hRpos haR hbR hγ hδ (by by_contra! h0; linarith [h0.1, h0.2]) hc hd
            (by rw [hv_cd, hv0, neg_zero])
        · rcases hdeg hRpos hcR hdR hα hβ (by by_contra! h0; exact hab0 (by linarith [h0.1, h0.2]))
            ha hb hv0 with ⟨w, hw₁, hw₂⟩
          exact ⟨-w, hw₂, (show -(-w) = w by ext; simp).symm ▸ hw₁⟩
    · have hRpos : 0 < R := hR.lt_of_ne' fun h0 ↦ hv0 <| by
        subst h0; simp [eq_zero_of_norm_le_zero haR, eq_zero_of_norm_le_zero hbR, v]
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hk : 0 < R / ‖v‖ := div_pos hRpos hvn
      have hkv : ‖(R / ‖v‖) • v‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hk.le, div_mul_cancel₀ R hvn.ne']
      exact ⟨⟨(R / ‖v‖) • v⟩, hray hR haR hbR hk hkv hα hβ ha hb rfl,
        (TropComplex.ext (smul_neg (R / ‖v‖) v).symm :
          (-(⟨(R / ‖v‖) • v⟩ : TropComplex)) = ⟨(R / ‖v‖) • -v⟩).symm ▸
          hray hR hcR hdR hk (by rwa [smul_neg, _root_.norm_neg]) hγ hδ hc hd hv_cd⟩

private lemma hadd_comm_aux (a b : TropComplex) : HyperAdd.hadd a b = HyperAdd.hadd b a := by
  ext u; rw [mem_hadd_iff_zeroSumMax3_neg, mem_hadd_iff_zeroSumMax3_neg, zeroSumMax3_comm]

private lemma mem_hadd_iff_neg_mem {u c d : TropComplex} :
    d ∈ HyperAdd.hadd u c ↔ -u ∈ HyperAdd.hadd c (-d) := by
  rw [mem_hadd_iff_zeroSumMax3_neg, neg_mem_hadd_iff_zeroSumMax3, val_neg]
  exact ⟨zeroSumMax3_rot, fun h ↦ zeroSumMax3_rot (zeroSumMax3_rot h)⟩

private lemma mem_hadd_rev_left {x y z : TropComplex} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) := by
  rw [mem_hadd_iff_zeroSumMax3_neg] at hz ⊢; rw [val_neg]
  rcases hz with ⟨R, hR, hxR, hyR, hzR, α, β, γ, hα, hβ, hγ, hp, hx, hy, hz', hs⟩
  refine ⟨R, hR, _root_.norm_neg z.val ▸ hzR, by simpa using hyR, by simpa using hxR,
    γ, β, α, hγ, hβ, hα, by linarith, fun h ↦ _root_.norm_neg z.val ▸ hz' h,
    fun h ↦ (_root_.norm_neg y.val).trans (hy h),
    fun h ↦ (_root_.norm_neg x.val).trans (hx h), ?_⟩
  calc γ • z.val + β • -y.val + α • -x.val
      = -(α • x.val + β • y.val + γ • -z.val) := by simp only [smul_neg]; abel
    _ = 0 := by rw [hs, neg_zero]

private lemma mul_mem_hadd {x y z u : TropComplex} (hu : u ∈ HyperAdd.hadd y z) :
    x * u ∈ HyperAdd.hadd (x * y) (x * z) := by
  rw [mem_hadd_iff_zeroSumMax3_neg] at hu ⊢
  rcases hu with ⟨R, hR, hyR, hzR, huR, α, β, γ, hα, hβ, hγ, hp, hy, hz, hnu, hs⟩
  have hnx : 0 ≤ ‖x.val‖ := _root_.norm_nonneg x.val
  refine ⟨‖x.val‖ * R, mul_nonneg hnx hR,
    by rw [val_mul, _root_.norm_mul]; exact mul_le_mul_of_nonneg_left hyR hnx,
    by rw [val_mul, _root_.norm_mul]; exact mul_le_mul_of_nonneg_left hzR hnx,
    by rw [_root_.norm_neg, val_mul, _root_.norm_mul]
       exact mul_le_mul_of_nonneg_left (_root_.norm_neg u.val ▸ huR) hnx,
    α, β, γ, hα, hβ, hγ, hp, fun h ↦ by rw [val_mul, _root_.norm_mul, hy h],
    fun h ↦ by rw [val_mul, _root_.norm_mul, hz h],
    fun h ↦ by rw [_root_.norm_neg, val_mul, _root_.norm_mul, ← _root_.norm_neg u.val, hnu h], ?_⟩
  calc α • (x * y).val + β • (x * z).val + γ • -(x * u).val
      = x.val * (α • y.val + β • z.val + γ • -u.val) := by
        simp only [val_mul, Complex.real_smul]; ring
    _ = 0 := by rw [hs, mul_zero]

private lemma trop_mul_hadd (x y z : TropComplex) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  ext w; simp only [Set.mem_image]; refine ⟨fun ⟨u, hu, hw⟩ ↦ hw ▸ mul_mem_hadd hu, fun hw ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; rw [zero_mul, zero_mul, hadd_self, Set.mem_singleton_iff] at hw; subst hw
    rcases hadd_nonempty_aux y z with ⟨u, hu⟩; exact ⟨u, hu, zero_mul u⟩
  · exact ⟨x⁻¹ * w, by simpa only [inv_mul_cancel_left₀ hx] using mul_mem_hadd (x := x⁻¹) hw,
      mul_inv_cancel_left₀ hx w⟩

/-- Krasner hyperfield structure on Viro's tropical complex carrier `TropComplex`. -/
noncomputable instance instKrasnerHyperfield : KrasnerHyperfield TropComplex where
  hadd_nonempty z w := by exact hadd_nonempty_aux z w
  hadd_assoc a b c := by
    have hrw : ∀ x y z d : TropComplex,
        d ∈ haddRight (HyperAdd.hadd x y) z ↔ ZeroSumMax4 x.val y.val z.val (-d.val) :=
      fun x y z d ↦
        (mem_haddRight_iff.trans (exists_congr fun _ ↦ and_congr_right' mem_hadd_iff_neg_mem)).trans
          exists_mem_hadd_neg_mem_iff_zeroSumMax4
    have hlr : haddLeft a (HyperAdd.hadd b c) = haddRight (HyperAdd.hadd b c) a := by
      ext d; simp only [mem_haddLeft_iff, mem_haddRight_iff, hadd_comm_aux a]
    ext d; rw [hlr, hrw, hrw]
    constructor <;> rintro ⟨R, α, β, γ, δ, hR, h1, h2, h3, h4, hα, hβ, hγ, hδ, hp, p1, p2, p3, p4,
      hs⟩
    · exact ⟨R, β, γ, α, δ, hR, h2, h3, h1, h4, hβ, hγ, hα, hδ, by linarith, p2, p3, p1, p4,
        by rw [← hs]; abel⟩
    · exact ⟨R, γ, α, β, δ, hR, h3, h1, h2, h4, hγ, hα, hβ, hδ, by linarith, p3, p1, p2, p4,
        by rw [← hs]; abel⟩
  zero_hadd x := by
    by_cases hx : x = 0; · exact hx ▸ hadd_self 0
    exact hadd_of_norm_lt (by simpa [val_eq_zero_iff] using hx)
  hadd_zero x := by
    by_cases hx : x = 0; · exact hx ▸ hadd_self 0
    exact hadd_of_norm_gt (by simpa [val_eq_zero_iff] using hx)
  mem_hadd_rev {x y z} hz := by
    exact ⟨mem_hadd_rev_left hz, hadd_comm_aux z (-x) ▸ mem_hadd_rev_left (hadd_comm_aux x y ▸ hz)⟩
  hadd_comm a b := by exact hadd_comm_aux a b
  mul_hadd x y z := by exact trop_mul_hadd x y z
  hadd_mul x y z := by simp_rw [mul_comm _ z]; exact trop_mul_hadd z x y

/-! ### Section 4: Finite-Hypersum Dominance and Closed-Disk Absorption -/

/-- Modulus bound `‖u‖ ≤ R` for all `u ∈ haddFinset s g` when `0 ≤ R` and `∀ i ∈ s, ‖g i‖ ≤ R`. -/
theorem norm_le_of_mem_haddFinset {ι : Type*} {s : Finset ι} {g : ι → TropComplex}
    {u : TropComplex} {R : ℝ} (hR : 0 ≤ R) (hg : ∀ i ∈ s, ‖(g i).val‖ ≤ R)
    (hu : u ∈ AddCanonicalHypergroup.haddFinset s g) : ‖u.val‖ ≤ R := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    rw [AddCanonicalHypergroup.haddFinset_empty, Set.mem_singleton_iff] at hu; simpa [hu] using hR
  | insert i t hi ih =>
    rcases mem_haddLeft_iff.mp (AddCanonicalHypergroup.haddFinset_insert hi g ▸ hu) with
      ⟨v, hv, huv⟩
    exact (norm_le_max_of_mem_hadd huv).trans (max_le (hg i (Finset.mem_insert_self i t))
      (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) hv))

private lemma haddRight_closedBall {R : ℝ} {w : TropComplex} (hw : ‖w.val‖ ≤ R) :
    haddRight {u : TropComplex | ‖u.val‖ ≤ R} w = {u : TropComplex | ‖u.val‖ ≤ R} := by
  ext u; rw [mem_haddRight_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨a, ha, hau⟩; exact (norm_le_max_of_mem_hadd hau).trans (max_le ha hw)
  · intro hu; rcases lt_or_ge ‖w.val‖ ‖u.val‖ with hlt | hge
    · exact ⟨u, hu, by rw [hadd_of_norm_gt hlt]; rfl⟩
    · have hmem : u ∈ HyperAdd.hadd (-w) (-(-w)) := by rw [hadd_neg_self]; simpa using hge
      rw [neg_neg] at hmem; exact ⟨-w, by simpa using hw, hmem⟩

private lemma haddFinset_const_norm_dichotomy {ι : Type*} {J : Finset ι} {g : ι → TropComplex}
    {R : ℝ} (hJ : J.Nonempty) (hg : ∀ j ∈ J, ‖(g j).val‖ = R) :
    (∀ u ∈ AddCanonicalHypergroup.haddFinset J g, ‖u.val‖ = R) ∨
      AddCanonicalHypergroup.haddFinset J g = {u : TropComplex | ‖u.val‖ ≤ R} := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j₀ =>
    left; intro u hu; rw [AddCanonicalHypergroup.haddFinset_singleton, Set.mem_singleton_iff] at hu
    exact hu ▸ hg j₀ (Finset.mem_singleton_self j₀)
  | cons j₀ K hj₀ _ ih =>
    rw [Finset.cons_eq_insert, AddCanonicalHypergroup.haddFinset_insert hj₀]
    have hz : ‖(g j₀).val‖ = R := hg j₀ (Finset.mem_cons_self j₀ K)
    have hsub : haddLeft (g j₀) (AddCanonicalHypergroup.haddFinset K g) ⊆
        {u : TropComplex | ‖u.val‖ ≤ R} := by
      rw [← AddCanonicalHypergroup.haddFinset_insert hj₀]
      exact fun u hu ↦ norm_le_of_mem_haddFinset (hz ▸ _root_.norm_nonneg _)
        (fun j hj ↦ (hg j (Finset.mem_cons.mpr (Finset.mem_insert.mp hj))).le) hu
    rcases ih (fun j hj ↦ hg j (Finset.mem_cons_of_mem hj)) with hconst | hdisk
    · by_cases hneg : -g j₀ ∈ AddCanonicalHypergroup.haddFinset K g
      · right; refine Set.Subset.antisymm hsub fun u (hu : ‖u.val‖ ≤ R) ↦ ?_
        exact mem_haddLeft_iff.mpr ⟨-g j₀, hneg, by rw [hadd_neg_self]; simpa [hz] using hu⟩
      · left; intro u hu; rcases mem_haddLeft_iff.mp hu with ⟨v, hv, huv⟩
        rw [hadd_of_norm_eq (hz.trans (hconst v hv).symm) (fun h ↦ hneg (h ▸ hv))] at huv
        exact huv.1.trans hz
    · right; refine Set.Subset.antisymm hsub fun u (hu : ‖u.val‖ ≤ R) ↦ ?_
      exact mem_haddLeft_iff.mpr ⟨-g j₀, by rw [hdisk]; simp [hz],
        by rw [hadd_neg_self]; simpa [hz] using hu⟩

/-- Pruning of strictly smaller modulus `< R` summands from `haddFinset` in `TropComplex`. -/
theorem haddFinset_eq_of_lt_norm {ι : Type*} {s J : Finset ι} {g : ι → TropComplex} {R : ℝ}
    (hJs : J ⊆ s) (hJ : J.Nonempty) (hJ_eq : ∀ j ∈ J, ‖(g j).val‖ = R)
    (hs_lt : ∀ i ∈ s, i ∉ J → ‖(g i).val‖ < R) :
    AddCanonicalHypergroup.haddFinset s g = AddCanonicalHypergroup.haddFinset J g := by
  classical
  rcases hJ with ⟨j₀, hj₀⟩
  rcases (_root_.norm_nonneg (g j₀).val).trans_eq (hJ_eq j₀ hj₀) |>.eq_or_lt with rfl | hRpos
  · congr 1; exact Finset.Subset.antisymm (fun i hi ↦ by
      by_contra hiJ; exact absurd (hs_lt i hi hiJ) (not_lt_of_ge (_root_.norm_nonneg _))) hJs
  · have hw_lt : ∀ (t : Finset ι), (∀ i ∈ t, ‖(g i).val‖ < R) →
        ∀ w ∈ AddCanonicalHypergroup.haddFinset t g, ‖w.val‖ < R := fun t ht ↦ by
      induction t using Finset.induction_on with
      | empty =>
        intro w hw
        simpa [Set.mem_singleton_iff.mp (AddCanonicalHypergroup.haddFinset_empty g ▸ hw)]
          using hRpos
      | insert i u hi ih =>
        intro w hw; rcases mem_haddLeft_iff.mp (AddCanonicalHypergroup.haddFinset_insert hi g ▸ hw)
          with ⟨v, hv, hwv⟩
        exact (norm_le_max_of_mem_hadd hwv).trans_lt (max_lt (ht i (Finset.mem_insert_self i u))
          (ih (fun k hk ↦ ht k (Finset.mem_insert_of_mem hk)) v hv))
    have hrem_lt := hw_lt (s \ J) fun i hi ↦ hs_lt i (Finset.mem_sdiff.mp hi).1
      (Finset.mem_sdiff.mp hi).2
    have hright : ∀ w ∈ AddCanonicalHypergroup.haddFinset (s \ J) g,
        haddRight (AddCanonicalHypergroup.haddFinset J g) w =
          AddCanonicalHypergroup.haddFinset J g := fun w hw ↦ by
      rcases haddFinset_const_norm_dichotomy ⟨j₀, hj₀⟩ hJ_eq with hconst | hdisk
      · ext u; rw [mem_haddRight_iff]; exact ⟨fun ⟨a, ha, hau⟩ ↦ (Set.mem_singleton_iff.mp
          (hadd_of_norm_gt ((hrem_lt w hw).trans_eq (hconst a ha).symm) ▸ hau)) ▸ ha,
          fun hu ↦ ⟨u, hu,
            by rw [hadd_of_norm_gt ((hrem_lt w hw).trans_eq (hconst u hu).symm)]; rfl⟩⟩
      · rw [hdisk]; exact haddRight_closedBall (hrem_lt w hw).le
    rw [← Finset.union_sdiff_of_subset hJs,
      AddCanonicalHypergroup.haddFinset_union_disjoint disjoint_sdiff_self_right]
    rcases AddCanonicalHypergroup.haddFinset_nonempty (s \ J) g with ⟨w₀, hw₀⟩
    ext u; rw [mem_haddSet_iff]; exact ⟨fun ⟨a, ha, w, hw, hau⟩ ↦
      hright w hw ▸ mem_haddRight_iff.mpr ⟨a, ha, hau⟩, fun hu ↦
      let ⟨a, ha, hau⟩ := mem_haddRight_iff.mp ((hright w₀ hw₀).symm ▸ hu); ⟨a, ha, w₀, hw₀, hau⟩⟩

/-- Closed-disk evaluation of `haddFinset` on `TropComplex` with two opposite maximal summands. -/
theorem haddFinset_eq_closedBall_of_neg_mem {ι : Type*} {J : Finset ι} {g : ι → TropComplex}
    {j₁ j₂ : ι} (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J) (hne : j₁ ≠ j₂) (hneg : g j₂ = -g j₁)
    (hmax : ∀ j ∈ J, ‖(g j).val‖ ≤ ‖(g j₁).val‖) :
    AddCanonicalHypergroup.haddFinset J g = {u : TropComplex | ‖u.val‖ ≤ ‖(g j₁).val‖} := by
  classical
  set R := ‖(g j₁).val‖
  refine Set.Subset.antisymm
    (fun u hu ↦ norm_le_of_mem_haddFinset (_root_.norm_nonneg _) hmax hu) ?_
  have hpair_sub : ({j₁, j₂} : Finset ι) ⊆ J := fun j hj ↦
    (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hj₁) (fun h ↦ Finset.mem_singleton.mp h ▸ hj₂)
  have hpair_eval : AddCanonicalHypergroup.haddFinset ({j₁, j₂} : Finset ι) g =
      {u : TropComplex | ‖u.val‖ ≤ R} := by
    rw [AddCanonicalHypergroup.haddFinset_insert (Finset.notMem_singleton.mpr hne),
      AddCanonicalHypergroup.haddFinset_singleton, haddLeft_singleton, hneg, hadd_neg_self]
  rcases AddCanonicalHypergroup.haddFinset_nonempty (J \ {j₁, j₂}) g with ⟨w, hw⟩
  have hw_le : ‖w.val‖ ≤ R := norm_le_of_mem_haddFinset (_root_.norm_nonneg _)
    (fun j hj ↦ hmax j (Finset.mem_sdiff.mp hj).1) hw
  intro u hu; rw [← Finset.union_sdiff_of_subset hpair_sub,
    AddCanonicalHypergroup.haddFinset_union_disjoint disjoint_sdiff_self_right, hpair_eval]
  rcases mem_haddRight_iff.mp ((haddRight_closedBall hw_le).symm ▸ hu) with ⟨a, ha, hau⟩
  exact mem_haddSet_iff.mpr ⟨a, ha, w, hw, hau⟩

/-- Viro's tropical complex hyperfield `TropComplex` is not doubly distributive. -/
theorem not_isDoublyDistributive : ¬ CommKrasnerHyperring.IsDoublyDistributive TropComplex := by
  intro hdd; let y : TropComplex := ⟨Complex.I⟩
  have hy_ne : y ≠ -1 := fun h ↦ by have him := congrArg (Complex.im ∘ val) h; simp [y] at him
  have h1 : (1 : TropComplex) ∈ HyperAdd.hadd (1 * 1) (1 * y) := by
    rw [mul_one, one_mul]; exact left_mem_hadd_of_norm_eq (by simp [y])
  have hm1 : (-1 : TropComplex) ∈ HyperAdd.hadd (y * 1) (y * y) := by
    rw [mul_one, show y * y = -1 from TropComplex.ext Complex.I_mul_I]
    exact right_mem_hadd_of_norm_eq (by simp [y])
  have h0mem : (0 : TropComplex) ∈
      haddSet (HyperAdd.hadd (1 * 1) (1 * y)) (HyperAdd.hadd (y * 1) (y * y)) :=
    mem_haddSet_iff.mpr ⟨1, h1, -1, hm1, Polygroup.zero_mem_hadd_neg 1⟩
  exact zero_notMem_image2_mul_hadd hy_ne hy_ne
    ((CommKrasnerHyperring.isDoublyDistributive_iff.mp hdd 1 y 1 y).symm ▸ h0mem)

end TropComplex

end Hyperstructure
