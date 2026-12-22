module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.NilpotentPurity
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PicardVessiotRing
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.WeightedBanach
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Overconvergent Ring, Overconvergent Field, and Formal Uniqueness of Invariant Subspaces

This module constructs the overconvergent differential field `(OverconvergentField p, D)` over
`ℂ_[p]` and proves formal uniqueness of invariant subspaces for connections with regular
singular lower-shift Jordan residue `G(0) = G_0`:

1. **Formal Euler derivation** `Dwork.eulerDerivPS` on `PowerSeries ℂ_[p]` and
   `Dwork.formalFieldDeriv` on `Dwork.FormalField p := FractionRing (PowerSeries ℂ_[p])`,
   with `Dwork.eq_C_mul_of_eulerDerivPS_eq` and `Dwork.not_exists_formalFieldDeriv_eq_neg_one`.
2. **Overconvergent ring and field** `Dwork.OverconvergentRing p`, `Dwork.ofTateDisk`,
   `Dwork.overconvergentDeriv`, `Dwork.OverconvergentField p`, `Dwork.overconvergentFieldDeriv`,
   `Dwork.ofTateDiskField`, `Dwork.toFormalField`, and the constant-field theorem
   `Dwork.isConstField_overconvergentField`.
3. **Formal gauge transformation and uniqueness**:
   `Dwork.exists_formal_gauge_jordan` produces `U ∈ GL_n(ℂ_[p][[T]])` with `U(0) = I` conjugating
   `D + G` to `D + G_0`, and `Dwork.eq_of_formal_invariant_finrank` shows that for any `1 ≤ d ≤ n`,
   there is at most one `d`-dimensional `(D + G)`-invariant subspace of `(Fin n → FormalField p)`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Matrix

/-! ### Generic Fraction-Ring Derivation Compatibility -/

section FractionDerivCompat

/-- Any injective `K`-algebra homomorphism `φ : R →ₐ[K] S` between integral domains lifts to a
`K`-algebra homomorphism `FractionRing R →ₐ[K] FractionRing S`. -/
def liftFractionAlgHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (hφ : Function.Injective φ) :
    FractionRing R →ₐ[K] FractionRing S :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors R)
    (f := (IsScalarTower.toAlgHom K S (FractionRing S)).comp φ)
    (fun y => by
      have hy : (y : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.property
      have hφy : φ y ≠ 0 := (map_ne_zero_iff φ hφ).mpr hy
      have hinj := IsFractionRing.injective S (FractionRing S)
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap S (FractionRing S)) hinj).mpr hφy))

@[simp]
lemma liftFractionAlgHom_algebraMap {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (hφ : Function.Injective φ) (a : R) :
    liftFractionAlgHom φ hφ (algebraMap R (FractionRing R) a) =
      algebraMap S (FractionRing S) (φ a) := by
  simp only [liftFractionAlgHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

lemma fractionRingDeriv_liftFractionAlgHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra K R] [Algebra K S]
    {D_R : Derivation K R R} {D_S : Derivation K S S}
    (φ : R →ₐ[K] S) (hφ : Function.Injective φ)
    (hcomm : ∀ a : R, D_S (φ a) = φ (D_R a)) (x : FractionRing R) :
    fractionRingDeriv D_S (liftFractionAlgHom φ hφ x) =
      liftFractionAlgHom φ hφ (fractionRingDeriv D_R x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbR : algebraMap R (FractionRing R) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hb0
  have hbS : algebraMap S (FractionRing S) (φ b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S _)).mpr ((map_ne_zero_iff φ hφ).mpr hb0)
  have hL : fractionRingDeriv D_R (algebraMap R (FractionRing R) a /
      algebraMap R (FractionRing R) b) * algebraMap R (FractionRing R) b =
      algebraMap R (FractionRing R) (D_R a) -
        (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) *
          algebraMap R (FractionRing R) (D_R b) := by
    have hmul : algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b *
        algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a :=
      div_mul_cancel₀ _ hbR
    have hD := congr_arg (fractionRingDeriv D_R) hmul
    rw [Derivation.leibniz, fractionRingDeriv_algebraMap, fractionRingDeriv_algebraMap,
      smul_eq_mul, smul_eq_mul] at hD
    linear_combination hD
  have hR : fractionRingDeriv D_S (algebraMap S (FractionRing S) (φ a) /
      algebraMap S (FractionRing S) (φ b)) * algebraMap S (FractionRing S) (φ b) =
      algebraMap S (FractionRing S) (D_S (φ a)) -
        (algebraMap S (FractionRing S) (φ a) / algebraMap S (FractionRing S) (φ b)) *
          algebraMap S (FractionRing S) (D_S (φ b)) := by
    have hmul : algebraMap S (FractionRing S) (φ a) / algebraMap S (FractionRing S) (φ b) *
        algebraMap S (FractionRing S) (φ b) = algebraMap S (FractionRing S) (φ a) :=
      div_mul_cancel₀ _ hbS
    have hD := congr_arg (fractionRingDeriv D_S) hmul
    rw [Derivation.leibniz, fractionRingDeriv_algebraMap, fractionRingDeriv_algebraMap,
      smul_eq_mul, smul_eq_mul] at hD
    linear_combination hD
  have hmap := congr_arg (liftFractionAlgHom φ hφ) hL
  simp only [map_mul, map_sub, map_div₀, liftFractionAlgHom_algebraMap] at hmap ⊢
  rw [hcomm a, hcomm b] at hR
  exact mul_right_cancel₀ hbS (hR.trans hmap.symm)

end FractionDerivCompat

/-! ### Part 1: Formal Euler Derivation on `PowerSeries ℂ_[p]` and `FormalField p` -/

section FormalField

/-- Euler derivation `D = T d/dT` on `PowerSeries ℂ_[p]`: `(eulerDerivPS p f).coeff k = k * f_k`. -/
def eulerDerivPS (p : ℕ) [Fact p.Prime] :
    Derivation ℂ_[p] (PowerSeries ℂ_[p]) (PowerSeries ℂ_[p]) :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun k => (k : ℂ_[p]) * PowerSeries.coeff k f
      map_add' := fun f g => by ext k; simp [mul_add]
      map_smul' := fun c f => by
        ext k
        simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
    (fun f g => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, smul_eq_mul]
      rw [mul_comm g _, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      simp only [PowerSeries.coeff_mk]
      have hsum : (n : ℂ_[p]) = (kl.1 : ℂ_[p]) + (kl.2 : ℂ_[p]) := by
        exact_mod_cast (Finset.mem_antidiagonal.mp hkl).symm
      rw [hsum]; ring)

@[simp]
lemma coeff_eulerDerivPS (p : ℕ) [Fact p.Prime] (f : PowerSeries ℂ_[p]) (k : ℕ) :
    PowerSeries.coeff k (eulerDerivPS p f) = (k : ℂ_[p]) * PowerSeries.coeff k f := by
  simp [eulerDerivPS]

lemma eulerDerivPS_toPowerSeries {p : ℕ} [Fact p.Prime] {r : PosReal} (f : TateDisk p r) :
    eulerDerivPS p (TateDisk.toPowerSeries f) = TateDisk.toPowerSeries (TateDisk.D f) := by
  ext k; simp

/-- The formal Laurent series field `FractionRing (PowerSeries ℂ_[p])`. -/
abbrev FormalField (p : ℕ) [Fact p.Prime] : Type := FractionRing (PowerSeries ℂ_[p])

/-- Extension of `eulerDerivPS p` to `FormalField p`. -/
def formalFieldDeriv (p : ℕ) [Fact p.Prime] :
    Derivation ℂ_[p] (FormalField p) (FormalField p) :=
  fractionRingDeriv (eulerDerivPS p)

@[simp]
lemma formalFieldDeriv_algebraMap (p : ℕ) [Fact p.Prime] (f : PowerSeries ℂ_[p]) :
    formalFieldDeriv p (algebraMap (PowerSeries ℂ_[p]) (FormalField p) f) =
      algebraMap (PowerSeries ℂ_[p]) (FormalField p) (eulerDerivPS p f) :=
  fractionRingDeriv_algebraMap (eulerDerivPS p) f

lemma formalFieldDeriv_div {p : ℕ} [Fact p.Prime] {a b : FormalField p} (hb : b ≠ 0) :
    formalFieldDeriv p (a / b) =
      (formalFieldDeriv p a * b - a * formalFieldDeriv p b) / b ^ 2 := by
  have hmul : a / b * b = a := div_mul_cancel₀ a hb
  have hD := congr_arg (formalFieldDeriv p) hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hD' := congr_arg (· * b) hD
  simp only [add_mul] at hD'
  have h1 : a / b * formalFieldDeriv p b * b = a * formalFieldDeriv p b := by
    rw [mul_right_comm, div_mul_cancel₀ a hb]
  rw [h1] at hD'
  rw [eq_div_iff (pow_ne_zero 2 hb)]
  linear_combination hD'

private lemma coeff_mul_eq_single_of_vanish {p : ℕ} [Fact p.Prime]
    {a b : PowerSeries ℂ_[p]} {k m : ℕ}
    (ha : ∀ i < k, PowerSeries.coeff i a = 0) (hb : ∀ j < m, PowerSeries.coeff j b = 0) :
    PowerSeries.coeff (k + m) (a * b) = PowerSeries.coeff k a * PowerSeries.coeff m b := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, m)]
  · intro ij hij hne
    have hsum : ij.1 + ij.2 = k + m := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 < k
    · rw [ha ij.1 h1, zero_mul]
    · have h2 : ij.2 < m := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [hb ij.2 h2, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal (n := k + m) (a := (k, m)) |>.mpr rfl) hnot

private lemma coeff_mul_eq_zero_of_vanish {p : ℕ} [Fact p.Prime]
    {a b : PowerSeries ℂ_[p]} {m n : ℕ}
    (ha : ∀ i < m, PowerSeries.coeff i a = 0) (hb : ∀ j < m, PowerSeries.coeff j b = 0)
    (hn : n < 2 * m) :
    PowerSeries.coeff n (a * b) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  by_cases h1 : ij.1 < m
  · rw [ha ij.1 h1, zero_mul]
  · rw [hb ij.2 (by omega), mul_zero]

/-- If `a, b ∈ ℂ_[p][[T]]` satisfy `b ≠ 0` and `(D a) * b = a * (D b)`, then `a = c • b` for some
constant `c ∈ ℂ_[p]`. -/
theorem eq_C_mul_of_eulerDerivPS_eq {p : ℕ} [Fact p.Prime] {a b : PowerSeries ℂ_[p]}
    (hb : b ≠ 0) (hD : eulerDerivPS p a * b = a * eulerDerivPS p b) :
    ∃ c : ℂ_[p], a = PowerSeries.C c * b := by
  classical
  have hex : ∃ k : ℕ, PowerSeries.coeff k b ≠ 0 := by
    by_contra h; push Not at h; exact hb (PowerSeries.ext h)
  let m := Nat.find hex
  have hbm : PowerSeries.coeff m b ≠ 0 := Nat.find_spec hex
  have hb_lt : ∀ j < m, PowerSeries.coeff j b = 0 := fun j hj =>
    by_contra fun hne => Nat.find_min hex hj hne
  have hDb_lt : ∀ j < m, PowerSeries.coeff j (eulerDerivPS p b) = 0 := fun j hj => by
    rw [coeff_eulerDerivPS, hb_lt j hj, mul_zero]
  have hvanish : ∀ (f : PowerSeries ℂ_[p]),
      eulerDerivPS p f * b = f * eulerDerivPS p b →
      ∀ k : ℕ, (∀ i < k, PowerSeries.coeff i f = 0) → k ≠ m → PowerSeries.coeff k f = 0 := by
    intro f hDf k hf_lt hne
    have hDf_lt : ∀ i < k, PowerSeries.coeff i (eulerDerivPS p f) = 0 := fun i hi => by
      rw [coeff_eulerDerivPS, hf_lt i hi, mul_zero]
    have hc := congr_arg (PowerSeries.coeff (k + m)) hDf
    rw [coeff_mul_eq_single_of_vanish hDf_lt hb_lt,
      coeff_mul_eq_single_of_vanish hf_lt hDb_lt,
      coeff_eulerDerivPS, coeff_eulerDerivPS] at hc
    have hfac : ((k : ℂ_[p]) - (m : ℂ_[p])) * (PowerSeries.coeff k f * PowerSeries.coeff m b) = 0 :=
      by linear_combination hc
    have hkm : (k : ℂ_[p]) - (m : ℂ_[p]) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hne)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hkm)).resolve_right hbm
  let c : ℂ_[p] := PowerSeries.coeff m a / PowerSeries.coeff m b
  let a' : PowerSeries ℂ_[p] := a - PowerSeries.C c * b
  have hDa' : eulerDerivPS p a' * b = a' * eulerDerivPS p b := by
    have hDc : eulerDerivPS p (PowerSeries.C c) = 0 := by
      change eulerDerivPS p (algebraMap ℂ_[p] (PowerSeries ℂ_[p]) c) = 0
      exact Derivation.map_algebraMap _ _
    have hD1 : eulerDerivPS p a' = eulerDerivPS p a - PowerSeries.C c * eulerDerivPS p b := by
      simp only [a', map_sub, Derivation.leibniz, hDc, smul_eq_mul, mul_zero, add_zero]
    rw [hD1]; linear_combination hD
  have ha'_zero : ∀ k : ℕ, PowerSeries.coeff k a' = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hkm : k = m
      · subst hkm
        simp only [a', c, map_sub, PowerSeries.coeff_C_mul]
        rw [div_mul_cancel₀ _ hbm, sub_self]
      · exact hvanish a' hDa' k ih hkm
  exact ⟨c, sub_eq_zero.mp (PowerSeries.ext ha'_zero)⟩

/-- No formal Laurent series `f ∈ FormalField p` satisfies `D f = -1` (since `log T` is not
a formal Laurent series). -/
theorem not_exists_formalFieldDeriv_eq_neg_one {p : ℕ} [Fact p.Prime] :
    ¬ ∃ f : FormalField p, formalFieldDeriv p f = -1 := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ_[p]) f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbF : algebraMap (PowerSeries ℂ_[p]) (FormalField p) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  rw [formalFieldDeriv_div hbF, formalFieldDeriv_algebraMap, formalFieldDeriv_algebraMap,
    div_eq_iff (pow_ne_zero 2 hbF)] at hf
  have hps : eulerDerivPS p a * b - a * eulerDerivPS p b = -(b * b) := by
    apply IsFractionRing.injective (PowerSeries ℂ_[p]) (FormalField p)
    simpa only [map_sub, map_mul, map_neg, sq, neg_one_mul] using hf
  have hex : ∃ k : ℕ, PowerSeries.coeff k b ≠ 0 := by
    by_contra h; push Not at h; exact hb0 (PowerSeries.ext h)
  let m := Nat.find hex
  have hbm : PowerSeries.coeff m b ≠ 0 := Nat.find_spec hex
  have hb_lt : ∀ j < m, PowerSeries.coeff j b = 0 := fun j hj =>
    by_contra fun hne => Nat.find_min hex hj hne
  have hDb_lt : ∀ j < m, PowerSeries.coeff j (eulerDerivPS p b) = 0 := fun j hj => by
    rw [coeff_eulerDerivPS, hb_lt j hj, mul_zero]
  have ha_lt : ∀ k < m, PowerSeries.coeff k a = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm
      have hlt_k : ∀ i < k, PowerSeries.coeff i a = 0 := fun i hi => ih i hi (hi.trans hkm)
      have hDa_lt : ∀ i < k, PowerSeries.coeff i (eulerDerivPS p a) = 0 := fun i hi => by
        rw [coeff_eulerDerivPS, hlt_k i hi, mul_zero]
      have hc := congr_arg (PowerSeries.coeff (k + m)) hps
      rw [map_sub, map_neg, coeff_mul_eq_single_of_vanish hDa_lt hb_lt,
        coeff_mul_eq_single_of_vanish hlt_k hDb_lt,
        coeff_mul_eq_zero_of_vanish hb_lt hb_lt (by omega), neg_zero,
        coeff_eulerDerivPS, coeff_eulerDerivPS] at hc
      have hfac : ((k : ℂ_[p]) - (m : ℂ_[p])) * (PowerSeries.coeff k a * PowerSeries.coeff m b) =
          0 := by linear_combination hc
      have hkm' : (k : ℂ_[p]) - (m : ℂ_[p]) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hkm.ne)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hkm')).resolve_right hbm
  have hDa_lt : ∀ i < m, PowerSeries.coeff i (eulerDerivPS p a) = 0 := fun i hi => by
    rw [coeff_eulerDerivPS, ha_lt i hi, mul_zero]
  have h2m := congr_arg (PowerSeries.coeff (m + m)) hps
  rw [map_sub, map_neg, coeff_mul_eq_single_of_vanish hDa_lt hb_lt,
    coeff_mul_eq_single_of_vanish ha_lt hDb_lt,
    coeff_mul_eq_single_of_vanish hb_lt hb_lt,
    coeff_eulerDerivPS, coeff_eulerDerivPS] at h2m
  have hsq : PowerSeries.coeff m b * PowerSeries.coeff m b = 0 := by linear_combination h2m
  exact (mul_eq_zero.mp hsq).elim hbm hbm

end FormalField

/-! ### Part 2: Overconvergent Ring `A†` and Overconvergent Field `L = Frac(A†)` -/

section Overconvergent

/-- Minimum of two positive real radii. -/
def PosReal.inf (r₁ r₂ : PosReal) : PosReal :=
  ⟨min r₁.val r₂.val, lt_min r₁.property r₂.property⟩

@[simp]
lemma PosReal.inf_val (r₁ r₂ : PosReal) : (PosReal.inf r₁ r₂).val = min r₁.val r₂.val := rfl

lemma PosReal.one_lt_pow {r : PosReal} (hr : 1 < r.val) {k : ℕ} (hk : 0 < k) :
    1 < (PosReal.pow r k).val := by
  simpa [PosReal.pow_val] using one_lt_pow₀ hr hk.ne'

/-- The ring `A†` of overconvergent power series over `ℂ_[p]`: power series converging on some
disk of radius `r > 1`. -/
def OverconvergentRing (p : ℕ) [Fact p.Prime] : Subalgebra ℂ_[p] (PowerSeries ℂ_[p]) where
  carrier := { f : PowerSeries ℂ_[p] |
    ∃ (r : PosReal), 1 < r.val ∧ ∃ g : TateDisk p r, TateDisk.toPowerSeries g = f }
  mul_mem' := by
    rintro _ _ ⟨r₁, hr₁, g₁, rfl⟩ ⟨r₂, hr₂, g₂, rfl⟩
    refine ⟨PosReal.inf r₁ r₂, lt_min hr₁ hr₂,
      TateDisk.restrict (min_le_left _ _) g₁ * TateDisk.restrict (min_le_right _ _) g₂, ?_⟩
    ext k; simp only [TateDisk.coeff_toPowerSeries, TateDisk.coeff_mul, PowerSeries.coeff_mul]; rfl
  add_mem' := by
    rintro _ _ ⟨r₁, hr₁, g₁, rfl⟩ ⟨r₂, hr₂, g₂, rfl⟩
    refine ⟨PosReal.inf r₁ r₂, lt_min hr₁ hr₂,
      TateDisk.restrict (min_le_left _ _) g₁ + TateDisk.restrict (min_le_right _ _) g₂, ?_⟩
    ext k; simp only [TateDisk.coeff_toPowerSeries, map_add]; rfl
  algebraMap_mem' := fun c =>
    ⟨⟨2, by norm_num⟩, by norm_num, algebraMap ℂ_[p] (TateDisk p ⟨2, by norm_num⟩) c, by
      ext k; simp [PowerSeries.coeff_C]⟩

@[simp]
lemma mem_overconvergentRing {p : ℕ} [Fact p.Prime] {f : PowerSeries ℂ_[p]} :
    f ∈ OverconvergentRing p ↔
      ∃ (r : PosReal), 1 < r.val ∧ ∃ g : TateDisk p r, TateDisk.toPowerSeries g = f :=
  Iff.rfl

/-- Canonical `ℂ_[p]`-algebra embedding `TateDisk p r →ₐ[ℂ_[p]] OverconvergentRing p`
for `r > 1`. -/
def ofTateDisk {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val) :
    TateDisk p r →ₐ[ℂ_[p]] OverconvergentRing p where
  toFun f := ⟨TateDisk.toPowerSeries f, r, hr, f, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' f g := Subtype.ext (map_mul _ f g)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f g)
  commutes' c := Subtype.ext (AlgHom.commutes _ c)

@[simp]
lemma ofTateDisk_val {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val) (f : TateDisk p r) :
    (ofTateDisk hr f : PowerSeries ℂ_[p]) = TateDisk.toPowerSeries f := rfl

lemma ofTateDisk_injective {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val) :
    Function.Injective (ofTateDisk (p := p) hr) :=
  fun _ _ h => TateDisk.toPowerSeries_injective (congr_arg Subtype.val h)

lemma ofTateDisk_restrict {p : ℕ} [Fact p.Prime] {r₁ r₂ : PosReal}
    (hr₁ : 1 < r₁.val) (hr₂ : 1 < r₂.val) (hle : r₁.val ≤ r₂.val) (f : TateDisk p r₂) :
    ofTateDisk hr₁ (TateDisk.restrict hle f) = ofTateDisk hr₂ f := by
  apply Subtype.ext; ext k; simp

/-- The Euler derivation `D = T d/dT` on `OverconvergentRing p`. -/
def overconvergentDeriv (p : ℕ) [Fact p.Prime] :
    Derivation ℂ_[p] (OverconvergentRing p) (OverconvergentRing p) :=
  Derivation.mk'
    { toFun := fun f =>
        ⟨eulerDerivPS p f.val, by
          obtain ⟨r, hr, g, hg⟩ := f.property
          exact ⟨r, hr, TateDisk.D g, by rw [← eulerDerivPS_toPowerSeries, hg]⟩⟩
      map_add' := fun f g => Subtype.ext (map_add (eulerDerivPS p) f.val g.val)
      map_smul' := fun c f => Subtype.ext (Derivation.map_smul (eulerDerivPS p) c f.val) }
    (fun f g => Subtype.ext (Derivation.leibniz (eulerDerivPS p) f.val g.val))

@[simp]
lemma overconvergentDeriv_val {p : ℕ} [Fact p.Prime] (f : OverconvergentRing p) :
    (overconvergentDeriv p f : PowerSeries ℂ_[p]) = eulerDerivPS p f.val := rfl

@[simp]
lemma overconvergentDeriv_ofTateDisk {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val)
    (f : TateDisk p r) :
    overconvergentDeriv p (ofTateDisk hr f) = ofTateDisk hr (TateDisk.D f) :=
  Subtype.ext (eulerDerivPS_toPowerSeries f)

/-- The overconvergent function field `L = Frac(A†)`. -/
abbrev OverconvergentField (p : ℕ) [Fact p.Prime] : Type :=
  FractionRing (OverconvergentRing p)

/-- The Euler derivation `D = T d/dT` on `OverconvergentField p`. -/
def overconvergentFieldDeriv (p : ℕ) [Fact p.Prime] :
    Derivation ℂ_[p] (OverconvergentField p) (OverconvergentField p) :=
  fractionRingDeriv (overconvergentDeriv p)

@[simp]
lemma overconvergentFieldDeriv_algebraMap {p : ℕ} [Fact p.Prime] (f : OverconvergentRing p) :
    overconvergentFieldDeriv p (algebraMap (OverconvergentRing p) (OverconvergentField p) f) =
      algebraMap (OverconvergentRing p) (OverconvergentField p) (overconvergentDeriv p f) :=
  fractionRingDeriv_algebraMap (overconvergentDeriv p) f

/-- Canonical embedding `TateDisk p r →ₐ[ℂ_[p]] OverconvergentField p` for `r > 1`. -/
def ofTateDiskField {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val) :
    TateDisk p r →ₐ[ℂ_[p]] OverconvergentField p :=
  (IsScalarTower.toAlgHom ℂ_[p] (OverconvergentRing p) (OverconvergentField p)).comp (ofTateDisk hr)

@[simp]
lemma ofTateDiskField_apply {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val)
    (f : TateDisk p r) :
    ofTateDiskField (p := p) hr f =
      algebraMap (OverconvergentRing p) (OverconvergentField p) (ofTateDisk hr f) := rfl

lemma ofTateDiskField_injective {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val) :
    Function.Injective (ofTateDiskField (p := p) hr) :=
  (IsFractionRing.injective (OverconvergentRing p) (OverconvergentField p)).comp
    (ofTateDisk_injective hr)

lemma ofTateDiskField_restrict {p : ℕ} [Fact p.Prime] {r₁ r₂ : PosReal}
    (hr₁ : 1 < r₁.val) (hr₂ : 1 < r₂.val) (hle : r₁.val ≤ r₂.val) (f : TateDisk p r₂) :
    ofTateDiskField (p := p) hr₁ (TateDisk.restrict hle f) = ofTateDiskField (p := p) hr₂ f :=
  congr_arg (algebraMap (OverconvergentRing p) (OverconvergentField p))
    (ofTateDisk_restrict hr₁ hr₂ hle f)

lemma overconvergentFieldDeriv_ofTateDiskField {p : ℕ} [Fact p.Prime] {r : PosReal}
    (hr : 1 < r.val) (f : TateDisk p r) :
    overconvergentFieldDeriv p (ofTateDiskField (p := p) hr f) =
      ofTateDiskField (p := p) hr (TateDisk.D f) := by
  rw [ofTateDiskField_apply, overconvergentFieldDeriv_algebraMap, overconvergentDeriv_ofTateDisk,
    ofTateDiskField_apply]

/-- Canonical embedding `OverconvergentField p →ₐ[ℂ_[p]] FormalField p`. -/
def toFormalField (p : ℕ) [Fact p.Prime] : OverconvergentField p →ₐ[ℂ_[p]] FormalField p :=
  liftFractionAlgHom (OverconvergentRing p).val Subtype.val_injective

@[simp]
lemma toFormalField_algebraMap {p : ℕ} [Fact p.Prime] (f : OverconvergentRing p) :
    toFormalField p (algebraMap (OverconvergentRing p) (OverconvergentField p) f) =
      algebraMap (PowerSeries ℂ_[p]) (FormalField p) f.val :=
  liftFractionAlgHom_algebraMap (OverconvergentRing p).val Subtype.val_injective f

lemma toFormalField_ofTateDiskField {p : ℕ} [Fact p.Prime] {r : PosReal} (hr : 1 < r.val)
    (f : TateDisk p r) :
    toFormalField p (ofTateDiskField (p := p) hr f) =
      algebraMap (PowerSeries ℂ_[p]) (FormalField p) (TateDisk.toPowerSeries f) :=
  toFormalField_algebraMap (ofTateDisk hr f)

lemma toFormalField_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (toFormalField p) :=
  (toFormalField p).toRingHom.injective

lemma formalFieldDeriv_toFormalField {p : ℕ} [Fact p.Prime] (x : OverconvergentField p) :
    formalFieldDeriv p (toFormalField p x) = toFormalField p (overconvergentFieldDeriv p x) :=
  fractionRingDeriv_liftFractionAlgHom (OverconvergentRing p).val Subtype.val_injective
    (fun _ => rfl) x

/-- The constant field of `(OverconvergentField p, overconvergentFieldDeriv p)` is `ℂ_[p]`. -/
theorem isConstField_overconvergentField (p : ℕ) [Fact p.Prime] :
    IsConstField ℂ_[p] (OverconvergentField p) (overconvergentFieldDeriv p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := OverconvergentRing p) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbL : algebraMap (OverconvergentRing p) (OverconvergentField p) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have hmul : algebraMap (OverconvergentRing p) (OverconvergentField p) a /
      algebraMap (OverconvergentRing p) (OverconvergentField p) b *
      algebraMap (OverconvergentRing p) (OverconvergentField p) b =
      algebraMap (OverconvergentRing p) (OverconvergentField p) a :=
    div_mul_cancel₀ _ hbL
  have hD := congr_arg (overconvergentFieldDeriv p) hmul
  rw [Derivation.leibniz, hx, smul_zero, add_zero, smul_eq_mul,
    overconvergentFieldDeriv_algebraMap, overconvergentFieldDeriv_algebraMap] at hD
  have hD' : overconvergentDeriv p a * b = a * overconvergentDeriv p b := by
    apply IsFractionRing.injective (OverconvergentRing p) (OverconvergentField p)
    have hmul' := congr_arg (· * algebraMap (OverconvergentRing p) (OverconvergentField p) b) hD
    rw [mul_right_comm, div_mul_cancel₀ _ hbL] at hmul'
    simpa only [map_mul] using hmul'.symm
  have hb1 : (b : PowerSeries ℂ_[p]) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
  have hD1 : eulerDerivPS p a.val * b.val = a.val * eulerDerivPS p b.val :=
      congr_arg Subtype.val hD'
  obtain ⟨c, hc⟩ := eq_C_mul_of_eulerDerivPS_eq hb1 hD1
  have hab : a = algebraMap ℂ_[p] (OverconvergentRing p) c * b := Subtype.ext hc
  refine ⟨c, ?_⟩
  rw [hab, map_mul, mul_div_cancel_right₀ _ hbL,
    ← IsScalarTower.algebraMap_apply ℂ_[p] (OverconvergentRing p) (OverconvergentField p)]

end Overconvergent

/-! ### Part 3: Formal Gauge Transformation and Uniqueness of Invariant Subspaces -/

section FormalUniqueness

private lemma jordanShiftMatrix_pow_apply {K : Type*} [CommRing K] (n k : ℕ) (i j : Fin n) :
    ((jordanShiftMatrix K n) ^ k) i j = if i.val = j.val + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Fin.val_ne_of_ne h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, jordanShiftMatrix_apply]
    by_cases h : i.val = j.val + (k + 1)
    · have hklt : j.val + k < n := by have := i.isLt; omega
      simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨j.val + k, hklt⟩ : Fin n)]
      · simp [show j.val + (k + 1) = j.val + k + 1 by omega]
      · intro r _ hr
        have hne : r.val ≠ j.val + k := fun h' => hr (Fin.ext h')
        simp [hne]
      · exact fun hnot => absurd (Finset.mem_univ _) hnot
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.val = j.val + k
      · simp [show i.val ≠ r.val + 1 by omega]
      · simp [hr]

lemma jordanShiftMatrix_pow_eq_zero {K : Type*} [CommRing K] (n : ℕ) :
    (jordanShiftMatrix K n) ^ n = 0 := by
  ext i j
  rw [jordanShiftMatrix_pow_apply, Matrix.zero_apply]
  have := i.isLt
  simp [show i.val ≠ j.val + n by omega]

private def adJordan (p n : ℕ) [Fact p.Prime] :
    Module.End ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p]) :=
  LinearMap.mulLeft ℂ_[p] (jordanShiftMatrix ℂ_[p] n) -
    LinearMap.mulRight ℂ_[p] (jordanShiftMatrix ℂ_[p] n)

private lemma adJordan_apply {p : ℕ} [Fact p.Prime] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ_[p]) :
    adJordan p n X = jordanShiftMatrix ℂ_[p] n * X - X * jordanShiftMatrix ℂ_[p] n := rfl

private lemma adJordan_pow_two_mul_eq_zero {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (adJordan p n) ^ (2 * n) = 0 := by
  let G0 : Matrix (Fin n) (Fin n) ℂ_[p] := jordanShiftMatrix ℂ_[p] n
  let L : Module.End ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p]) := LinearMap.mulLeft ℂ_[p] G0
  let R : Module.End ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p]) := LinearMap.mulRight ℂ_[p] G0
  have hcomm : Commute L (-R) := by
    change L * (-R) = (-R) * L
    ext X i j
    change (L (-R X)) i j = (-R (L X)) i j
    simp [L, R, Matrix.mul_assoc]
  have hL_pow : ∀ k (X : Matrix (Fin n) (Fin n) ℂ_[p]), (L ^ k) X = G0 ^ k * X := fun k => by
    induction k with
    | zero => intro X; simp
    | succ k ih =>
      intro X
      rw [pow_succ']; change L ((L ^ k) X) = _
      rw [ih]; simp [L, pow_succ', Matrix.mul_assoc]
  have hR_pow : ∀ k (X : Matrix (Fin n) (Fin n) ℂ_[p]), (R ^ k) X = X * G0 ^ k := fun k => by
    induction k with
    | zero => intro X; simp
    | succ k ih =>
      intro X
      rw [pow_succ']; change R ((R ^ k) X) = _
      rw [ih]; simp [R, pow_succ, Matrix.mul_assoc]
  have hLn : L ^ n = 0 := by
    ext X i j; rw [hL_pow, jordanShiftMatrix_pow_eq_zero, zero_mul]; simp
  have hRn : R ^ n = 0 := by
    ext X i j; rw [hR_pow, jordanShiftMatrix_pow_eq_zero, mul_zero]; simp
  change (L - R) ^ (2 * n) = 0
  rw [sub_eq_add_neg, hcomm.add_pow]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_le : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjn : n ≤ j
  · have hLj : L ^ j = 0 := by
      rw [← Nat.add_sub_of_le hjn, pow_add, hLn, zero_mul]
    simp [hLj]
  · have hge : n ≤ 2 * n - j := by omega
    have hR0 : R ^ (2 * n - j) = 0 := by
      rw [← Nat.add_sub_of_le hge, pow_add, hRn, zero_mul]
    have hRj : (-R) ^ (2 * n - j) = 0 := by
      rw [show -R = (-1 : ℂ_[p]) • R by ext X; simp, smul_pow, hR0, smul_zero]
    simp [hRj]

private def invShiftAd (p n k : ℕ) [Fact p.Prime] :
    Module.End ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p]) :=
  ∑ m ∈ Finset.range (2 * n),
    ((-1 : ℂ_[p]) ^ m * ((k : ℂ_[p]) ^ (m + 1))⁻¹) • (adJordan p n) ^ m

private lemma shiftAd_comp_invShiftAd {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (X : Matrix (Fin n) (Fin n) ℂ_[p]) :
    (k : ℂ_[p]) • invShiftAd p n k X + adJordan p n (invShiftAd p n k X) = X := by
  have hk0 : (k : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n' =>
    let N := 2 * (n' + 1)
    let term : ℕ → Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ_[p] := fun m =>
      ((-1 : ℂ_[p]) ^ m * ((k : ℂ_[p]) ^ m)⁻¹) • ((adJordan p (n' + 1) ^ m) X)
    have h1 : (k : ℂ_[p]) • invShiftAd p (n' + 1) k X = ∑ m ∈ Finset.range N, term m := by
      simp only [invShiftAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul, term]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; rw [pow_succ', mul_inv, ← mul_assoc, mul_comm (k : ℂ_[p]), mul_assoc,
        mul_inv_cancel_left₀ hk0]
    have h2 : adJordan p (n' + 1) (invShiftAd p (n' + 1) k X) =
        - ∑ m ∈ Finset.range N, term (m + 1) := by
      simp only [invShiftAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum,
        map_smul, ← Finset.sum_neg_distrib, term]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hpow : adJordan p (n' + 1) ((adJordan p (n' + 1) ^ m) X) =
          (adJordan p (n' + 1) ^ (m + 1)) X := by
        rw [pow_succ']; rfl
      rw [hpow, ← neg_smul]; congr 1; rw [pow_succ]; ring
    rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_range_sub' term N]
    have hzero : term N = 0 := by
      simp [term, N, adJordan_pow_two_mul_eq_zero]
    simp [hzero, term]

private def gaugeCoeff {p n : ℕ} [Fact p.Prime]
    (Gc : ℕ → Matrix (Fin n) (Fin n) ℂ_[p]) : ℕ → Matrix (Fin n) (Fin n) ℂ_[p]
  | 0 => 1
  | k + 1 =>
    invShiftAd p n (k + 1)
      (- ∑ j : Fin (k + 1), Gc (j.val + 1) * gaugeCoeff Gc (k - j.val))
termination_by m => m

/-- Formal gauge transformation: for any `G ∈ M_n(ℂ_[p][[T]])` with `G(0) = G_0` (the lower-shift
Jordan block), there exists `U ∈ M_n(ℂ_[p][[T]])` with `U(0) = I`, `IsUnit U.det`, and
`D(U) + G * U = U * G_0`. -/
theorem exists_formal_gauge_jordan {p n : ℕ} [Fact p.Prime]
    (G : Matrix (Fin n) (Fin n) (PowerSeries ℂ_[p]))
    (hG0 : ∀ i j, PowerSeries.constantCoeff (G i j) = jordanShiftMatrix ℂ_[p] n i j) :
    ∃ U : Matrix (Fin n) (Fin n) (PowerSeries ℂ_[p]),
      (∀ i j, PowerSeries.constantCoeff (U i j) = (1 : Matrix (Fin n) (Fin n) ℂ_[p]) i j) ∧
      IsUnit U.det ∧
      U.map (eulerDerivPS p) + G * U =
        U * (jordanShiftMatrix ℂ_[p] n).map PowerSeries.C := by
  let Gc : ℕ → Matrix (Fin n) (Fin n) ℂ_[p] := fun m i j => PowerSeries.coeff m (G i j)
  have hGc0 : Gc 0 = jordanShiftMatrix ℂ_[p] n := by
    ext i j; simp [Gc, PowerSeries.coeff_zero_eq_constantCoeff, hG0]
  let Uc : ℕ → Matrix (Fin n) (Fin n) ℂ_[p] := gaugeCoeff Gc
  have hUc0 : Uc 0 = 1 := by simp [Uc, gaugeCoeff]
  have hUc_succ : ∀ k : ℕ, Uc (k + 1) =
      invShiftAd p n (k + 1) (- ∑ j : Fin (k + 1), Gc (j.val + 1) * Uc (k - j.val)) := fun k => by
    simp only [Uc]; rw [gaugeCoeff]
  let U : Matrix (Fin n) (Fin n) (PowerSeries ℂ_[p]) :=
    fun i j => PowerSeries.mk fun m => Uc m i j
  have hU0 : ∀ i j, PowerSeries.constantCoeff (U i j) =
      (1 : Matrix (Fin n) (Fin n) ℂ_[p]) i j := fun i j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [U, hUc0]
  have hUdet : IsUnit U.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hmap : PowerSeries.constantCoeff U.det =
        (U.map (PowerSeries.constantCoeff (R := ℂ_[p]))).det :=
      RingHom.map_det PowerSeries.constantCoeff U
    have hU1 : U.map (PowerSeries.constantCoeff (R := ℂ_[p])) = 1 := by
      ext i j; exact hU0 i j
    rw [hmap, hU1, Matrix.det_one]
    exact isUnit_one
  refine ⟨U, hU0, hUdet, ?_⟩
  ext i j m
  have hcoeff_mul : ∀ (A B : Matrix (Fin n) (Fin n) (PowerSeries ℂ_[p])) (r : ℕ),
      PowerSeries.coeff r ((A * B) i j) =
        ∑ ab ∈ Finset.antidiagonal r,
          ∑ l : Fin n, PowerSeries.coeff ab.1 (A i l) * PowerSeries.coeff ab.2 (B l j) :=
    fun A B r => by
      simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul]
      exact Finset.sum_comm
  simp only [Matrix.add_apply, Matrix.map_apply, map_add, coeff_eulerDerivPS]
  rw [hcoeff_mul G U m, hcoeff_mul U _ m]
  have hRHS : (∑ ab ∈ Finset.antidiagonal m,
      ∑ l : Fin n, PowerSeries.coeff ab.1 (U i l) *
        PowerSeries.coeff ab.2 (((jordanShiftMatrix ℂ_[p] n).map PowerSeries.C) l j)) =
      (Uc m * jordanShiftMatrix ℂ_[p] n) i j := by
    rw [Finset.sum_eq_single (m, 0)]
    · simp only [Matrix.mul_apply, U, PowerSeries.coeff_mk, Matrix.map_apply, PowerSeries.coeff_C,
        ↓reduceIte]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      have h2 : ab.2 ≠ 0 := fun h0 => hne (Prod.ext (by omega) h0)
      simp only [Matrix.map_apply, PowerSeries.coeff_C, h2, ↓reduceIte, mul_zero,
        Finset.sum_const_zero]
    · exact fun hnot => absurd (Finset.mem_antidiagonal (n := m) (a := (m, 0)) |>.mpr (add_zero m))
        hnot
  rw [hRHS]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, U, PowerSeries.coeff_mk, hUc0, Matrix.one_mul]
    rw [← Matrix.mul_one (jordanShiftMatrix ℂ_[p] n), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
  | succ k =>
    have hsplit := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ∑ l : Fin n, PowerSeries.coeff a (G i l) * PowerSeries.coeff b (U l j)) (k + 1)
    rw [hsplit, Finset.sum_range_succ']
    have h0term : (∑ l : Fin n, PowerSeries.coeff 0 (G i l) * PowerSeries.coeff (k + 1) (U l j)) =
        (jordanShiftMatrix ℂ_[p] n * Uc (k + 1)) i j := by
      rw [← hGc0, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Gc, U, PowerSeries.coeff_mk]
    have hrest : (∑ x ∈ Finset.range (k + 1),
        ∑ l : Fin n, PowerSeries.coeff (x + 1) (G i l) *
          PowerSeries.coeff (k + 1 - (x + 1)) (U l j)) =
        (∑ t : Fin (k + 1), Gc (t.val + 1) * Uc (k - t.val)) i j := by
      rw [Matrix.sum_apply,
        Fin.sum_univ_eq_sum_range (fun t => (Gc (t + 1) * Uc (k - t)) i j) (k + 1)]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsub : k + 1 - (t + 1) = k - t := by omega
      rw [hsub, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Gc, U, PowerSeries.coeff_mk]
    simp only [Nat.sub_zero]
    rw [h0term, hrest]
    have hshift := congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ_[p] => M i j)
      (shiftAd_comp_invShiftAd (p := p) (n := n) (k := k + 1) (Nat.succ_pos k)
        (- ∑ t : Fin (k + 1), Gc (t.val + 1) * Uc (k - t.val)))
    rw [← hUc_succ k, adJordan_apply] at hshift
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, U, PowerSeries.coeff_mk] at hshift ⊢
    linear_combination hshift

/-- The standard `d`-dimensional tail subspace `{ v | ∀ j < n - d, v j = 0 }` of
`(Fin n → FormalField p)`. -/
def formalTailSubspace (p n d : ℕ) [Fact p.Prime] :
    Submodule (FormalField p) (Fin n → FormalField p) where
  carrier := { v | ∀ j : Fin n, j.val < n - d → v j = 0 }
  zero_mem' _ _ := rfl
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  smul_mem' c _ ha j hj := by simp [ha j hj]

@[simp]
lemma mem_formalTailSubspace {p n d : ℕ} [Fact p.Prime] {v : Fin n → FormalField p} :
    v ∈ formalTailSubspace p n d ↔ ∀ j : Fin n, j.val < n - d → v j = 0 := Iff.rfl

lemma finrank_formalTailSubspace {p n d : ℕ} [Fact p.Prime] (hd : d ≤ n) :
    Module.finrank (FormalField p) (formalTailSubspace p n d) = d := by
  let e : (Fin d → FormalField p) ≃ₗ[FormalField p] formalTailSubspace p n d :=
    { toFun := fun w => ⟨fun j => if h : n - d ≤ j.val then w ⟨j.val - (n - d), by omega⟩ else 0,
        fun j hj => by simp [show ¬ n - d ≤ j.val by omega]⟩
      invFun := fun v i => v.val ⟨n - d + i.val, by omega⟩
      map_add' := fun w₁ w₂ => by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c w => by ext j; dsimp; split_ifs <;> simp
      left_inv := fun w => by
        ext i; simp only [Nat.le_add_right, ↓reduceDIte, Nat.add_sub_cancel_left]
      right_inv := fun v => by
        ext j; dsimp
        split_ifs with h
        · exact congr_arg v.val (Fin.ext (by dsimp; omega))
        · exact (v.property j (by omega)).symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma jordanShift_mulVec_apply {K : Type*} [CommRing K] {n : ℕ}
    (v : Fin n → K) (i : Fin n) :
    (jordanShiftMatrix K n *ᵥ v) i =
      if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : 0 < i.val
  · simp only [h, ↓reduceDIte]
    have hlt : i.val - 1 < n := by have := i.isLt; omega
    rw [Finset.sum_eq_single (⟨i.val - 1, hlt⟩ : Fin n)]
    · simp [jordanShiftMatrix_apply, Nat.sub_add_cancel h]
    · intro j _ hj
      have hne : i.val ≠ j.val + 1 := fun heq => hj (Fin.ext (by dsimp; omega))
      simp [jordanShiftMatrix_apply, hne]
    · exact fun hnot => absurd (Finset.mem_univ _) hnot
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [jordanShiftMatrix_apply, show i.val ≠ j.val + 1 by omega]

/-- Formal uniqueness for the nilpotent Jordan connection `D + G_0`: every `d`-dimensional
`(D + G_0)`-invariant subspace of `(Fin n → FormalField p)` equals `formalTailSubspace p n d`. -/
theorem eq_formalTailSubspace_of_jordan_invariant {p n d : ℕ} [Fact p.Prime]
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (W : Submodule (FormalField p) (Fin n → FormalField p))
    (hdim : Module.finrank (FormalField p) W = d)
    (hinv : ∀ v ∈ W,
      (fun i => formalFieldDeriv p (v i) +
        (jordanShiftMatrix (FormalField p) n *ᵥ v) i) ∈ W) :
    W = formalTailSubspace p n d := by
  classical
  have hne_bot : W ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hdim; omega
  obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hex_idx : ∃ k : ℕ, ∃ hk : k < n, ∃ v ∈ W, v ⟨k, hk⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv₀_ne (funext fun i => hall i.val i.isLt v₀ hv₀W)
  let m := Nat.find hex_idx
  have hm_spec := Nat.find_spec hex_idx
  obtain ⟨hm_lt, v_init, hv_initW, hv_init_ne⟩ := hm_spec
  have hW_sub : W ≤ formalTailSubspace p n (n - m) := by
    intro v hv j hj
    have hjm : j.val < m := by omega
    by_contra hne
    exact Nat.find_min hex_idx hjm ⟨j.isLt, v, hv, hne⟩
  have hd_le : d ≤ n - m := by
    rw [← hdim, ← finrank_formalTailSubspace (p := p) (Nat.sub_le n m)]
    exact Submodule.finrank_mono hW_sub
  -- Inductively build vectors `e_t ∈ W` with leading nonzero entry at `m + t`.
  have hstep : ∀ t : ℕ, ∀ hlt : m + t < n,
      ∃ v ∈ W, (∀ j : Fin n, j.val < m + t → v j = 0) ∧ v ⟨m + t, hlt⟩ ≠ 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨v_init, hv_initW, fun j hj => hW_sub hv_initW j (by omega), hv_init_ne⟩
    | succ t ih =>
      intro hlt
      have hlt_prev : m + t < n := by omega
      obtain ⟨v, hvW, hv_lt, hv_ne⟩ := ih hlt_prev
      let v₁ : Fin n → FormalField p := (v ⟨m + t, hlt_prev⟩)⁻¹ • v
      have hv₁W : v₁ ∈ W := W.smul_mem _ hvW
      have hv₁_lt : ∀ j : Fin n, j.val < m + t → v₁ j = 0 := fun j hj => by
        simp [v₁, hv_lt j hj]
      have hv₁_eq : v₁ ⟨m + t, hlt_prev⟩ = 1 := by
        simp [v₁, inv_mul_cancel₀ hv_ne]
      let w : Fin n → FormalField p :=
        fun i => formalFieldDeriv p (v₁ i) + (jordanShiftMatrix (FormalField p) n *ᵥ v₁) i
      have hwW : w ∈ W := hinv v₁ hv₁W
      refine ⟨w, hwW, fun j hj => ?_, ?_⟩
      · simp only [w, jordanShift_mulVec_apply]
        by_cases hjm : j.val < m + t
        · rw [hv₁_lt j hjm, map_zero, zero_add]
          split_ifs with hpos
          · exact hv₁_lt ⟨j.val - 1, by have := j.isLt; omega⟩ (by dsimp; omega)
          · rfl
        · have hj_eq : j = ⟨m + t, hlt_prev⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq, hv₁_eq, Derivation.map_one_eq_zero, zero_add]
          split_ifs with hpos
          · exact hv₁_lt ⟨m + t - 1, by omega⟩ (by dsimp at hpos ⊢; omega)
          · rfl
      · simp only [w, jordanShift_mulVec_apply]
        have hpos : 0 < m + (t + 1) := by omega
        simp only [hpos, ↓reduceDIte]
        have hidx : (⟨m + (t + 1) - 1, by omega⟩ : Fin n) = ⟨m + t, hlt_prev⟩ := Fin.ext rfl
        rw [hidx, hv₁_eq]
        intro h0
        exact not_exists_formalFieldDeriv_eq_neg_one
          ⟨v₁ ⟨m + (t + 1), hlt⟩, eq_neg_of_add_eq_zero_left h0⟩
  let b : Fin (n - m) → W := fun t =>
    ⟨(hstep t.val (by omega)).choose, (hstep t.val (by omega)).choose_spec.1⟩
  have hb_lt : ∀ (t : Fin (n - m)) (j : Fin n), j.val < m + t.val → (b t).val j = 0 :=
    fun t => (hstep t.val (by omega)).choose_spec.2.1
  have hb_ne : ∀ (t : Fin (n - m)), (b t).val ⟨m + t.val, by omega⟩ ≠ 0 :=
    fun t => (hstep t.val (by omega)).choose_spec.2.2
  have hb_li : LinearIndependent (FormalField p) b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : ∀ k : ℕ, ∀ hk : k < n - m, c ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        have hev := congr_arg (fun x : W => x.val ⟨m + k, by omega⟩) hc
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (n - m))] at hev
        · exact (mul_eq_zero.mp hev).resolve_right (hb_ne ⟨k, hk⟩)
        · intro t _ ht
          by_cases htk : t.val < k
          · rw [ih t.val htk (by omega), zero_mul]
          · have hlt' : m + k < m + t.val := by
              have hne : t.val ≠ k := fun h => ht (Fin.ext h)
              omega
            rw [hb_lt t ⟨m + k, by omega⟩ hlt', mul_zero]
        · exact fun hnot => absurd (Finset.mem_univ _) hnot
    intro t; exact hzero t.val t.isLt
  have hnm_le : n - m ≤ d := by
    rw [← hdim]
    simpa [Fintype.card_fin] using hb_li.fintype_card_le_finrank
  have hmeq : n - m = d := le_antisymm hnm_le hd_le
  have hsub' : W ≤ formalTailSubspace p n d := hmeq ▸ hW_sub
  exact Submodule.eq_of_le_of_finrank_eq hsub' (by rw [hdim, finrank_formalTailSubspace hdn])

/-- **Formal uniqueness of `(D + G)`-invariant subspaces**: if `G ∈ M_n(ℂ_[p][[T]])` has constant
term `G(0) = G_0` (the lower-shift Jordan block), then for any `1 ≤ d ≤ n`, there is at most one
`d`-dimensional `(D + G)`-invariant subspace of `(Fin n → FormalField p)`. -/
theorem eq_of_formal_invariant_finrank {p n d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (G : Matrix (Fin n) (Fin n) (PowerSeries ℂ_[p]))
    (hG0 : ∀ i j, PowerSeries.constantCoeff (G i j) = jordanShiftMatrix ℂ_[p] n i j)
    (W₁ W₂ : Submodule (FormalField p) (Fin n → FormalField p))
    (hdim₁ : Module.finrank (FormalField p) W₁ = d)
    (hdim₂ : Module.finrank (FormalField p) W₂ = d)
    (hinv₁ : ∀ v ∈ W₁,
      (fun i => formalFieldDeriv p (v i) +
        (G.map (algebraMap (PowerSeries ℂ_[p]) (FormalField p)) *ᵥ v) i) ∈ W₁)
    (hinv₂ : ∀ v ∈ W₂,
      (fun i => formalFieldDeriv p (v i) +
        (G.map (algebraMap (PowerSeries ℂ_[p]) (FormalField p)) *ᵥ v) i) ∈ W₂) :
    W₁ = W₂ := by
  obtain ⟨U, _, hUdet, hUode⟩ := exists_formal_gauge_jordan (p := p) G hG0
  let ι := algebraMap (PowerSeries ℂ_[p]) (FormalField p)
  let Uf : Matrix (Fin n) (Fin n) (FormalField p) := U.map ι
  let Gf : Matrix (Fin n) (Fin n) (FormalField p) := G.map ι
  have hUf_unit : IsUnit Uf.det := by
    have hdet : Uf.det = ι U.det := (RingHom.map_det ι U).symm
    rw [hdet]; exact hUdet.map ι
  let Φ : (Fin n → FormalField p) ≃ₗ[FormalField p] (Fin n → FormalField p) :=
    { toFun := fun w => Uf *ᵥ w
      invFun := fun v => Uf⁻¹ *ᵥ v
      map_add' := fun _ _ => Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _
      left_inv := fun w => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Uf hUf_unit, Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Uf hUf_unit, Matrix.one_mulVec] }
  have hUf_ode : Uf.map (formalFieldDeriv p) + Gf * Uf =
      Uf * jordanShiftMatrix (FormalField p) n := by
    have hmap := congr_arg (Matrix.map · ι) hUode
    have h1 : (U.map (eulerDerivPS p)).map ι = Uf.map (formalFieldDeriv p) := by
      ext i j; simp [Uf, ι]
    have h2 : (G * U).map ι = Gf * Uf := Matrix.map_mul
    have h3 : (U * (jordanShiftMatrix ℂ_[p] n).map PowerSeries.C).map ι =
        Uf * jordanShiftMatrix (FormalField p) n := by
      rw [Matrix.map_mul]; congr 1
      ext i j; simp only [Matrix.map_apply, jordanShiftMatrix_apply]
      split_ifs <;> simp
    have hadd : (U.map (eulerDerivPS p) + G * U).map ι =
        (U.map (eulerDerivPS p)).map ι + (G * U).map ι := by
      ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
    rw [hadd, h1, h2, h3] at hmap
    exact hmap
  have hconj : ∀ w : Fin n → FormalField p,
      (fun i => formalFieldDeriv p ((Φ w) i) + (Gf *ᵥ (Φ w)) i) =
      Φ (fun i => formalFieldDeriv p (w i) + (jordanShiftMatrix (FormalField p) n *ᵥ w) i) := by
    intro w; ext i
    have hD_mulVec : formalFieldDeriv p ((Uf *ᵥ w) i) =
        ((Uf.map (formalFieldDeriv p)) *ᵥ w) i + (Uf *ᵥ (fun j => formalFieldDeriv p (w j))) i := by
      simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
        Matrix.map_apply, Finset.sum_add_distrib]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hassoc1 : (Gf *ᵥ (Uf *ᵥ w)) i = ((Gf * Uf) *ᵥ w) i := by rw [Matrix.mulVec_mulVec]
    have hassoc2 : (Uf *ᵥ (jordanShiftMatrix (FormalField p) n *ᵥ w)) i =
        ((Uf * jordanShiftMatrix (FormalField p) n) *ᵥ w) i := by rw [Matrix.mulVec_mulVec]
    change formalFieldDeriv p ((Uf *ᵥ w) i) + (Gf *ᵥ (Uf *ᵥ w)) i =
      (Uf *ᵥ ((fun j => formalFieldDeriv p (w j)) + jordanShiftMatrix (FormalField p) n *ᵥ w)) i
    rw [Matrix.mulVec_add, Pi.add_apply, hD_mulVec, hassoc1, hassoc2,
      ← hUf_ode, Matrix.add_mulVec, Pi.add_apply]
    ring
  have hcomap_eq : ∀ (W : Submodule (FormalField p) (Fin n → FormalField p)),
      Module.finrank (FormalField p) W = d →
      (∀ v ∈ W, (fun i => formalFieldDeriv p (v i) + (Gf *ᵥ v) i) ∈ W) →
      W.comap Φ.toLinearMap = formalTailSubspace p n d := by
    intro W hdim hinv
    refine eq_formalTailSubspace_of_jordan_invariant hd1 hdn (W.comap Φ.toLinearMap) ?_ ?_
    · have hmap : (W.comap Φ.toLinearMap).map Φ.toLinearMap = W :=
        Submodule.map_comap_eq_self (by simp [LinearEquiv.range])
      calc
        Module.finrank (FormalField p) (W.comap Φ.toLinearMap)
          = Module.finrank (FormalField p) ((W.comap Φ.toLinearMap).map Φ.toLinearMap) :=
            (Submodule.equivMapOfInjective Φ.toLinearMap Φ.injective _).finrank_eq
        _ = Module.finrank (FormalField p) W := by rw [hmap]
        _ = d := hdim
    · intro w hw
      change Φ (fun i => formalFieldDeriv p (w i) +
        (jordanShiftMatrix (FormalField p) n *ᵥ w) i) ∈ W
      rw [← hconj w]
      exact hinv (Φ w) hw
  have heq := (hcomap_eq W₁ hdim₁ hinv₁).trans (hcomap_eq W₂ hdim₂ hinv₂).symm
  have hmap1 : (W₁.comap Φ.toLinearMap).map Φ.toLinearMap = W₁ :=
    Submodule.map_comap_eq_self (by simp [LinearEquiv.range])
  have hmap2 : (W₂.comap Φ.toLinearMap).map Φ.toLinearMap = W₂ :=
    Submodule.map_comap_eq_self (by simp [LinearEquiv.range])
  rw [← hmap1, ← hmap2, heq]

end FormalUniqueness

end Dwork

end
