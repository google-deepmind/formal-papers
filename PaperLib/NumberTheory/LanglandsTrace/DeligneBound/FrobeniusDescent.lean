module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.OverconvergentField

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Primitive `p`-th Root, `ζ`-Norming Frobenius Descent, and Radius Extension

This module establishes the two analytic-algebraic Frobenius descent results for Dwork's
overconvergent connection `D + G`:

1. **Primitive `p`-th root and `ζ`-norming descent**:
   `Dwork.exists_primitive_p_root`, formal Frobenius `Dwork.frobFormal`, and
   `Dwork.descend_frob_of_tateDisk_frac`, proving that if `f(T^p) ∈ Frac(TateDisk p ρ)` then
   `f ∈ Frac(TateDisk p (ρ^p))`.
2. **Pivot basis and Frobenius radius extension**:
   `Dwork.exists_pivot_basis_matrix` and `Dwork.exists_tateDisk_basis_of_invariant`, proving that
   any `d`-dimensional `(D + G)`-invariant subspace `W ⊆ (OverconvergentField p)^n` (`1 ≤ d < n`)
   has a pivot basis whose entries all lie in `Frac(TateDisk p (r_c^p))`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Matrix Polynomial

lemma PosReal.le_pow {r : PosReal} (hr : 1 ≤ r.val) {k : ℕ} (hk : 1 ≤ k) :
    r.val ≤ (PosReal.pow r k).val := by
  simpa [PosReal.pow_val] using le_self_pow₀ hr (by omega)

/-! ### Part 1: Primitive `p`-th Root, Formal Frobenius, and `ζ`-Norming Descent -/

section FrobDescent

/-- There exists a primitive `p`-th root of unity in `ℂ_[p]`. -/
theorem exists_primitive_p_root (p : ℕ) [Fact p.Prime] :
    ∃ ζ : ℂ_[p], ζ ^ p = 1 ∧ ζ ≠ 1 := by
  have hp : p.Prime := Fact.out
  let P : Polynomial ℂ_[p] := ∑ k ∈ Finset.range p, Polynomial.X ^ k
  have hPdeg : P.degree ≠ 0 := by
    have hcoeff : P.coeff (p - 1) = 1 := by
      have hsum : P.coeff (p - 1) =
          ∑ k ∈ Finset.range p, ((Polynomial.X : Polynomial ℂ_[p]) ^ k).coeff (p - 1) := by
        simp [P]
      rw [hsum, Finset.sum_eq_single (p - 1)]
      · simp
      · intro k _ hk; rw [Polynomial.coeff_X_pow]; simp [hk.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.sub_lt hp.pos one_pos)) hnot
    have hge : ((p - 1 : ℕ) : WithBot ℕ) ≤ P.degree :=
      Polynomial.le_degree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    have hpos : (0 : WithBot ℕ) < ((p - 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
    exact (hpos.trans_le hge).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P hPdeg
  have hsum : ∑ k ∈ Finset.range p, ζ ^ k = 0 := by
    have hev : P.eval ζ = ∑ k ∈ Finset.range p, ζ ^ k := by
      change Polynomial.evalRingHom ζ (∑ k ∈ Finset.range p, Polynomial.X ^ k) = _
      simp only [map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    rw [← hev]; exact hζ
  have hpow : ζ ^ p = 1 := by
    have hgeom : (∑ k ∈ Finset.range p, ζ ^ k) * (ζ - 1) = ζ ^ p - 1 := geom_sum_mul ζ p
    rw [hsum, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hne : ζ ≠ 1 := by
    intro h1
    rw [h1] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact Nat.cast_ne_zero.mpr hp.ne_zero hsum
  exact ⟨ζ, hpow, hne⟩

private lemma norm_eq_one_of_pow_eq_one {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζp : ζ ^ p = 1) : ‖ζ‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hpow : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζp, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖ζ‖ ^ p < 1 := pow_lt_one₀ (norm_nonneg ζ) hlt hp.ne_zero
    linarith
  · have : 1 < ‖ζ‖ ^ p := one_lt_pow₀ hgt hp.ne_zero
    linarith

private lemma pow_ne_one_of_not_dvd {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) {m : ℕ} (hnd : ¬ p ∣ m) : ζ ^ m ≠ 1 := by
  have hord : orderOf ζ = p := orderOf_eq_prime hζp hζ1
  intro h1
  exact hnd (hord ▸ orderOf_dvd_of_pow_eq_one h1)

/-- Formal Frobenius endomorphism `f(T) ↦ f(T^p)` on `PowerSeries ℂ_[p]`. -/
def frobPS (p : ℕ) [Fact p.Prime] : PowerSeries ℂ_[p] →ₐ[ℂ_[p]] PowerSeries ℂ_[p] where
  toFun f := PowerSeries.mk fun k => if p ∣ k then PowerSeries.coeff (k / p) f else 0
  map_one' := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    ext k; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hd h0
      · exact absurd h0 (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd) hp).ne'
      · rfl
      · rfl
  map_mul' f g := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    ext k; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    split_ifs with hd
    · obtain ⟨n, rfl⟩ := hd; rw [Nat.mul_div_cancel_left n hp]; symm
      rw [← Finset.sum_filter_of_ne (p := fun ij => p ∣ ij.1 ∧ p ∣ ij.2)]
      · refine Finset.sum_nbij' (fun ij => (ij.1 / p, ij.2 / p))
          (fun ab => (p * ab.1, p * ab.2)) ?_ ?_ ?_ ?_ ?_
        · intro ij hij; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij ⊢
          obtain ⟨a, ha⟩ := hij.2.1; obtain ⟨b, hb⟩ := hij.2.2
          rw [ha, hb, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
          exact Nat.eq_of_mul_eq_mul_left hp (by linarith)
        · intro ab hab; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
          exact ⟨by rw [← mul_add, hab], dvd_mul_right p _, dvd_mul_right p _⟩
        · intro ij hij; simp only [Finset.mem_filter] at hij
          ext <;> dsimp <;> exact Nat.mul_div_cancel' (by first | exact hij.2.1 | exact hij.2.2)
        · intro ab _; ext <;> dsimp <;> exact Nat.mul_div_cancel_left _ hp
        · intro ij hij; simp only [Finset.mem_filter] at hij; simp [hij.2.1, hij.2.2]
      · intro ij _ hne; by_contra hnot; apply hne
        by_cases h1 : p ∣ ij.1
        · simp [h1, show ¬ p ∣ ij.2 from fun h2 => hnot ⟨h1, h2⟩]
        · simp [h1]
    · exact (Finset.sum_eq_zero fun ij hij => by
        by_cases h1 : p ∣ ij.1
        · have h2 : ¬ p ∣ ij.2 := fun h2 => hd (Finset.mem_antidiagonal.mp hij ▸ dvd_add h1 h2)
          simp [h1, h2]
        · simp [h1]).symm
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp
  commutes' c := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    ext k; simp only [PowerSeries.coeff_mk, PowerSeries.algebraMap_eq, PowerSeries.coeff_C]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hd h0
      · exact absurd h0 (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd) hp).ne'
      · rfl
      · rfl

@[simp]
lemma coeff_frobPS (p : ℕ) [Fact p.Prime] (f : PowerSeries ℂ_[p]) (k : ℕ) :
    PowerSeries.coeff k (frobPS p f) = if p ∣ k then PowerSeries.coeff (k / p) f else 0 := by
  simp [frobPS]

lemma frobPS_injective (p : ℕ) [Fact p.Prime] : Function.Injective (frobPS p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  intro f g h; ext k
  have hc := congr_arg (PowerSeries.coeff (p * k)) h
  simpa [dvd_mul_right, Nat.mul_div_cancel_left k hp] using hc

lemma frobPS_toPowerSeries {p : ℕ} [Fact p.Prime] {r : PosReal}
    (f : TateDisk p (PosReal.pow r p)) :
    frobPS p (TateDisk.toPowerSeries f) =
      TateDisk.toPowerSeries (TateDisk.frob p (Fact.out : p.Prime).pos f) := by
  ext k; simp

lemma eulerDerivPS_frobPS {p : ℕ} [Fact p.Prime] (f : PowerSeries ℂ_[p]) :
    eulerDerivPS p (frobPS p f) = (p : ℂ_[p]) • frobPS p (eulerDerivPS p f) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ext k; simp only [coeff_eulerDerivPS, coeff_frobPS, map_smul, smul_eq_mul]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hp, Nat.cast_mul]; ring
  · simp

/-- Formal Frobenius `f(T) ↦ f(T^p)` on `FormalField p`. -/
def frobFormal (p : ℕ) [Fact p.Prime] : FormalField p →ₐ[ℂ_[p]] FormalField p :=
  liftFractionAlgHom (frobPS p) (frobPS_injective p)

@[simp]
lemma frobFormal_algebraMap (p : ℕ) [Fact p.Prime] (f : PowerSeries ℂ_[p]) :
    frobFormal p (algebraMap (PowerSeries ℂ_[p]) (FormalField p) f) =
      algebraMap (PowerSeries ℂ_[p]) (FormalField p) (frobPS p f) :=
  liftFractionAlgHom_algebraMap (frobPS p) (frobPS_injective p) f

lemma formalFieldDeriv_frobFormal {p : ℕ} [Fact p.Prime] (x : FormalField p) :
    formalFieldDeriv p (frobFormal p x) = (p : ℂ_[p]) • frobFormal p (formalFieldDeriv p x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ_[p]) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbF : algebraMap (PowerSeries ℂ_[p]) (FormalField p) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have hfbF : algebraMap (PowerSeries ℂ_[p]) (FormalField p) (frobPS p b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      ((map_ne_zero_iff _ (frobPS_injective p)).mpr hb0)
  simp only [map_div₀, frobFormal_algebraMap, formalFieldDeriv_div hbF, formalFieldDeriv_div hfbF,
    formalFieldDeriv_algebraMap, eulerDerivPS_frobPS, map_sub, map_mul, map_pow]
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  simp only [map_mul, ← IsScalarTower.algebraMap_apply ℂ_[p] (PowerSeries ℂ_[p]) (FormalField p)]
  ring

/-- Canonical `ℂ_[p]`-algebra embedding `FractionRing (TateDisk p ρ) →ₐ[ℂ_[p]] FormalField p`. -/
def tateFracToFormal (p : ℕ) [Fact p.Prime] (ρ : PosReal) :
    FractionRing (TateDisk p ρ) →ₐ[ℂ_[p]] FormalField p :=
  liftFractionAlgHom (TateDisk.toPowerSeries (p := p) (r := ρ)) TateDisk.toPowerSeries_injective

@[simp]
lemma tateFracToFormal_algebraMap (p : ℕ) [Fact p.Prime] (ρ : PosReal) (f : TateDisk p ρ) :
    tateFracToFormal p ρ (algebraMap (TateDisk p ρ) (FractionRing (TateDisk p ρ)) f) =
      algebraMap (PowerSeries ℂ_[p]) (FormalField p) (TateDisk.toPowerSeries f) :=
  liftFractionAlgHom_algebraMap _ TateDisk.toPowerSeries_injective f

private def rotPS {p : ℕ} [Fact p.Prime] (ζ : ℂ_[p]) :
    PowerSeries ℂ_[p] →ₐ[ℂ_[p]] PowerSeries ℂ_[p] where
  toFun f := PowerSeries.mk fun k => ζ ^ k * PowerSeries.coeff k f
  map_one' := by
    ext k; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]; split_ifs with h <;> simp [h]
  map_mul' f g := by
    ext n; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp [mul_add]
  commutes' c := by
    ext k; simp only [PowerSeries.coeff_mk, PowerSeries.algebraMap_eq, PowerSeries.coeff_C]
    split_ifs with h <;> simp [h]

private lemma rotPS_injective {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : ζ ≠ 0) :
    Function.Injective (rotPS (p := p) ζ) := fun f g h => PowerSeries.ext fun k =>
  mul_left_cancel₀ (pow_ne_zero k hζ) (by simpa [rotPS] using congr_arg (PowerSeries.coeff k) h)

private lemma rotPS_frobPS {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζp : ζ ^ p = 1)
    (f : PowerSeries ℂ_[p]) : rotPS ζ (frobPS p f) = frobPS p f := by
  ext k; simp only [rotPS, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, coeff_frobPS]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd; rw [pow_mul, hζp, one_pow, one_mul]
  · rw [mul_zero]

private def rotTateDisk {p : ℕ} [Fact p.Prime] {ρ : PosReal} (ζ : ℂ_[p]) (hζ : ‖ζ‖ = 1) :
    TateDisk p ρ →ₐ[ℂ_[p]] TateDisk p ρ where
  toFun f := TateDisk.ofFun (fun k => ζ ^ k * f.coeff k) <| by
    refine (TateDisk.tendsto_coeff_zero f).congr fun k => ?_
    rw [norm_mul, norm_pow, hζ, one_pow, one_mul]
  map_one' := TateDisk.ext fun k => by
    simp only [TateDisk.coeff_ofFun, TateDisk.coeff_one]; split_ifs with h <;> simp [h]
  map_mul' f g := TateDisk.ext fun n => by
    simp only [TateDisk.coeff_ofFun, TateDisk.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  map_zero' := TateDisk.ext fun k => by simp
  map_add' f g := TateDisk.ext fun k => by simp [mul_add]
  commutes' c := TateDisk.ext fun k => by
    simp only [TateDisk.coeff_ofFun, TateDisk.coeff_algebraMap]; split_ifs with h <;> simp [h]

private lemma coeff_rotTateDisk {p : ℕ} [Fact p.Prime] {ρ : PosReal} (ζ : ℂ_[p]) (hζ : ‖ζ‖ = 1)
    (f : TateDisk p ρ) (k : ℕ) : (rotTateDisk ζ hζ f).coeff k = ζ ^ k * f.coeff k := rfl

private lemma rotTateDisk_injective {p : ℕ} [Fact p.Prime] {ρ : PosReal} {ζ : ℂ_[p]}
    (hζ : ‖ζ‖ = 1) : Function.Injective (rotTateDisk (p := p) (ρ := ρ) ζ hζ) := by
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζ; norm_num at hζ
  intro f g h; ext k
  exact mul_left_cancel₀ (pow_ne_zero k hζ0)
    (by simpa [coeff_rotTateDisk] using congr_arg (fun u => u.coeff k) h)

private lemma toPowerSeries_rotTateDisk {p : ℕ} [Fact p.Prime] {ρ : PosReal} (ζ : ℂ_[p])
    (hζ : ‖ζ‖ = 1) (f : TateDisk p ρ) :
    TateDisk.toPowerSeries (rotTateDisk ζ hζ f) = rotPS ζ (TateDisk.toPowerSeries f) := by
  ext k; simp [rotPS, coeff_rotTateDisk]

private lemma eq_frob_U_of_rotTateDisk_eq {p : ℕ} [Fact p.Prime] {ρ : PosReal}
    {ζ : ℂ_[p]} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) (hζn : ‖ζ‖ = 1)
    {f : TateDisk p ρ} (hfix : rotTateDisk ζ hζn f = f) :
    f = TateDisk.frob p (Fact.out : p.Prime).pos (TateDisk.U p (Fact.out : p.Prime).pos f) := by
  ext k; simp only [TateDisk.coeff_frob, TateDisk.coeff_U]
  split_ifs with hd
  · rw [Nat.mul_div_cancel' hd]
  · have hc : ζ ^ k * f.coeff k = f.coeff k := by
      simpa [coeff_rotTateDisk] using congr_arg (fun u => u.coeff k) hfix
    have hfac : (ζ ^ k - 1) * f.coeff k = 0 := by linear_combination hc
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (pow_ne_one_of_not_dvd hζp hζ1 hd))

/-- **`ζ`-norming Frobenius descent**: if `frobFormal p x ∈ Frac(TateDisk p ρ)`, then
`x ∈ Frac(TateDisk p (ρ^p))`. -/
theorem descend_frob_of_tateDisk_frac {p : ℕ} [Fact p.Prime] {ρ : PosReal} {x : FormalField p}
    (hx : frobFormal p x ∈ Set.range (tateFracToFormal p ρ)) :
    x ∈ Set.range (tateFracToFormal p (PosReal.pow ρ p)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p ρ) y
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨ζ, hζp, hζ1⟩ := exists_primitive_p_root p
  have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζp
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hζn; norm_num at hζn
  have hζjn : ∀ j : ℕ, ‖ζ ^ j‖ = 1 := fun j => by rw [norm_pow, hζn, one_pow]
  let rotF : FormalField p →ₐ[ℂ_[p]] FormalField p :=
    liftFractionAlgHom (rotPS ζ) (rotPS_injective hζ0)
  have hrotF_frob : ∀ z : FormalField p, rotF (frobFormal p z) = frobFormal p z := by
    intro z
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ_[p]) z
    simp only [map_div₀, frobFormal_algebraMap, rotF, liftFractionAlgHom_algebraMap,
      rotPS_frobPS hζp]
  let tail : TateDisk p ρ := ∏ j ∈ Finset.Ico 1 p, rotTateDisk (ζ ^ j) (hζjn j) b
  let btilde : TateDisk p ρ := ∏ j ∈ Finset.range p, rotTateDisk (ζ ^ j) (hζjn j) b
  let atilde : TateDisk p ρ := a * tail
  have hbtilde_eq : btilde = b * tail := by
    have hp0 : 0 < p := hp.pos
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0mem : 0 ∉ Finset.Ico 1 p := by simp
    have hrot0 : rotTateDisk (ζ ^ 0) (hζjn 0) b = b := TateDisk.ext fun k => by
      simp [coeff_rotTateDisk]
    rw [show btilde = ∏ j ∈ insert 0 (Finset.Ico 1 p), rotTateDisk (ζ ^ j) (hζjn j) b by
        rw [← hsplit], Finset.prod_insert h0mem, hrot0]
  have hrot_ne : ∀ j : ℕ, rotTateDisk (ζ ^ j) (hζjn j) b ≠ 0 := fun j =>
    (map_ne_zero_iff _ (rotTateDisk_injective (hζjn j))).mpr hb0
  have htail0 : tail ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hrot_ne j
  have hbtilde0 : btilde ≠ 0 := by rw [hbtilde_eq]; exact mul_ne_zero hb0 htail0
  have hrot_comp : ∀ j : ℕ, rotTateDisk ζ hζn (rotTateDisk (ζ ^ j) (hζjn j) b) =
      rotTateDisk (ζ ^ ((j + 1) % p)) (hζjn ((j + 1) % p)) b := fun j => TateDisk.ext fun k => by
    simp only [coeff_rotTateDisk, ← mul_assoc, ← mul_pow]
    congr 2
    have hmod : ζ ^ (j + 1) = ζ ^ ((j + 1) % p) := by
      conv_lhs => rw [← Nat.div_add_mod (j + 1) p, pow_add, pow_mul, hζp, one_pow, one_mul]
    rw [← hmod, pow_succ']
  have hbtilde_fix : rotTateDisk ζ hζn btilde = btilde := by
    simp only [btilde, map_prod, hrot_comp]
    refine Finset.prod_nbij' (fun j => (j + 1) % p) (fun j => (j + p - 1) % p) ?_ ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro j hj
      have hjlt := Finset.mem_range.mp hj
      by_cases hlast : j + 1 = p
      · simp [hlast, Nat.mod_self, show p - 1 = j by omega, Nat.mod_eq_of_lt hjlt]
      · have hlt : j + 1 < p := by omega
        rw [Nat.mod_eq_of_lt hlt, show j + 1 + p - 1 = j + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    · intro j hj
      have hjlt := Finset.mem_range.mp hj
      by_cases h0 : j = 0
      · subst h0; simp [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos),
          Nat.sub_add_cancel hp.one_le]
      · have hlt : j + p - 1 = (j - 1) + p := by omega
        rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - 1 < p),
          Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.mod_eq_of_lt hjlt]
    · intro _ _; rfl
  let ι := algebraMap (PowerSeries ℂ_[p]) (FormalField p)
  have hfrac_eq : frobFormal p x = ι (TateDisk.toPowerSeries atilde) /
      ι (TateDisk.toPowerSeries btilde) := by
    simp only [map_div₀, tateFracToFormal_algebraMap] at hy
    rw [← hy, hbtilde_eq]
    have htailF : ι (TateDisk.toPowerSeries tail) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        ((map_ne_zero_iff _ TateDisk.toPowerSeries_injective).mpr htail0)
    simp only [atilde, map_mul]
    exact (mul_div_mul_right _ _ htailF).symm
  have hbtildeF : ι (TateDisk.toPowerSeries btilde) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      ((map_ne_zero_iff _ TateDisk.toPowerSeries_injective).mpr hbtilde0)
  have hatilde_eq_mul : ι (TateDisk.toPowerSeries atilde) =
      frobFormal p x * ι (TateDisk.toPowerSeries btilde) :=
    (eq_div_iff hbtildeF).mp hfrac_eq |>.symm
  have hatilde_fix : rotTateDisk ζ hζn atilde = atilde := by
    have hrot_a := congr_arg rotF hatilde_eq_mul
    rw [map_mul rotF (frobFormal p x) _, hrotF_frob] at hrot_a
    have hrot_bt : rotF (ι (TateDisk.toPowerSeries btilde)) =
        ι (TateDisk.toPowerSeries btilde) := by
      simp only [rotF, ι, liftFractionAlgHom_algebraMap, ← toPowerSeries_rotTateDisk ζ hζn,
        hbtilde_fix]
    have hrot_at : rotF (ι (TateDisk.toPowerSeries atilde)) =
        ι (TateDisk.toPowerSeries (rotTateDisk ζ hζn atilde)) := by
      simp only [rotF, ι, liftFractionAlgHom_algebraMap, toPowerSeries_rotTateDisk]
    rw [hrot_at, hrot_bt, ← hatilde_eq_mul] at hrot_a
    exact TateDisk.toPowerSeries_injective (IsFractionRing.injective _ _ hrot_a)
  let a₁ : TateDisk p (PosReal.pow ρ p) := TateDisk.U p hp.pos atilde
  let b₁ : TateDisk p (PosReal.pow ρ p) := TateDisk.U p hp.pos btilde
  have ha₁ : atilde = TateDisk.frob p hp.pos a₁ :=
    eq_frob_U_of_rotTateDisk_eq hζp hζ1 hζn hatilde_fix
  have hb₁ : btilde = TateDisk.frob p hp.pos b₁ :=
    eq_frob_U_of_rotTateDisk_eq hζp hζ1 hζn hbtilde_fix
  let x₁ : FractionRing (TateDisk p (PosReal.pow ρ p)) :=
    algebraMap (TateDisk p (PosReal.pow ρ p)) _ a₁ /
      algebraMap (TateDisk p (PosReal.pow ρ p)) _ b₁
  refine ⟨x₁, ?_⟩
  apply (frobFormal p).toRingHom.injective
  change frobFormal p (tateFracToFormal p (PosReal.pow ρ p) x₁) = frobFormal p x
  rw [hfrac_eq, ha₁, hb₁]
  simp only [x₁, map_div₀, tateFracToFormal_algebraMap, frobFormal_algebraMap,
    frobPS_toPowerSeries, ι]

end FrobDescent

/-! ### Part 2: Pivot Basis Matrix and Frobenius Radius Extension -/

section RadiusExtension

private lemma exists_nonzero_minor_of_linearIndependent {K : Type*} [Field K] {n d : ℕ}
    (V : Matrix (Fin n) (Fin d) K)
    (hli : LinearIndependent K (fun c : Fin d => fun i : Fin n => V i c)) :
    ∃ I : Fin d → Fin n, (V.submatrix I id).det ≠ 0 := by
  classical
  let f : (Fin d → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin V
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hsum : ∑ c : Fin d, x c • (fun i => V i c) = 0 := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hi := congr_fun hx i
      simpa [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hx0 := Fintype.linearIndependent_iff.mp hli x hsum
    exact funext hx0
  let S : Submodule K (Fin d → K) := Submodule.span K (Set.range (fun i : Fin n => V i))
  have hspan : S = ⊤ := by
    by_contra hne
    have hlt : Module.finrank K S < d := by
      have hle := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      simpa [Module.finrank_fin_fun] using hle
    have hquot : 0 < Module.finrank K ((Fin d → K) ⧸ S) := by
      have hadd := Submodule.finrank_quotient_add_finrank S
      rw [Module.finrank_fin_fun] at hadd; omega
    have hnt : Nontrivial ((Fin d → K) ⧸ S) := Module.nontrivial_of_finrank_pos hquot
    obtain ⟨φ, hφ0⟩ := exists_ne (0 : Module.Dual K ((Fin d → K) ⧸ S))
    let ψ : Module.Dual K (Fin d → K) := φ.comp S.mkQ
    have hψ_ne : ψ ≠ 0 := fun h0 => hφ0 (LinearMap.ext fun q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
      exact LinearMap.congr_fun h0 x)
    let x : Fin d → K := fun c => ψ (Pi.single c 1)
    have hx_ne : x ≠ 0 := fun h0 => hψ_ne (LinearMap.ext fun y => by
      have hy : y = ∑ c : Fin d, y c • Pi.single c (1 : K) := by
        ext c; simp [Pi.single_apply]
      rw [hy, map_sum]
      exact Finset.sum_eq_zero fun c _ => by
        rw [map_smul, show ψ (Pi.single c 1) = x c from rfl, h0, Pi.zero_apply, smul_zero])
    have hVx : f x = 0 := by
      ext i
      have hVi : V i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      have hψi : ψ (V i) = 0 := by
        simp only [ψ, LinearMap.comp_apply]
        have hq : S.mkQ (V i) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hVi
        rw [hq, map_zero]
      have hdecomp : V i = ∑ c : Fin d, V i c • Pi.single c (1 : K) := by
        ext c; simp [Pi.single_apply]
      rw [hdecomp, map_sum] at hψi
      simpa [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, x, smul_eq_mul] using hψi
    exact hx_ne (hf_inj (by rw [hVx, map_zero]))
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range fun i : Fin n => V i)
  have hfin : s.Finite := (Set.finite_range _).subset hs_sub
  let b := Module.Basis.mk hs_li (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span]; exact hspan.ge)
  have hcard : @Fintype.card s hfin.fintype = d := by
    have h := @Module.finrank_eq_card_basis _ _ _ _ _ _ _ hfin.fintype b
    rw [Module.finrank_fin_fun] at h; exact h.symm
  let e : Fin d ≃ s := (@Fintype.equivFinOfCardEq s hfin.fintype d hcard).symm
  let I : Fin d → Fin n := fun a => (hs_sub (e a).property).choose
  have hI_spec : ∀ a : Fin d, V (I a) = (e a).val := fun a => (hs_sub (e a).property).choose_spec
  refine ⟨I, ?_⟩
  have hrows_li : LinearIndependent K (fun a : Fin d => (V.submatrix I id) a) := by
    have heq : (fun a : Fin d => (V.submatrix I id) a) = (fun x : s => (x : Fin d → K)) ∘ e := by
      ext a c; exact congr_fun (hI_spec a) c
    rw [heq]
    exact hs_li.comp e e.injective
  intro hdet
  have hns : ¬ IsUnit (V.submatrix I id).det := by rw [hdet]; exact not_isUnit_zero
  have hunit : IsUnit (V.submatrix I id).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrows_li)
  exact hns hunit

/-- Every `d`-dimensional subspace `W ≤ (Fin n → K)` has a pivot basis matrix `M : M_{n × d}(K)`
with `M.submatrix I id = 1`, columns in `W`, and `v = M *ᵥ (v ∘ I)` for all `v ∈ W`. -/
lemma exists_pivot_basis_matrix {K : Type*} [Field K] {n d : ℕ}
    (W : Submodule K (Fin n → K)) (hdim : Module.finrank K W = d) :
    ∃ (I : Fin d → Fin n) (M : Matrix (Fin n) (Fin d) K),
      (∀ c : Fin d, (fun i => M i c) ∈ W) ∧
      M.submatrix I id = 1 ∧
      ∀ v ∈ W, v = M *ᵥ (v ∘ I) := by
  let b : Module.Basis (Fin d) K W := Module.finBasisOfFinrankEq K W hdim
  let V : Matrix (Fin n) (Fin d) K := fun i c => (b c).val i
  have hV_li : LinearIndependent K (fun c : Fin d => fun i : Fin n => V i c) := by
    rw [Fintype.linearIndependent_iff]
    intro x hx
    have hsum : ∑ c : Fin d, x c • b c = 0 := Subtype.ext <| funext fun i => by
      simpa [V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hx i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent x hsum
  obtain ⟨I, hdet⟩ := exists_nonzero_minor_of_linearIndependent V hV_li
  let B : Matrix (Fin d) (Fin d) K := V.submatrix I id
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let M : Matrix (Fin n) (Fin d) K := V * B⁻¹
  have hcols : ∀ c : Fin d, (fun i => M i c) ∈ W := fun c => by
    have heq : (fun i => M i c) = ∑ k : Fin d, B⁻¹ k c • (b k).val := by
      ext i
      change ∑ k : Fin d, V i k * B⁻¹ k c = (∑ k : Fin d, B⁻¹ k c • (b k).val) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [heq]; exact W.sum_mem fun k _ => W.smul_mem _ (b k).property
  have hsub : M.submatrix I id = 1 := by
    have h1 : (V * B⁻¹).submatrix I id = B * B⁻¹ := by
      ext a c; simp [B, Matrix.mul_apply]
    rw [h1, Matrix.mul_nonsing_inv B hB]
  have hrep : ∀ v ∈ W, v = M *ᵥ (v ∘ I) := by
    intro v hv
    let x : Fin d → K := fun c => b.repr ⟨v, hv⟩ c
    have hv_eq : v = V *ᵥ x := by
      have h1 := congr_arg Subtype.val (b.sum_repr ⟨v, hv⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1
      ext i
      have hi := congr_fun h1.symm i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]; simp only [Matrix.mulVec, dotProduct, V, x]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    have hvM : v = M *ᵥ (B *ᵥ x) := by
      rw [hv_eq, Matrix.mulVec_mulVec, show M * B = V by
        simp only [M, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.mul_one]]
    have hvI : v ∘ I = B *ᵥ x := by
      ext a
      have ha := congr_fun hvM (I a)
      have hsub_a : (M *ᵥ (B *ᵥ x)) (I a) = ((M.submatrix I id) *ᵥ (B *ᵥ x)) a := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsub_a, hsub, Matrix.one_mulVec] at ha
      exact ha
    rw [hvI]; exact hvM
  exact ⟨I, M, hcols, hsub, hrep⟩

private lemma linearIndependent_cols_of_submatrix_one {K : Type*} [Field K] {n d : ℕ}
    {I : Fin d → Fin n} {M : Matrix (Fin n) (Fin d) K} (hsub : M.submatrix I id = 1) :
    LinearIndependent K (fun c : Fin d => fun i : Fin n => M i c) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx c
  have h := congr_fun hx (I c)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  have hsub_c : ∀ k : Fin d, M (I c) k = if c = k then 1 else 0 := fun k => by
    simpa [Matrix.one_apply] using congr_fun (congr_fun hsub c) k
  simp_rw [hsub_c, mul_ite, mul_one, mul_zero] at h
  simpa using h

private lemma formal_span_invariant_of_cols {p n d : ℕ} [Fact p.Prime]
    (G : Matrix (Fin n) (Fin n) (FormalField p)) (M : Matrix (Fin n) (Fin d) (FormalField p))
    (hcol : ∀ c : Fin d, ∃ u : Fin d → FormalField p,
      (fun i => formalFieldDeriv p (M i c) + (G *ᵥ (fun j => M j c)) i) = M *ᵥ u) :
    ∀ v ∈ Submodule.span (FormalField p) (Set.range fun c : Fin d => fun i => M i c),
      (fun i => formalFieldDeriv p (v i) + (G *ᵥ v) i) ∈
        Submodule.span (FormalField p) (Set.range fun c : Fin d => fun i => M i c) := by
  let W := Submodule.span (FormalField p) (Set.range fun c : Fin d => fun i => M i c)
  intro v hv
  refine Submodule.span_induction (p := fun v _ =>
    (fun i => formalFieldDeriv p (v i) + (G *ᵥ v) i) ∈ W) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨c, rfl⟩
    obtain ⟨u, hu⟩ := hcol c
    rw [hu]
    have hlin : M *ᵥ u = ∑ k : Fin d, u k • (fun i => M i k) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hlin]
    exact W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  · simp only [map_zero, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
    exact W.zero_mem
  · intro x y _ _ hx hy
    have hadd : (fun i => formalFieldDeriv p ((x + y) i) + (G *ᵥ (x + y)) i) =
        (fun i => formalFieldDeriv p (x i) + (G *ᵥ x) i) +
          (fun i => formalFieldDeriv p (y i) + (G *ᵥ y) i) := by
      ext i; simp only [Pi.add_apply, map_add, Matrix.mulVec_add]; ring
    rw [hadd]; exact W.add_mem hx hy
  · intro a x hxW hx
    have hsmul : (fun i => formalFieldDeriv p ((a • x) i) + (G *ᵥ (a • x)) i) =
        formalFieldDeriv p a • x + a • (fun i => formalFieldDeriv p (x i) + (G *ᵥ x) i) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Derivation.leibniz, Matrix.mulVec_smul, smul_eq_mul]
      ring
    rw [hsmul]; exact W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ hx)

private lemma formal_frob_intertwining_formula {p n d : ℕ} [Fact p.Prime]
    (hd1 : 1 ≤ d) (hdn : d < n)
    {r_c : PosReal} (hr_c : 1 < r_c.val)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_c p)))
    (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (hG0 : ∀ i j, (G i j).evalZero = jordanShiftMatrix ℂ_[p] n i j)
    (hAp0 : (A_p.map TateDisk.evalZero).det ≠ 0)
    (hFrob : ∀ i j, TateDisk.D (A_p i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A_p k j =
      ∑ k, A_p i k * TateDisk.restrict (PosReal.le_pow hr_c.le (Fact.out : p.Prime).one_le)
        (G k j))
    (I : Fin d → Fin n) (Mf : Matrix (Fin n) (Fin d) (FormalField p))
    (hMf_sub : Mf.submatrix I id = 1)
    (hMf_col_inv : ∀ c : Fin d, ∃ u : Fin d → FormalField p,
      (fun i => formalFieldDeriv p (Mf i c) +
        (G.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) *ᵥ (fun j => Mf j c)) i) = Mf *ᵥ u) :
    let Af : Matrix (Fin n) (Fin n) (FormalField p) :=
      A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p) (TateDisk.toPowerSeries g))
    let C : Matrix (Fin d) (Fin d) (FormalField p) := (Af * Mf).submatrix I id
    IsUnit C.det ∧ Mf.map (frobFormal p) = (Af * Mf) * C⁻¹ := by
  have hp : p.Prime := Fact.out
  let ιF := algebraMap (PowerSeries ℂ_[p]) (FormalField p)
  let Gps : Matrix (Fin n) (Fin n) (PowerSeries ℂ_[p]) := G.map TateDisk.toPowerSeries
  let Gf : Matrix (Fin n) (Fin n) (FormalField p) := Gps.map ιF
  have hGps0 : ∀ i j, PowerSeries.constantCoeff (Gps i j) = jordanShiftMatrix ℂ_[p] n i j :=
    fun i j => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa [Gps, TateDisk.evalZero_apply] using hG0 i j
  let Wf : Submodule (FormalField p) (Fin n → FormalField p) :=
    Submodule.span (FormalField p) (Set.range fun c : Fin d => fun i => Mf i c)
  have hWf_dim : Module.finrank (FormalField p) Wf = d := by
    rw [finrank_span_eq_card (linearIndependent_cols_of_submatrix_one hMf_sub), Fintype.card_fin]
  have hWf_inv : ∀ v ∈ Wf, (fun i => formalFieldDeriv p (v i) + (Gf *ᵥ v) i) ∈ Wf :=
    formal_span_invariant_of_cols Gf Mf hMf_col_inv
  let Af : Matrix (Fin n) (Fin n) (FormalField p) :=
    A_p.map (fun g => ιF (TateDisk.toPowerSeries g))
  have hAf_unit : IsUnit Af.det := by
    rw [isUnit_iff_ne_zero]
    have hps_det_ne : (A_p.map TateDisk.toPowerSeries).det ≠ 0 := by
      intro h0
      have hc := congr_arg (PowerSeries.constantCoeff (R := ℂ_[p])) h0
      rw [map_zero, RingHom.map_det] at hc
      change ((A_p.map TateDisk.toPowerSeries).map
        (PowerSeries.constantCoeff (R := ℂ_[p]))).det = 0 at hc
      have hmap : (A_p.map TateDisk.toPowerSeries).map
          (PowerSeries.constantCoeff (R := ℂ_[p])) = A_p.map TateDisk.evalZero := by
        ext i j; simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [hmap] at hc; exact hAp0 hc
    have hdet : Af.det = ιF (A_p.map TateDisk.toPowerSeries).det := by
      have heq : Af = (A_p.map TateDisk.toPowerSeries).map ιF := by ext i j; simp [Af]
      rw [heq]; exact (RingHom.map_det ιF _).symm
    rw [hdet]
    exact (map_ne_zero_iff ιF (IsFractionRing.injective _ _)).mpr hps_det_ne
  let Mfrob : Matrix (Fin n) (Fin d) (FormalField p) := Mf.map (frobFormal p)
  have hMfrob_sub : Mfrob.submatrix I id = 1 := by
    ext a b
    have h := congr_fun (congr_fun hMf_sub a) b
    simp only [Mfrob, Matrix.submatrix_apply, Matrix.map_apply, id_eq, Matrix.one_apply] at h ⊢
    rw [h]; split_ifs <;> simp
  let Wfrob : Submodule (FormalField p) (Fin n → FormalField p) :=
    Submodule.span (FormalField p) (Set.range fun c : Fin d => fun i => Mfrob i c)
  have hAf_ode : Af.map (formalFieldDeriv p) + (p : ℂ_[p]) • (Gf.map (frobFormal p) * Af) =
      Af * Gf := by
    ext i j
    have hf := congr_arg (fun g => ιF (TateDisk.toPowerSeries g)) (hFrob i j)
    simp only [map_add, map_smul, map_sum, map_mul, ← eulerDerivPS_toPowerSeries,
      ← frobPS_toPowerSeries] at hf
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Af, Gf,
      Gps, ιF, formalFieldDeriv_algebraMap, frobFormal_algebraMap] at hf ⊢
    have hres : ∀ k, TateDisk.toPowerSeries
        (TateDisk.restrict (PosReal.le_pow hr_c.le hp.one_le) (G k j)) =
        TateDisk.toPowerSeries (G k j) := fun k => by ext m; simp
    simp_rw [hres] at hf
    simpa only [Algebra.smul_def, map_sum, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ_[p] (PowerSeries ℂ_[p]) (FormalField p)] using hf
  have hWfrob_inv : ∀ v ∈ Wfrob,
      (fun i => formalFieldDeriv p (v i) +
        (((p : ℂ_[p]) • Gf.map (frobFormal p)) *ᵥ v) i) ∈ Wfrob := by
    refine formal_span_invariant_of_cols ((p : ℂ_[p]) • Gf.map (frobFormal p)) Mfrob fun c => ?_
    obtain ⟨u, hu⟩ := hMf_col_inv c
    refine ⟨fun k => (p : ℂ_[p]) • frobFormal p (u k), funext fun i => ?_⟩
    have hi := congr_arg (frobFormal p) (congr_fun hu i)
    simp only [map_add, Matrix.mulVec, dotProduct, map_sum, map_mul] at hi
    have hsm := congr_arg ((p : ℂ_[p]) • ·) hi
    simp only [smul_add, Finset.smul_sum, ← formalFieldDeriv_frobFormal] at hsm
    simp only [Mfrob, Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      smul_mul_assoc]
    have hGf' : G.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
        (TateDisk.toPowerSeries g)) = Gf := by ext a b; rfl
    rw [hGf'] at hsm
    rw [hsm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def]; ring
  let Ψ : (Fin n → FormalField p) ≃ₗ[FormalField p] (Fin n → FormalField p) :=
    { toFun := fun w => Af *ᵥ w
      invFun := fun v => Af⁻¹ *ᵥ v
      map_add' := fun _ _ => Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ => Matrix.mulVec_smul _ _ _
      left_inv := fun w => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Af hAf_unit, Matrix.one_mulVec]
      right_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Af hAf_unit, Matrix.one_mulVec] }
  let Wpull : Submodule (FormalField p) (Fin n → FormalField p) := Wfrob.comap Ψ.toLinearMap
  have hWpull_dim : Module.finrank (FormalField p) Wpull = d := by
    have hmap : Wpull.map Ψ.toLinearMap = Wfrob :=
      Submodule.map_comap_eq_self (by simp [LinearEquiv.range])
    calc Module.finrank (FormalField p) Wpull
        = Module.finrank (FormalField p) (Wpull.map Ψ.toLinearMap) :=
          (Submodule.equivMapOfInjective Ψ.toLinearMap Ψ.injective _).finrank_eq
      _ = Module.finrank (FormalField p) Wfrob := by rw [hmap]
      _ = d := by
        rw [finrank_span_eq_card (linearIndependent_cols_of_submatrix_one hMfrob_sub),
          Fintype.card_fin]
  have hWpull_inv : ∀ w ∈ Wpull,
      (fun i => formalFieldDeriv p (w i) + (Gf *ᵥ w) i) ∈ Wpull := by
    intro w hw
    change Af *ᵥ (fun i => formalFieldDeriv p (w i) + (Gf *ᵥ w) i) ∈ Wfrob
    have heq : Af *ᵥ (fun i => formalFieldDeriv p (w i) + (Gf *ᵥ w) i) =
        fun i => formalFieldDeriv p ((Af *ᵥ w) i) +
          (((p : ℂ_[p]) • Gf.map (frobFormal p)) *ᵥ (Af *ᵥ w)) i := by
      ext i
      have hD_mul : formalFieldDeriv p ((Af *ᵥ w) i) =
          (Af.map (formalFieldDeriv p) *ᵥ w) i +
            (Af *ᵥ (fun j => formalFieldDeriv p (w j))) i := by
        simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul,
          Matrix.map_apply, Finset.sum_add_distrib]
        rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      change (Af *ᵥ ((fun j => formalFieldDeriv p (w j)) + Gf *ᵥ w)) i = _
      rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, ← hAf_ode, Matrix.add_mulVec,
        Pi.add_apply, hD_mul, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.smul_mulVec]
      ring
    rw [heq]; exact hWfrob_inv (Af *ᵥ w) hw
  have hW_eq : Wpull = Wf :=
    eq_of_formal_invariant_finrank hd1 hdn.le Gps hGps0 Wpull Wf hWpull_dim hWf_dim
      hWpull_inv hWf_inv
  let C : Matrix (Fin d) (Fin d) (FormalField p) := (Af * Mf).submatrix I id
  have hAM_eq : Af * Mf = Mfrob * C := by
    have hcol : ∀ c : Fin d, (fun i => (Af * Mf) i c) = Mfrob *ᵥ (fun a => C a c) := by
      intro c
      have hmem : (fun i => (Af * Mf) i c) ∈ Wfrob := by
        have hMc : (fun i => Mf i c) ∈ Wpull := by
          rw [hW_eq]; exact Submodule.subset_span ⟨c, rfl⟩
        exact hMc
      obtain ⟨y, hy⟩ : ∃ y : Fin d → FormalField p, (fun i => (Af * Mf) i c) = Mfrob *ᵥ y := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨y, hy⟩ := hmem
        refine ⟨y, funext fun i => ?_⟩
        have hi := congr_fun hy.symm i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]; simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hy_eq : y = fun a => C a c := by
        ext a
        have ha := congr_fun hy (I a)
        have hsub_a : (Mfrob *ᵥ y) (I a) = ((Mfrob.submatrix I id) *ᵥ y) a := by
          simp [Matrix.mulVec, dotProduct]
        rw [hsub_a, hMfrob_sub, Matrix.one_mulVec] at ha
        exact ha.symm
      rw [hy_eq] at hy; exact hy
    ext i c; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (hcol c) i
  have hC_unit : IsUnit C.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨u, hu0, hCu⟩ : ∃ u : Fin d → FormalField p, u ≠ 0 ∧ C *ᵥ u = 0 := by
      by_contra hall; push Not at hall
      have hinj : Function.Injective (Matrix.mulVecLin C) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro u hu; by_contra hne; exact hall u hne hu
      have hli : LinearIndependent (FormalField p) (fun j : Fin d => fun i : Fin d => C i j) := by
        rw [Fintype.linearIndependent_iff]
        intro x hx
        have hCx : Matrix.mulVecLin C x = 0 := by
          ext i; have hi := congr_fun hx i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
        have hx0 : x = 0 := hinj (by rw [hCx, map_zero])
        exact fun c => congr_fun hx0 c
      have hunit : IsUnit Cᵀ.det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)
      rw [Matrix.det_transpose, hdet] at hunit
      exact not_isUnit_zero hunit
    have hAMu : (Af * Mf) *ᵥ u = 0 := by
      rw [hAM_eq, ← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero]
    have hMu : Mf *ᵥ u = 0 := by
      have h1 := congr_arg (Af⁻¹ *ᵥ ·) hAMu
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Af hAf_unit,
        Matrix.one_mul, Matrix.mulVec_zero] at h1
      exact h1
    have hIu : u = 0 := by
      ext a
      have ha := congr_fun hMu (I a)
      have hsub_a : (Mf *ᵥ u) (I a) = ((Mf.submatrix I id) *ᵥ u) a := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsub_a, hMf_sub, Matrix.one_mulVec] at ha
      exact ha
    exact hu0 hIu
  refine ⟨hC_unit, ?_⟩
  calc Mf.map (frobFormal p)
      = Mfrob * (C * C⁻¹) := by rw [Matrix.mul_nonsing_inv C hC_unit, Matrix.mul_one]
    _ = (Af * Mf) * C⁻¹ := by rw [← Matrix.mul_assoc, ← hAM_eq]

private lemma radius_boost_step {p n d : ℕ} [Fact p.Prime] {r_c ρ : PosReal}
    (hle : ρ.val ≤ r_c.val) (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (I : Fin d → Fin n) (Mf : Matrix (Fin n) (Fin d) (FormalField p))
    (hC_unit : IsUnit (((A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
      (TateDisk.toPowerSeries g)) * Mf).submatrix I id).det))
    (hMfrob_formula : Mf.map (frobFormal p) =
      (A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
        (TateDisk.toPowerSeries g)) * Mf) *
        ((A_p.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) * Mf).submatrix I id)⁻¹)
    (hMρ : ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p ρ)) :
    ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p (PosReal.pow ρ p)) := by
  let ιF := algebraMap (PowerSeries ℂ_[p]) (FormalField p)
  let Af : Matrix (Fin n) (Fin n) (FormalField p) :=
    A_p.map (fun g => ιF (TateDisk.toPowerSeries g))
  let C : Matrix (Fin d) (Fin d) (FormalField p) := (Af * Mf).submatrix I id
  let Mρ : Matrix (Fin n) (Fin d) (FractionRing (TateDisk p ρ)) :=
    fun i c => (hMρ i c).choose
  have hMρ_eq : Mf = Mρ.map (tateFracToFormal p ρ) := by
    ext i c; exact (hMρ i c).choose_spec.symm
  let Aρ : Matrix (Fin n) (Fin n) (FractionRing (TateDisk p ρ)) :=
    A_p.map (fun g => algebraMap (TateDisk p ρ) _ (TateDisk.restrict hle g))
  have hAρ_eq : Af = Aρ.map (tateFracToFormal p ρ) := by
    ext i j; simp only [Af, Aρ, Matrix.map_apply, tateFracToFormal_algebraMap, ιF]
    congr 1
  let Cρ : Matrix (Fin d) (Fin d) (FractionRing (TateDisk p ρ)) := (Aρ * Mρ).submatrix I id
  have hCρ_eq : C = Cρ.map (tateFracToFormal p ρ) := by
    ext a b
    simp only [C, Cρ, Matrix.submatrix_apply, id_eq, Matrix.map_apply, hAρ_eq, hMρ_eq,
      Matrix.mul_apply, map_sum, map_mul]
  have hCρ_unit : IsUnit Cρ.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hdet : C.det = tateFracToFormal p ρ Cρ.det := by
      rw [hCρ_eq]; exact (RingHom.map_det (tateFracToFormal p ρ).toRingHom Cρ).symm
    rw [h0, map_zero] at hdet
    exact hC_unit.ne_zero hdet
  have hMfrob_in : ∀ i c, (Mf.map (frobFormal p)) i c ∈ Set.range (tateFracToFormal p ρ) := by
    intro i c
    refine ⟨((Aρ * Mρ) * Cρ⁻¹) i c, ?_⟩
    have hmap : (((Aρ * Mρ) * Cρ⁻¹).map (tateFracToFormal p ρ)) = (Af * Mf) * C⁻¹ := by
      have h1 : (Aρ * Mρ).map (tateFracToFormal p ρ) = Af * Mf := by
        rw [hAρ_eq, hMρ_eq]; exact Matrix.map_mul
      have h2 : Cρ⁻¹.map (tateFracToFormal p ρ) = C⁻¹ := by
        have hmul : C * Cρ⁻¹.map (tateFracToFormal p ρ) = 1 := by
          rw [hCρ_eq, ← Matrix.map_mul, Matrix.mul_nonsing_inv Cρ hCρ_unit]
          ext a b; simp [Matrix.one_apply]
        calc Cρ⁻¹.map (tateFracToFormal p ρ)
            = C⁻¹ * (C * Cρ⁻¹.map (tateFracToFormal p ρ)) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hC_unit, Matrix.one_mul]
          _ = C⁻¹ := by rw [hmul, Matrix.mul_one]
      rw [Matrix.map_mul, h1, h2]
    rw [hMfrob_formula, ← hmap]; rfl
  intro i c
  exact descend_frob_of_tateDisk_frac (hMfrob_in i c)

private lemma exists_common_tateFrac_radius {p n d : ℕ} [Fact p.Prime] {r_c : PosReal}
    (hr_c : 1 < r_c.val) (M : Matrix (Fin n) (Fin d) (OverconvergentField p)) :
    ∃ ρ₀ : PosReal, 1 < ρ₀.val ∧ ρ₀.val ≤ r_c.val ∧
      ∀ i c, toFormalField p (M i c) ∈ Set.range (tateFracToFormal p ρ₀) := by
  classical
  have hentry : ∀ ic : Fin n × Fin d, ∃ ρ : PosReal, 1 < ρ.val ∧
      toFormalField p (M ic.1 ic.2) ∈ Set.range (tateFracToFormal p ρ) := by
    intro ⟨i, c⟩
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := OverconvergentRing p) (M i c)
    obtain ⟨ra, hra, ga, hga⟩ := a.property
    obtain ⟨rb, hrb, gb, hgb⟩ := b.property
    let ρ := PosReal.inf ra rb
    have hρ : 1 < ρ.val := lt_min hra hrb
    let ga' : TateDisk p ρ := TateDisk.restrict (min_le_left _ _) ga
    let gb' : TateDisk p ρ := TateDisk.restrict (min_le_right _ _) gb
    refine ⟨ρ, hρ, algebraMap (TateDisk p ρ) _ ga' / algebraMap (TateDisk p ρ) _ gb', ?_⟩
    simp only [← hab, map_div₀, tateFracToFormal_algebraMap, toFormalField_algebraMap]
    have hga' : TateDisk.toPowerSeries ga' = a.val := by rw [← hga]; ext k; rfl
    have hgb' : TateDisk.toPowerSeries gb' = b.val := by rw [← hgb]; ext k; rfl
    rw [hga', hgb']
  let ρfun : Fin n × Fin d → PosReal := fun ic => (hentry ic).choose
  have hρ_gt : ∀ ic, 1 < (ρfun ic).val := fun ic => (hentry ic).choose_spec.1
  have hρ_mem : ∀ ic, toFormalField p (M ic.1 ic.2) ∈ Set.range (tateFracToFormal p (ρfun ic)) :=
    fun ic => (hentry ic).choose_spec.2
  let S : Finset (Option (Fin n × Fin d)) := Finset.univ
  let rad : Option (Fin n × Fin d) → PosReal := fun o => o.elim r_c ρfun
  obtain ⟨o₀, _, ho₀⟩ := Finset.exists_min_image S (fun o => (rad o).val) ⟨none, Finset.mem_univ _⟩
  let ρ₀ := rad o₀
  have hρ₀_gt : 1 < ρ₀.val := by cases o₀ with | none => exact hr_c | some ic => exact hρ_gt ic
  have hρ₀_le_rc : ρ₀.val ≤ r_c.val := ho₀ none (Finset.mem_univ _)
  refine ⟨ρ₀, hρ₀_gt, hρ₀_le_rc, fun i c => ?_⟩
  have hle_ic : ρ₀.val ≤ (ρfun (i, c)).val := ho₀ (some (i, c)) (Finset.mem_univ _)
  obtain ⟨y, hy⟩ := hρ_mem (i, c)
  let res := liftFractionAlgHom (TateDisk.restrict (p := p) hle_ic)
    (TateDisk.restrict_injective hle_ic)
  refine ⟨res y, ?_⟩
  rw [← hy]
  obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p (ρfun (i, c))) y
  simp only [map_div₀, res, liftFractionAlgHom_algebraMap, tateFracToFormal_algebraMap]
  have hres_ps : ∀ f : TateDisk p (ρfun (i, c)),
      TateDisk.toPowerSeries (TateDisk.restrict hle_ic f) = TateDisk.toPowerSeries f :=
    fun f => by ext k; simp
  rw [hres_ps u, hres_ps v]

/-- **Frobenius radius extension**: any `d`-dimensional `(D + G)`-invariant subspace `W` of
`(OverconvergentField p)^n` (`1 ≤ d < n`) has a pivot basis whose entries all lie in
`Frac(TateDisk p (r_c ^ p))`. -/
theorem exists_tateDisk_basis_of_invariant {p n d : ℕ} [Fact p.Prime]
    (hd1 : 1 ≤ d) (hdn : d < n)
    {r_c : PosReal} (hr_c : 1 < r_c.val)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_c p)))
    (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (hG0 : ∀ i j, (G i j).evalZero = jordanShiftMatrix ℂ_[p] n i j)
    (hAp0 : (A_p.map TateDisk.evalZero).det ≠ 0)
    (hFrob : ∀ i j, TateDisk.D (A_p i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A_p k j =
      ∑ k, A_p i k * TateDisk.restrict (PosReal.le_pow hr_c.le (Fact.out : p.Prime).one_le)
        (G k j))
    (W : Submodule (OverconvergentField p) (Fin n → OverconvergentField p))
    (hdim : Module.finrank (OverconvergentField p) W = d)
    (hinv : ∀ v ∈ W,
      (fun i => overconvergentFieldDeriv p (v i) +
        (G.map (ofTateDiskField (p := p)
          (PosReal.one_lt_pow hr_c (Fact.out : p.Prime).pos)) *ᵥ v) i) ∈ W) :
    ∃ (I : Fin d → Fin n)
      (M : Matrix (Fin n) (Fin d) (FractionRing (TateDisk p (PosReal.pow r_c p)))),
      M.submatrix I id = 1 ∧
      let ι₁ : FractionRing (TateDisk p (PosReal.pow r_c p)) →ₐ[ℂ_[p]] FormalField p :=
        tateFracToFormal p (PosReal.pow r_c p)
      let Gf : Matrix (Fin n) (Fin n) (FormalField p) :=
        G.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p) (TateDisk.toPowerSeries g))
      ∀ c : Fin d,
        (fun i => formalFieldDeriv p (ι₁ (M i c)) +
          (Gf *ᵥ (fun j => ι₁ (M j c))) i) ∈
        Submodule.span (FormalField p)
          (Set.range fun k : Fin d => fun i => ι₁ (M i k)) := by
  classical
  have hp : p.Prime := Fact.out
  let r₁ := PosReal.pow r_c p
  have hr₁ : 1 < r₁.val := PosReal.one_lt_pow hr_c hp.pos
  obtain ⟨I, M, hMcols, hMsub, hMrep⟩ := exists_pivot_basis_matrix W hdim
  let Mf : Matrix (Fin n) (Fin d) (FormalField p) := M.map (toFormalField p)
  have hMf_sub : Mf.submatrix I id = 1 := by
    ext a b
    have h := congr_fun (congr_fun hMsub a) b
    simp only [Mf, Matrix.submatrix_apply, Matrix.map_apply, id_eq, Matrix.one_apply] at h ⊢
    rw [h]; split_ifs <;> simp
  let Gf : Matrix (Fin n) (Fin n) (FormalField p) :=
    G.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p) (TateDisk.toPowerSeries g))
  have hMf_col_inv : ∀ c : Fin d,
      ∃ u : Fin d → FormalField p,
        (fun i => formalFieldDeriv p (Mf i c) + (Gf *ᵥ (fun j => Mf j c)) i) = Mf *ᵥ u := by
    intro c
    let v : Fin n → OverconvergentField p := fun i => M i c
    let w : Fin n → OverconvergentField p := fun i =>
      overconvergentFieldDeriv p (v i) + (G.map (ofTateDiskField (p := p) hr₁) *ᵥ v) i
    have hw_rep : w = M *ᵥ (w ∘ I) := hMrep w (hinv v (hMcols c))
    refine ⟨fun k => toFormalField p (w (I k)), funext fun i => ?_⟩
    have h1 : toFormalField p (w i) = toFormalField p ((M *ᵥ (w ∘ I)) i) :=
      congr_arg (toFormalField p) (congr_fun hw_rep i)
    have hadd : ∀ x y : OverconvergentField p,
        toFormalField p (x + y) = toFormalField p x + toFormalField p y :=
      (toFormalField p).map_add'
    have hmul : ∀ x y : OverconvergentField p,
        toFormalField p (x * y) = toFormalField p x * toFormalField p y :=
      (toFormalField p).map_mul'
    have hsum_map : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → OverconvergentField p),
        toFormalField p (∑ k ∈ s, f k) = ∑ k ∈ s, toFormalField p (f k) := by
      intro m s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    have hL : toFormalField p (w i) =
        formalFieldDeriv p (Mf i c) + (Gf *ᵥ (fun j => Mf j c)) i := by
      dsimp only [w, v, Mf, Gf, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hadd, hsum_map]
      congr 1
      · exact (formalFieldDeriv_toFormalField (M i c)).symm
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmul, toFormalField_ofTateDiskField]
    have hR : toFormalField p ((M *ᵥ (w ∘ I)) i) =
        (Mf *ᵥ (fun k => toFormalField p (w (I k)))) i := by
      dsimp only [Mf, Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply]
      rw [hsum_map]
      exact Finset.sum_congr rfl fun k _ => hmul _ _
    rw [← hL, ← hR]; exact h1
  obtain ⟨hC_unit, hMfrob_formula⟩ :=
    formal_frob_intertwining_formula hd1 hdn hr_c G A_p hG0 hAp0 hFrob I Mf hMf_sub hMf_col_inv
  obtain ⟨ρ₀, hρ₀_gt, hρ₀_le, hMρ₀⟩ := exists_common_tateFrac_radius hr_c M
  have hiter : ∀ k : ℕ, ∀ i c,
      Mf i c ∈ Set.range (tateFracToFormal p (PosReal.inf r_c (PosReal.pow ρ₀ (p ^ k)))) := by
    intro k
    induction k with
    | zero =>
      intro i c
      have heq : PosReal.inf r_c (PosReal.pow ρ₀ (p ^ 0)) = ρ₀ := by
        apply Subtype.ext; simp [min_eq_right hρ₀_le]
      rw [heq]; exact hMρ₀ i c
    | succ k ih =>
      let ρk := PosReal.inf r_c (PosReal.pow ρ₀ (p ^ k))
      have hboosted := radius_boost_step (min_le_left _ _ : ρk.val ≤ r_c.val) A_p I Mf
        hC_unit hMfrob_formula ih
      have hle_next :
          (PosReal.inf r_c (PosReal.pow ρ₀ (p ^ (k + 1)))).val ≤ (PosReal.pow ρk p).val := by
        simp only [PosReal.inf_val, PosReal.pow_val, ρk]
        by_cases hcmp : r_c.val ≤ ρ₀.val ^ (p ^ k)
        · rw [min_eq_left hcmp]
          exact (min_le_left _ _).trans (PosReal.le_pow hr_c.le hp.one_le)
        · push Not at hcmp
          rw [min_eq_right hcmp.le, ← pow_mul, ← pow_succ]
          exact min_le_right _ _
      intro i c
      obtain ⟨y, hy⟩ := hboosted i c
      let res := liftFractionAlgHom (TateDisk.restrict (p := p) hle_next)
        (TateDisk.restrict_injective hle_next)
      refine ⟨res y, ?_⟩
      rw [← hy]
      obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p (PosReal.pow ρk p)) y
      change tateFracToFormal p _ (res (algebraMap (TateDisk p (PosReal.pow ρk p)) _ u /
          algebraMap (TateDisk p (PosReal.pow ρk p)) _ v)) =
        tateFracToFormal p (PosReal.pow ρk p) (algebraMap (TateDisk p (PosReal.pow ρk p)) _ u /
          algebraMap (TateDisk p (PosReal.pow ρk p)) _ v)
      simp only [map_div₀, res, liftFractionAlgHom_algebraMap, tateFracToFormal_algebraMap]
      have hres_ps : ∀ f : TateDisk p (PosReal.pow ρk p),
          TateDisk.toPowerSeries (TateDisk.restrict hle_next f) = TateDisk.toPowerSeries f :=
        fun f => by ext m; rfl
      rw [hres_ps u, hres_ps v]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, r_c.val ≤ ρ₀.val ^ (p ^ N) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((r_c.val - 1) / (ρ₀.val - 1))
    refine ⟨N, ?_⟩
    have hδ : 0 < ρ₀.val - 1 := by linarith
    have h1 : r_c.val - 1 < (N : ℝ) * (ρ₀.val - 1) := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) ≤ (p ^ N : ℕ) := by
      exact_mod_cast (Nat.lt_pow_self hp.one_lt (n := N)).le
    have hbern : 1 + (p ^ N : ℕ) * (ρ₀.val - 1) ≤ (1 + (ρ₀.val - 1)) ^ (p ^ N) :=
      one_add_mul_le_pow (by linarith) (p ^ N)
    have h3 : (N : ℝ) * (ρ₀.val - 1) ≤ (p ^ N : ℕ) * (ρ₀.val - 1) :=
      mul_le_mul_of_nonneg_right h2 hδ.le
    linarith [show (1 + (ρ₀.val - 1)) ^ (p ^ N) = ρ₀.val ^ (p ^ N) by ring]
  have hMrc : ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p r_c) := by
    have heq : PosReal.inf r_c (PosReal.pow ρ₀ (p ^ N)) = r_c := by
      apply Subtype.ext; simp [min_eq_left hN]
    intro i c
    have h := hiter N i c
    rwa [heq] at h
  have hMr₁ : ∀ i c, Mf i c ∈ Set.range (tateFracToFormal p r₁) :=
    radius_boost_step le_rfl A_p I Mf hC_unit hMfrob_formula hMrc
  let Mr₁ : Matrix (Fin n) (Fin d) (FractionRing (TateDisk p r₁)) :=
    fun i c => (hMr₁ i c).choose
  have hMr₁_eq : ∀ i c, tateFracToFormal p r₁ (Mr₁ i c) = Mf i c :=
    fun i c => (hMr₁ i c).choose_spec
  refine ⟨I, Mr₁, ?_, ?_⟩
  · ext a b
    apply (tateFracToFormal p r₁).toRingHom.injective
    have h := congr_fun (congr_fun hMf_sub a) b
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h ⊢
    change tateFracToFormal p r₁ (Mr₁ (I a) b) = tateFracToFormal p r₁ (if a = b then 1 else 0)
    rw [hMr₁_eq, h]; split_ifs <;> simp
  · dsimp only
    intro c
    have hspan_eq : Submodule.span (FormalField p)
        (Set.range fun k : Fin d => fun i => tateFracToFormal p r₁ (Mr₁ i k)) =
        Submodule.span (FormalField p) (Set.range fun k : Fin d => fun i => Mf i k) := by
      congr 1; ext v; simp [hMr₁_eq]
    rw [hspan_eq]
    have hvec_eq : (fun i => formalFieldDeriv p (tateFracToFormal p r₁ (Mr₁ i c)) +
        (Gf *ᵥ (fun j => tateFracToFormal p r₁ (Mr₁ j c))) i) =
        fun i => formalFieldDeriv p (Mf i c) + (Gf *ᵥ (fun j => Mf j c)) i := by
      ext i
      have hcol : (fun j => tateFracToFormal p r₁ (Mr₁ j c)) = fun j => Mf j c :=
        funext fun j => hMr₁_eq j c
      rw [hMr₁_eq i c, hcol]
    change (fun i => formalFieldDeriv p (tateFracToFormal p r₁ (Mr₁ i c)) +
      (Gf *ᵥ (fun j => tateFracToFormal p r₁ (Mr₁ j c))) i) ∈ _
    rw [hvec_eq]
    exact formal_span_invariant_of_cols Gf Mf hMf_col_inv (fun j => Mf j c)
      (Submodule.subset_span ⟨c, rfl⟩)

end RadiusExtension

end Dwork

end
