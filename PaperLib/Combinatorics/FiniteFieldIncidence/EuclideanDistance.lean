module

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.SphereFourier
import PaperLib.Combinatorics.FiniteFieldIncidence.IsoscelesTriples
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.NumberTheory.Kloosterman.DiscriminantSum
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Finite-Field Euclidean Spheres, Fourier Decay, and Distance Set Bounds

This module develops squared Euclidean distances and bipartite distance sets on `Fin d → F` over
finite fields of odd characteristic under standard Lean axioms, building directly on the canonical
spheres `PaperLib.FiniteFieldDistance.sphere`, normalized discrete Fourier transform
`PaperLib.FiniteFieldDistance.vecFourier`, and distance counts
`PaperLib.FiniteFieldDistance.distCount`:

1. **Squared Euclidean distance and bipartite distance sets**:
   defines `euclidDistSq` and `euclidDistSet` with their membership, symmetry,
   translation-invariance, and monotonicity API, plus bridges to
   `PaperLib.FiniteFieldDistance.quadNormSq` and `PaperLib.FiniteFieldDistance.distCount`.
2. **Sphere Fourier decay and Iosevich–Rudnev distance surjectivity**:
   proves the Kloosterman–Salié sphere Fourier decay bound `norm_vecFourier_sphereIndicator_le`,
   the sphere cardinality asymptotic `abs_card_sphere_sub_pow_le`, the bipartite nonzero-distance
   criterion `mem_euclidDistSet_of_card_mul_card_gt`, and the Iosevich–Rudnev distance
   surjectivity theorem `iosevich_rudnev_euclidDistSet_eq_univ`.
3. **Planar $q^{4/3}$ distance bound (`d = 2`)**:
   proves the Chapman–Erdogan–Hart–Iosevich–Koh planar distance bounds
   `card_euclidDistSet_planar_ge` and `exists_const_card_euclidDistSet_planar_ge` via elementary
   circle-chord `L⁴` restriction and 1D Plancherel orthogonality.
4. **Concrete witnesses on `ZMod 5`**:
   exhibits explicit sphere cardinalities and proper-subset distance surjectivity over `ZMod 5`
   (`witness_zmod5_euclidDistSet`).

## Main declarations

- `FiniteFieldIncidence.euclidDistSq`, `FiniteFieldIncidence.euclidDistSet`,
  `FiniteFieldIncidence.euclidDistSq_eq_quadNormSq_sub`,
  `FiniteFieldIncidence.distCount_pos_iff_mem_euclidDistSet`.
- `FiniteFieldIncidence.norm_vecFourier_sphereIndicator_le`,
  `FiniteFieldIncidence.abs_card_sphere_sub_pow_le`,
  `FiniteFieldIncidence.mem_euclidDistSet_of_card_mul_card_gt`,
  `FiniteFieldIncidence.iosevich_rudnev_euclidDistSet_eq_univ`.
- `FiniteFieldIncidence.card_euclidDistSet_planar_ge`,
  `FiniteFieldIncidence.exists_const_card_euclidDistSet_planar_ge`,
  `FiniteFieldIncidence.witness_zmod5_euclidDistSet`.

## References

* Clément Francois, Hossein Nassajian Mojarrad, Duc Hiep Pham, Chun-Yen Shen, *On the
  two-parameter Erdős-Falconer distance problem over finite fields*, arXiv:2101.10959 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace FiniteFieldIncidence

open scoped BigOperators

/-! ### 1. Squared Euclidean distance and bipartite distance sets -/

/-- Squared Euclidean distance `∑ i : Fin d, (x i - y i) ^ 2` on `Fin d → F`. -/
def euclidDistSq {F : Type*} [Ring F] {d : ℕ} (x y : Fin d → F) : F :=
  ∑ i : Fin d, (x i - y i) ^ 2

theorem euclidDistSq_def {F : Type*} [Ring F] {d : ℕ} :
    euclidDistSq (F := F) (d := d) = fun x y ↦ ∑ i : Fin d, (x i - y i) ^ 2 := by
  rfl

theorem euclidDistSq_apply {F : Type*} [Ring F] {d : ℕ} (x y : Fin d → F) :
    euclidDistSq x y = ∑ i : Fin d, (x i - y i) ^ 2 := by
  rfl

@[simp]
theorem euclidDistSq_self {F : Type*} [Ring F] {d : ℕ} (x : Fin d → F) :
    euclidDistSq x x = 0 := by
  simp [euclidDistSq]

/-- Symmetrized equality `euclidDistSq x y = euclidDistSq y x`. -/
theorem euclidDistSq_comm {F : Type*} [Ring F] {d : ℕ} (x y : Fin d → F) :
    euclidDistSq x y = euclidDistSq y x := by
  simp only [euclidDistSq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_sub (y i) (x i), neg_sq]

/-- Translation invariance `euclidDistSq (x + z) (y + z) = euclidDistSq x y`. -/
theorem euclidDistSq_add_right {F : Type*} [Ring F] {d : ℕ} (x y z : Fin d → F) :
    euclidDistSq (x + z) (y + z) = euclidDistSq x y := by
  simp [euclidDistSq]

/-- Distance to the origin equals the sum of squared coordinates. -/
@[simp]
theorem euclidDistSq_zero_right {F : Type*} [Ring F] {d : ℕ} (x : Fin d → F) :
    euclidDistSq x 0 = ∑ i : Fin d, x i ^ 2 := by
  simp [euclidDistSq]

/-- Squared Euclidean distance agrees with `PaperLib.FiniteFieldDistance.quadNormSq (x - y)`. -/
theorem euclidDistSq_eq_quadNormSq_sub {F : Type*} [CommRing F] {d : ℕ}
    (x y : Fin d → F) :
    euclidDistSq x y = PaperLib.FiniteFieldDistance.quadNormSq (x - y) := by
  rfl

/-- Bipartite set of squared Euclidean distances `{euclidDistSq x y | x ∈ X, y ∈ Y}`. -/
noncomputable def euclidDistSet {F : Type*} [Ring F] {d : ℕ}
    (X Y : Finset (Fin d → F)) : Finset F :=
  @Finset.image ((Fin d → F) × (Fin d → F)) F (Classical.decEq F)
    (fun p ↦ euclidDistSq p.1 p.2) (X ×ˢ Y)

theorem euclidDistSet_def {F : Type*} [Ring F] {d : ℕ}
    (X Y : Finset (Fin d → F)) :
    euclidDistSet X Y =
      @Finset.image ((Fin d → F) × (Fin d → F)) F (Classical.decEq F)
        (fun p ↦ euclidDistSq p.1 p.2) (X ×ˢ Y) := by
  rfl

@[simp]
theorem mem_euclidDistSet_iff {F : Type*} [Ring F] {d : ℕ}
    {X Y : Finset (Fin d → F)} {t : F} :
    t ∈ euclidDistSet X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, euclidDistSq x y = t := by
  rw [euclidDistSet_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Symmetry of the bipartite squared distance set. -/
theorem euclidDistSet_comm {F : Type*} [Ring F] {d : ℕ}
    (X Y : Finset (Fin d → F)) :
    euclidDistSet X Y = euclidDistSet Y X := by
  ext t
  simp only [mem_euclidDistSet_iff]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, (euclidDistSq_comm x y).symm.trans h⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, (euclidDistSq_comm y x).symm.trans h⟩⟩

/-- Monotonicity of `euclidDistSet` in both arguments. -/
theorem euclidDistSet_mono {F : Type*} [Ring F] {d : ℕ}
    {X₁ X₂ Y₁ Y₂ : Finset (Fin d → F)} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    euclidDistSet X₁ Y₁ ⊆ euclidDistSet X₂ Y₂ := by
  intro t ht
  rcases mem_euclidDistSet_iff.mp ht with ⟨x, hx, y, hy, hxy⟩
  exact mem_euclidDistSet_iff.mpr ⟨x, hX hx, y, hY hy, hxy⟩

/-- Nonemptiness of `euclidDistSet X Y` for nonempty `X` and `Y`. -/
theorem euclidDistSet_nonempty {F : Type*} [Ring F] {d : ℕ}
    {X Y : Finset (Fin d → F)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (euclidDistSet X Y).Nonempty := by
  rcases hX with ⟨x, hx⟩
  rcases hY with ⟨y, hy⟩
  exact ⟨euclidDistSq x y, mem_euclidDistSet_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩

/-- Positivity of `PaperLib.FiniteFieldDistance.distCount t X Y` characterizes
`t ∈ euclidDistSet X Y`. -/
theorem distCount_pos_iff_mem_euclidDistSet {F : Type*} [CommRing F] [DecidableEq F]
    {d : ℕ} {X Y : Finset (Fin d → F)} {t : F} :
    0 < PaperLib.FiniteFieldDistance.distCount t X Y ↔ t ∈ euclidDistSet X Y := by
  rw [PaperLib.FiniteFieldDistance.distCount_def, Finset.card_pos, Finset.Nonempty,
    mem_euclidDistSet_iff]
  simp only [Prod.exists, PaperLib.FiniteFieldDistance.mem_distPairs_iff,
    euclidDistSq_eq_quadNormSq_sub]
  exact ⟨fun ⟨x, y, hx, hy, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, hx, hy, h⟩⟩

/-! ### 2. Sphere Fourier decay and Iosevich–Rudnev distance surjectivity -/

section SphereFourierAndSurjectivity

private lemma norm_quadGaussSum_eq_sqrt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ‖ =
      Real.sqrt (Fintype.card F : ℝ) := by
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ₁ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hχ₂ : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  have hsq := congrArg norm (gaussSum_sq hχ₁ hχ₂ hψ)
  rw [norm_pow, norm_mul, Complex.norm_natCast] at hsq
  have hχ1 : ‖χ (-1)‖ = 1 := by
    change ‖((quadraticChar F (-1) : ℤ) : ℂ)‖ = 1
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F)) with h | h <;> simp [h]
  rw [hχ1, one_mul] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_twisted_kloosterman_sum_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (d : ℕ)
    {t : F} (ht : t ≠ 0) (j : F) :
    ‖∑ s ∈ Finset.univ.erase (0 : F),
        ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * ψ (t * s + j / (4 * s))‖ ≤
      2 * Real.sqrt (Fintype.card F : ℝ) := by
  let f : F → ℂ := fun s ↦
    if s = 0 then 0
    else ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * ψ (t * s + j / (4 * s))
  have herase :
      ∑ s ∈ Finset.univ.erase (0 : F),
          ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * ψ (t * s + j / (4 * s)) =
        ∑ u : Fˣ,
          ((quadraticChar F (-(u : F)) : ℤ) : ℂ) ^ d * ψ (t * (u : F) + (j / 4) * ↑u⁻¹) := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset F) f (Finset.mem_univ (0 : F))
    have h2 := Fintype.sum_eq_zero_add_sum_units f
    have h0 : f 0 = 0 := by simp [f]
    rw [h0, zero_add] at h1 h2
    calc ∑ s ∈ Finset.univ.erase (0 : F),
            ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * ψ (t * s + j / (4 * s))
        = ∑ s ∈ Finset.univ.erase (0 : F), f s :=
          Finset.sum_congr rfl fun s hs ↦ by simp [f, (Finset.mem_erase.mp hs).1]
      _ = ∑ u : Fˣ, f (u : F) := h1.trans h2
      _ = ∑ u : Fˣ,
            ((quadraticChar F (-(u : F)) : ℤ) : ℂ) ^ d * ψ (t * (u : F) + (j / 4) * ↑u⁻¹) :=
          Finset.sum_congr rfl fun u _ ↦ by
            simp only [f, Units.ne_zero, ↓reduceIte, Units.val_inv_eq_inv_val]
            congr 2
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
  rw [herase]
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have heven :
        ∑ u : Fˣ,
            ((quadraticChar F (-(u : F)) : ℤ) : ℂ) ^ (2 * k) *
              ψ (t * (u : F) + (j / 4) * ↑u⁻¹) =
          AddChar.kloostermanSum ψ t (j / 4) := by
      rw [AddChar.kloostermanSum_def]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsq : ((quadraticChar F (-(u : F)) : ℤ) : ℂ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr u.ne_zero)
      rw [pow_mul, hsq, one_pow, one_mul]
    rw [heven]
    exact AddChar.norm_kloostermanSum_le_two_mul_sqrt_card hψ.ne_one (Or.inl ht)
  · have hodd :
        ∑ u : Fˣ,
            ((quadraticChar F (-(u : F)) : ℤ) : ℂ) ^ (2 * k + 1) *
              ψ (t * (u : F) + (j / 4) * ↑u⁻¹) =
          ((quadraticChar F (-1) : ℤ) : ℂ) * AddChar.salieSum ψ t (j / 4) := by
      rw [AddChar.salieSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsq : ((quadraticChar F (-(u : F)) : ℤ) : ℂ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr u.ne_zero)
      rw [pow_add, pow_one, pow_mul, hsq, one_pow, one_mul,
        show -(u : F) = -1 * (u : F) by ring, map_mul, Int.cast_mul, mul_assoc]
    have hχ1 : ‖((quadraticChar F (-1) : ℤ) : ℂ)‖ = 1 := by
      rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F)) with h | h <;> simp [h]
    rw [hodd, norm_mul, hχ1, one_mul]
    exact AddChar.norm_salieSum_le_two_mul_sqrt_card hchar hψ.ne_one t (j / 4)

private lemma rpow_half_sub_one_sq {q : ℝ} (hq : 0 < q) {d : ℕ} (hd : 1 ≤ d) :
    (q ^ (((d : ℝ) - 1) / 2)) ^ 2 = q ^ (d - 1) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq.le]
  have hexp : ((d : ℝ) - 1) / 2 * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]
    ring
  rw [hexp, Real.rpow_natCast]

private lemma norm_card_pow_mul_sphereFourierDeviation_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0) (m : Fin d → F) :
    ‖(Fintype.card F : ℂ) ^ d * PaperLib.FiniteFieldDistance.sphereFourierDeviation d ψ t m‖ ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [PaperLib.FiniteFieldDistance.sphereFourierDeviation_def, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_inv, norm_pow, Complex.norm_natCast, norm_pow,
    norm_quadGaussSum_eq_sqrt hchar hψ]
  have hpref :
      q ^ d * ((q ^ (d + 1))⁻¹ * Real.sqrt q ^ d * (2 * Real.sqrt q)) =
        2 * q ^ (((d : ℝ) - 1) / 2) := by
    have hlhs_nonneg : 0 ≤ q⁻¹ * Real.sqrt q ^ (d + 1) := by positivity
    have hrhs_nonneg : 0 ≤ q ^ (((d : ℝ) - 1) / 2) := by positivity
    have hsq_eq : (q⁻¹ * Real.sqrt q ^ (d + 1)) ^ 2 = (q ^ (((d : ℝ) - 1) / 2)) ^ 2 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm (d + 1) 2, pow_mul, Real.sq_sqrt hq_pos.le,
        rpow_half_sub_one_sq hq_pos hd, show d + 1 = (d - 1) + 2 by omega, pow_add]
      field_simp [hq_pos.ne']
    have heq : q⁻¹ * Real.sqrt q ^ (d + 1) = q ^ (((d : ℝ) - 1) / 2) := by
      rw [← Real.sqrt_sq hlhs_nonneg, ← Real.sqrt_sq hrhs_nonneg, hsq_eq]
    calc q ^ d * ((q ^ (d + 1))⁻¹ * Real.sqrt q ^ d * (2 * Real.sqrt q))
        = 2 * ((q ^ d * (q ^ (d + 1))⁻¹) * (Real.sqrt q ^ d * Real.sqrt q)) := by ring
      _ = 2 * (q⁻¹ * Real.sqrt q ^ (d + 1)) := by
          rw [pow_succ q d, mul_inv, ← mul_assoc (q ^ d) (q ^ d)⁻¹,
            mul_inv_cancel₀ (pow_ne_zero d hq_pos.ne'), one_mul, ← pow_succ]
      _ = 2 * q ^ (((d : ℝ) - 1) / 2) := by rw [heq]
  change q ^ d * ((q ^ (d + 1))⁻¹ * Real.sqrt q ^ d * _) ≤ _
  calc q ^ d * ((q ^ (d + 1))⁻¹ * Real.sqrt q ^ d *
        ‖∑ s ∈ Finset.univ.erase (0 : F),
            ((quadraticChar F (-s) : ℤ) : ℂ) ^ d *
              ψ (t * s + PaperLib.FiniteFieldDistance.quadNormSq m / (4 * s))‖)
      ≤ q ^ d * ((q ^ (d + 1))⁻¹ * Real.sqrt q ^ d * (2 * Real.sqrt q)) := by
        gcongr
        exact norm_twisted_kloosterman_sum_le hchar hψ d ht
          (PaperLib.FiniteFieldDistance.quadNormSq m)
    _ = 2 * q ^ (((d : ℝ) - 1) / 2) := hpref

/-- **Kloosterman–Salié sphere Fourier decay**: over a finite field `F` with `ringChar F ≠ 2` in
dimension `d ≥ 2`, for every primitive additive character `ψ : AddChar F ℂ`, nonzero radius
`t ≠ 0`, and nonzero frequency `m ≠ 0`,
`‖PaperLib.FiniteFieldDistance.vecFourier ψ (PaperLib.FiniteFieldDistance.sphereIndicator d t) m‖ ≤
2 * |F| ^ ((d - 1) / 2) / |F| ^ d`. -/
theorem norm_vecFourier_sphereIndicator_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {t : F} (ht : t ≠ 0)
    {m : Fin d → F} (hm : m ≠ 0) :
    ‖PaperLib.FiniteFieldDistance.vecFourier ψ
        (PaperLib.FiniteFieldDistance.sphereIndicator d t) m‖ ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) / (Fintype.card F : ℝ) ^ d := by
  have hqd_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ d :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) d
  rw [PaperLib.FiniteFieldDistance.vecFourier_sphereIndicator_eq_add_sphereFourierDeviation
    hchar hψ d t m]
  simp only [hm, ↓reduceIte, zero_add]
  have hnorm :
      ‖PaperLib.FiniteFieldDistance.sphereFourierDeviation d ψ t m‖ =
        ‖(Fintype.card F : ℂ) ^ d *
            PaperLib.FiniteFieldDistance.sphereFourierDeviation d ψ t m‖ /
          (Fintype.card F : ℝ) ^ d := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ hqd_pos.ne']
  rw [hnorm]
  exact div_le_div_of_nonneg_right
    (norm_card_pow_mul_sphereFourierDeviation_le hchar (by omega) hψ ht m) hqd_pos.le

/-- **Finite-field sphere cardinality asymptotic**: over a finite field `F` with `ringChar F ≠ 2`
in dimension `d ≥ 2`, every canonical sphere `PaperLib.FiniteFieldDistance.sphere d t` of nonzero
squared radius `t ≠ 0` satisfies `|#(sphere d t) - |F| ^ (d - 1)| ≤ 2 * |F| ^ ((d - 1) / 2)`. -/
theorem abs_card_sphere_sub_pow_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) :
    |((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      2 * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  let ψ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hid := congrArg ((Fintype.card F : ℂ) ^ d * ·)
    (PaperLib.FiniteFieldDistance.vecFourier_sphereIndicator_eq_add_sphereFourierDeviation
      hchar hψ d t 0)
  rw [PaperLib.FiniteFieldDistance.vecFourier_sphereIndicator_zero,
    mul_div_cancel₀ _ (pow_ne_zero d hqC)]
    at hid
  simp only [↓reduceIte, mul_add] at hid
  have hmain : (Fintype.card F : ℂ) ^ d * (Fintype.card F : ℂ)⁻¹ =
      (Fintype.card F : ℂ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hqC, mul_one]
  rw [hmain] at hid
  have hsub :
      ((((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) -
          (Fintype.card F : ℝ) ^ (d - 1) : ℝ) : ℂ) =
        (Fintype.card F : ℂ) ^ d * PaperLib.FiniteFieldDistance.sphereFourierDeviation d ψ t 0 := by
    push_cast
    linear_combination hid
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsub]
  exact norm_card_pow_mul_sphereFourierDeviation_le hchar (by omega) hψ ht 0

/-- **Bipartite nonzero-distance criterion**: over a finite field `F` with `ringChar F ≠ 2` in
dimension `d ≥ 2`, if `16 * |F| ^ (d + 1) < |X| * |Y|`, then every nonzero `t ∈ F` belongs to
`euclidDistSet X Y`. -/
theorem mem_euclidDistSet_of_card_mul_card_gt {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {X Y : Finset (Fin d → F)} {t : F} (ht : t ≠ 0)
    (hXY : 16 * (Fintype.card F : ℝ) ^ (d + 1) < (X.card : ℝ) * (Y.card : ℝ)) :
    t ∈ euclidDistSet X Y := by
  classical
  rw [← distCount_pos_iff_mem_euclidDistSet]
  let ψ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqd_pos : 0 < q ^ d := by positivity
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : ℝ := (X.card : ℝ) * (Y.card : ℝ)
  have hP_pos : 0 < P := lt_trans (by positivity) hXY
  have hcard_le (Z : Finset (Fin d → F)) : (Z.card : ℝ) ≤ q ^ d := by
    have hnat : Z.card ≤ Fintype.card F ^ d := by
      simpa [Fintype.card_fun, Fintype.card_fin] using Z.card_le_univ
    dsimp only [q]; exact_mod_cast hnat
  have hP_le : P ≤ q ^ (d - 1) * q ^ (d + 1) :=
    (mul_le_mul (hcard_le X) (hcard_le Y) (Nat.cast_nonneg _) hqd_pos.le).trans_eq
      (by rw [← pow_add, ← pow_add, show d + d = (d - 1) + (d + 1) by omega])
  let u : ℝ := q ^ (((d : ℝ) - 1) / 2)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hq_pos _
  have hu_sq : u ^ 2 = q ^ (d - 1) := rpow_half_sub_one_sq hq_pos (by omega)
  have h4_lt_u : 4 < u := by
    have h16 : 16 * q ^ (d + 1) < u ^ 2 * q ^ (d + 1) := by
      rw [hu_sq]; exact lt_of_lt_of_le hXY hP_le
    have h := lt_of_mul_lt_mul_right h16 (by positivity : 0 ≤ q ^ (d + 1))
    nlinarith
  have hS_ge :
      (1 / 2 : ℝ) * q ^ (d - 1) < ((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) := by
    have habs := abs_le.mp (abs_card_sphere_sub_pow_le hchar hd ht)
    rw [← hu_sq] at habs ⊢
    nlinarith [habs.1]
  have hmain_gt :
      (1 / 2 : ℝ) * (P / q) < P * ((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) / q ^ d := by
    have hmul := mul_lt_mul_of_pos_left hS_ge hP_pos
    have hqd_split : q ^ d = q ^ (d - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hrew : P * ((1 / 2 : ℝ) * q ^ (d - 1)) / q ^ d = (1 / 2 : ℝ) * (P / q) := by
      rw [hqd_split]; field_simp [hq_pos.ne']
    rw [← hrew]
    exact div_lt_div_of_pos_right hmul hqd_pos
  let fX := PaperLib.FiniteFieldDistance.vecFourier ψ
    (PaperLib.FiniteFieldDistance.finsetIndicator X)
  let fY := PaperLib.FiniteFieldDistance.vecFourier ψ
    (PaperLib.FiniteFieldDistance.finsetIndicator Y)
  let fS := PaperLib.FiniteFieldDistance.vecFourier ψ
    (PaperLib.FiniteFieldDistance.sphereIndicator d t)
  have herr_le :
      ‖(Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m ∈ Finset.univ.erase (0 : Fin d → F), fX (-m) * fY m * fS m‖ ≤
        2 * u * Real.sqrt P := by
    have hcs :
        (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖fX (-m)‖ * ‖fY m‖) ^ 2 ≤ P / q ^ (2 * d) := by
      calc (∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖fX (-m)‖ * ‖fY m‖) ^ 2
          ≤ (∑ m : Fin d → F, ‖fX (-m)‖ * ‖fY m‖) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) 2
        _ ≤ (∑ m : Fin d → F, ‖fX (-m)‖ ^ 2) * (∑ m : Fin d → F, ‖fY m‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = ((X.card : ℝ) / q ^ d) * ((Y.card : ℝ) / q ^ d) := by
            have hre := Fintype.sum_equiv (Equiv.neg (Fin d → F)) (fun m ↦ ‖fX (-m)‖ ^ 2)
              (fun m ↦ ‖fX m‖ ^ 2) (fun _ ↦ rfl)
            rw [hre, PaperLib.FiniteFieldDistance.sum_norm_vecFourier_finsetIndicator_sq hψ X,
              PaperLib.FiniteFieldDistance.sum_norm_vecFourier_finsetIndicator_sq hψ Y]
        _ = P / q ^ (2 * d) := by rw [div_mul_div_comm, ← pow_add, ← two_mul]
    have hl1 : ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖fX (-m)‖ * ‖fY m‖ ≤
        Real.sqrt P / q ^ d := by
      have hrhs_sq : (Real.sqrt P / q ^ d) ^ 2 = P / q ^ (2 * d) := by
        rw [div_pow, Real.sq_sqrt hP_pos.le, ← pow_mul, mul_comm d 2]
      rw [← hrhs_sq] at hcs
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt P / q ^ d)]
      exact Real.sqrt_le_sqrt hcs
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc q ^ (2 * d) * ‖∑ m ∈ Finset.univ.erase (0 : Fin d → F), fX (-m) * fY m * fS m‖
        ≤ q ^ (2 * d) * ∑ m ∈ Finset.univ.erase (0 : Fin d → F),
            ‖fX (-m)‖ * ‖fY m‖ * (2 * u / q ^ d) := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [norm_mul, norm_mul]
          gcongr
          exact norm_vecFourier_sphereIndicator_le hchar hd hψ ht hm0
      _ = q ^ (2 * d) * (2 * u / q ^ d) *
            ∑ m ∈ Finset.univ.erase (0 : Fin d → F), ‖fX (-m)‖ * ‖fY m‖ := by
          rw [← Finset.sum_mul]; ring
      _ ≤ q ^ (2 * d) * (2 * u / q ^ d) * (Real.sqrt P / q ^ d) := by gcongr
      _ = 2 * u * Real.sqrt P := by rw [two_mul d, pow_add]; field_simp [hqd_pos.ne']
  have hfourier := PaperLib.FiniteFieldDistance.distCount_eq_fourier_sum hψ d t X Y
  change (PaperLib.FiniteFieldDistance.distCount t X Y : ℂ) =
    (Fintype.card F : ℂ) ^ (2 * d) * ∑ m : Fin d → F, fX (-m) * fY m * fS m at hfourier
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → F)), mul_add] at hfourier
  have hzero_term :
      (Fintype.card F : ℂ) ^ (2 * d) * (fX (-0) * fY 0 * fS 0) =
        ((P * ((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) / q ^ d : ℝ) : ℂ) := by
    dsimp only [fX, fY, fS]
    rw [neg_zero, PaperLib.FiniteFieldDistance.vecFourier_finsetIndicator_zero,
      PaperLib.FiniteFieldDistance.vecFourier_finsetIndicator_zero,
      PaperLib.FiniteFieldDistance.vecFourier_sphereIndicator_zero, two_mul, pow_add]
    push_cast [P, q]; field_simp [pow_ne_zero d hqC]
  rw [hzero_term] at hfourier
  have hdiff :
      ((P * ((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) / q ^ d -
          (PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) : ℝ) : ℂ) =
        -((Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m ∈ Finset.univ.erase (0 : Fin d → F), fX (-m) * fY m * fS m) := by
    push_cast at hfourier ⊢; linear_combination -hfourier
  have hreal_diff :
      P * ((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) / q ^ d -
          (PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) ≤ 2 * u * Real.sqrt P := by
    calc P * ((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) / q ^ d -
            (PaperLib.FiniteFieldDistance.distCount t X Y : ℝ)
        ≤ ‖((P * ((PaperLib.FiniteFieldDistance.sphere d t).card : ℝ) / q ^ d -
            (PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ 2 * u * Real.sqrt P := by rw [hdiff, norm_neg]; exact herr_le
  have herr_lt_main : 2 * u * Real.sqrt P < (1 / 2 : ℝ) * (P / q) := by
    have h16_eq : 16 * q ^ (d + 1) = (4 * q * u) ^ 2 := by
      rw [mul_pow, mul_pow, hu_sq, show d + 1 = 2 + (d - 1) by omega, pow_add]; ring
    have hsqrt_gt : 4 * q * u < Real.sqrt P := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * q * u), ← h16_eq]
      exact Real.sqrt_lt_sqrt (by positivity) hXY
    have hmul := mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.mpr hP_pos)
    rw [Real.mul_self_sqrt hP_pos.le] at hmul
    have hdiv := div_lt_div_of_pos_right hmul hq_pos
    have hlhs : 4 * q * u * Real.sqrt P / q = 4 * u * Real.sqrt P := by field_simp [hq_pos.ne']
    linarith
  have hpos_real : (0 : ℝ) < (PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) := by
    linarith [hmain_gt, hreal_diff, herr_lt_main]
  exact_mod_cast hpos_real

/-- **Iosevich–Rudnev distance surjectivity**: over a finite field `F` with `ringChar F ≠ 2` in
dimension `d ≥ 2`, any subset `E ⊆ F^d` with `4 * |F| ^ ((d + 1) / 2) < |E|` determines all
squared Euclidean distances: `euclidDistSet E E = Finset.univ`. -/
theorem iosevich_rudnev_euclidDistSet_eq_univ {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Fin d → F)}
    (hE : 4 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) < (E.card : ℝ)) :
    euclidDistSet E E = Finset.univ := by
  ext t
  simp only [Finset.mem_univ, iff_true]
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  by_cases ht : t = 0
  · subst ht
    have hpos : (0 : ℝ) < (E.card : ℝ) := lt_trans (by positivity) hE
    rcases Finset.card_pos.mp (by exact_mod_cast hpos) with ⟨x, hx⟩
    exact mem_euclidDistSet_iff.mpr ⟨x, hx, x, hx, euclidDistSq_self x⟩
  · refine mem_euclidDistSet_of_card_mul_card_gt hchar hd ht ?_
    have hsq : (4 * q ^ (((d : ℝ) + 1) / 2)) ^ 2 = 16 * q ^ (d + 1) := by
      rw [mul_pow, ← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq_pos.le]
      have hexp : ((d : ℝ) + 1) / 2 * (2 : ℕ) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]; norm_num
    have hlt_sq : (4 * q ^ (((d : ℝ) + 1) / 2)) ^ 2 < (E.card : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hE (by positivity) two_ne_zero
    rwa [hsq, sq] at hlt_sq

end SphereFourierAndSurjectivity

/-! ### 3. Planar $q^{4/3}$ distance bound (`d = 2`) -/

section PlanarFourThirds

private lemma card_circleChord_le_two_of_fst_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {j : F} (hj : j ≠ 0)
    {v : Fin 2 → F} (hv0 : v 0 ≠ 0) :
    ((PaperLib.FiniteFieldDistance.sphere 2 j).filter
      (fun m ↦ v - m ∈ PaperLib.FiniteFieldDistance.sphere 2 j)).card ≤ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  set C := (PaperLib.FiniteFieldDistance.sphere 2 j).filter
    (fun m ↦ v - m ∈ PaperLib.FiniteFieldDistance.sphere 2 j)
  let N : F := v 0 ^ 2 + v 1 ^ 2
  have hmem_eq {m : Fin 2 → F} (hm : m ∈ C) :
      m 0 ^ 2 + m 1 ^ 2 = j ∧ (v 0 - m 0) ^ 2 + (v 1 - m 1) ^ 2 = j := by
    rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
    rw [PaperLib.FiniteFieldDistance.mem_sphere_iff, PaperLib.FiniteFieldDistance.quadNormSq_def,
      Fin.sum_univ_two] at hm1 hm2
    exact ⟨hm1, hm2⟩
  have hlin {m : Fin 2 → F} (hm : m ∈ C) : 2 * v 0 * m 0 = N - 2 * v 1 * m 1 := by
    rcases hmem_eq hm with ⟨hm1, hm2⟩
    dsimp only [N]
    linear_combination hm1 - hm2
  have hquad {m : Fin 2 → F} (hm : m ∈ C) :
      4 * N * m 1 ^ 2 - 4 * N * v 1 * m 1 + (N ^ 2 - 4 * v 0 ^ 2 * j) = 0 := by
    rcases hmem_eq hm with ⟨hm1, hm2⟩
    dsimp only [N]
    linear_combination 4 * v 0 ^ 2 * hm1 -
      (2 * v 0 * m 0 + v 0 ^ 2 + v 1 ^ 2 - 2 * v 1 * m 1) * (hm1 - hm2)
  by_cases hne : C.Nonempty
  · rcases hne with ⟨a, ha⟩
    by_cases hN : N = 0
    · exfalso
      have hqa := hquad ha
      rw [hN] at hqa
      have hnz : 4 * v 0 ^ 2 * j ≠ 0 := mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hv0)) hj
      exact hnz (by linear_combination -hqa)
    · have hsub : C ⊆ {a, v - a} := by
        intro b hb
        have hfac : (4 * N) * ((b 1 - a 1) * (b 1 - (v 1 - a 1))) = 0 := by
          linear_combination hquad hb - hquad ha
        have hroots : (b 1 - a 1) * (b 1 - (v 1 - a 1)) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h4 hN)
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hroots with hb1 | hb1
        · left
          have hb1' : b 1 = a 1 := sub_eq_zero.mp hb1
          have hl2 := hlin hb
          rw [hb1'] at hl2
          have hb0_mul : (2 * v 0) * (b 0 - a 0) = 0 := by
            linear_combination hl2 - hlin ha
          have hb0' : b 0 = a 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hb0_mul).resolve_left (mul_ne_zero h2 hv0))
          ext i
          fin_cases i
          · exact hb0'
          · exact hb1'
        · right
          have hb1' : b 1 = v 1 - a 1 := sub_eq_zero.mp hb1
          have hl1 := hlin ha
          have hl2 := hlin hb
          rw [hb1'] at hl2
          dsimp only [N] at hl1 hl2
          have hb0_mul : (2 * v 0) * (b 0 - (v 0 - a 0)) = 0 := by
            linear_combination hl1 + hl2
          have hb0' : b 0 = v 0 - a 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hb0_mul).resolve_left (mul_ne_zero h2 hv0))
          ext i
          fin_cases i
          · exact hb0'
          · exact hb1'
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

private lemma card_circleChord_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {j : F} (hj : j ≠ 0) {v : Fin 2 → F} (hv : v ≠ 0) :
    ((PaperLib.FiniteFieldDistance.sphere 2 j).filter
      (fun m ↦ v - m ∈ PaperLib.FiniteFieldDistance.sphere 2 j)).card ≤ 2 := by
  by_cases hv0 : v 0 ≠ 0
  · exact card_circleChord_le_two_of_fst_ne_zero hchar hj hv0
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    let σ : (Fin 2 → F) ≃ (Fin 2 → F) := Equiv.piCongrLeft' (fun _ ↦ F) (Equiv.swap 0 1)
    have hnorm (x : Fin 2 → F) :
        PaperLib.FiniteFieldDistance.quadNormSq (σ x) =
          PaperLib.FiniteFieldDistance.quadNormSq x := by
      simp [σ, PaperLib.FiniteFieldDistance.quadNormSq_def, Fin.sum_univ_two, add_comm]
    have hcard_eq :
        ((PaperLib.FiniteFieldDistance.sphere 2 j).filter
          (fun m ↦ v - m ∈ PaperLib.FiniteFieldDistance.sphere 2 j)).card =
        ((PaperLib.FiniteFieldDistance.sphere 2 j).filter
          (fun m ↦ σ v - m ∈ PaperLib.FiniteFieldDistance.sphere 2 j)).card := by
      refine Finset.card_equiv σ fun m ↦ ?_
      have hsub : σ v - σ m = σ (v - m) := by ext i; rfl
      simp only [Finset.mem_filter, PaperLib.FiniteFieldDistance.mem_sphere_iff, hsub, hnorm]
    rw [hcard_eq]
    have hσv0 : (σ v) 0 ≠ 0 := by simpa [σ] using hv1
    exact card_circleChord_le_two_of_fst_ne_zero hchar hj hσv0

private lemma sum_circleChord_fiber {F M : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    [AddCommMonoid M] (S : Finset (Fin 2 → F)) (φ : (Fin 2 → F) → (Fin 2 → F) → M) :
    ∑ v : Fin 2 → F, ∑ m ∈ S.filter (fun m ↦ v - m ∈ S), φ m (v - m) =
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, φ m₁ m₂ := by
  have hpart := (Finset.sum_fiberwise_of_maps_to
    (s := S ×ˢ S) (t := (Finset.univ : Finset (Fin 2 → F)))
    (g := fun p : (Fin 2 → F) × (Fin 2 → F) ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun p ↦ φ p.1 p.2)).symm
  rw [Finset.sum_product] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine Finset.sum_nbij' (fun m ↦ (m, v - m)) Prod.fst ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩, add_sub_cancel m v⟩
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpv⟩
    rcases Finset.mem_product.mp hpS with ⟨hp1, hp2⟩
    refine Finset.mem_filter.mpr ⟨hp1, ?_⟩
    rwa [← hpv, add_sub_cancel_left]
  · intro _ _; rfl
  · intro ⟨m₁, m₂⟩ hp
    have hpv : m₁ + m₂ = v := (Finset.mem_filter.mp hp).2
    ext <;> simp [← hpv]
  · intro _ _; rfl

private lemma sphereSpectralMass_planar_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (Z : Finset (Fin 2 → F)) {j : F} (hj : j ≠ 0) :
    PaperLib.FiniteFieldDistance.sphereSpectralMass e Z j ≤
      2 * (Z.card : ℝ) * Real.sqrt (Z.card : ℝ) / (Fintype.card F : ℝ) ^ 3 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S := PaperLib.FiniteFieldDistance.sphere 2 j
  set σ : ℝ := PaperLib.FiniteFieldDistance.sphereSpectralMass e Z j
  have hσ_nonneg : 0 ≤ σ := PaperLib.FiniteFieldDistance.sphereSpectralMass_nonneg e Z j
  have hσ_eq :
      σ = ∑ m ∈ S,
        ‖PaperLib.FiniteFieldDistance.vecFourier e
            (PaperLib.FiniteFieldDistance.finsetIndicator Z) m‖ ^ 2 :=
    rfl
  let g : (Fin 2 → F) → ℂ := fun m ↦
    if m ∈ S then
      star (PaperLib.FiniteFieldDistance.vecFourier e
        (PaperLib.FiniteFieldDistance.finsetIndicator Z) m)
    else 0
  have hg_sq : ∑ m ∈ S, ‖g m‖ ^ 2 = σ := by
    rw [hσ_eq]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [g, hm]
  let C : (Fin 2 → F) → Finset (Fin 2 → F) := fun v ↦ S.filter (fun m ↦ v - m ∈ S)
  let H : (Fin 2 → F) → ℂ := fun v ↦ ∑ m ∈ C v, g m * g (v - m)
  let Φ : (Fin 2 → F) → ℂ := fun x ↦ ∑ m ∈ S, g m * e (-(x ⬝ᵥ m))
  have hΦ_sq (x : Fin 2 → F) :
      Φ x ^ 2 = (Fintype.card F : ℂ) ^ 2 * PaperLib.FiniteFieldDistance.vecFourier e H x := by
    rw [PaperLib.FiniteFieldDistance.vecFourier_def, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hqC), one_mul]
    calc Φ x ^ 2
        = (∑ m₁ ∈ S, g m₁ * e (-(x ⬝ᵥ m₁))) * (∑ m₂ ∈ S, g m₂ * e (-(x ⬝ᵥ m₂))) := sq (Φ x)
      _ = ∑ m₁ ∈ S, ∑ m₂ ∈ S, g m₁ * g m₂ * e (-(x ⬝ᵥ (m₁ + m₂))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          rw [dotProduct_add, neg_add, e.map_add_eq_mul]
          ring
      _ = ∑ v : Fin 2 → F, ∑ m ∈ C v, g m * g (v - m) * e (-(x ⬝ᵥ (m + (v - m)))) :=
          (sum_circleChord_fiber S fun m₁ m₂ ↦ g m₁ * g m₂ * e (-(x ⬝ᵥ (m₁ + m₂)))).symm
      _ = ∑ v : Fin 2 → F, H v * e (-(v ⬝ᵥ x)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [H, Finset.sum_mul, add_sub_cancel, dotProduct_comm x v]
  have hL4 : ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4 ≤ 3 * q ^ 2 * σ ^ 2 := by
    have h4_eq (x : Fin 2 → F) :
        ‖Φ x‖ ^ 4 = q ^ 4 * ‖PaperLib.FiniteFieldDistance.vecFourier e H x‖ ^ 2 := by
      have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hΦ_sq x)
      rw [norm_pow, ← pow_mul, norm_mul, norm_pow, Complex.norm_natCast, mul_pow,
        ← pow_mul] at h
      exact h
    simp_rw [h4_eq, ← Finset.mul_sum, PaperLib.FiniteFieldDistance.sum_norm_vecFourier_sq he H]
    have hq4 : q ^ 4 * ((q ^ 2)⁻¹ * ∑ v : Fin 2 → F, ‖H v‖ ^ 2) =
        q ^ 2 * ∑ v : Fin 2 → F, ‖H v‖ ^ 2 := by
      field_simp [hq_pos.ne']
    rw [hq4, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2 → F))]
    have hH0 : ‖H 0‖ ^ 2 ≤ σ ^ 2 := by
      have hC0 : C 0 = S := by ext m; simp [C, S]
      calc ‖H 0‖ ^ 2
          ≤ (∑ m ∈ C 0, ‖g m * g (0 - m)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ m ∈ S, ‖g m‖ * ‖g (-m)‖) ^ 2 := by
            rw [hC0]; congr 1
            exact Finset.sum_congr rfl fun m _ ↦ by rw [zero_sub, norm_mul]
        _ ≤ (∑ m ∈ S, ‖g m‖ ^ 2) * ∑ m ∈ S, ‖g (-m)‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = σ ^ 2 := by
            have hneg_sum : ∑ m ∈ S, ‖g (-m)‖ ^ 2 = ∑ m ∈ S, ‖g m‖ ^ 2 :=
              Finset.sum_equiv (Equiv.neg (Fin 2 → F)) (fun m ↦ by simp [S]) fun _ _ ↦ rfl
            rw [hneg_sum, hg_sq, sq]
    have hHnz : ∑ v ∈ Finset.univ.erase (0 : Fin 2 → F), ‖H v‖ ^ 2 ≤ 2 * σ ^ 2 := by
      have hv_le (v : Fin 2 → F) (hv : v ∈ Finset.univ.erase (0 : Fin 2 → F)) :
          ‖H v‖ ^ 2 ≤ 2 * ∑ m ∈ C v, ‖g m‖ ^ 2 * ‖g (v - m)‖ ^ 2 := by
        have hcard : ((C v).card : ℝ) ≤ 2 := by
          exact_mod_cast card_circleChord_le_two hchar hj (Finset.mem_erase.mp hv).1
        calc ‖H v‖ ^ 2
            ≤ (∑ m ∈ C v, (1 : ℝ) * ‖g m * g (v - m)‖) ^ 2 := by
              simp only [one_mul]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (∑ _m ∈ C v, (1 : ℝ) ^ 2) * ∑ m ∈ C v, ‖g m * g (v - m)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = ((C v).card : ℝ) * ∑ m ∈ C v, ‖g m‖ ^ 2 * ‖g (v - m)‖ ^ 2 := by simp [mul_pow]
          _ ≤ 2 * ∑ m ∈ C v, ‖g m‖ ^ 2 * ‖g (v - m)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ by positivity)
      calc ∑ v ∈ Finset.univ.erase (0 : Fin 2 → F), ‖H v‖ ^ 2
          ≤ ∑ v ∈ Finset.univ.erase (0 : Fin 2 → F),
              2 * ∑ m ∈ C v, ‖g m‖ ^ 2 * ‖g (v - m)‖ ^ 2 := Finset.sum_le_sum hv_le
        _ ≤ ∑ v : Fin 2 → F, 2 * ∑ m ∈ C v, ‖g m‖ ^ 2 * ‖g (v - m)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = 2 * ∑ v : Fin 2 → F, ∑ m ∈ C v, ‖g m‖ ^ 2 * ‖g (v - m)‖ ^ 2 :=
            (Finset.mul_sum ..).symm
        _ = 2 * ∑ m₁ ∈ S, ∑ m₂ ∈ S, ‖g m₁‖ ^ 2 * ‖g m₂‖ ^ 2 := by
            rw [sum_circleChord_fiber S fun m₁ m₂ ↦ ‖g m₁‖ ^ 2 * ‖g m₂‖ ^ 2]
        _ = 2 * σ ^ 2 := by rw [← Finset.sum_mul_sum, hg_sq, sq]
    nlinarith [sq_nonneg q]
  have hdual_eq : ∑ x ∈ Z, Φ x = (Fintype.card F : ℂ) ^ 2 * (σ : ℂ) := by
    simp only [Φ]
    rw [Finset.sum_comm]
    have hZ_four (m : Fin 2 → F) :
        ∑ x ∈ Z, e (-(x ⬝ᵥ m)) =
          (Fintype.card F : ℂ) ^ 2 *
            PaperLib.FiniteFieldDistance.vecFourier e
              (PaperLib.FiniteFieldDistance.finsetIndicator Z) m := by
      rw [PaperLib.FiniteFieldDistance.vecFourier_def, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hqC), one_mul]
      simp [PaperLib.FiniteFieldDistance.finsetIndicator_apply]
    calc ∑ m ∈ S, ∑ x ∈ Z, g m * e (-(x ⬝ᵥ m))
        = ∑ m ∈ S, g m * ((Fintype.card F : ℂ) ^ 2 *
            PaperLib.FiniteFieldDistance.vecFourier e
              (PaperLib.FiniteFieldDistance.finsetIndicator Z) m) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum, hZ_four m]
      _ = (Fintype.card F : ℂ) ^ 2 * (σ : ℂ) := by
          rw [hσ_eq, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [g, hm, ↓reduceIte, RCLike.star_def]
          rw [mul_left_comm, RCLike.conj_mul]
          simp
  have hdual_pow4 : q ^ 8 * σ ^ 4 ≤ (Z.card : ℝ) ^ 3 * ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4 := by
    have hlhs : q ^ 8 * σ ^ 4 = ‖∑ x ∈ Z, Φ x‖ ^ 4 := by
      rw [hdual_eq, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hσ_nonneg, mul_pow, ← pow_mul]
    have hcs1 : (∑ x ∈ Z, ‖Φ x‖) ^ 2 ≤ (Z.card : ℝ) * ∑ x ∈ Z, ‖Φ x‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Z (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖Φ x‖)
    have hcs2 : (∑ x ∈ Z, ‖Φ x‖ ^ 2) ^ 2 ≤ (Z.card : ℝ) * ∑ x ∈ Z, ‖Φ x‖ ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Z (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖Φ x‖ ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h
      exact h
    rw [hlhs]
    calc ‖∑ x ∈ Z, Φ x‖ ^ 4
        ≤ (∑ x ∈ Z, ‖Φ x‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 4
      _ = ((∑ x ∈ Z, ‖Φ x‖) ^ 2) ^ 2 := by ring
      _ ≤ ((Z.card : ℝ) * ∑ x ∈ Z, ‖Φ x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
      _ = (Z.card : ℝ) ^ 2 * (∑ x ∈ Z, ‖Φ x‖ ^ 2) ^ 2 := by ring
      _ ≤ (Z.card : ℝ) ^ 2 * ((Z.card : ℝ) * ∑ x ∈ Z, ‖Φ x‖ ^ 4) := by gcongr
      _ = (Z.card : ℝ) ^ 3 * ∑ x ∈ Z, ‖Φ x‖ ^ 4 := by ring
      _ ≤ (Z.card : ℝ) ^ 3 * ∑ x : Fin 2 → F, ‖Φ x‖ ^ 4 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) (by positivity)
  by_cases hσ0 : σ = 0
  · rw [hσ0]; positivity
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nonneg (Ne.symm hσ0)
    have h8 : q ^ 8 * σ ^ 4 ≤ 4 * q ^ 2 * (Z.card : ℝ) ^ 3 * σ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hL4 (by positivity : 0 ≤ (Z.card : ℝ) ^ 3)
      nlinarith [hdual_pow4, hmul, (by positivity : 0 ≤ (Z.card : ℝ) ^ 3 * (q ^ 2 * σ ^ 2))]
    have hσ_sq_le : σ ^ 2 ≤ (2 * (Z.card : ℝ) * Real.sqrt (Z.card : ℝ) / q ^ 3) ^ 2 := by
      have hrhs_eq :
          (2 * (Z.card : ℝ) * Real.sqrt (Z.card : ℝ) / q ^ 3) ^ 2 =
            4 * (Z.card : ℝ) ^ 3 / q ^ 6 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
        ring
      rw [hrhs_eq, le_div_iff₀ (by positivity : 0 < q ^ 6)]
      have hcancel :
          (q ^ 2 * σ ^ 2) * (σ ^ 2 * q ^ 6) ≤ (q ^ 2 * σ ^ 2) * (4 * (Z.card : ℝ) ^ 3) := by
        calc (q ^ 2 * σ ^ 2) * (σ ^ 2 * q ^ 6)
            = q ^ 8 * σ ^ 4 := by ring
          _ ≤ 4 * q ^ 2 * (Z.card : ℝ) ^ 3 * σ ^ 2 := h8
          _ = (q ^ 2 * σ ^ 2) * (4 * (Z.card : ℝ) ^ 3) := by ring
      exact le_of_mul_le_mul_left hcancel (by positivity)
    have hrhs_nonneg : 0 ≤ 2 * (Z.card : ℝ) * Real.sqrt (Z.card : ℝ) / q ^ 3 := by positivity
    rw [← Real.sqrt_sq hσ_nonneg, ← Real.sqrt_sq hrhs_nonneg]
    exact Real.sqrt_le_sqrt hσ_sq_le

private lemma sum_norm_addChar_linear_sq {F : Type*} [Field F] [Fintype F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F → ℂ) :
    ∑ t : F, ‖∑ s : F, a s * e (t * s)‖ ^ 2 =
      (Fintype.card F : ℝ) * ∑ s : F, ‖a s‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hnorm (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
    rw [RCLike.star_def, RCLike.mul_conj]; simp
  simp_rw [hnorm]
  have hterm (t : F) :
      (∑ s₁ : F, a s₁ * e (t * s₁)) * star (∑ s₂ : F, a s₂ * e (t * s₂)) =
        ∑ s₁ : F, ∑ s₂ : F, a s₁ * star (a s₂) * e ((s₁ - s₂) * t) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hconj : star (a s₂ * e (t * s₂)) = star (a s₂) * e (-(t * s₂)) := by
      rw [star_mul', RCLike.star_def, ← AddChar.map_neg_eq_conj, mul_comm]
    rw [hconj, show (a s₁ * e (t * s₁)) * (star (a s₂) * e (-(t * s₂))) =
        a s₁ * star (a s₂) * (e (t * s₁) * e (-(t * s₂))) by ring,
      ← e.map_add_eq_mul, show t * s₁ + -(t * s₂) = (s₁ - s₂) * t by ring]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner (s₁ : F) :
      ∑ t : F, ∑ s₂ : F, a s₁ * star (a s₂) * e ((s₁ - s₂) * t) =
        (Fintype.card F : ℂ) * (a s₁ * star (a s₁)) := by
    rw [Finset.sum_comm]
    have hs₂ (s₂ : F) :
        ∑ t : F, a s₁ * star (a s₂) * e ((s₁ - s₂) * t) =
          a s₁ * star (a s₂) * if s₁ - s₂ = 0 then (Fintype.card F : ℂ) else 0 := by
      rw [← Finset.mul_sum, show (fun t : F ↦ e ((s₁ - s₂) * t)) =
          fun t : F ↦ e (t * (s₁ - s₂)) by ext t; rw [mul_comm],
        AddChar.sum_mulShift (s₁ - s₂) he]
      split_ifs <;> simp
    simp_rw [hs₂]
    simp [sub_eq_zero, mul_comm (Fintype.card F : ℂ)]
  simp_rw [hinner, ← Finset.mul_sum]

private lemma distCount_zero_planar_le_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (U V : Finset (Fin 2 → F)) :
    PaperLib.FiniteFieldDistance.distCount (0 : F) U V ≤ 2 * Fintype.card F * U.card := by
  rw [PaperLib.FiniteFieldDistance.distCount_eq_sum_card_filter]
  calc ∑ x ∈ U, (V.filter (fun y ↦ PaperLib.FiniteFieldDistance.quadNormSq (x - y) = 0)).card
      ≤ ∑ _x ∈ U, 2 * Fintype.card F := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        let V₂ : Finset (F × F) := V.map (finTwoArrowEquiv F).toEmbedding
        have hcard_eq :
            (V.filter (fun y ↦ PaperLib.FiniteFieldDistance.quadNormSq (x - y) = 0)).card =
              (@Finset.filter (F × F) (fun p ↦ planarDistSq (finTwoArrowEquiv F x) p = 0)
                (Classical.decPred _) V₂).card := by
          refine Finset.card_equiv (finTwoArrowEquiv F) fun y ↦ ?_
          have heta : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
          simp [V₂, heta, PaperLib.FiniteFieldDistance.quadNormSq_def, Fin.sum_univ_two,
            planarDistSq_def]
        rw [hcard_eq]
        convert card_filter_planarDistSq_eq_zero_le (finTwoArrowEquiv F x) V₂
    _ = 2 * Fintype.card F * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma distCount_zero_planar_sq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (X Y : Finset (Fin 2 → F)) :
    (PaperLib.FiniteFieldDistance.distCount (0 : F) X Y : ℝ) ^ 2 ≤
      4 * (Fintype.card F : ℝ) ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
  have hX : (PaperLib.FiniteFieldDistance.distCount (0 : F) X Y : ℝ) ≤
      2 * (Fintype.card F : ℝ) * (X.card : ℝ) := by exact_mod_cast distCount_zero_planar_le_left X Y
  have hY : (PaperLib.FiniteFieldDistance.distCount (0 : F) X Y : ℝ) ≤
      2 * (Fintype.card F : ℝ) * (Y.card : ℝ) := by
    rw [PaperLib.FiniteFieldDistance.distCount_comm]
    exact_mod_cast distCount_zero_planar_le_left Y X
  calc (PaperLib.FiniteFieldDistance.distCount (0 : F) X Y : ℝ) ^ 2
      ≤ (2 * (Fintype.card F : ℝ) * (X.card : ℝ)) *
          (2 * (Fintype.card F : ℝ) * (Y.card : ℝ)) := by
        rw [sq]; exact mul_le_mul hX hY (Nat.cast_nonneg _) (by positivity)
    _ = 4 * (Fintype.card F : ℝ) ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by ring

private lemma sum_ne_zero_distCount_sub_planar_sq_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) (X Y : Finset (Fin 2 → F)) :
    ∃ S₁ : ℝ, 0 ≤ S₁ ∧
      S₁ ^ 4 ≤ 16 * (Fintype.card F : ℝ) ^ 4 * ((X.card : ℝ) * (Y.card : ℝ)) ^ 5 ∧
      ∑ t ∈ Finset.univ.erase (0 : F),
          ((PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) -
            (X.card : ℝ) * (Y.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 ≤
        2 * (Fintype.card F : ℝ) * ((X.card : ℝ) * (Y.card : ℝ)) + 2 * S₁ := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  set P : ℝ := (X.card : ℝ) * (Y.card : ℝ)
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let fX := PaperLib.FiniteFieldDistance.vecFourier e
    (PaperLib.FiniteFieldDistance.finsetIndicator X)
  let fY := PaperLib.FiniteFieldDistance.vecFourier e
    (PaperLib.FiniteFieldDistance.finsetIndicator Y)
  let σX := PaperLib.FiniteFieldDistance.sphereSpectralMass e X
  let σY := PaperLib.FiniteFieldDistance.sphereSpectralMass e Y
  let A : F → ℂ := fun j ↦ ∑ m ∈ PaperLib.FiniteFieldDistance.sphere 2 j, fX (-m) * fY m
  have hA_sq (j : F) : ‖A j‖ ^ 2 ≤ σX j * σY j := by
    calc ‖A j‖ ^ 2
        ≤ (∑ m ∈ PaperLib.FiniteFieldDistance.sphere 2 j, ‖fX (-m)‖ * ‖fY m‖) ^ 2 := by
          simp_rw [← norm_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ m ∈ PaperLib.FiniteFieldDistance.sphere 2 j, ‖fX (-m)‖ ^ 2) *
            (∑ m ∈ PaperLib.FiniteFieldDistance.sphere 2 j, ‖fY m‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = σX j * σY j := by
          have hneg : ∑ m ∈ PaperLib.FiniteFieldDistance.sphere 2 j, ‖fX (-m)‖ ^ 2 =
              ∑ m ∈ PaperLib.FiniteFieldDistance.sphere 2 j, ‖fX m‖ ^ 2 :=
            Finset.sum_equiv (Equiv.neg (Fin 2 → F)) (fun _ ↦ by simp) fun _ _ ↦ rfl
          rw [hneg]; rfl
  let S₁ : ℝ := q ^ 6 * ∑ j ∈ Finset.univ.erase (0 : F), ‖A j‖ ^ 2
  refine ⟨S₁, by positivity, ?_, ?_⟩
  · have hZ_sq (Z : Finset (Fin 2 → F)) :
        ∑ j ∈ Finset.univ.erase (0 : F),
            (PaperLib.FiniteFieldDistance.sphereSpectralMass e Z j) ^ 2 ≤
          2 * (Z.card : ℝ) ^ 2 * Real.sqrt (Z.card : ℝ) / q ^ 5 := by
      let B : ℝ := 2 * (Z.card : ℝ) * Real.sqrt (Z.card : ℝ) / q ^ 3
      calc ∑ j ∈ Finset.univ.erase (0 : F),
              (PaperLib.FiniteFieldDistance.sphereSpectralMass e Z j) ^ 2
          ≤ ∑ j ∈ Finset.univ.erase (0 : F),
              B * PaperLib.FiniteFieldDistance.sphereSpectralMass e Z j :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [sq]
              exact mul_le_mul_of_nonneg_right
                (sphereSpectralMass_planar_le hchar he Z (Finset.mem_erase.mp hj).1)
                (PaperLib.FiniteFieldDistance.sphereSpectralMass_nonneg e Z j)
        _ = B * ∑ j ∈ Finset.univ.erase (0 : F),
              PaperLib.FiniteFieldDistance.sphereSpectralMass e Z j := (Finset.mul_sum ..).symm
        _ ≤ B * ∑ j : F, PaperLib.FiniteFieldDistance.sphereSpectralMass e Z j :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun j ↦
                PaperLib.FiniteFieldDistance.sphereSpectralMass_nonneg e Z j) (by positivity)
        _ = 2 * (Z.card : ℝ) ^ 2 * Real.sqrt (Z.card : ℝ) / q ^ 5 := by
            rw [PaperLib.FiniteFieldDistance.sum_sphereSpectralMass_eq he Z]
            dsimp only [B, q]; field_simp [hq_pos.ne']
    have hsumA_sq :
        (∑ j ∈ Finset.univ.erase (0 : F), ‖A j‖ ^ 2) ^ 2 ≤
          4 * P ^ 2 * Real.sqrt (X.card : ℝ) * Real.sqrt (Y.card : ℝ) / q ^ 10 := by
      calc (∑ j ∈ Finset.univ.erase (0 : F), ‖A j‖ ^ 2) ^ 2
          ≤ (∑ j ∈ Finset.univ.erase (0 : F), σX j * σY j) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.sum_le_sum fun j _ ↦ hA_sq j) 2
        _ ≤ (∑ j ∈ Finset.univ.erase (0 : F), σX j ^ 2) *
              (∑ j ∈ Finset.univ.erase (0 : F), σY j ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (2 * (X.card : ℝ) ^ 2 * Real.sqrt (X.card : ℝ) / q ^ 5) *
              (2 * (Y.card : ℝ) ^ 2 * Real.sqrt (Y.card : ℝ) / q ^ 5) :=
            mul_le_mul (hZ_sq X) (hZ_sq Y)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = 4 * P ^ 2 * Real.sqrt (X.card : ℝ) * Real.sqrt (Y.card : ℝ) / q ^ 10 := by
            dsimp only [P]; field_simp [hq_pos.ne']; ring
    have hS₁_sq :
        S₁ ^ 2 ≤ 4 * q ^ 2 * P ^ 2 * Real.sqrt (X.card : ℝ) * Real.sqrt (Y.card : ℝ) := by
      calc S₁ ^ 2 = q ^ 12 * (∑ j ∈ Finset.univ.erase (0 : F), ‖A j‖ ^ 2) ^ 2 := by
            dsimp only [S₁]; ring
        _ ≤ q ^ 12 * (4 * P ^ 2 * Real.sqrt (X.card : ℝ) * Real.sqrt (Y.card : ℝ) / q ^ 10) :=
            mul_le_mul_of_nonneg_left hsumA_sq (by positivity)
        _ = 4 * q ^ 2 * P ^ 2 * Real.sqrt (X.card : ℝ) * Real.sqrt (Y.card : ℝ) := by
            field_simp [hq_pos.ne']
    calc S₁ ^ 4 = (S₁ ^ 2) ^ 2 := by ring
      _ ≤ (4 * q ^ 2 * P ^ 2 * Real.sqrt (X.card : ℝ) * Real.sqrt (Y.card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hS₁_sq 2
      _ = 16 * q ^ 4 * P ^ 5 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          dsimp only [P]; ring
  · let ε : ℂ := ((quadraticChar F (-1) : ℤ) : ℂ)
    let K : F → F → ℂ := fun t j ↦ ∑ s ∈ Finset.univ.erase (0 : F), e (t * s + j / (4 * s))
    have hε_norm : ‖ε‖ = 1 := by
      dsimp only [ε]
      rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F)) with h | h <;> simp [h]
    have hdev2 (t : F) (m : Fin 2 → F) :
        PaperLib.FiniteFieldDistance.sphereFourierDeviation 2 e t m =
          ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ * K t (PaperLib.FiniteFieldDistance.quadNormSq m) := by
      let χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
      have hχ₁ : χ ≠ 1 :=
        (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
      have hχ₂ : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
      have hG2 : gaussSum χ e ^ 2 = ε * (Fintype.card F : ℂ) := by
        simpa [χ, ε, MulChar.ringHomComp_apply] using gaussSum_sq hχ₁ hχ₂ he
      have hsum_eq :
          ∑ s ∈ Finset.univ.erase (0 : F),
              ((quadraticChar F (-s) : ℤ) : ℂ) ^ 2 *
                e (t * s + PaperLib.FiniteFieldDistance.quadNormSq m / (4 * s)) =
            K t (PaperLib.FiniteFieldDistance.quadNormSq m) :=
        Finset.sum_congr rfl fun s hs ↦ by
          have hsq : ((quadraticChar F (-s) : ℤ) : ℂ) ^ 2 = 1 := by
            exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (Finset.mem_erase.mp hs).1)
          rw [hsq, one_mul]
      have hpref :
          ((Fintype.card F : ℂ) ^ (2 + 1))⁻¹ * (ε * (Fintype.card F : ℂ)) =
            ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ := by field_simp [hqC]; ring
      rw [PaperLib.FiniteFieldDistance.sphereFourierDeviation_def, hG2, hsum_eq, hpref]
    let T₁ : F → ℂ := fun t ↦
      ε * (Fintype.card F : ℂ) ^ 2 * ∑ j ∈ Finset.univ.erase (0 : F), A j * K t j
    have hpoint (t : F) (ht : t ∈ Finset.univ.erase (0 : F)) :
        ((PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) - P / q) ^ 2 ≤
          2 * P + 2 * ‖T₁ t‖ ^ 2 := by
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      have hid := PaperLib.FiniteFieldDistance.distCount_sub_eq_fourier_sum hchar he 2 t X Y
      simp_rw [hdev2 t] at hid
      have hfib :
          (Fintype.card F : ℂ) ^ (2 * 2) *
              ∑ m : Fin 2 → F,
                fX (-m) * fY m *
                  (ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ *
                    K t (PaperLib.FiniteFieldDistance.quadNormSq m)) =
            ε * (Fintype.card F : ℂ) ^ 2 * ∑ j : F, A j * K t j := by
        have hpart := (Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin 2 → F))) (t := (Finset.univ : Finset F))
          (g := fun m : Fin 2 → F ↦ PaperLib.FiniteFieldDistance.quadNormSq m)
          (fun _ _ ↦ Finset.mem_univ _)
          (f := fun m ↦ fX (-m) * fY m *
            (ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ *
              K t (PaperLib.FiniteFieldDistance.quadNormSq m)))).symm
        rw [hpart, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfj :
            ∑ m ∈ Finset.univ.filter
                (fun m : Fin 2 → F ↦ PaperLib.FiniteFieldDistance.quadNormSq m = j),
                fX (-m) * fY m *
                  (ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ *
                    K t (PaperLib.FiniteFieldDistance.quadNormSq m)) =
              A j * (ε * ((Fintype.card F : ℂ) ^ 2)⁻¹ * K t j) := by
          dsimp only [A]
          rw [PaperLib.FiniteFieldDistance.sphere_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
        rw [hfj]; field_simp [hqC]; ring
      change (PaperLib.FiniteFieldDistance.distCount t X Y : ℂ) -
          (X.card : ℂ) * (Y.card : ℂ) / (Fintype.card F : ℂ) = _ at hid
      rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), mul_add] at hid
      have hram : K t 0 = -1 := by
        have hfull := Finset.add_sum_erase (Finset.univ : Finset F)
          (fun s ↦ e (t * s)) (Finset.mem_univ (0 : F))
        have hzero : ∑ s : F, e (t * s) = 0 := by
          simpa [mul_comm t, ht0] using AddChar.sum_mulShift t he
        rw [mul_zero, e.map_zero_eq_one, hzero] at hfull
        dsimp only [K]; simp only [zero_div, add_zero]; linear_combination hfull
      rw [hram] at hid
      have hΔC :
          (((PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) - P / q : ℝ) : ℂ) =
            ε * (Fintype.card F : ℂ) ^ 2 * (A 0 * -1) + T₁ t := by
        dsimp only [T₁, P, q]; push_cast; exact hid
      have hT0_sq : ‖ε * (Fintype.card F : ℂ) ^ 2 * (A 0 * -1)‖ ^ 2 ≤ P := by
        rw [norm_mul, norm_mul, norm_mul, hε_norm, one_mul, norm_pow, Complex.norm_natCast,
          norm_neg, norm_one, mul_one, mul_pow, ← pow_mul]
        calc q ^ 4 * ‖A 0‖ ^ 2 ≤ q ^ 4 * (σX 0 * σY 0) :=
              mul_le_mul_of_nonneg_left (hA_sq 0) (by positivity)
          _ ≤ q ^ 4 * (((X.card : ℝ) / q ^ 2) * ((Y.card : ℝ) / q ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (PaperLib.FiniteFieldDistance.sphereSpectralMass_le_card_div he X 0)
                  (PaperLib.FiniteFieldDistance.sphereSpectralMass_le_card_div he Y 0)
                  (PaperLib.FiniteFieldDistance.sphereSpectralMass_nonneg e Y 0) (by positivity))
                (by positivity)
          _ = P := by dsimp only [P]; field_simp [hq_pos.ne']
      have hnorm_Δ :
          ((PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) - P / q) ^ 2 =
            ‖ε * (Fintype.card F : ℂ) ^ 2 * (A 0 * -1) + T₁ t‖ ^ 2 := by
        rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, hΔC]
      have htri_sq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (ε * (Fintype.card F : ℂ) ^ 2 * (A 0 * -1)) (T₁ t)) 2
      nlinarith [sq_nonneg (‖ε * (Fintype.card F : ℂ) ^ 2 * (A 0 * -1)‖ - ‖T₁ t‖)]
    have hT1_sum : ∑ t : F, ‖T₁ t‖ ^ 2 ≤ S₁ := by
      let b : F → ℂ := fun s ↦
        if s = 0 then 0 else ∑ j ∈ Finset.univ.erase (0 : F), A j * e (j / (4 * s))
      have hT1_eq (t : F) :
          T₁ t = ε * (Fintype.card F : ℂ) ^ 2 * ∑ s : F, b s * e (t * s) := by
        dsimp only [T₁, K]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
          show b 0 * e (t * 0) = 0 by simp [b], zero_add]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [b, (Finset.mem_erase.mp hs).1, ↓reduceIte, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [e.map_add_eq_mul]; ring
      have hT1_planch :
          ∑ t : F, ‖T₁ t‖ ^ 2 = q ^ 5 * ∑ s ∈ Finset.univ.erase (0 : F), ‖b s‖ ^ 2 := by
        have hnorm_t (t : F) : ‖T₁ t‖ ^ 2 = q ^ 4 * ‖∑ s : F, b s * e (t * s)‖ ^ 2 := by
          rw [hT1_eq t, norm_mul, norm_mul, hε_norm, one_mul, norm_pow, Complex.norm_natCast,
            mul_pow, ← pow_mul]
        simp_rw [hnorm_t, ← Finset.mul_sum, sum_norm_addChar_linear_sq he b]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
          show ‖b 0‖ ^ 2 = 0 by simp [b], zero_add]
        ring
      let φ : F ≃ F :=
        { toFun := fun s ↦ (4 * s)⁻¹
          invFun := fun u ↦ (4 * u)⁻¹
          left_inv := fun s ↦ by
            dsimp only; rw [mul_inv_rev, inv_inv, mul_comm (4 : F) s, mul_assoc,
              mul_inv_cancel₀ h4, mul_one]
          right_inv := fun u ↦ by
            dsimp only; rw [mul_inv_rev, inv_inv, mul_comm (4 : F) u, mul_assoc,
              mul_inv_cancel₀ h4, mul_one] }
      let A' : F → ℂ := fun j ↦ if j = 0 then 0 else A j
      have hb_le :
          ∑ s ∈ Finset.univ.erase (0 : F), ‖b s‖ ^ 2 ≤
            q * ∑ j ∈ Finset.univ.erase (0 : F), ‖A j‖ ^ 2 := by
        have hbs (s : F) (hs : s ∈ Finset.univ.erase (0 : F)) :
            b s = ∑ j : F, A' j * e (φ s * j) := by
          simp only [b, (Finset.mem_erase.mp hs).1, ↓reduceIte,
            ← Finset.add_sum_erase (Finset.univ : Finset F) (fun j ↦ A' j * e (φ s * j))
              (Finset.mem_univ (0 : F)),
            show A' 0 * e (φ s * 0) = 0 by simp [A'], zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ by
            simp only [A', (Finset.mem_erase.mp hj).1, ↓reduceIte, φ, Equiv.coe_fn_mk,
              div_eq_mul_inv, mul_comm j]
        calc ∑ s ∈ Finset.univ.erase (0 : F), ‖b s‖ ^ 2
            = ∑ s ∈ Finset.univ.erase (0 : F), ‖∑ j : F, A' j * e (φ s * j)‖ ^ 2 :=
              Finset.sum_congr rfl fun s hs ↦ by rw [hbs s hs]
          _ = ∑ u ∈ Finset.univ.erase (0 : F), ‖∑ j : F, A' j * e (u * j)‖ ^ 2 :=
              Finset.sum_equiv φ (fun s ↦ by simp [φ, h4]) fun _ _ ↦ rfl
          _ ≤ ∑ u : F, ‖∑ j : F, A' j * e (u * j)‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = q * ∑ j : F, ‖A' j‖ ^ 2 := sum_norm_addChar_linear_sq he A'
          _ = q * ∑ j ∈ Finset.univ.erase (0 : F), ‖A j‖ ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
                show ‖A' 0‖ ^ 2 = 0 by simp [A'], zero_add]
              congr 1
              exact Finset.sum_congr rfl fun j hj ↦ by simp [A', (Finset.mem_erase.mp hj).1]
      rw [hT1_planch]
      calc q ^ 5 * ∑ s ∈ Finset.univ.erase (0 : F), ‖b s‖ ^ 2
          ≤ q ^ 5 * (q * ∑ j ∈ Finset.univ.erase (0 : F), ‖A j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb_le (by positivity)
        _ = S₁ := by dsimp only [S₁]; ring
    calc ∑ t ∈ Finset.univ.erase (0 : F),
            ((PaperLib.FiniteFieldDistance.distCount t X Y : ℝ) - P / q) ^ 2
        ≤ ∑ t ∈ Finset.univ.erase (0 : F), (2 * P + 2 * ‖T₁ t‖ ^ 2) := Finset.sum_le_sum hpoint
      _ ≤ ∑ t : F, (2 * P + 2 * ‖T₁ t‖ ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = 2 * q * P + 2 * ∑ t : F, ‖T₁ t‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
      _ ≤ 2 * q * P + 2 * S₁ := by gcongr

private lemma le_of_cube_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  linarith [pow_lt_pow_left₀ hlt hy (by omega : 3 ≠ 0)]

/-- **Chapman–Erdogan–Hart–Iosevich–Koh planar $q^{4/3}$ distance bound (explicit constant)**:
over a finite field `F` with `ringChar F ≠ 2`, if `C > 0` and
`C * |F| ^ (8 / 3) ≤ |X| * |Y|` for `X, Y ⊆ F^2`, then
`(C ^ 2 / (64 * (C ^ 2 + 1))) * |F| ≤ #(euclidDistSet X Y)`. -/
theorem card_euclidDistSet_planar_ge {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {C : ℝ} (hC : 0 < C)
    {X Y : Finset (Fin 2 → F)}
    (hXY : C * (Fintype.card F : ℝ) ^ (8 / 3 : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ)) :
    C ^ 2 / (64 * (C ^ 2 + 1)) * (Fintype.card F : ℝ) ≤
      ((euclidDistSet X Y).card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hq_pos : 0 < q := by positivity
  set P : ℝ := (X.card : ℝ) * (Y.card : ℝ)
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hXY
  have hP_cube : C ^ 3 * q ^ 8 ≤ P ^ 3 := by
    have hpow8 : (q ^ (8 / 3 : ℝ)) ^ 3 = q ^ 8 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hq_pos.le]; norm_num
    calc C ^ 3 * q ^ 8 = (C * q ^ (8 / 3 : ℝ)) ^ 3 := by rw [mul_pow, hpow8]
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by positivity) hXY 3
  by_cases hbig : 4096 ≤ C ^ 3 * q ^ 2
  · have h16_le_P : 16 * q ^ 2 ≤ P :=
      le_of_cube_le hP_pos.le <| by
        calc (16 * q ^ 2) ^ 3 = 4096 * q ^ 6 := by ring
          _ ≤ (C ^ 3 * q ^ 2) * q ^ 6 := mul_le_mul_of_nonneg_right hbig (by positivity)
          _ = C ^ 3 * q ^ 8 := by ring
          _ ≤ P ^ 3 := hP_cube
    have hCq2_le_P : C * q ^ 2 ≤ P :=
      le_of_cube_le hP_pos.le <| by
        have hq6_le_q8 : q ^ 6 ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by omega)
        calc (C * q ^ 2) ^ 3 = C ^ 3 * q ^ 6 := by ring
          _ ≤ C ^ 3 * q ^ 8 := mul_le_mul_of_nonneg_left hq6_le_q8 (by positivity)
          _ ≤ P ^ 3 := hP_cube
    let ν : F → ℝ := fun t ↦ (PaperLib.FiniteFieldDistance.distCount t X Y : ℝ)
    have hν0_le : ν 0 ≤ (1 / 2 : ℝ) * P := by
      have hν0_nonneg : 0 ≤ ν 0 := Nat.cast_nonneg _
      have hsq : ν 0 ^ 2 ≤ ((1 / 2 : ℝ) * P) ^ 2 := by
        calc ν 0 ^ 2 ≤ 4 * q ^ 2 * P := distCount_zero_planar_sq_le X Y
          _ ≤ ((1 / 2 : ℝ) * P) ^ 2 := by nlinarith
      rw [← Real.sqrt_sq hν0_nonneg,
        ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * P)]
      exact Real.sqrt_le_sqrt hsq
    let Dstar : Finset F := (euclidDistSet X Y).erase 0
    have hsum_Dstar : (1 / 2 : ℝ) * P ≤ ∑ t ∈ Dstar, ν t := by
      have htot : ν 0 + ∑ t ∈ Finset.univ.erase (0 : F), ν t = P := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset F) ν (Finset.mem_univ (0 : F))
        have h2 : ∑ t : F, ν t = P := by
          dsimp only [ν, P]; exact_mod_cast PaperLib.FiniteFieldDistance.sum_distCount_eq_mul X Y
        exact h1.trans h2
      have hsub_eq : ∑ t ∈ Finset.univ.erase (0 : F), ν t = ∑ t ∈ Dstar, ν t := by
        refine (Finset.sum_subset (Finset.erase_subset_erase 0 (Finset.subset_univ _))
          fun t ht hnot ↦ ?_).symm
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have hnot_mem : t ∉ euclidDistSet X Y := fun hm ↦ hnot (Finset.mem_erase.mpr ⟨ht0, hm⟩)
        have hzero_nat : PaperLib.FiniteFieldDistance.distCount t X Y = 0 := by
          by_contra hnz
          exact hnot_mem (distCount_pos_iff_mem_euclidDistSet.mp (Nat.pos_of_ne_zero hnz))
        simp [ν, hzero_nat]
      linarith
    rcases sum_ne_zero_distCount_sub_planar_sq_le hchar X Y with
      ⟨S₁, hS₁_nonneg, hS₁_pow4, hΔ_sum⟩
    have hS₁_le : S₁ ≤ 2 * (1 + 1 / C) * (P ^ 2 / q) := by
      set R : ℝ := 2 * (1 + 1 / C) * (P ^ 2 / q)
      have hR_nonneg : 0 ≤ R := by positivity
      have hC_ident : 1 ≤ C ^ 3 * (1 + 1 / C) ^ 4 := by
        have h1 : 1 ≤ (C + 1) ^ 3 * (1 + 1 / C) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
            (by linarith [div_pos one_pos hC])
        have h2 : C ^ 3 * (1 + 1 / C) ^ 4 = (C + 1) ^ 3 * (1 + 1 / C) := by
          field_simp [hC.ne']
        linarith
      have hpow4 : S₁ ^ 4 ≤ R ^ 4 := by
        have hstep : C ^ 3 * q ^ 4 * S₁ ^ 4 ≤ C ^ 3 * q ^ 4 * R ^ 4 := by
          calc C ^ 3 * q ^ 4 * S₁ ^ 4
              ≤ C ^ 3 * q ^ 4 * (16 * q ^ 4 * P ^ 5) :=
                mul_le_mul_of_nonneg_left hS₁_pow4 (by positivity)
            _ = 16 * (C ^ 3 * q ^ 8) * P ^ 5 := by ring
            _ ≤ 16 * P ^ 3 * P ^ 5 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hP_cube (by positivity)) (by positivity)
            _ = 16 * P ^ 8 * 1 := by ring
            _ ≤ 16 * P ^ 8 * (C ^ 3 * (1 + 1 / C) ^ 4) :=
                mul_le_mul_of_nonneg_left hC_ident (by positivity)
            _ = C ^ 3 * q ^ 4 * R ^ 4 := by dsimp only [R]; field_simp [hq_pos.ne']; ring
        exact le_of_mul_le_mul_left hstep (by positivity)
      have hsq : S₁ ^ 2 ≤ R ^ 2 := by
        rw [← Real.sqrt_sq (sq_nonneg S₁), ← Real.sqrt_sq (sq_nonneg R)]
        exact Real.sqrt_le_sqrt (by simpa [← pow_mul] using hpow4)
      rw [← Real.sqrt_sq hS₁_nonneg, ← Real.sqrt_sq hR_nonneg]
      exact Real.sqrt_le_sqrt hsq
    have hqP_le : q * P ≤ (1 / C) * (P ^ 2 / q) := by
      rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity : 0 < C * q)]
      calc q * P * (C * q) = (C * q ^ 2) * P := by ring
        _ ≤ P * P := mul_le_mul_of_nonneg_right hCq2_le_P hP_pos.le
        _ = P ^ 2 := (sq P).symm
    have hν2_sum : ∑ t ∈ Dstar, ν t ^ 2 ≤ (10 + 12 / C) * (P ^ 2 / q) := by
      have hsub_D : Dstar ⊆ Finset.univ.erase (0 : F) :=
        Finset.erase_subset_erase 0 (Finset.subset_univ _)
      have hpt (t : F) : ν t ^ 2 ≤ 2 * (P / q) ^ 2 + 2 * (ν t - P / q) ^ 2 := by
        nlinarith [sq_nonneg (ν t - 2 * (P / q))]
      calc ∑ t ∈ Dstar, ν t ^ 2
          ≤ ∑ t ∈ Finset.univ.erase (0 : F), ν t ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun _ _ _ ↦ sq_nonneg _
        _ ≤ ∑ t ∈ Finset.univ.erase (0 : F), (2 * (P / q) ^ 2 + 2 * (ν t - P / q) ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hpt t
        _ = 2 * ((Finset.univ.erase (0 : F)).card : ℝ) * (P / q) ^ 2 +
              2 * ∑ t ∈ Finset.univ.erase (0 : F), (ν t - P / q) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 2 * q * (P / q) ^ 2 +
              2 * (2 * ((1 / C) * (P ^ 2 / q)) + 2 * (2 * (1 + 1 / C) * (P ^ 2 / q))) := by
            have hcard_er : ((Finset.univ.erase (0 : F)).card : ℝ) ≤ q := by
              dsimp only [q]
              exact_mod_cast (Finset.card_erase_le (s := (Finset.univ : Finset F))).trans_eq
                Finset.card_univ
            have h1 : 2 * ((Finset.univ.erase (0 : F)).card : ℝ) * (P / q) ^ 2 ≤
                2 * q * (P / q) ^ 2 := by gcongr
            linarith [hΔ_sum]
        _ = (10 + 12 / C) * (P ^ 2 / q) := by field_simp [hq_pos.ne', hC.ne']; ring
    have hcs_D :
        ((1 / 2 : ℝ) * P) ^ 2 ≤ ((euclidDistSet X Y).card : ℝ) * ((10 + 12 / C) * (P ^ 2 / q)) := by
      have hcard_D : (Dstar.card : ℝ) ≤ ((euclidDistSet X Y).card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      calc ((1 / 2 : ℝ) * P) ^ 2
          ≤ (∑ t ∈ Dstar, (1 : ℝ) * ν t) ^ 2 := by
            simp only [one_mul]; exact pow_le_pow_left₀ (by positivity) hsum_Dstar 2
        _ ≤ (∑ _t ∈ Dstar, (1 : ℝ) ^ 2) * ∑ t ∈ Dstar, ν t ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (Dstar.card : ℝ) * ∑ t ∈ Dstar, ν t ^ 2 := by simp
        _ ≤ ((euclidDistSet X Y).card : ℝ) * ((10 + 12 / C) * (P ^ 2 / q)) :=
            mul_le_mul hcard_D hν2_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have h40_le : q / (40 + 48 / C) ≤ ((euclidDistSet X Y).card : ℝ) := by
      rw [div_le_iff₀ (by positivity : 0 < 40 + 48 / C)]
      have hrew :
          ((euclidDistSet X Y).card : ℝ) * ((10 + 12 / C) * (P ^ 2 / q)) =
            P ^ 2 / (4 * q) * (((euclidDistSet X Y).card : ℝ) * (40 + 48 / C)) := by
        field_simp [hq_pos.ne', hC.ne']; ring
      have hlhs_rew : ((1 / 2 : ℝ) * P) ^ 2 = P ^ 2 / (4 * q) * q := by
        field_simp [hq_pos.ne']; ring
      rw [hrew, hlhs_rew] at hcs_D
      exact le_of_mul_le_mul_left hcs_D (by positivity : 0 < P ^ 2 / (4 * q))
    have hconst_le : C ^ 2 / (64 * (C ^ 2 + 1)) ≤ 1 / (40 + 48 / C) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 1 * (64 * (C ^ 2 + 1)) - C ^ 2 * (40 + 48 / C) = 24 * (C - 1) ^ 2 + 40 := by
        field_simp [hC.ne']; ring
      nlinarith [sq_nonneg (C - 1)]
    calc C ^ 2 / (64 * (C ^ 2 + 1)) * q
        ≤ 1 / (40 + 48 / C) * q := mul_le_mul_of_nonneg_right hconst_le hq_pos.le
      _ = q / (40 + 48 / C) := one_div_mul_eq_div _ _
      _ ≤ ((euclidDistSet X Y).card : ℝ) := h40_le
  · push Not at hbig
    have hne : (euclidDistSet X Y).Nonempty := by
      have hX_pos : 0 < X.card := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0, P] at hP_pos
      have hY_pos : 0 < Y.card := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0, P] at hP_pos
      exact euclidDistSet_nonempty (Finset.card_pos.mp hX_pos) (Finset.card_pos.mp hY_pos)
    have hcard_ge_one : (1 : ℝ) ≤ ((euclidDistSet X Y).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos hne
    have hsmall : C ^ 2 * q ≤ 64 * (C ^ 2 + 1) := by
      by_cases hC1 : C ≤ 1
      · have hC4 : C ^ 4 * q ^ 2 ≤ C ^ 3 * q ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by calc C ^ 4 = C ^ 3 * C := by ring
                  _ ≤ C ^ 3 * 1 := mul_le_mul_of_nonneg_left hC1 (by positivity)
                  _ = C ^ 3 := mul_one _)
            (by positivity)
        nlinarith [sq_nonneg C, sq_nonneg (C ^ 2 * q - 64)]
      · push Not at hC1
        have h1_le_C3 : 1 ≤ C ^ 3 := one_le_pow₀ hC1.le
        have hq2 : q ^ 2 < 64 ^ 2 := by nlinarith [sq_nonneg q]
        have hq64 : q ≤ 64 := by nlinarith [sq_nonneg (q - 64)]
        nlinarith [sq_nonneg C]
    have hle_one : C ^ 2 / (64 * (C ^ 2 + 1)) * q ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; exact hsmall
    exact hle_one.trans hcard_ge_one

/-- **Chapman–Erdogan–Hart–Iosevich–Koh planar $q^{4/3}$ distance theorem**: for every `C > 0`,
there exists a positive constant `c > 0` (independent of the finite field `F`) such that for
every finite field `F` with `ringChar F ≠ 2` and all `X, Y ⊆ F^2` satisfying
`C * |F| ^ (8 / 3) ≤ |X| * |Y|`, one has `c * |F| ≤ #(euclidDistSet X Y)`. -/
theorem exists_const_card_euclidDistSet_planar_ge.{u} {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type u} [Field F] [Fintype F],
      ringChar F ≠ 2 → ∀ (X Y : Finset (Fin 2 → F)),
        C * (Fintype.card F : ℝ) ^ (8 / 3 : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) →
        c * (Fintype.card F : ℝ) ≤ ((euclidDistSet X Y).card : ℝ) :=
  ⟨C ^ 2 / (64 * (C ^ 2 + 1)), by positivity,
    fun hchar _ _ hXY ↦ card_euclidDistSet_planar_ge hchar hC hXY⟩

end PlanarFourThirds

/-! ### 4. Concrete witnesses on `ZMod 5` -/

section Witnesses

/-- Concrete witness over `ZMod 5` in dimension `2`: the unit sphere has `4` points, the
zero-radius sphere has `9` points (reflecting isotropic lines `y = ±2x`), and the `4`-element
proper subset `{![0, 0], ![3, 0], ![2, 1], ![2, 2]}` realizes all `5` squared distances in
`ZMod 5`. -/
theorem witness_zmod5_euclidDistSet :
    (PaperLib.FiniteFieldDistance.sphere 2 (1 : ZMod 5)).card = 4 ∧
      (PaperLib.FiniteFieldDistance.sphere 2 (0 : ZMod 5)).card = 9 ∧
      let E : Finset (Fin 2 → ZMod 5) := {![0, 0], ![3, 0], ![2, 1], ![2, 2]}
      E.card = 4 ∧ euclidDistSet E E = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro E
    refine ⟨by decide, ?_⟩
    ext t
    simp only [mem_euclidDistSet_iff, Finset.mem_univ, iff_true]
    fin_cases t
    · exact ⟨![0, 0], by simp [E], ![0, 0], by simp [E],
        by rw [euclidDistSq_apply, Fin.sum_univ_two]; rfl⟩
    · exact ⟨![2, 1], by simp [E], ![2, 2], by simp [E],
        by rw [euclidDistSq_apply, Fin.sum_univ_two]; rfl⟩
    · exact ⟨![3, 0], by simp [E], ![2, 1], by simp [E],
        by rw [euclidDistSq_apply, Fin.sum_univ_two]; rfl⟩
    · exact ⟨![0, 0], by simp [E], ![2, 2], by simp [E],
        by rw [euclidDistSq_apply, Fin.sum_univ_two]; rfl⟩
    · exact ⟨![0, 0], by simp [E], ![3, 0], by simp [E],
        by rw [euclidDistSq_apply, Fin.sum_univ_two]; rfl⟩

end Witnesses

end FiniteFieldIncidence
