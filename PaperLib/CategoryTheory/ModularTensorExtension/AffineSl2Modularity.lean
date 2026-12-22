module

public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.Sl2Semisimple

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Modular Tensor Realization of Level-$k$ Affine $\mathfrak{sl}_2$ WZW Categories

Constructs the level-$k$ affine $\mathfrak{sl}_2$ modular Verlinde fusion ring
`sl2ModularFusionRing k hk` on `sl2Alcove k` for every $k \ge 1$ and proves that the semisimplified
Temperley--Lieb category `Sl2TL k` provides a categorical modular realization of it via
`jwSimpleEquiv k hk`.

## Main declarations

- `CategoryTheory.sl2Fusion`: truncated Clebsch--Gordan fusion multiplicities $N_{a, b}^c$ for
  affine $\mathfrak{sl}_2$ at level $k$.
- `CategoryTheory.sl2ModularFusionRing`: the level-$k$ affine $\mathfrak{sl}_2$ modular Verlinde
  fusion ring on `sl2Alcove k`, satisfying `IsSl2KacPetersonRing k`.
- `CategoryTheory.isModularRealization_sl2TL`: `IsModularRealization` witnessing that `Sl2TL k`
  categorically realizes `sl2ModularFusionRing k hk` along `jwSimpleEquiv k hk`.
- `CategoryTheory.affine_sl2_wzw_modularity_proof`: complete proof under standard Lean axioms of
  the affine
  $\mathfrak{sl}_2$ WZW modularity theorem for every $k \ge 1$.
-/

public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory
open scoped PaperLib.CategoryTheory.MonoidalIdeal PaperLib.CategoryTheory.MonoidalQuotient

/-! ### Part A: Truncated Clebsch--Gordan Fusion Rules and Kac--Peterson Identities -/

/-- Truncated Clebsch--Gordan (Verlinde) fusion multiplicity `N_{a, b}^c` for affine
$\mathfrak{sl}_2$ at level $k$. -/
@[expose]
def sl2Fusion (k : ℕ) (a b c : sl2Alcove k) : ℕ :=
  if a.val + b.val + c.val ≤ 2 * k ∧ Even (a.val + b.val + c.val) ∧
      a.val ≤ b.val + c.val ∧ b.val ≤ a.val + c.val ∧ c.val ≤ a.val + b.val then 1 else 0

lemma sl2Fusion_comm (k : ℕ) (a b c : sl2Alcove k) :
    sl2Fusion k a b c = sl2Fusion k b a c := by
  simp only [sl2Fusion]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, ⟨r, hr⟩, h3, h4, h5⟩ <;>
    exact ⟨by omega, ⟨r, by omega⟩, by omega, by omega, by omega⟩

@[simp]
lemma sl2Fusion_zero_left (k : ℕ) (a b : sl2Alcove k) :
    sl2Fusion k 0 a b = if a = b then 1 else 0 := by
  simp only [sl2Fusion, Fin.val_zero, zero_add]
  congr 1
  apply propext
  constructor
  · rintro ⟨_, _, _, h4, h5⟩
    exact Fin.ext (by omega)
  · rintro rfl
    have ha : a.val ≤ k := Nat.lt_succ_iff.mp a.isLt
    exact ⟨by omega, ⟨a.val, by omega⟩, by omega, by omega, by omega⟩

@[simp]
lemma sl2Fusion_zero_right (k : ℕ) (a b : sl2Alcove k) :
    sl2Fusion k a 0 b = if a = b then 1 else 0 := by
  rw [sl2Fusion_comm, sl2Fusion_zero_left]

@[simp]
lemma sl2Fusion_zero_out (k : ℕ) (a b : sl2Alcove k) :
    sl2Fusion k a b 0 = if b = a then 1 else 0 := by
  simp only [sl2Fusion, Fin.val_zero, add_zero]
  congr 1
  apply propext
  constructor
  · rintro ⟨_, _, h3, h4, _⟩
    exact Fin.ext (by omega)
  · rintro rfl
    have hb : b.val ≤ k := Nat.lt_succ_iff.mp b.isLt
    exact ⟨by omega, ⟨b.val, by omega⟩, by omega, by omega, by omega⟩

private lemma sl2Fusion_one_right {k : ℕ} (hk : 1 ≤ k) (a c : sl2Alcove k) :
    sl2Fusion k a ⟨1, by omega⟩ c = if c.val + 1 = a.val ∨ a.val + 1 = c.val then 1 else 0 := by
  simp only [sl2Fusion]
  congr 1
  apply propext
  have ha : a.val ≤ k := Nat.lt_succ_iff.mp a.isLt
  have hc : c.val ≤ k := Nat.lt_succ_iff.mp c.isLt
  constructor
  · rintro ⟨_, ⟨r, hr⟩, h3, h4, h5⟩
    omega
  · rintro (h | h)
    · exact ⟨by omega, ⟨a.val, by omega⟩, by omega, by omega, by omega⟩
    · exact ⟨by omega, ⟨c.val, by omega⟩, by omega, by omega, by omega⟩

private lemma sl2Fusion_eq_one_iff (k : ℕ) (i j m : sl2Alcove k) :
    sl2Fusion k i j m = 1 ↔
      i.val + j.val + m.val ≤ 2 * k ∧ Even (i.val + j.val + m.val) ∧
        i.val ≤ j.val + m.val ∧ j.val ≤ i.val + m.val ∧ m.val ≤ i.val + j.val := by
  simp only [sl2Fusion, ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not]

private lemma sl2Fusion_eq_ite (k : ℕ) (i j m : sl2Alcove k) :
    sl2Fusion k i j m = if sl2Fusion k i j m = 1 then 1 else 0 := by
  simp only [sl2Fusion]
  split_ifs <;> simp_all

private lemma sum_sl2Fusion_eq_range {α : Type*} [AddCommMonoid α]
    (k : ℕ) (i j : sl2Alcove k) (f : ℕ → α) :
    ∑ m : sl2Alcove k, (if sl2Fusion k i j m = 1 then f m.val else 0) =
      ∑ t ∈ Finset.range (min (min i.val j.val) (k - max i.val j.val) + 1),
        f (max i.val j.val - min i.val j.val + 2 * t) := by
  classical
  let L := max i.val j.val - min i.val j.val
  let d := min (min i.val j.val) (k - max i.val j.val)
  have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ ↦ (m.val - L) / 2) (fun m hm ↦ ?_)
    (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun t ht ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_filter] at hm
    rw [sl2Fusion_eq_one_iff] at hm
    rcases hm.2 with ⟨h1, ⟨r, hr⟩, h3, h4, h5⟩
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_filter] at hm₁ hm₂
    rw [sl2Fusion_eq_one_iff] at hm₁ hm₂
    rcases hm₁.2 with ⟨_, ⟨r₁, hr₁⟩, h3₁, h4₁, _⟩
    rcases hm₂.2 with ⟨_, ⟨r₂, hr₂⟩, h3₂, h4₂, _⟩
    exact Fin.ext (by omega)
  · rw [Finset.mem_range] at ht
    have hlt : L + 2 * t < k + 1 := by omega
    refine ⟨⟨L + 2 * t, hlt⟩, ?_, by dsimp only; omega⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (sl2Fusion_eq_one_iff k i j ⟨L + 2 * t, hlt⟩).mpr ?_⟩
    dsimp only
    exact ⟨by omega, ⟨max i.val j.val + t, by omega⟩, by omega, by omega, by omega⟩
  · rw [Finset.mem_filter] at hm
    rw [sl2Fusion_eq_one_iff] at hm
    rcases hm.2 with ⟨_, ⟨r, hr⟩, h3, h4, _⟩
    congr 1
    omega

private lemma sl2SMatrix_eq_div_sin (k : ℕ) (i j : sl2Alcove k) :
    sl2SMatrix k i j =
      Real.sin (Real.pi * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1) / ((k : ℝ) + 2)) /
        Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  rw [sl2SMatrix_def, sl2SMatrixKP_def, sl2SMatrixKP_def]
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  exact mul_div_mul_left _ _ hsq

private lemma sin_pi_div_k_add_two_pos (k : ℕ) :
    0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
  rw [div_lt_iff₀ hm]
  nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]

private lemma sl2_character_law (k : ℕ) (i j x : sl2Alcove k) :
    sl2SMatrix k i x * sl2SMatrix k j x =
      sl2QDim k x * ∑ m : sl2Alcove k, (sl2Fusion k i j m : ℝ) * sl2SMatrix k m x := by
  let θ : ℝ := Real.pi * ((x.val : ℝ) + 1) / ((k : ℝ) + 2)
  let s₀ : ℝ := Real.sin (Real.pi / ((k : ℝ) + 2))
  have hs₀ : s₀ ≠ 0 := (sin_pi_div_k_add_two_pos k).ne'
  have hm_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hS : ∀ a : sl2Alcove k, sl2SMatrix k a x = Real.sin (((a.val : ℝ) + 1) * θ) / s₀ := by
    intro a
    rw [sl2SMatrix_eq_div_sin]
    congr 2
    dsimp only [θ]
    ring
  have hQ : sl2QDim k x = Real.sin θ / s₀ := by
    rw [sl2QDim_eq_div_sin]
  let L := max i.val j.val - min i.val j.val
  let d := min (min i.val j.val) (k - max i.val j.val)
  have hsum_eq :
      ∑ m : sl2Alcove k,
          (sl2Fusion k i j m : ℝ) * (2 * Real.sin (((m.val : ℝ) + 1) * θ) * Real.sin θ) =
        ∑ t ∈ Finset.range (d + 1),
          2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ := by
    calc ∑ m : sl2Alcove k,
            (sl2Fusion k i j m : ℝ) * (2 * Real.sin (((m.val : ℝ) + 1) * θ) * Real.sin θ)
        = ∑ m : sl2Alcove k,
            (if sl2Fusion k i j m = 1 then
              2 * Real.sin (((m.val : ℝ) + 1) * θ) * Real.sin θ else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          conv_lhs => rw [sl2Fusion_eq_ite k i j m]
          split_ifs <;> simp
      _ = ∑ t ∈ Finset.range (d + 1),
            2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ :=
          sum_sl2Fusion_eq_range k i j
            (fun n ↦ 2 * Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ)
  have htel :
      ∑ t ∈ Finset.range (d + 1),
          2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ =
        Real.cos ((L : ℝ) * θ) - Real.cos (((L + 2 * (d + 1) : ℕ) : ℝ) * θ) := by
    have hterm : ∀ t : ℕ,
        2 * Real.sin (((L + 2 * t : ℕ) + 1 : ℝ) * θ) * Real.sin θ =
          Real.cos (((L + 2 * t : ℕ) : ℝ) * θ) -
            Real.cos (((L + 2 * (t + 1) : ℕ) : ℝ) * θ) := by
      intro t
      have h1 : (((L + 2 * t : ℕ) : ℝ) * θ) =
          (((L + 2 * t : ℕ) + 1 : ℝ) * θ) - θ := by push_cast; ring
      have h2 : (((L + 2 * (t + 1) : ℕ) : ℝ) * θ) =
          (((L + 2 * t : ℕ) + 1 : ℝ) * θ) + θ := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hterm]
    simpa only [mul_zero, add_zero] using
      Finset.sum_range_sub' (fun t ↦ Real.cos (((L + 2 * t : ℕ) : ℝ) * θ)) (d + 1)
  have hcosL :
      Real.cos ((L : ℝ) * θ) =
        Real.cos ((((i.val : ℝ) + 1) * θ) - (((j.val : ℝ) + 1) * θ)) := by
    rcases le_total i.val j.val with hij | hji
    · have hL : L = j.val - i.val := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hij]
      have hneg : ((j.val : ℝ) - (i.val : ℝ)) * θ =
          -((((i.val : ℝ) + 1) * θ) - (((j.val : ℝ) + 1) * θ)) := by ring
      rw [hneg, Real.cos_neg]
    · have hL : L = i.val - j.val := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hji]
      congr 1
      ring
  have hcosU :
      Real.cos (((L + 2 * (d + 1) : ℕ) : ℝ) * θ) =
        Real.cos ((((i.val : ℝ) + 1) * θ) + (((j.val : ℝ) + 1) * θ)) := by
    have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    by_cases hsum : i.val + j.val ≤ k
    · have hU : L + 2 * (d + 1) = i.val + j.val + 2 := by dsimp only [L, d]; omega
      rw [hU]
      congr 1
      push_cast
      ring
    · have hU : L + 2 * (d + 1) = 2 * (k + 2) - (i.val + j.val + 2) := by
        dsimp only [L, d]; omega
      rw [hU, Nat.cast_sub (by omega : i.val + j.val + 2 ≤ 2 * (k + 2))]
      have harg :
          (((2 * (k + 2) : ℕ) : ℝ) - ((i.val + j.val + 2 : ℕ) : ℝ)) * θ =
            -((((i.val : ℝ) + 1) * θ) + (((j.val : ℝ) + 1) * θ)) +
              (((x.val + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [θ]
        push_cast
        field_simp [hm_ne]
        ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have htrig :
      2 * Real.sin (((i.val : ℝ) + 1) * θ) * Real.sin (((j.val : ℝ) + 1) * θ) =
        ∑ m : sl2Alcove k,
          (sl2Fusion k i j m : ℝ) * (2 * Real.sin (((m.val : ℝ) + 1) * θ) * Real.sin θ) := by
    rw [hsum_eq, htel, hcosL, hcosU, Real.cos_sub, Real.cos_add]
    ring
  rw [hS i, hS j, hQ]
  simp_rw [hS]
  have hrhs :
      Real.sin θ / s₀ * ∑ m : sl2Alcove k, (sl2Fusion k i j m : ℝ) *
          (Real.sin (((m.val : ℝ) + 1) * θ) / s₀) =
        (∑ m : sl2Alcove k,
            (sl2Fusion k i j m : ℝ) * (2 * Real.sin (((m.val : ℝ) + 1) * θ) * Real.sin θ)) /
          (2 * s₀ ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hs₀]
  rw [hrhs, ← htrig]
  field_simp [hs₀]

private lemma sl2_sum_qdim_sq_eq_inv (k : ℕ) :
    ∑ m : sl2Alcove k, sl2QDim k m ^ 2 = (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by
  have horth := sl2SMatrixKP_orthog k 0 0
  simp only [↓reduceIte] at horth
  calc ∑ m : sl2Alcove k, sl2QDim k m ^ 2
      = (∑ m : sl2Alcove k, sl2SMatrixKP k 0 m * sl2SMatrixKP k 0 m) *
          (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sl2QDim_def, sl2SMatrix_def]
        ring
    _ = (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by rw [horth, one_mul]

private lemma sl2_sMatrix_orthog_real (k : ℕ) (i j : sl2Alcove k) :
    ∑ l : sl2Alcove k, sl2SMatrix k i l * sl2SMatrix k j l =
      if i = j then ∑ m : sl2Alcove k, sl2QDim k m ^ 2 else 0 := by
  calc ∑ l : sl2Alcove k, sl2SMatrix k i l * sl2SMatrix k j l
      = (∑ l : sl2Alcove k, sl2SMatrixKP k i l * sl2SMatrixKP k j l) *
          (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sl2SMatrix_def, sl2SMatrix_def]
        ring
    _ = (if i = j then (1 : ℝ) else 0) * (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by
        rw [sl2SMatrixKP_orthog]
    _ = if i = j then ∑ m : sl2Alcove k, sl2QDim k m ^ 2 else 0 := by
        rw [sl2_sum_qdim_sq_eq_inv]
        split_ifs <;> ring

/-- Row Hermitian orthogonality of the normalized level-$k$ affine $\mathfrak{sl}_2$ $S$-matrix. -/
theorem sl2_sMatrix_orthog (k : ℕ) (i j : sl2Alcove k) :
    ∑ l : sl2Alcove k, (sl2SMatrix k i l : ℂ) * star (sl2SMatrix k j l : ℂ) =
      if i = j then ((∑ m : sl2Alcove k, sl2QDim k m ^ 2 : ℝ) : ℂ) else 0 := by
  have h := congrArg Complex.ofReal (sl2_sMatrix_orthog_real k i j)
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal,
    apply_ite Complex.ofReal, Complex.ofReal_zero] using h

/-- Verlinde formula expressing `sl2Fusion k` from the level-$k$ affine $\mathfrak{sl}_2$
$S$-matrix and quantum dimensions. -/
theorem sl2_verlinde (k : ℕ) (a b c : sl2Alcove k) :
    (sl2Fusion k a b c : ℂ) =
      ((∑ m : sl2Alcove k, sl2QDim k m ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ x : sl2Alcove k, (sl2SMatrix k a x : ℂ) * (sl2SMatrix k b x : ℂ) *
          star (sl2SMatrix k c x : ℂ) / (sl2QDim k x : ℂ) := by
  have hDpos : 0 < ∑ m : sl2Alcove k, sl2QDim k m ^ 2 :=
    Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (sl2QDim_pos k m)) ⟨0, Finset.mem_univ _⟩
  have hreal :
      (sl2Fusion k a b c : ℝ) =
        (∑ m : sl2Alcove k, sl2QDim k m ^ 2)⁻¹ *
          ∑ x : sl2Alcove k,
            sl2SMatrix k a x * sl2SMatrix k b x * sl2SMatrix k c x / sl2QDim k x := by
    have hstep :
        ∑ x : sl2Alcove k,
            sl2SMatrix k a x * sl2SMatrix k b x * sl2SMatrix k c x / sl2QDim k x =
          ∑ m : sl2Alcove k, (sl2Fusion k a b m : ℝ) *
            ∑ x : sl2Alcove k, sl2SMatrix k m x * sl2SMatrix k c x := by
      calc ∑ x : sl2Alcove k,
              sl2SMatrix k a x * sl2SMatrix k b x * sl2SMatrix k c x / sl2QDim k x
          = ∑ x : sl2Alcove k, ∑ m : sl2Alcove k,
              (sl2Fusion k a b m : ℝ) * (sl2SMatrix k m x * sl2SMatrix k c x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hqx : sl2QDim k x ≠ 0 := (sl2QDim_pos k x).ne'
            rw [sl2_character_law k a b x, mul_assoc, mul_div_cancel_left₀ _ hqx, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ∑ m : sl2Alcove k, (sl2Fusion k a b m : ℝ) *
              ∑ x : sl2Alcove k, sl2SMatrix k m x * sl2SMatrix k c x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
    have hsum :
        ∑ m : sl2Alcove k,
            (sl2Fusion k a b m : ℝ) * ∑ x : sl2Alcove k, sl2SMatrix k m x * sl2SMatrix k c x =
          (sl2Fusion k a b c : ℝ) * ∑ m : sl2Alcove k, sl2QDim k m ^ 2 := by
      simp_rw [sl2_sMatrix_orthog_real]
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]
      · intro m _ hmc
        simp only [eq_false hmc, ite_false, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hstep, hsum, ← mul_assoc, mul_comm (∑ m : sl2Alcove k, sl2QDim k m ^ 2)⁻¹, mul_assoc,
      inv_mul_cancel₀ hDpos.ne', mul_one]
  have hC := congrArg Complex.ofReal hreal
  simpa only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal] using hC

/-- Ribbon balancing equation for the level-$k$ affine $\mathfrak{sl}_2$ $S$-matrix, Casimir
twists, and fusion coefficients. -/
theorem sl2_balancing (k : ℕ) (i j : sl2Alcove k) :
    (sl2SMatrix k i j : ℂ) =
      (sl2Twist k i)⁻¹ * (sl2Twist k j)⁻¹ *
        ∑ m : sl2Alcove k, (sl2Fusion k i j m : ℂ) * sl2Twist k m * (sl2QDim k m : ℂ) := by
  let ω : ℂ := (Real.pi : ℂ) * Complex.I / (2 * ((k : ℂ) + 2))
  let E : ℂ → ℂ := fun z ↦ Complex.exp (z * ω)
  have hm_ne : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  have hE_add : ∀ a b : ℂ, E (a + b) = E a * E b := fun a b ↦ by
    dsimp only [E]; rw [add_mul, Complex.exp_add]
  have hE_inv : ∀ a : ℂ, (E a)⁻¹ = E (-a) := fun a ↦ by
    dsimp only [E]; rw [← Complex.exp_neg, neg_mul]
  have hE_period : ∀ (z : ℂ) (n : ℤ), E (z + 4 * ((k : ℂ) + 2) * (n : ℂ)) = E z := by
    intro z n
    rw [hE_add]
    have h1 : E (4 * ((k : ℂ) + 2) * (n : ℂ)) = 1 := by
      dsimp only [E, ω]
      have harg : 4 * ((k : ℂ) + 2) * (n : ℂ) * ((Real.pi : ℂ) * Complex.I / (2 * ((k : ℂ) + 2))) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hm_ne]
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1, mul_one]
  have htwist : ∀ a : sl2Alcove k, sl2Twist k a = E ((a.val : ℂ) * ((a.val : ℂ) + 2)) := by
    intro a
    rw [sl2Twist_def]
    dsimp only [E, ω]
    congr 1
    ring
  have hsin_E : ∀ r : ℝ,
      (Real.sin (Real.pi * r / ((k : ℝ) + 2)) : ℂ) * (2 * Complex.I) =
        E (2 * (r : ℂ)) - E (-2 * (r : ℂ)) := by
    intro r
    rw [Complex.ofReal_sin, Complex.sin]
    have hmul :
        (Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) *
          Complex.I / 2 * (2 * Complex.I) =
          Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) *
            Complex.I / 2 * (2 * Complex.I)
          = (Complex.exp (-((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((Real.pi * r / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) *
            (Complex.I * Complex.I) := by ring
        _ = _ := by rw [hI2]; ring
    rw [hmul]
    dsimp only [E, ω]
    congr 2 <;> (push_cast; field_simp [hm_ne])
  have hdenom : E 2 - E (-2) = (Real.sin (Real.pi / ((k : ℝ) + 2)) : ℂ) * (2 * Complex.I) := by
    simpa only [mul_one, Complex.ofReal_one] using (hsin_E 1).symm
  have hdenom_ne : E 2 - E (-2) ≠ 0 := by
    rw [hdenom]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sin_pi_div_k_add_two_pos k).ne')
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hQ_mul : ∀ m : sl2Alcove k,
      (sl2QDim k m : ℂ) * (E 2 - E (-2)) =
        E (2 * ((m.val : ℂ) + 1)) - E (-2 * ((m.val : ℂ) + 1)) := by
    intro m
    rw [sl2QDim_eq_div_sin, Complex.ofReal_div, hdenom, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sin_pi_div_k_add_two_pos k).ne')]
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      hsin_E ((m.val : ℝ) + 1)
  have hS_mul :
      (sl2SMatrix k i j : ℂ) * (E 2 - E (-2)) =
        E (2 * ((i.val : ℂ) + 1) * ((j.val : ℂ) + 1)) -
          E (-2 * ((i.val : ℂ) + 1) * ((j.val : ℂ) + 1)) := by
    rw [sl2SMatrix_eq_div_sin, Complex.ofReal_div, hdenom, ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sin_pi_div_k_add_two_pos k).ne')]
    have hr := hsin_E (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))
    have harg : Real.pi * (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1)) / ((k : ℝ) + 2) =
        Real.pi * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1) / ((k : ℝ) + 2) := by ring
    rw [harg] at hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, mul_assoc] using hr
  let L := max i.val j.val - min i.val j.val
  let d := min (min i.val j.val) (k - max i.val j.val)
  have hsum_mul :
      (∑ m : sl2Alcove k, (sl2Fusion k i j m : ℂ) * sl2Twist k m * (sl2QDim k m : ℂ)) *
          (E 2 - E (-2)) =
        E (((L + 2 * (d + 1) : ℕ) : ℂ) ^ 2 - 2) - E ((L : ℂ) ^ 2 - 2) := by
    calc (∑ m : sl2Alcove k, (sl2Fusion k i j m : ℂ) * sl2Twist k m * (sl2QDim k m : ℂ)) *
            (E 2 - E (-2))
        = ∑ m : sl2Alcove k,
            (if sl2Fusion k i j m = 1 then
              E (((m.val : ℂ) + 2) ^ 2 - 2) - E ((m.val : ℂ) ^ 2 - 2) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          conv_lhs => rw [sl2Fusion_eq_ite k i j m]
          split_ifs
          · simp only [Nat.cast_one, one_mul]
            rw [mul_assoc, hQ_mul m, htwist m, mul_sub, ← hE_add, ← hE_add]
            congr 2 <;> ring
          · simp
      _ = ∑ t ∈ Finset.range (d + 1),
            (E (((L + 2 * (t + 1) : ℕ) : ℂ) ^ 2 - 2) -
              E (((L + 2 * t : ℕ) : ℂ) ^ 2 - 2)) := by
          rw [sum_sl2Fusion_eq_range k i j
            (fun n ↦ E (((n : ℂ) + 2) ^ 2 - 2) - E ((n : ℂ) ^ 2 - 2))]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 2
          push_cast
          ring
      _ = E (((L + 2 * (d + 1) : ℕ) : ℂ) ^ 2 - 2) - E ((L : ℂ) ^ 2 - 2) := by
          simpa only [mul_zero, add_zero] using
            Finset.sum_range_sub (fun t ↦ E (((L + 2 * t : ℕ) : ℂ) ^ 2 - 2)) (d + 1)
  have hEL : E ((L : ℂ) ^ 2 - 2) = E (((i.val : ℂ) - (j.val : ℂ)) ^ 2 - 2) := by
    congr 1
    rcases le_total i.val j.val with hij | hji
    · have hL : L = j.val - i.val := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hij]; ring
    · have hL : L = i.val - j.val := by dsimp only [L]; omega
      rw [hL, Nat.cast_sub hji]
  have hEU : E (((L + 2 * (d + 1) : ℕ) : ℂ) ^ 2 - 2) =
      E (((i.val : ℂ) + (j.val : ℂ) + 2) ^ 2 - 2) := by
    have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    by_cases hsum : i.val + j.val ≤ k
    · have hU : L + 2 * (d + 1) = i.val + j.val + 2 := by dsimp only [L, d]; omega
      rw [hU]; congr 1; push_cast; ring
    · have hU : L + 2 * (d + 1) = 2 * (k + 2) - (i.val + j.val + 2) := by dsimp only [L, d]; omega
      rw [hU, Nat.cast_sub (by omega : i.val + j.val + 2 ≤ 2 * (k + 2))]
      let n : ℤ := (k : ℤ) - (i.val : ℤ) - (j.val : ℤ)
      have hsq : (((2 * (k + 2) : ℕ) : ℂ) - ((i.val + j.val + 2 : ℕ) : ℂ)) ^ 2 - 2 =
          (((i.val : ℂ) + (j.val : ℂ) + 2) ^ 2 - 2) + 4 * ((k : ℂ) + 2) * (n : ℂ) := by
        dsimp only [n]; push_cast; ring
      rw [hsq, hE_period]
  apply mul_right_cancel₀ hdenom_ne
  rw [hS_mul, mul_assoc ((sl2Twist k i)⁻¹ * (sl2Twist k j)⁻¹), hsum_mul, hEU, hEL,
    htwist i, htwist j, hE_inv, hE_inv, ← hE_add, mul_sub, ← hE_add, ← hE_add]
  congr 2 <;> ring

/-- The level-$k$ affine $\mathfrak{sl}_2$ modular Verlinde fusion ring on `sl2Alcove k`. -/
@[expose]
noncomputable def sl2ModularFusionRing (k : ℕ) : ModularFusionRing (sl2Alcove k) where
  unit := 0
  dual := id
  fusion := sl2Fusion k
  qdim := sl2QDim k
  twist := sl2Twist k
  sMatrix := Matrix.of fun i j ↦ (sl2SMatrix k i j : ℂ)
  dual_unit := rfl
  dual_dual _ := rfl
  fusion_comm := sl2Fusion_comm k
  fusion_unit_left := sl2Fusion_zero_left k
  fusion_dual := sl2Fusion_zero_out k
  qdim_pos := sl2QDim_pos k
  qdim_unit := sl2QDim_zero k
  qdim_dual _ := rfl
  twist_unit := sl2Twist_zero k
  twist_dual _ := rfl
  norm_twist := norm_sl2Twist k
  sMatrix_symm i j := congrArg Complex.ofReal (sl2SMatrix_symm k i j)
  sMatrix_unit_left _ := rfl
  sMatrix_orthog := sl2_sMatrix_orthog k
  balancing := sl2_balancing k
  verlinde := sl2_verlinde k

@[simp]
lemma sl2ModularFusionRing_unit (k : ℕ) : (sl2ModularFusionRing k).unit = 0 := rfl

@[simp]
lemma sl2ModularFusionRing_fusion (k : ℕ) (a b c : sl2Alcove k) :
    (sl2ModularFusionRing k).fusion a b c = sl2Fusion k a b c := rfl

@[simp]
lemma sl2ModularFusionRing_qdim (k : ℕ) (j : sl2Alcove k) :
    (sl2ModularFusionRing k).qdim j = sl2QDim k j := rfl

@[simp]
lemma sl2ModularFusionRing_twist (k : ℕ) (j : sl2Alcove k) :
    (sl2ModularFusionRing k).twist j = sl2Twist k j := rfl

@[simp]
lemma sl2ModularFusionRing_sMatrix (k : ℕ) (i j : sl2Alcove k) :
    (sl2ModularFusionRing k).sMatrix i j = (sl2SMatrix k i j : ℂ) := rfl

/-- `sl2ModularFusionRing k` satisfies the Kac--Peterson compatibility predicate
`IsSl2KacPetersonRing k`. -/
theorem isSl2KacPetersonRing_sl2ModularFusionRing (k : ℕ) :
    IsSl2KacPetersonRing k (sl2ModularFusionRing k) where
  unit_eq := rfl
  twist_eq _ := rfl
  sMatrix_eq _ _ := rfl

/-! ### Part B: Categorical Fusion Rules and Modular Realization on `Sl2TL k` -/

private noncomputable def tensorLeftBiprodIso {k : ℕ} (X Y Z : Sl2TL k) :
    X ⊗ (Y ⊞ Z) ≅ (X ⊗ Y) ⊞ (X ⊗ Z) where
  hom := biprod.lift (X ◁ biprod.fst) (X ◁ biprod.snd)
  inv := biprod.desc (X ◁ biprod.inl) (X ◁ biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← MonoidalPreadditive.whiskerLeft_add, biprod.total, whiskerLeft_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        biprod.lift_fst, biprod.lift_snd, ← whiskerLeft_comp, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd, whiskerLeft_id, MonoidalPreadditive.whiskerLeft_zero,
        Category.id_comp]

private lemma simpleMultiplicities_jwObj_apply {k : ℕ} (hk : 1 ≤ k) (a c : sl2Alcove k) :
    let _ := sl2Abelian k hk
    let _ := sl2FiniteSemisimple k hk
    TauCeti.simpleMultiplicities (jwObj k hk a) (jwSimpleEquiv k hk c) =
      if a = c then 1 else 0 := by
  classical
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  let _ : Simple (jwObj k hk a) := simple_jwObj hk a
  dsimp only
  rw [TauCeti.simpleMultiplicities_simple]
  change (Finsupp.single (jwSimpleEquiv k hk a) 1) (jwSimpleEquiv k hk c) = _
  simp only [Finsupp.single_apply, (jwSimpleEquiv k hk).injective.eq_iff, eq_comm (a := c) (b := a)]

private lemma simpleMultiplicities_jwObj_tensor_zero {k : ℕ} (hk : 1 ≤ k) (a c : sl2Alcove k) :
    let _ := sl2Abelian k hk
    let _ := sl2FiniteSemisimple k hk
    TauCeti.simpleMultiplicities (jwObj k hk a ⊗ jwObj k hk 0) (jwSimpleEquiv k hk c) =
      sl2Fusion k a 0 c := by
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  dsimp only
  rw [TauCeti.simpleMultiplicities_eq_of_iso
    (tensorIso (Iso.refl (jwObj k hk a)) (jwObjZeroIso k hk) ≪≫ ρ_ (jwObj k hk a)),
    simpleMultiplicities_jwObj_apply, sl2Fusion_zero_right]

private lemma simpleMultiplicities_jwObj_tensor_one {k : ℕ} (hk : 1 ≤ k) (a c : sl2Alcove k) :
    let _ := sl2Abelian k hk
    let _ := sl2FiniteSemisimple k hk
    TauCeti.simpleMultiplicities (jwObj k hk a ⊗ jwObj k hk ⟨1, by omega⟩) (jwSimpleEquiv k hk c) =
      sl2Fusion k a ⟨1, by omega⟩ c := by
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  dsimp only
  rw [sl2Fusion_one_right hk]
  by_cases ha0 : a.val = 0
  · have ha : a = 0 := Fin.ext ha0
    subst ha
    rw [TauCeti.simpleMultiplicities_eq_of_iso
      (tensorIso (jwObjZeroIso k hk) (Iso.refl _) ≪≫ λ_ _),
      simpleMultiplicities_jwObj_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; right; have := congrArg Fin.val h1; dsimp only at this; omega
    · exfalso; apply h1; exact Fin.ext (by dsimp only; omega)
    · rfl
  · by_cases hak : a.val < k
    · let m := a.val - 1
      have hm1 : m + 1 = a.val := by omega
      have hm2 : m + 2 ≤ k := by omega
      have ha : a = ⟨m + 1, by omega⟩ := Fin.ext hm1.symm
      have e : jwObj k hk a ⊗ jwObj k hk ⟨1, by omega⟩ ≅
          jwObj k hk ⟨m, by omega⟩ ⊞ jwObj k hk ⟨m + 2, by omega⟩ :=
        eqToIso (congrArg (fun x ↦ jwObj k hk x ⊗ jwObj k hk ⟨1, by omega⟩) ha) ≪≫
          jwTensorOneIso hk hm2
      rw [TauCeti.simpleMultiplicities_eq_of_iso e, TauCeti.simpleMultiplicities_biprod,
        add_apply, simpleMultiplicities_jwObj_apply, simpleMultiplicities_jwObj_apply]
      by_cases h1 : (⟨m, by omega⟩ : sl2Alcove k) = c
      · have h2 : (⟨m + 2, by omega⟩ : sl2Alcove k) ≠ c := by
          intro h2; have := congrArg Fin.val (h1.trans h2.symm); dsimp only at this; omega
        have h3 : c.val + 1 = a.val ∨ a.val + 1 = c.val := by
          left; have := congrArg Fin.val h1; dsimp only at this; omega
        simp only [eq_true h1, eq_false h2, eq_true h3, ite_true, ite_false, add_zero]
      · by_cases h2 : (⟨m + 2, by omega⟩ : sl2Alcove k) = c
        · have h3 : c.val + 1 = a.val ∨ a.val + 1 = c.val := by
            right; have := congrArg Fin.val h2; dsimp only at this; omega
          simp only [eq_false h1, eq_true h2, eq_true h3, ite_true, ite_false, zero_add]
        · have h3 : ¬ (c.val + 1 = a.val ∨ a.val + 1 = c.val) := by
            rintro (h | h)
            · exact h1 (Fin.ext (by dsimp only; omega))
            · exact h2 (Fin.ext (by dsimp only; omega))
          simp only [eq_false h1, eq_false h2, eq_false h3, ite_false, add_zero]
    · have ha : a = ⟨k, by omega⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
      have e : jwObj k hk a ⊗ jwObj k hk ⟨1, by omega⟩ ≅ jwObj k hk ⟨k - 1, by omega⟩ :=
        eqToIso (congrArg (fun x ↦ jwObj k hk x ⊗ jwObj k hk ⟨1, by omega⟩) ha) ≪≫
          jwTensorOneTopIso hk
      rw [TauCeti.simpleMultiplicities_eq_of_iso e, simpleMultiplicities_jwObj_apply]
      have hc : c.val ≤ k := Nat.lt_succ_iff.mp c.isLt
      have ha' : a.val = k := by have := a.isLt; omega
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; left; have := congrArg Fin.val h1; dsimp only at this; omega
      · exfalso; apply h1; exact Fin.ext (by dsimp only; omega)
      · rfl

private lemma sl2Fusion_pieri_step {k : ℕ} (hk : 1 ≤ k) (a c : sl2Alcove k) {m : ℕ}
    (hm : m + 2 ≤ k) :
    ∑ d : sl2Alcove k, sl2Fusion k a ⟨m + 1, by omega⟩ d * sl2Fusion k d ⟨1, by omega⟩ c =
      sl2Fusion k a ⟨m, by omega⟩ c + sl2Fusion k a ⟨m + 2, by omega⟩ c := by
  have hassoc :=
    (sl2ModularFusionRing k).fusion_assoc a ⟨m + 1, by omega⟩ ⟨1, by omega⟩ c
  simp only [sl2ModularFusionRing_fusion] at hassoc
  rw [hassoc]
  have h1 : ∀ d : sl2Alcove k,
      sl2Fusion k ⟨m + 1, by omega⟩ ⟨1, by omega⟩ d =
        if d = ⟨m, by omega⟩ ∨ d = ⟨m + 2, by omega⟩ then 1 else 0 := by
    intro d
    rw [sl2Fusion_one_right hk]
    congr 1
    apply propext
    simp only [Fin.ext_iff]
    omega
  simp_rw [h1]
  have hne : (⟨m, by omega⟩ : sl2Alcove k) ≠ ⟨m + 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  calc ∑ d : sl2Alcove k,
          sl2Fusion k a d c * (if d = ⟨m, by omega⟩ ∨ d = ⟨m + 2, by omega⟩ then 1 else 0)
      = ∑ d ∈ ({(⟨m, by omega⟩ : sl2Alcove k), ⟨m + 2, by omega⟩} : Finset (sl2Alcove k)),
          sl2Fusion k a d c := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun d hd ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          simp only [hd, ite_true, mul_one]
        · intro d _ hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          simp only [hd, ite_false, mul_zero]
    _ = sl2Fusion k a ⟨m, by omega⟩ c + sl2Fusion k a ⟨m + 2, by omega⟩ c := by
        rw [Finset.sum_pair hne]

/-- The simple multiplicities of `jwObj k hk a ⊗ jwObj k hk b` match `sl2Fusion k a b`. -/
theorem simpleMultiplicities_jwObj_tensor {k : ℕ} (hk : 1 ≤ k) (a b c : sl2Alcove k) :
    let _ := sl2Abelian k hk
    let _ := sl2FiniteSemisimple k hk
    TauCeti.simpleMultiplicities (jwObj k hk a ⊗ jwObj k hk b) (jwSimpleEquiv k hk c) =
      sl2Fusion k a b c := by
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  dsimp only
  suffices h : ∀ n : ℕ, ∀ hn : n < k + 1, ∀ c : sl2Alcove k,
      TauCeti.simpleMultiplicities (jwObj k hk a ⊗ jwObj k hk ⟨n, hn⟩) (jwSimpleEquiv k hk c) =
        sl2Fusion k a ⟨n, hn⟩ c from h b.val b.isLt c
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn c
    match n with
    | 0 => exact simpleMultiplicities_jwObj_tensor_zero hk a c
    | 1 => exact simpleMultiplicities_jwObj_tensor_one hk a c
    | m + 2 =>
      have hm2 : m + 2 ≤ k := by omega
      have hLHS :
          TauCeti.simpleMultiplicities
              ((jwObj k hk a ⊗ jwObj k hk ⟨m + 1, by omega⟩) ⊗ jwObj k hk ⟨1, by omega⟩)
              (jwSimpleEquiv k hk c) =
            sl2Fusion k a ⟨m, by omega⟩ c + sl2Fusion k a ⟨m + 2, by omega⟩ c := by
        rw [simpleMultiplicities_tensor_right hk]
        have hterm : ∀ d : sl2Alcove k,
            TauCeti.simpleMultiplicities (jwObj k hk a ⊗ jwObj k hk ⟨m + 1, by omega⟩)
                (jwSimpleEquiv k hk d) *
              TauCeti.simpleMultiplicities (jwObj k hk d ⊗ jwObj k hk ⟨1, by omega⟩)
                (jwSimpleEquiv k hk c) =
              sl2Fusion k a ⟨m + 1, by omega⟩ d * sl2Fusion k d ⟨1, by omega⟩ c := fun d ↦ by
          rw [ih (m + 1) (by omega) (by omega) d, simpleMultiplicities_jwObj_tensor_one hk d c]
        simp_rw [hterm]
        exact sl2Fusion_pieri_step hk a c hm2
      have eAssoc :
          (jwObj k hk a ⊗ jwObj k hk ⟨m + 1, by omega⟩) ⊗ jwObj k hk ⟨1, by omega⟩ ≅
            (jwObj k hk a ⊗ jwObj k hk ⟨m, by omega⟩) ⊞
              (jwObj k hk a ⊗ jwObj k hk ⟨m + 2, by omega⟩) :=
        α_ _ _ _ ≪≫
          tensorIso (Iso.refl _) (jwTensorOneIso hk hm2) ≪≫
          tensorLeftBiprodIso _ _ _
      have hRHS :
          TauCeti.simpleMultiplicities
              ((jwObj k hk a ⊗ jwObj k hk ⟨m + 1, by omega⟩) ⊗ jwObj k hk ⟨1, by omega⟩)
              (jwSimpleEquiv k hk c) =
            sl2Fusion k a ⟨m, by omega⟩ c +
              TauCeti.simpleMultiplicities (jwObj k hk a ⊗ jwObj k hk ⟨m + 2, by omega⟩)
                (jwSimpleEquiv k hk c) := by
        rw [TauCeti.simpleMultiplicities_eq_of_iso eAssoc, TauCeti.simpleMultiplicities_biprod,
          add_apply, ih m (by omega) (by omega) c]
      exact Nat.add_left_cancel (hRHS.symm.trans hLHS)

private lemma end_of_sum {C : Type*} [Category* C] [Preadditive C] {X : C} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ X)) :
    End.of (∑ i ∈ s, f i) = ∑ i ∈ s, End.of (f i) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma twist_hom_conj {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [TauCeti.BalancedCategory C] {X Y : C} (e : X ≅ Y) :
    e.hom ≫ TauCeti.BalancedCategory.twist.hom.app Y ≫ e.inv =
      TauCeti.BalancedCategory.twist.hom.app X := by
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality e.hom
  dsimp only [Functor.id_map, Functor.id_obj] at hnat
  rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `Sl2TL k` categorically realizes `sl2ModularFusionRing k` along `jwSimpleEquiv k hk`. -/
theorem isModularRealization_sl2TL (k : ℕ) (hk : 1 ≤ k) :
    let _ := sl2Abelian k hk
    let _ := sl2FiniteSemisimple k hk
    let _ := sl2Balanced k
    let _ := sl2Ribbon k hk
    let _ := sl2SimpleUnit k hk
    let _ := sl2FinDimUnit k hk
    IsModularRealization (sl2ModularFusionRing k) (Sl2TL k) (jwSimpleEquiv k hk) := by
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  let _ := sl2Balanced k
  let _ := sl2Ribbon k hk
  let _ := sl2SimpleUnit k hk
  let _ := sl2FinDimUnit k hk
  let e := jwSimpleEquiv k hk
  let hrepr (j : sl2Alcove k) : (e j).repr ≅ jwObj k hk j := by
    let _ : Simple (jwObj k hk j) := simple_jwObj hk j
    exact TauCeti.SimpleClasses.classOfReprIso (jwObj k hk j)
  have hmap_unit :
      e (sl2ModularFusionRing k).unit = TauCeti.SimpleClasses.classOf (𝟙_ (Sl2TL k)) := by
    let _ : Simple (jwObj k hk 0) := simple_jwObj hk 0
    change TauCeti.SimpleClasses.classOf (jwObj k hk 0) = _
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨jwObjZeroIso k hk⟩
  have hmap_fusion (i j m : sl2Alcove k) :
      TauCeti.simpleMultiplicities ((e i).repr ⊗ (e j).repr) (e m) =
        (sl2ModularFusionRing k).fusion i j m := by
    rw [TauCeti.simpleMultiplicities_eq_of_iso (tensorIso (hrepr i) (hrepr j))]
    exact simpleMultiplicities_jwObj_tensor hk i j m
  have hmap_qdim (j : sl2Alcove k) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Sl2TL k)) (End.of (TauCeti.quantumDim (e j).repr)) =
        ((sl2ModularFusionRing k).qdim j : ℂ) := by
    rw [TauCeti.quantumDim_congr (hrepr j), quantumDim_jwObj hk j]
    exact endAlgEquivOfSimple_unit_smul k hk (sl2QDim k j : ℂ)
  have hmap_twist (j : sl2Alcove k) :
      TauCeti.BalancedCategory.twist.hom.app (e j).repr =
        (sl2ModularFusionRing k).twist j • 𝟙 (e j).repr := by
    rw [← twist_hom_conj (hrepr j)]
    have htw : TauCeti.BalancedCategory.twist.hom.app (jwObj k hk j) =
        sl2Twist k j • 𝟙 (jwObj k hk j) := twist_jwObj hk j
    rw [htw, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
    rfl
  refine ⟨hmap_unit, hmap_fusion, hmap_qdim, hmap_twist, fun i j ↦ ?_⟩
  let M := sl2ModularFusionRing k
  have hbraid :
      (β_ (e i).repr (e j).repr).hom ≫ (β_ (e j).repr (e i).repr).hom =
        ((M.twist i)⁻¹ * (M.twist j)⁻¹) •
          TauCeti.BalancedCategory.twist.hom.app ((e i).repr ⊗ (e j).repr) := by
    have htw_ten :
        TauCeti.BalancedCategory.twist.hom.app (e i).repr ⊗ₘ
            TauCeti.BalancedCategory.twist.hom.app (e j).repr =
          (M.twist i * M.twist j) • 𝟙 ((e i).repr ⊗ (e j).repr) := by
      rw [hmap_twist i, hmap_twist j, tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul]
      dsimp only [Functor.id_obj]
      rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, mul_comm]
    have hten := TauCeti.BalancedCategory.twist_tensor (e i).repr (e j).repr
    dsimp only [Functor.id_obj] at hten
    rw [htw_ten, Linear.smul_comp, Category.id_comp] at hten
    have hmul := congrArg (((M.twist i)⁻¹ * (M.twist j)⁻¹) • ·) hten.symm
    have hinv : ((M.twist i)⁻¹ * (M.twist j)⁻¹) * (M.twist i * M.twist j) = 1 := by
      have hi : M.twist i ≠ 0 := M.twist_ne_zero i
      have hj : M.twist j ≠ 0 := M.twist_ne_zero j
      field_simp [hi, hj]
    rwa [smul_smul, hinv, one_smul] at hmul
  rw [hopfLink_def, hbraid, TauCeti.trace_smul]
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples ((e i).repr ⊗ (e j).repr)
  let _ := hι; let _ := hf; let _ := hbf
  have htr_d :
      TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app ((e i).repr ⊗ (e j).repr)) =
        ∑ a : ι, TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)) := by
    have hcd :
        TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app ((e i).repr ⊗ (e j).repr)) =
          TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (⨁ f)) := by
      rw [← twist_hom_conj d]
      exact TauCeti.trace_conj d.symm _
    rw [hcd, TauCeti.trace_biproduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hna := TauCeti.BalancedCategory.twist.hom.naturality (biproduct.ι f a)
    dsimp only [Functor.id_map, Functor.id_obj] at hna
    rw [← Category.assoc, hna, Category.assoc, biproduct.ι_π_self, Category.comp_id]
  have htr_f (a : ι) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Sl2TL k))
          (End.of (TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)))) =
        M.twist (e.symm (TauCeti.SimpleClasses.classOf (f a))) *
          (M.qdim (e.symm (TauCeti.SimpleClasses.classOf (f a))) : ℂ) := by
    let m := e.symm (TauCeti.SimpleClasses.classOf (f a))
    have hm : (e m).repr ≅ f a := by
      simpa only [m, Equiv.apply_symm_apply] using TauCeti.SimpleClasses.classOfReprIso (f a)
    have htr : TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app (f a)) =
        M.twist m • TauCeti.quantumDim (e m).repr := by
      rw [← TauCeti.trace_conj hm.symm, Iso.symm_inv, Iso.symm_hom, twist_hom_conj hm,
        hmap_twist m, TauCeti.trace_smul, TauCeti.trace_id]
    rw [htr, End.of_smul, map_smul, smul_eq_mul, hmap_qdim m]
  have hEnd :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (Sl2TL k))
          (End.of (((M.twist i)⁻¹ * (M.twist j)⁻¹) •
            TauCeti.trace (TauCeti.BalancedCategory.twist.hom.app ((e i).repr ⊗ (e j).repr)))) =
        (M.twist i)⁻¹ * (M.twist j)⁻¹ *
          ∑ m : sl2Alcove k, (M.fusion i j m : ℂ) * M.twist m * (M.qdim m : ℂ) := by
    rw [End.of_smul, map_smul, smul_eq_mul, htr_d, end_of_sum, map_sum]
    congr 1
    simp_rw [htr_f]
    classical
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset (sl2Alcove k)))
      (g := fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 2
    have hcard :
        (Finset.univ.filter (fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a)) = m)).card =
          TauCeti.simpleMultiplicities ((e i).repr ⊗ (e j).repr) (e m) := by
      rw [TauCeti.simpleMultiplicities_apply_eq_card f d (e m), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_eq]
    rw [hcard, hmap_fusion i j m]
  exact hEnd.trans (M.balancing i j).symm

/-- Pure-proof under standard Lean axioms of affine $\mathfrak{sl}_2$ WZW modularity for every
level $k \ge 1$. -/
theorem affine_sl2_wzw_modularity_proof (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : ModularFusionRing (sl2Alcove k),
      IsSl2KacPetersonRing k M ∧ ExistsModularRealization M := by
  refine ⟨sl2ModularFusionRing k, isSl2KacPetersonRing_sl2ModularFusionRing k, ?_⟩
  let _ := sl2Abelian k hk
  let _ := sl2FiniteSemisimple k hk
  let _ := sl2Balanced k
  let _ := sl2Ribbon k hk
  let _ := sl2SimpleUnit k hk
  let _ := sl2FinDimUnit k hk
  exact ⟨Sl2TL k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨jwSimpleEquiv k hk, isModularRealization_sl2TL k hk⟩⟩

end CategoryTheory
