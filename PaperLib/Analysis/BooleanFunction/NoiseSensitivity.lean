module

public import PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry
public import PaperLib.Analysis.BooleanFunction.Hypercontractivity

import Mathlib.Analysis.MeanInequalities

/-!
# Quadratic Noise-Gradient Tensorization and the Eldan–Gross Sensitivity Inequality

Pointwise quadratic tensorization along the hypercube noise operator $T_\rho$, variance decay in
terms of expected square-root sensitivity, coordinate-exposure martingale hypercontractivity,
Talagrand's small-variance sensitivity inequality, and the Eldan–Gross sensitivity–influence
inequality under standard Lean axioms.

## Main declarations

- `BooleanFunction.one_sub_noiseOp_sq_le`: pointwise quadratic noise-gradient inequality
  $1 - (T_\rho f(x))^2 \le T_\rho\bigl(\sqrt{(1 - f^2)^2 + 2(1 - \rho^2)|\nabla f|^2}\bigr)(x)$
  for bounded functions $|f| \le 1$ on arbitrary finite index types.
- `BooleanFunction.IsBoolValued.cubeVar_sub_cubeVar_noiseOp_le`: semigroup variance-decay bound
  $\mathrm{Var}[f] - \mathrm{Var}[T_\rho f] \le \sqrt{2(1 - \rho^2)}\,
  \mathbb{E}_x[\sqrt{\mathrm{sens}_f(x)}]$ for $\pm 1$-valued functions.
- `BooleanFunction.cubeVar_noiseOp_le_sum_coordInf_sq_rpow`: coordinate-exposure martingale
  hypercontractive inequality $\mathrm{Var}[T_\rho f] \le (\sum_i \mathrm{Inf}_i(f)^2)^{\theta}\,
  \mathrm{Var}[f]^{1 - \theta}$ with $\theta = (1 - \rho^2)/(1 + \rho^2)$.
- `BooleanFunction.talagrand_small_boolVar_sensitivity`: Talagrand's small-variance sensitivity
  bound $\frac{4}{3\sqrt{3}}\,\mathrm{Var}_{0, 1}(f)\,\sqrt{\log(e / (4\,\mathrm{Var}_{0, 1}(f)))}
  \le \mathbb{E}_x[\sqrt{\mathrm{sens}_f(x)}]$.
- `BooleanFunction.one_fourth_eldan_gross_sensitivity`: quantitative Eldan–Gross
  sensitivity–influence inequality with explicit constant $1 / 4$.
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Two-Point Polynomial Tensorization and Noise-Gradient Inequality -/

section QuadraticTensorization
universe u

private lemma two_point_one_sub_sq_le {a b p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    1 - (p * a + q * b) ^ 2 ≤
      Real.sqrt ((p * (1 - a ^ 2) + q * (1 - b ^ 2)) ^ 2 + 2 * p * q * (a - b) ^ 2) := by
  let μ : ℝ := p * a + q * b
  let v : ℝ := p * q * (a - b) ^ 2
  have hv_nn : 0 ≤ v := mul_nonneg (mul_nonneg hp hq) (sq_nonneg _)
  have hq_eq : q = 1 - p := by linarith
  have hid : p * (1 - a ^ 2) + q * (1 - b ^ 2) = (1 - μ ^ 2) - v := by
    dsimp [μ, v]; rw [hq_eq]; ring
  have hsq : (1 - μ ^ 2) ^ 2 ≤ ((1 - μ ^ 2) - v) ^ 2 + 2 * v := by
    nlinarith [sq_nonneg μ, sq_nonneg v, mul_nonneg (sq_nonneg μ) hv_nn]
  rw [show 2 * p * q * (a - b) ^ 2 = 2 * v by dsimp [v]; ring, hid]
  exact (le_abs_self (1 - μ ^ 2)).trans
    ((Real.sqrt_sq_eq_abs (1 - μ ^ 2)).symm ▸ Real.sqrt_le_sqrt hsq)

private lemma sqrt_sq_add_sq_noiseOp_le {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (u v : Ω[ι] → ℝ) (x : Ω[ι]) :
    Real.sqrt ((noiseOp ρ u x) ^ 2 + (noiseOp ρ v x) ^ 2) ≤
      noiseOp ρ (fun y ↦ Real.sqrt (u y ^ 2 + v y ^ 2)) x := by
  let w : Ω[ι] → ℝ := noiseKernel ρ x
  have hw_nn : ∀ y : Ω[ι], 0 ≤ w y := fun y ↦ noiseKernel_nonneg hρ x y
  let r : Ω[ι] → ℝ := fun y ↦ Real.sqrt (u y ^ 2 + v y ^ 2)
  have hr_nn : 0 ≤ ∑ y : Ω[ι], w y * r y :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw_nn y) (Real.sqrt_nonneg _)
  rw [noiseOp_eq_sum_noiseKernel, noiseOp_eq_sum_noiseKernel, noiseOp_eq_sum_noiseKernel]
  change Real.sqrt ((∑ y : Ω[ι], w y * u y) ^ 2 + (∑ y : Ω[ι], w y * v y) ^ 2) ≤
    ∑ y : Ω[ι], w y * r y
  rw [← Real.sqrt_sq hr_nn]
  refine Real.sqrt_le_sqrt ?_
  have hcs1 : (∑ y : Ω[ι], w y * u y) ^ 2 + (∑ y : Ω[ι], w y * v y) ^ 2 =
      ∑ y : Ω[ι], ∑ z : Ω[ι], (w y * w z) * (u y * u z + v y * v z) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  have hcs2 : (∑ y : Ω[ι], w y * r y) ^ 2 =
      ∑ y : Ω[ι], ∑ z : Ω[ι], (w y * w z) * (r y * r z) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hcs1, hcs2]
  refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw_nn y) (hw_nn z))
  have hpt : u y * u z + v y * v z ≤ r y * r z := by
    have h1 : (u y * u z + v y * v z) ^ 2 ≤ (r y * r z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (u y * v z - v y * u z)]
    exact (le_abs_self _).trans (( sq_le_sq.mp h1 ).trans_eq (abs_of_nonneg (by positivity)))
  exact hpt

private lemma coordDiff_sliceBool_ne {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool)
    (f : Ω[ι] → ℝ) (j : {k : ι // k ≠ i}) (z : {k : ι // k ≠ i} → Bool) :
    coordDiff j (fun w ↦ f (sliceBool i b w)) z = coordDiff j.val f (sliceBool i b z) := by
  rw [coordDiff_apply, coordDiff_apply]
  have hupd : ∀ c : Bool, sliceBool i b (Function.update z j c) =
      Function.update (sliceBool i b z) j.val c := fun c ↦ by
    ext k
    by_cases hki : k = i
    · subst hki
      rw [sliceBool_same, Function.update_of_ne j.property.symm, sliceBool_same]
    · rw [sliceBool_of_ne i b _ hki]
      by_cases hkj : k = j.val
      · subst hkj
        have hsub : (⟨j.val, hki⟩ : {m : ι // m ≠ i}) = j := Subtype.ext rfl
        rw [hsub, Function.update_self, Function.update_self]
      · have hsub : (⟨k, hki⟩ : {m : ι // m ≠ i}) ≠ j := fun h ↦ hkj (congr_arg Subtype.val h)
        rw [Function.update_of_ne hsub, Function.update_of_ne hkj, sliceBool_of_ne i b z hki]
  rw [hupd false, hupd true]

private lemma noiseOp_sliceBool_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ρ : ℝ) (b : Bool) (f : Ω[ι] → ℝ) (z : {k : ι // k ≠ i} → Bool) :
    noiseOp ρ f (sliceBool i b z) =
      ((1 + ρ * σ b) / 2) * noiseOp ρ (fun w ↦ f (sliceBool i false w)) z +
        ((1 - ρ * σ b) / 2) * noiseOp ρ (fun w ↦ f (sliceBool i true w)) z := by
  cases b
  · rw [noiseOp_sliceBool_false, boolSign_false]; ring
  · rw [noiseOp_sliceBool_true, boolSign_true]; ring

/-- **Pointwise Quadratic Noise-Gradient Inequality**: for every finite index type $\iota$,
correlation $\rho \in [0, 1]$, function $f : (\iota \to \mathrm{Bool}) \to [-1, 1]$, and input
$x \in \iota \to \mathrm{Bool}$,
$1 - (T_\rho f(x))^2 \le T_\rho\bigl(\sqrt{(1 - f^2)^2 + 2(1 - \rho^2) \sum_i (D_i f)^2}\bigr)(x)$.
-/
theorem one_sub_noiseOp_sq_le {ι : Type u} [Fintype ι] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (x : ι → Bool) :
    1 - (noiseOp ρ f x) ^ 2 ≤
      noiseOp ρ (fun y ↦
        Real.sqrt ((1 - f y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ i : ι, coordDiff i f y ^ 2)) x := by
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1⟩
  suffices h : ∀ (m : ℕ) {α : Type u} [Fintype α] [DecidableEq α], Fintype.card α = m →
      ∀ {g : Ω[α] → ℝ}, (∀ y, |g y| ≤ 1) → ∀ z : Ω[α],
        1 - (noiseOp ρ g z) ^ 2 ≤
          noiseOp ρ (fun y ↦
            Real.sqrt ((1 - g y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ i : α, coordDiff i g y ^ 2)) z by
    classical exact h (Fintype.card ι) rfl hf x
  intro m
  induction m with
  | zero =>
    intro α _ _ hcard g hg z
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have hconst : g = fun _ ↦ g z := funext fun y ↦ congr_arg g (funext fun i ↦ hempty.elim i)
    have hgz2 : g z ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg z)
    have hsum0 : ∀ y : Ω[α], (∑ i : α, coordDiff i g y ^ 2) = 0 := fun _ ↦
      Finset.sum_eq_zero fun i _ ↦ hempty.elim i
    conv_lhs => rw [hconst, noiseOp_const]
    simp_rw [hsum0, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    have hrhs : (fun y : Ω[α] ↦ |1 - g y ^ 2|) = fun _ ↦ 1 - g z ^ 2 := funext fun y ↦ by
      have hy : y = z := funext fun i ↦ hempty.elim i
      rw [hy, abs_of_nonneg (by linarith)]
    rw [hrhs, noiseOp_const]
  | succ m ih =>
    intro α _ _ hcard g hg z
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    let β := {j : α // j ≠ i₀}
    have hcard_β : Fintype.card β = m := by
      have h1 : Fintype.card {j : α // j = i₀} = 1 := Fintype.card_unique
      have h2 := Fintype.card_subtype_compl (fun j : α ↦ j = i₀)
      dsimp [β]; omega
    let b₀ : Bool := z i₀
    let z' : Ω[β] := fun j ↦ z j.val
    have hz_eq : z = sliceBool i₀ b₀ z' := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [b₀]
      · simp [z', hj]
    let g₀ : Ω[β] → ℝ := fun w ↦ g (sliceBool i₀ false w)
    let g₁ : Ω[β] → ℝ := fun w ↦ g (sliceBool i₀ true w)
    let p : ℝ := (1 + ρ * σ b₀) / 2
    let q : ℝ := (1 - ρ * σ b₀) / 2
    have hp : 0 ≤ p := by
      dsimp [p]; rcases boolSign_eq_one_or_neg_one b₀ with h | h <;> rw [h] <;> linarith
    have hq : 0 ≤ q := by
      dsimp [q]; rcases boolSign_eq_one_or_neg_one b₀ with h | h <;> rw [h] <;> linarith
    have hpq : p + q = 1 := by dsimp [p, q]; ring
    have hpq_prod : p * q = (1 - ρ ^ 2) / 4 := by
      dsimp [p, q]; rcases boolSign_eq_one_or_neg_one b₀ with h | h <;> rw [h] <;> ring
    let a : ℝ := noiseOp ρ g₀ z'
    let b : ℝ := noiseOp ρ g₁ z'
    have ha_abs : |a| ≤ 1 := (abs_noiseOp_le hρ_abs g₀ z').trans
      ((noiseOp_mono hρ_abs (fun w ↦ hg (sliceBool i₀ false w)) z').trans_eq (by simp))
    have hb_abs : |b| ≤ 1 := (abs_noiseOp_le hρ_abs g₁ z').trans
      ((noiseOp_mono hρ_abs (fun w ↦ hg (sliceBool i₀ true w)) z').trans_eq (by simp))
    have hstep0 : 1 - (noiseOp ρ g z) ^ 2 ≤
        Real.sqrt ((p * (1 - a ^ 2) + q * (1 - b ^ 2)) ^ 2 + 2 * p * q * (a - b) ^ 2) := by
      rw [hz_eq, noiseOp_sliceBool_weights]
      exact two_point_one_sub_sq_le hp hq hpq
    let U : Ω[α] → ℝ := fun y ↦
      Real.sqrt ((1 - g y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ j : β, coordDiff j.val g y ^ 2)
    let V : Ω[α] → ℝ := fun y ↦ Real.sqrt (2 * (1 - ρ ^ 2)) * |coordDiff i₀ g y|
    have hih0 : 1 - a ^ 2 ≤ noiseOp ρ (fun w ↦ U (sliceBool i₀ false w)) z' := by
      dsimp [a, g₀]
      simpa only [U, β, coordDiff_sliceBool_ne] using
        ih hcard_β (fun w ↦ hg (sliceBool i₀ false w)) z'
    have hih1 : 1 - b ^ 2 ≤ noiseOp ρ (fun w ↦ U (sliceBool i₀ true w)) z' := by
      dsimp [b, g₁]
      simpa only [U, β, coordDiff_sliceBool_ne] using
        ih hcard_β (fun w ↦ hg (sliceBool i₀ true w)) z'
    have hU_nn : 0 ≤ p * (1 - a ^ 2) + q * (1 - b ^ 2) := by
      have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg a) ha_abs
      have hb2 : b ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg b) hb_abs
      nlinarith
    have hU_le : p * (1 - a ^ 2) + q * (1 - b ^ 2) ≤ noiseOp ρ U z := by
      rw [hz_eq, noiseOp_sliceBool_weights]
      exact add_le_add (mul_le_mul_of_nonneg_left hih0 hp) (mul_le_mul_of_nonneg_left hih1 hq)
    have hdiff_slice : ∀ (c : Bool) (w : Ω[β]),
        |g₀ w - g₁ w| = 2 * |coordDiff i₀ g (sliceBool i₀ c w)| := fun c w ↦ by
      rw [coordDiff_apply, update_sliceBool, update_sliceBool, abs_div, abs_two]
      dsimp [g₀, g₁]; ring
    have hab_le : |a - b| ≤ noiseOp ρ (fun y ↦ 2 * |coordDiff i₀ g y|) z := by
      have hab_eq : a - b = noiseOp ρ (fun w ↦ g₀ w - g₁ w) z' :=
        (congr_fun (noiseOp_sub ρ g₀ g₁) z').symm
      rw [hab_eq]
      refine (abs_noiseOp_le hρ_abs (fun w ↦ g₀ w - g₁ w) z').trans ?_
      rw [hz_eq, noiseOp_sliceBool_weights]
      have hslice0 : (fun w : Ω[β] ↦ 2 * |coordDiff i₀ g (sliceBool i₀ false w)|) =
          fun w ↦ |g₀ w - g₁ w| := funext fun w ↦ (hdiff_slice false w).symm
      have hslice1 : (fun w : Ω[β] ↦ 2 * |coordDiff i₀ g (sliceBool i₀ true w)|) =
          fun w ↦ |g₀ w - g₁ w| := funext fun w ↦ (hdiff_slice true w).symm
      rw [hslice0, hslice1]
      linarith
    have hV_sq : 2 * p * q * (a - b) ^ 2 ≤ (noiseOp ρ V z) ^ 2 := by
      have h1mf : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      have h2pq : 2 * p * q * (a - b) ^ 2 =
          (Real.sqrt ((1 - ρ ^ 2) / 2) * |a - b|) ^ 2 := by
        rw [show 2 * p * q = 2 * (p * q) by ring, hpq_prod, mul_pow,
          Real.sq_sqrt (by positivity), sq_abs]
        ring
      have hV_eq : noiseOp ρ V z =
          Real.sqrt ((1 - ρ ^ 2) / 2) * noiseOp ρ (fun y ↦ 2 * |coordDiff i₀ g y|) z := by
        have hV_pt : V = fun y ↦ Real.sqrt ((1 - ρ ^ 2) / 2) * (2 * |coordDiff i₀ g y|) :=
          funext fun y ↦ by
            dsimp [V]
            have h2 : Real.sqrt ((1 - ρ ^ 2) / 2) * 2 = Real.sqrt (2 * (1 - ρ ^ 2)) := by
              have h4 : (2 : ℝ) = Real.sqrt 4 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
              conv_lhs => arg 2; rw [h4]
              rw [← Real.sqrt_mul (by positivity)]
              congr 1; ring
            calc Real.sqrt (2 * (1 - ρ ^ 2)) * |coordDiff i₀ g y|
                = (Real.sqrt ((1 - ρ ^ 2) / 2) * 2) * |coordDiff i₀ g y| := by rw [h2]
              _ = Real.sqrt ((1 - ρ ^ 2) / 2) * (2 * |coordDiff i₀ g y|) := by ring
        rw [hV_pt, noiseOp_smul]
      rw [h2pq, hV_eq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hab_le (Real.sqrt_nonneg _)) 2
    have hcomb : Real.sqrt ((p * (1 - a ^ 2) + q * (1 - b ^ 2)) ^ 2 + 2 * p * q * (a - b) ^ 2) ≤
        Real.sqrt ((noiseOp ρ U z) ^ 2 + (noiseOp ρ V z) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hU_nn hU_le 2) hV_sq)
    refine (hstep0.trans hcomb).trans ((sqrt_sq_add_sq_noiseOp_le hρ_abs U V z).trans_eq ?_)
    refine congr_fun (congr_arg (noiseOp ρ) (funext fun y ↦ congr_arg Real.sqrt ?_)) z
    have h1mf : 0 ≤ 2 * (1 - ρ ^ 2) := by nlinarith
    have hU2 : U y ^ 2 = (1 - g y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ j : β, coordDiff j.val g y ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _)
        (mul_nonneg h1mf (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hV2 : V y ^ 2 = 2 * (1 - ρ ^ 2) * coordDiff i₀ g y ^ 2 := by
      dsimp [V]; rw [mul_pow, Real.sq_sqrt h1mf, sq_abs]
    have hsum_split : (∑ i : α, coordDiff i g y ^ 2) =
        coordDiff i₀ g y ^ 2 + ∑ j : β, coordDiff j.val g y ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
        (fun j _ ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ j.val⟩, Subtype.ext
            rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hU2, hV2, hsum_split]
    ring

private lemma IsBoolValued.sum_coordDiff_sq_eq_pointwiseSensitivity {ι : Type*}
    [Fintype ι] [DecidableEq ι] {f : Ω[ι] → ℝ} (hf : IsBoolValued f) (x : Ω[ι]) :
    (∑ i : ι, coordDiff i f x ^ 2) = (pointwiseSensitivity f x : ℝ) := by
  rw [pointwiseSensitivity_def]
  have hpt : ∀ i : ι, coordDiff i f x ^ 2 = if i ∈ sensitiveCoords f x then 1 else 0 := fun i ↦ by
    rw [coordDiff_eq_boolSign_mul_sub_flipCoord]
    simp only [mem_sensitiveCoords_iff]
    rcases boolSign_eq_one_or_neg_one (x i) with hxi | hxi <;>
      rcases isBoolValued_iff.mp hf x with hfx | hfx <;>
      rcases isBoolValued_iff.mp hf (flipCoord i x) with hfl | hfl <;>
      rw [hxi, hfx, hfl] <;> norm_num
  simp_rw [hpt]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Noise-Semigroup Variance-Decay Inequality**: for every finite decidable index type $\iota$,
correlation $\rho \in [0, 1]$, and Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to
\{-1, 1\}$,
$\mathrm{Var}[f] - \mathrm{Var}[T_\rho f] \le \sqrt{2(1 - \rho^2)}\,
\mathbb{E}_x[\sqrt{\mathrm{sens}_f(x)}]$. -/
theorem IsBoolValued.cubeVar_sub_cubeVar_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : (ι → Bool) → ℝ} (hf : IsBoolValued f) :
    cubeVar f - cubeVar (noiseOp ρ f) ≤
      Real.sqrt (2 * (1 - ρ ^ 2)) *
        cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  have hf_abs : ∀ x : Ω[ι], |f x| ≤ 1 := fun x ↦ by
    rcases isBoolValued_iff.mp hf x with h | h <;> simp [h]
  have hvar_diff : cubeVar f - cubeVar (noiseOp ρ f) =
      cubeExpect (fun x ↦ 1 - (noiseOp ρ f x) ^ 2) := by
    rw [hf.cubeVar_eq, cubeVar_eq_sub, cubeExpect_noiseOp, cubeExpect_sub, cubeExpect_const]
    ring
  rw [hvar_diff]
  have h1 := cubeExpect_mono (fun x ↦ one_sub_noiseOp_sq_le hρ0 hρ1 hf_abs x)
  rw [cubeExpect_noiseOp] at h1
  refine h1.trans_eq ?_
  have hpt : (fun y : Ω[ι] ↦
      Real.sqrt ((1 - f y ^ 2) ^ 2 + 2 * (1 - ρ ^ 2) * ∑ i : ι, coordDiff i f y ^ 2)) =
      fun y ↦ Real.sqrt (2 * (1 - ρ ^ 2)) * Real.sqrt (pointwiseSensitivity f y : ℝ) :=
    funext fun y ↦ by
      rw [hf.sq_eq_one y, sub_self, zero_pow two_ne_zero, zero_add,
        hf.sum_coordDiff_sq_eq_pointwiseSensitivity y,
        Real.sqrt_mul (by nlinarith : 0 ≤ 2 * (1 - ρ ^ 2))]
  rw [hpt, cubeExpect_smul]

end QuadraticTensorization

/-! ### Coordinate-Exposure Martingale and Hypercontractive Influence Interpolation -/

section MartingaleHypercontractivity

private lemma cubeLpNorm_sq_le_one_two_interp {ι : Type*} [Fintype ι] {r : ℝ}
    (hr1 : 1 < r) (hr2 : r < 2) (u : Ω[ι] → ℝ) :
    cubeLpNorm r u ^ 2 ≤
      cubeLpNorm 1 u ^ (2 * (2 - r) / r) *
        (cubeExpect (fun x ↦ u x ^ 2)) ^ ((r - 1) * (2 / r)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  let p : ℝ := 1 / (2 - r)
  let q : ℝ := 1 / (r - 1)
  have hp1 : 1 < p := by dsimp [p]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq1 : 1 < q := by dsimp [q]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hpq : 1 / p + 1 / q = 1 := by dsimp [p, q]; simp only [one_div, inv_inv]; ring
  let A : Ω[ι] → ℝ := fun x ↦ |u x| ^ (2 - r)
  let B : Ω[ι] → ℝ := fun x ↦ |u x| ^ (2 * r - 2)
  have hAB : cubeExpect (fun x ↦ |u x| ^ r) = cubeInner A B := by
    rw [cubeInner_def]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    dsimp [A, B]
    rw [← Real.rpow_add' (abs_nonneg (u x)) (by linarith)]
    congr 1; ring
  have hhold :=
    (le_abs_self (cubeInner A B)).trans (abs_cubeInner_le_cubeLpNorm_mul hp1 hq1 hpq A B)
  rw [← hAB] at hhold
  have hA_norm : cubeLpNorm p A = cubeLpNorm 1 u ^ (2 - r) := by
    rw [cubeLpNorm_def, cubeLpNorm_one]
    have h1p : 1 / p = 2 - r := by dsimp [p]; simp only [one_div, inv_inv]
    rw [h1p]
    congr 1; refine congr_arg cubeExpect (funext fun x ↦ ?_)
    dsimp [A]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ (by linarith), Real.rpow_one]
  have hB_norm : cubeLpNorm q B = (cubeExpect (fun x ↦ u x ^ 2)) ^ (r - 1) := by
    rw [cubeLpNorm_def]
    have h1q : 1 / q = r - 1 := by dsimp [q]; simp only [one_div, inv_inv]
    rw [h1q]
    congr 1; refine congr_arg cubeExpect (funext fun x ↦ ?_)
    dsimp [B]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      show (2 * r - 2) * (1 / (r - 1)) = 2 by field_simp [show r - 1 ≠ 0 by linarith],
      Real.rpow_two, sq_abs]
  rw [hA_norm, hB_norm] at hhold
  have hlhs : cubeLpNorm r u ^ 2 = (cubeExpect (fun x ↦ |u x| ^ r)) ^ (2 / r) := by
    rw [cubeLpNorm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul
      (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)]
    congr 1; ring
  rw [hlhs]
  refine (Real.rpow_le_rpow (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)
    hhold (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (cubeLpNorm_nonneg 1 u) _)
    (Real.rpow_nonneg (cubeExpect_nonneg fun x ↦ sq_nonneg (u x)) _),
    ← Real.rpow_mul (cubeLpNorm_nonneg 1 u),
    ← Real.rpow_mul (cubeExpect_nonneg fun x ↦ sq_nonneg (u x))]
  congr 2; ring

private lemma sum_rpow_mul_rpow_le {α : Type*} (s : Finset α) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {a b : α → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i ^ θ * b i ^ (1 - θ)) ≤
      (∑ i ∈ s, a i) ^ θ * (∑ i ∈ s, b i) ^ (1 - θ) := by
  let p : ℝ := θ⁻¹
  let q : ℝ := (1 - θ)⁻¹
  have hp1 : 1 < p := one_lt_inv₀ hθ0 |>.mpr hθ1
  have hq1 : 1 < q := one_lt_inv₀ (sub_pos.mpr hθ1) |>.mpr (by linarith)
  have hpq : p.HolderConjugate q :=
    ⟨by dsimp [p, q]; rw [inv_inv, inv_inv]; ring, zero_lt_one.trans hp1, zero_lt_one.trans hq1⟩
  have hraw := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun i ↦ a i ^ θ) (g := fun i ↦ b i ^ (1 - θ)) hpq
    (fun i hi ↦ Real.rpow_nonneg (ha i hi) θ)
    (fun i hi ↦ Real.rpow_nonneg (hb i hi) (1 - θ))
  refine hraw.trans_eq ?_
  have h1p : 1 / p = θ := by dsimp [p]; simp
  have h1q : 1 / q = 1 - θ := by dsimp [q]; simp
  rw [h1p, h1q]
  congr 2
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (ha i hi), mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (hb i hi), mul_inv_cancel₀ (sub_pos.mpr hθ1).ne', Real.rpow_one]

private def suffixSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)

private lemma suffixSet_zero (n : ℕ) : suffixSet n 0 = Finset.univ := by
  ext i; simp [suffixSet]

private lemma suffixSet_self (n : ℕ) : suffixSet n n = ∅ := by
  ext i; simp [suffixSet, not_le_of_gt i.isLt]

private lemma suffixSet_eq_insert {n k : ℕ} (hk : k < n) :
    suffixSet n k = insert ⟨k, hk⟩ (suffixSet n (k + 1)) := by
  ext i
  simp only [suffixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

private lemma notMem_suffixSet_succ {n k : ℕ} (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∉ suffixSet n (k + 1) := by
  simp [suffixSet]

private lemma noiseOp_juntaProj {ι : Type*} [Fintype ι] (ρ : ℝ) (J : Finset ι)
    (f : Ω[ι] → ℝ) : noiseOp ρ (juntaProj J f) = juntaProj J (noiseOp ρ f) := by
  classical
  apply walshLinearEquiv.injective
  ext S
  simp only [walshLinearEquiv_apply, fourierCoeff_noiseOp, fourierCoeff_juntaProj]
  split_ifs <;> ring

private lemma coordExpect_juntaProj_suffixSet {n k : ℕ} (hk : k < n) (f : Ω[Fin n] → ℝ) :
    coordExpect ⟨k, hk⟩ (juntaProj (suffixSet n k) f) = juntaProj (suffixSet n (k + 1)) f := by
  apply walshLinearEquiv.injective
  ext S
  simp only [walshLinearEquiv_apply, fourierCoeff_coordExpect, fourierCoeff_juntaProj]
  by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ S
  · have hnot : ¬ S ⊆ suffixSet n (k + 1) := fun hsub ↦ notMem_suffixSet_succ hk (hsub hmem)
    simp [hmem, hnot]
  · have hiff : S ⊆ suffixSet n k ↔ S ⊆ suffixSet n (k + 1) := by
      rw [suffixSet_eq_insert hk]
      exact ⟨fun hsub i hi ↦ (Finset.mem_insert.mp (hsub hi)).resolve_left
        (fun heq ↦ hmem (heq ▸ hi)),
        fun hsub ↦ hsub.trans (Finset.subset_insert _ _)⟩
    simp [hmem, hiff]

private lemma coordExpect_comm {ι : Type*} (i j : ι) (f : Ω[ι] → ℝ) :
    coordExpect i (coordExpect j f) = coordExpect j (coordExpect i f) := by
  classical
  funext x
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [coordExpect_apply, Function.update_comm hij]
    ring

private lemma cubeLpNorm_one_coordExpect_le {ι : Type*} [Fintype ι] (i : ι) (f : Ω[ι] → ℝ) :
    cubeLpNorm 1 (coordExpect i f) ≤ cubeLpNorm 1 f := by
  classical
  rw [cubeLpNorm_one, cubeLpNorm_one]
  have hpt : ∀ x : Ω[ι], |coordExpect i f x| ≤ (1 / 2 : ℝ) * (|f x| + |f (flipCoord i x)|) :=
    fun x ↦ by
      rw [coordExpect_eq_add_flipCoord, abs_div, abs_two]
      linarith [abs_add_le (f x) (f (flipCoord i x))]
  refine (cubeExpect_mono hpt).trans_eq ?_
  rw [cubeExpect_smul, cubeExpect_add, cubeExpect_flipCoord i (fun x ↦ |f x|)]
  ring

private lemma cubeLpNorm_one_juntaProj_suffixSet_le {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (f : Ω[Fin n] → ℝ) :
    cubeLpNorm 1 (juntaProj (suffixSet n k) f) ≤ cubeLpNorm 1 f := by
  induction k with
  | zero => rw [suffixSet_zero, show juntaProj Finset.univ f = f from funext (juntaProj_univ f)]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    rw [← coordExpect_juntaProj_suffixSet hk_lt]
    apply le_trans (cubeLpNorm_one_coordExpect_le ⟨k, hk_lt⟩ (juntaProj (suffixSet n k) f))
    exact ih hk_lt.le

private lemma juntaProj_suffixSet_coordExpect_comm {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (j : Fin n) (f : Ω[Fin n] → ℝ) :
    coordExpect j (juntaProj (suffixSet n k) f) = juntaProj (suffixSet n k) (coordExpect j f) := by
  induction k with
  | zero =>
    simp only [suffixSet_zero, show ∀ g : Ω[Fin n] → ℝ, juntaProj Finset.univ g = g from
      fun g ↦ funext (juntaProj_univ g)]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    rw [← coordExpect_juntaProj_suffixSet hk_lt, ← coordExpect_juntaProj_suffixSet hk_lt,
      coordExpect_comm j ⟨k, hk_lt⟩, ih hk_lt.le]

private lemma cubeExpect_martingaleDiff_sq {n k : ℕ} (hk : k < n) (h : Ω[Fin n] → ℝ) :
    cubeExpect (fun x ↦ (juntaProj (suffixSet n k) h x - juntaProj (suffixSet n (k + 1)) h x) ^ 2) =
      cubeExpect (fun x ↦ juntaProj (suffixSet n k) h x ^ 2) -
        cubeExpect (fun x ↦ juntaProj (suffixSet n (k + 1)) h x ^ 2) := by
  rw [parseval, cubeExpect_juntaProj_sq, cubeExpect_juntaProj_sq]
  have hsub : (suffixSet n (k + 1)).powerset ⊆ (suffixSet n k).powerset := by
    rw [suffixSet_eq_insert hk]
    exact Finset.powerset_mono.mpr (Finset.subset_insert _ _)
  rw [← Finset.sum_sdiff hsub]
  have hdiff : ∑ S : Finset (Fin n),
      fourierCoeff (fun x ↦ juntaProj (suffixSet n k) h x - juntaProj (suffixSet n (k + 1)) h x)
        S ^ 2 = ∑ S ∈ (suffixSet n k).powerset \ (suffixSet n (k + 1)).powerset,
        fourierCoeff h S ^ 2 := by
    simp_rw [fourierCoeff_sub, fourierCoeff_juntaProj]
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hS
      simp [hS.1, hS.2]
    · intro S _ hnot
      rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hnot
      by_cases h1 : S ⊆ suffixSet n k
      · have h2 : S ⊆ suffixSet n (k + 1) := by tauto
        simp [h1, h2]
      · have h2 : ¬ S ⊆ suffixSet n (k + 1) := fun h2 ↦ h1
          (h2.trans (by rw [suffixSet_eq_insert hk]; exact Finset.subset_insert _ _))
        simp [h1, h2]
  rw [hdiff]; ring

private lemma sum_cubeExpect_martingaleDiff_sq {n : ℕ} (h : Ω[Fin n] → ℝ) :
    (∑ j : Fin n, cubeExpect (fun x ↦
      (juntaProj (suffixSet n j.val) h x - juntaProj (suffixSet n (j.val + 1)) h x) ^ 2)) =
      cubeVar h := by
  let φ : ℕ → ℝ := fun k ↦ cubeExpect (fun x ↦ juntaProj (suffixSet n k) h x ^ 2)
  have hfin : (∑ j : Fin n,
      cubeExpect (fun x ↦
        (juntaProj (suffixSet n j.val) h x - juntaProj (suffixSet n (j.val + 1)) h x) ^ 2)) =
      ∑ k ∈ Finset.range n, (φ k - φ (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ cubeExpect_martingaleDiff_sq j.isLt h
  rw [hfin, Finset.sum_range_sub' φ n]
  have h0 : φ 0 = cubeExpect (fun x ↦ h x ^ 2) := by
    dsimp [φ]; simp_rw [suffixSet_zero, juntaProj_univ]
  have hn : φ n = (cubeExpect h) ^ 2 := by
    dsimp [φ]; simp_rw [suffixSet_self, juntaProj_empty, cubeExpect_const]
  rw [h0, hn, ← cubeVar_eq_sub]

/-- **Coordinate-Exposure Martingale Hypercontractive Inequality**: for every $n \in \mathbb{N}$,
$\rho \in (0, 1)$, and $\pm 1$-valued function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\{-1, 1\}$,
$\mathrm{Var}[T_\rho f] \le (\sum_i \mathrm{Inf}_i(f)^2)^{(1 - \rho^2)/(1 + \rho^2)}\,
\mathrm{Var}[f]^{2\rho^2 / (1 + \rho^2)}$. -/
theorem cubeVar_noiseOp_le_sum_coordInf_sq_rpow {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) :
    cubeVar (noiseOp ρ f) ≤
      (∑ i : Fin n, coordInf i f ^ 2) ^ ((1 - ρ ^ 2) / (1 + ρ ^ 2)) *
        (cubeVar f) ^ (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  let r : ℝ := 1 + ρ ^ 2
  let θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
  have hr1 : 1 < r := by dsimp [r]; nlinarith
  have hr2 : r < 2 := by dsimp [r]; nlinarith
  have hθ0 : 0 < θ := div_pos (by nlinarith) (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have h1mθ : 1 - θ = 2 * ρ ^ 2 / (1 + ρ ^ 2) := by
    dsimp [θ]; field_simp; ring
  let d : Fin n → Ω[Fin n] → ℝ := fun j x ↦
    juntaProj (suffixSet n j.val) f x - juntaProj (suffixSet n (j.val + 1)) f x
  have hvar_noise : cubeVar (noiseOp ρ f) =
      ∑ j : Fin n, cubeLpNorm 2 (noiseOp ρ (d j)) ^ 2 := by
    rw [← sum_cubeExpect_martingaleDiff_sq (noiseOp ρ f)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cubeLpNorm_two_sq]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    have hcomm1 := congr_fun (noiseOp_juntaProj ρ (suffixSet n j.val) f) x
    have hcomm2 := congr_fun (noiseOp_juntaProj ρ (suffixSet n (j.val + 1)) f) x
    have hsub := congr_fun (noiseOp_sub ρ (juntaProj (suffixSet n j.val) f)
      (juntaProj (suffixSet n (j.val + 1)) f)) x
    dsimp [d]
    rw [hsub, hcomm1, hcomm2]
  have hd_l1 : ∀ j : Fin n, cubeLpNorm 1 (d j) ≤ coordInf j f := fun j ↦ by
    have hdj : d j = juntaProj (suffixSet n j.val) (fun x ↦ f x - coordExpect j f x) := by
      funext x
      dsimp [d]
      rw [← coordExpect_juntaProj_suffixSet j.isLt f,
        juntaProj_suffixSet_coordExpect_comm j.val j.isLt.le j f, juntaProj_def, juntaProj_def,
        juntaProj_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_sub]; ring
    rw [hdj]
    refine (cubeLpNorm_one_juntaProj_suffixSet_le j.val j.isLt.le _).trans_eq ?_
    rw [cubeLpNorm_one, ← hf.cubeExpect_abs_coordDiff_rpow zero_lt_one j]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    have hpt := coordExpect_add_boolSign_mul_coordDiff j f x
    have hex : f x - coordExpect j f x = σ (x j) * coordDiff j f x := by linarith
    rw [hex, abs_mul, Real.rpow_one]
    rcases boolSign_eq_one_or_neg_one (x j) with h | h <;> rw [h] <;> simp
  have hterm_le : ∀ j : Fin n, cubeLpNorm 2 (noiseOp ρ (d j)) ^ 2 ≤
      (coordInf j f ^ 2) ^ θ * (cubeExpect (fun x ↦ d j x ^ 2)) ^ (1 - θ) := fun j ↦ by
    have hbonami : cubeLpNorm 2 (noiseOp ρ (d j)) ≤ cubeLpNorm r (d j) :=
      cubeLpNorm_two_noiseOp_le hr1 hr2.le
        (by rw [abs_of_pos hρ0]; dsimp [r]; rw [add_sub_cancel_left, Real.sqrt_sq hρ0.le]) (d j)
    have hsq := (pow_le_pow_left₀ (cubeLpNorm_nonneg 2 _) hbonami 2).trans
      (cubeLpNorm_sq_le_one_two_interp hr1 hr2 (d j))
    have hexp1 : 2 * (2 - r) / r = 2 * θ := by dsimp [r, θ]; ring
    have hexp2 : (r - 1) * (2 / r) = 1 - θ := by dsimp [r, θ]; field_simp; ring
    rw [hexp1, hexp2] at hsq
    refine hsq.trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (cubeExpect_nonneg fun x ↦ sq_nonneg _) _)
    have hpow2 : (coordInf j f ^ 2) ^ θ = (coordInf j f) ^ (2 * θ) := by
      rw [← Real.rpow_natCast (coordInf j f) 2, ← Real.rpow_mul (coordInf_nonneg j f),
        Nat.cast_ofNat]
    rw [hpow2]
    exact Real.rpow_le_rpow (cubeLpNorm_nonneg 1 _) (hd_l1 j) (by positivity)
  rw [hvar_noise, ← h1mθ]
  calc ∑ j : Fin n, cubeLpNorm 2 (noiseOp ρ (d j)) ^ 2
      ≤ ∑ j : Fin n, (coordInf j f ^ 2) ^ θ *
          (cubeExpect (fun x ↦ d j x ^ 2)) ^ (1 - θ) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ ≤ (∑ j : Fin n, coordInf j f ^ 2) ^ θ *
          (∑ j : Fin n, cubeExpect (fun x ↦ d j x ^ 2)) ^ (1 - θ) :=
        sum_rpow_mul_rpow_le Finset.univ hθ0 hθ1 (fun j _ ↦ sq_nonneg _)
          (fun j _ ↦ cubeExpect_nonneg fun x ↦ sq_nonneg _)
    _ = (∑ j : Fin n, coordInf j f ^ 2) ^ θ * (cubeVar f) ^ (1 - θ) := by
        rw [sum_cubeExpect_martingaleDiff_sq f]

end MartingaleHypercontractivity

/-! ### Talagrand's Small-Variance Bound and Eldan–Gross Sensitivity Inequality -/

section EldanGrossProof

private lemma IsBoolValued.cubeLpNorm_one_sub_cubeExpect_eq_cubeVar {ι : Type*} [Fintype ι]
    {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    cubeLpNorm 1 (fun x ↦ f x - cubeExpect f) = cubeVar f := by
  let μ : ℝ := cubeExpect f
  have hμ_abs : |μ| ≤ 1 := (abs_cubeExpect_le f).trans
    ((cubeExpect_mono fun x ↦ by
      rcases isBoolValued_iff.mp hf x with h | h <;> simp [h]).trans_eq (cubeExpect_const 1))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hμ_abs
  have hpt : ∀ x : Ω[ι], |f x - μ| = 1 - μ * f x := fun x ↦ by
    rcases isBoolValued_iff.mp hf x with h | h
    · rw [h, mul_one, abs_of_nonneg (by linarith)]
    · rw [h, mul_neg_one, sub_neg_eq_add, abs_of_nonpos (by linarith)]; ring
  rw [cubeLpNorm_one, hf.cubeVar_eq]
  have hfun : (fun x : Ω[ι] ↦ |f x - μ|) = fun x ↦ 1 - μ * f x := funext hpt
  rw [hfun, cubeExpect_sub, cubeExpect_const, cubeExpect_smul]
  dsimp [μ]; ring

private lemma cubeVar_noiseOp_le_cubeVar_rpow {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {f : Ω[Fin n] → ℝ} (hf : IsBoolValued f) :
    cubeVar (noiseOp ρ f) ≤ (cubeVar f) ^ (1 + (1 - ρ ^ 2) / (1 + ρ ^ 2)) := by
  let u : Ω[Fin n] → ℝ := fun x ↦ f x - cubeExpect f
  let r : ℝ := 1 + ρ ^ 2
  let θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
  have hr1 : 1 < r := by dsimp [r]; nlinarith
  have hr2 : r < 2 := by dsimp [r]; nlinarith
  have hu_l2 : cubeExpect (fun x ↦ u x ^ 2) = cubeVar f := (cubeVar_def f).symm
  have hu_l1 : cubeLpNorm 1 u = cubeVar f := hf.cubeLpNorm_one_sub_cubeExpect_eq_cubeVar
  have hvar_eq : cubeVar (noiseOp ρ f) = cubeLpNorm 2 (noiseOp ρ u) ^ 2 := by
    rw [cubeLpNorm_two_sq, cubeVar_def, cubeExpect_noiseOp]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    have hsub := congr_fun (noiseOp_sub ρ f (fun _ ↦ cubeExpect f)) x
    simp only [noiseOp_const] at hsub
    dsimp [u]; rw [hsub]
  have hbonami : cubeLpNorm 2 (noiseOp ρ u) ≤ cubeLpNorm r u :=
    cubeLpNorm_two_noiseOp_le hr1 hr2.le
      (by rw [abs_of_pos hρ0]; dsimp [r]; rw [add_sub_cancel_left, Real.sqrt_sq hρ0.le]) u
  have hsq := (pow_le_pow_left₀ (cubeLpNorm_nonneg 2 _) hbonami 2).trans
    (cubeLpNorm_sq_le_one_two_interp hr1 hr2 u)
  rw [hvar_eq]
  refine hsq.trans_eq ?_
  rw [hu_l1, hu_l2, ← Real.rpow_add' (cubeVar_nonneg f)]
  · congr 1; dsimp [r]; field_simp; ring
  · have hpos : 0 < 2 * (2 - r) / r + (r - 1) * (2 / r) := by
      have hsum : 2 * (2 - r) / r + (r - 1) * (2 / r) = 2 / r := by field_simp; ring
      rw [hsum]; positivity
    exact hpos.ne'

private lemma exp_neg_half_le_two_thirds : Real.exp (- (1 / 2 : ℝ)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hinv : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (- (1 / 2 : ℝ))]

/-- **Talagrand's Small-Variance Sensitivity Inequality**: for every $n \in \mathbb{N}$ and every
non-constant Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$,
$\frac{4}{3\sqrt{3}}\,\mathrm{Var}_{0, 1}(f)\,\sqrt{\log(e / (4\,\mathrm{Var}_{0, 1}(f)))} \le
\mathbb{E}_x[\sqrt{\mathrm{sens}_f(x)}]$. -/
theorem talagrand_small_boolVar_sensitivity (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hf : 0 < boolVar f) :
    (4 / (3 * Real.sqrt 3)) * boolVar f *
        Real.sqrt (Real.log (Real.exp 1 / (4 * boolVar f))) ≤
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  let g : Ω[Fin n] → ℝ := fun x ↦ σ (f x)
  have hg : IsBoolValued g := isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (f x)
  let V : ℝ := cubeVar g
  have hV_eq : V = 4 * boolVar f := cubeVar_boolSign_comp f
  have hV_pos : 0 < V := by linarith
  have hV_le1 : V ≤ 1 := hg.cubeVar_le_one
  have hsens_eq : ∀ x : Ω[Fin n], pointwiseSensitivity g x = pointwiseSensitivity f x := fun x ↦ by
    rw [pointwiseSensitivity_def, pointwiseSensitivity_def]
    congr 1; ext i
    rw [mem_sensitiveCoords_iff, mem_sensitiveCoords_iff]
    dsimp [g]
    cases hfx : f x <;> cases hfl : f (flipCoord i x) <;>
      simp only [boolSign_false, boolSign_true] <;> norm_num
  let S : ℝ := cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ))
  have hS_nn : 0 ≤ S := cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hS_ge_base : V ≤ Real.sqrt 2 * S := by
    have h0 := IsBoolValued.cubeVar_sub_cubeVar_noiseOp_le (ρ := 0) le_rfl zero_le_one hg
    simp only [noiseOp_zero_param, cubeVar_const, sub_zero, zero_pow two_ne_zero, mul_one,
      hsens_eq] at h0
    exact h0
  suffices hmain : (1 / (3 * Real.sqrt 3)) * V * Real.sqrt (Real.log (Real.exp 1 / V)) ≤ S by
    calc (4 / (3 * Real.sqrt 3)) * boolVar f *
          Real.sqrt (Real.log (Real.exp 1 / (4 * boolVar f)))
        = (1 / (3 * Real.sqrt 3)) * V * Real.sqrt (Real.log (Real.exp 1 / V)) := by
          rw [hV_eq]; ring
      _ ≤ S := hmain
  rcases lt_or_ge (Real.exp (-2)) V with hlarge | hsmall
  · have hlog_lt : Real.log (Real.exp 1 / V) < 3 := by
      rw [Real.log_div (Real.exp_pos 1).ne' hV_pos.ne', Real.log_exp]
      have hlogV : -2 < Real.log V := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlarge
      linarith
    have hsqrt_le : Real.sqrt (Real.log (Real.exp 1 / V)) ≤ Real.sqrt 3 :=
      Real.sqrt_le_sqrt hlog_lt.le
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : Real.sqrt 2 * Real.sqrt 3 ≤ 3 * Real.sqrt 3 :=
      mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 9)).trans_eq hsqrt9)
        (Real.sqrt_nonneg 3)
    have hpos3 : 0 < 3 * Real.sqrt 3 := by positivity
    calc (1 / (3 * Real.sqrt 3)) * V * Real.sqrt (Real.log (Real.exp 1 / V))
        ≤ (1 / (3 * Real.sqrt 3)) * (Real.sqrt 2 * S) * Real.sqrt 3 := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hS_ge_base (by positivity))
            hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 3 / (3 * Real.sqrt 3)) * S := by ring
      _ ≤ 1 * S := mul_le_mul_of_nonneg_right ((div_le_one hpos3).mpr h3)
          (cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _)
      _ = S := one_mul S
  · let L : ℝ := -Real.log V
    have hL_ge2 : 2 ≤ L := by
      have hlogV : Real.log V ≤ -2 := by
        simpa only [Real.log_exp] using Real.log_le_log hV_pos hsmall
      dsimp [L]; linarith
    have hL_pos : 0 < L := by linarith
    let ε : ℝ := 1 / L
    have hε_pos : 0 < ε := by positivity
    have hε_le_half : ε ≤ 1 / 2 := by
      dsimp [ε]; exact one_div_le_one_div_of_le zero_lt_two hL_ge2
    let ρ : ℝ := Real.sqrt (1 - ε)
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
    have hρ2 : ρ ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
    have hρ1 : ρ < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    let θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
    have hθ_ge : 1 / (2 * L) ≤ θ := by
      dsimp [θ]; rw [hρ2, sub_sub_cancel]
      have hden : 1 + (1 - ε) ≤ 2 := by linarith
      calc 1 / (2 * L) = ε / 2 := by dsimp [ε]; ring
        _ ≤ ε / (1 + (1 - ε)) := div_le_div_of_nonneg_left hε_pos.le (by linarith) hden
    have hVθ_le : V ^ θ ≤ 2 / 3 := by
      rw [Real.rpow_def_of_pos hV_pos]
      have hexp_arg : Real.log V * θ ≤ -(1 / 2 : ℝ) := by
        have h1 : 1 / 2 ≤ θ * L := by
          calc (1 / 2 : ℝ) = (1 / (2 * L)) * L := by field_simp [hL_pos.ne']
            _ ≤ θ * L := mul_le_mul_of_nonneg_right hθ_ge hL_pos.le
        dsimp [L] at h1; linarith
      exact (Real.exp_le_exp.mpr hexp_arg).trans exp_neg_half_le_two_thirds
    have hvar_t : cubeVar (noiseOp ρ g) ≤ (2 / 3) * V := by
      have h1 := cubeVar_noiseOp_le_cubeVar_rpow hρ0 hρ1 hg
      rw [Real.rpow_add hV_pos, Real.rpow_one] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hVθ_le hV_pos.le).trans_eq (mul_comm _ _))
    have hdecay := IsBoolValued.cubeVar_sub_cubeVar_noiseOp_le hρ0.le hρ1.le hg
    simp only [hsens_eq] at hdecay
    have h1mρ2 : 1 - ρ ^ 2 = ε := by rw [hρ2]; ring
    rw [h1mρ2] at hdecay
    have hthird : (1 / 3 : ℝ) * V ≤ Real.sqrt (2 / L) * S := by
      rw [show 2 * ε = 2 / L by dsimp [ε]; ring] at hdecay
      linarith
    have hlog_le : Real.log (Real.exp 1 / V) ≤ (3 / 2) * L := by
      rw [Real.log_div (Real.exp_pos 1).ne' hV_pos.ne', Real.log_exp]
      dsimp [L]; linarith
    have hsqrt_log : Real.sqrt (Real.log (Real.exp 1 / V)) ≤ Real.sqrt (3 / 2) * Real.sqrt L :=
      (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_mul (by norm_num) L)
    have hprod_sqrt : Real.sqrt (2 / L) * Real.sqrt (3 / 2) * Real.sqrt L = Real.sqrt 3 := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 / 2),
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / L)]
      congr 1; field_simp [hL_pos.ne']
    have hS_nn : 0 ≤ S := cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
    calc (1 / (3 * Real.sqrt 3)) * V * Real.sqrt (Real.log (Real.exp 1 / V))
        ≤ (1 / (3 * Real.sqrt 3)) * V * (Real.sqrt (3 / 2) * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
      _ = (1 / Real.sqrt 3) * ((1 / 3) * V) * (Real.sqrt (3 / 2) * Real.sqrt L) := by ring
      _ ≤ (1 / Real.sqrt 3) * (Real.sqrt (2 / L) * S) * (Real.sqrt (3 / 2) * Real.sqrt L) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hthird (by positivity)) (by positivity)
      _ = ((Real.sqrt (2 / L) * Real.sqrt (3 / 2) * Real.sqrt L) / Real.sqrt 3) * S := by ring
      _ = S := by rw [hprod_sqrt, div_self (by positivity), one_mul]

/-- **Quantitative Eldan–Gross Sensitivity–Influence Inequality**: for every $n \in \mathbb{N}$ and
every non-constant Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$,
$\frac{1}{4}\,\mathrm{Var}_{0, 1}(f)\,\sqrt{\log(2 + e / \sum_i \mathrm{Inf}_i(f)^2)} \le
\mathbb{E}_x[\sqrt{\mathrm{sens}_f(x)}]$. -/
theorem one_fourth_eldan_gross_sensitivity (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hf : 0 < boolVar f) :
    (1 / 4 : ℝ) * (boolVar f *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2))) ≤
      cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  let g : Ω[Fin n] → ℝ := fun x ↦ σ (f x)
  have hg : IsBoolValued g := isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (f x)
  let V : ℝ := cubeVar g
  have hV_eq : V = 4 * boolVar f := cubeVar_boolSign_comp f
  have hV_pos : 0 < V := by linarith
  have hV_le1 : V ≤ 1 := hg.cubeVar_le_one
  let W : ℝ := ∑ i : Fin n, boolCoordInf i f ^ 2
  have hW_pos : 0 < W := boolVar_pos_iff_sum_boolCoordInf_sq_pos.mp hf
  have hW_eq : W = ∑ i : Fin n, coordInf i g ^ 2 := rfl
  have hsens_eq : ∀ x : Ω[Fin n], pointwiseSensitivity g x = pointwiseSensitivity f x := fun x ↦ by
    rw [pointwiseSensitivity_def, pointwiseSensitivity_def]
    congr 1; ext i
    rw [mem_sensitiveCoords_iff, mem_sensitiveCoords_iff]
    dsimp [g]
    cases hfx : f x <;> cases hfl : f (flipCoord i x) <;>
      simp only [boolSign_false, boolSign_true] <;> norm_num
  let S : ℝ := cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ))
  have hS_nn : 0 ≤ S := cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
  suffices hmain : (1 / 16 : ℝ) * V * Real.sqrt (Real.log (2 + Real.exp 1 / W)) ≤ S by
    calc (1 / 4 : ℝ) * (boolVar f * Real.sqrt (Real.log (2 + Real.exp 1 / W)))
        = (1 / 16 : ℝ) * V * Real.sqrt (Real.log (2 + Real.exp 1 / W)) := by rw [hV_eq]; ring
      _ ≤ S := hmain
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have he_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have he1_eq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  rcases le_or_gt (Real.exp (-6)) W with hW_large | hW_small
  · have hdiv_le : Real.exp 1 / W ≤ Real.exp 7 := by
      calc Real.exp 1 / W ≤ Real.exp 1 / Real.exp (-6) :=
            div_le_div_of_nonneg_left (Real.exp_pos 1).le (Real.exp_pos _) hW_large
        _ = Real.exp 7 := by rw [← Real.exp_sub]; norm_num
    have he7_gt2 : (2 : ℝ) < Real.exp 7 * (Real.exp 1 - 1) := by
      have he7 : (1 : ℝ) ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
      have he1 : (2 : ℝ) ≤ Real.exp 1 := he_gt2.le
      have he7_big : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
      nlinarith
    have harg_le : 2 + Real.exp 1 / W ≤ Real.exp 8 := by
      have h8 : Real.exp 8 = Real.exp 7 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      linarith
    have hlog_le : Real.log (2 + Real.exp 1 / W) ≤ 8 := by
      simpa only [Real.log_exp] using Real.log_le_log (by positivity) harg_le
    have hbase : V ≤ Real.sqrt 2 * S := by
      have h0 := IsBoolValued.cubeVar_sub_cubeVar_noiseOp_le (ρ := 0) le_rfl zero_le_one hg
      simp only [noiseOp_zero_param, cubeVar_const, sub_zero, zero_pow two_ne_zero, mul_one,
        hsens_eq] at h0
      exact h0
    have hsqrt16 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
      rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 8 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc (1 / 16 : ℝ) * V * Real.sqrt (Real.log (2 + Real.exp 1 / W))
        ≤ (1 / 16 : ℝ) * (Real.sqrt 2 * S) * Real.sqrt 8 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbase (by norm_num))
            (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg _) (by positivity)
      _ = ((Real.sqrt 2 * Real.sqrt 8) / 16) * S := by ring
      _ = (1 / 4 : ℝ) * S := by rw [hsqrt16]; ring
      _ ≤ S := by linarith
  · let LW : ℝ := -Real.log W
    have hLW_gt6 : 6 < LW := by
      have hlogW : Real.log W < -6 := by
        simpa only [Real.log_exp] using Real.log_lt_log hW_pos hW_small
      dsimp [LW]; linarith
    have hW_lt1 : W < 1 := hW_small.trans_le (Real.exp_le_one_iff.mpr (by norm_num))
    have harg_lt_e2 : 2 + Real.exp 1 / W ≤ Real.exp 2 / W := by
      rw [show (2 : ℝ) + Real.exp 1 / W = (2 * W + Real.exp 1) / W by field_simp [hW_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ hW_pos.le
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [he_gt2]
    have hlog_bound : Real.log (2 + Real.exp 1 / W) ≤ (4 / 3) * LW := by
      have h1 : Real.log (2 + Real.exp 1 / W) ≤ 2 + LW := by
        have hle := Real.log_le_log (by positivity) harg_lt_e2
        rw [Real.log_div (Real.exp_pos 2).ne' hW_pos.ne', Real.log_exp] at hle
        dsimp [LW]; linarith
      linarith
    rcases le_or_gt V (Real.sqrt W) with hV_small | hV_big
    · have htal := talagrand_small_boolVar_sensitivity n f hf
      have htal_V : (1 / (3 * Real.sqrt 3)) * V * Real.sqrt (Real.log (Real.exp 1 / V)) ≤ S := by
        simpa only [hV_eq, show (4 / (3 * Real.sqrt 3)) * boolVar f =
          (1 / (3 * Real.sqrt 3)) * (4 * boolVar f) by ring] using htal
      have hlog_V : (1 / 3) * Real.log (2 + Real.exp 1 / W) ≤ Real.log (Real.exp 1 / V) := by
        rw [Real.log_div (Real.exp_pos 1).ne' hV_pos.ne', Real.log_exp]
        have hlogV : Real.log V ≤ -(1 / 2) * LW := by
          have h := Real.log_le_log hV_pos hV_small
          rw [Real.log_sqrt hW_pos.le] at h
          dsimp [LW]; linarith
        linarith
      have hsqrt_V : (1 / Real.sqrt 3) * Real.sqrt (Real.log (2 + Real.exp 1 / W)) ≤
          Real.sqrt (Real.log (Real.exp 1 / V)) := by
        have h1 := Real.sqrt_le_sqrt hlog_V
        rwa [Real.sqrt_mul (by norm_num), Real.sqrt_div one_pos.le, Real.sqrt_one] at h1
      have h1_9 : (1 / 16 : ℝ) ≤ (1 / (3 * Real.sqrt 3)) * (1 / Real.sqrt 3) := by
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        rw [one_div_mul_one_div, mul_assoc, hsq3]; norm_num
      calc (1 / 16 : ℝ) * V * Real.sqrt (Real.log (2 + Real.exp 1 / W))
          ≤ ((1 / (3 * Real.sqrt 3)) * (1 / Real.sqrt 3)) * V *
              Real.sqrt (Real.log (2 + Real.exp 1 / W)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_9 hV_pos.le)
              (Real.sqrt_nonneg _)
        _ = (1 / (3 * Real.sqrt 3)) * V *
              ((1 / Real.sqrt 3) * Real.sqrt (Real.log (2 + Real.exp 1 / W))) := by ring
        _ ≤ (1 / (3 * Real.sqrt 3)) * V * Real.sqrt (Real.log (Real.exp 1 / V)) :=
            mul_le_mul_of_nonneg_left hsqrt_V (by positivity)
        _ ≤ S := htal_V
    · let L : ℝ := Real.log (V / W)
      have hL_gt : (1 / 2) * LW < L := by
        dsimp [L]
        rw [Real.log_div hV_pos.ne' hW_pos.ne']
        have hlogV : -(1 / 2) * LW < Real.log V := by
          have h := Real.log_lt_log (Real.sqrt_pos.mpr hW_pos) hV_big
          rw [Real.log_sqrt hW_pos.le] at h
          dsimp [LW]; linarith
        dsimp [LW] at hlogV ⊢; linarith
      have hL_gt3 : 3 < L := by linarith
      have hL_pos : 0 < L := by linarith
      let ε : ℝ := 1 / L
      have hε_pos : 0 < ε := by positivity
      let ρ : ℝ := Real.sqrt (1 - ε)
      have h1mε : 2 / 3 < 1 - ε := by
        have hε_lt : ε < 1 / 3 := by
          dsimp [ε]; exact one_div_lt_one_div_of_lt (by norm_num) hL_gt3
        linarith
      have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
      have hρ2 : ρ ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
      have hρ1 : ρ < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      let θ : ℝ := (1 - ρ ^ 2) / (1 + ρ ^ 2)
      have hθ0 : 0 < θ := div_pos (by rw [hρ2]; linarith) (by positivity)
      have hθ_ge : 1 / (2 * L) ≤ θ := by
        dsimp [θ]; rw [hρ2, sub_sub_cancel]
        have hden : 1 + (1 - ε) ≤ 2 := by linarith
        calc 1 / (2 * L) = ε / 2 := by dsimp [ε]; ring
          _ ≤ ε / (1 + (1 - ε)) := div_le_div_of_nonneg_left hε_pos.le (by linarith) hden
      have hmart := cubeVar_noiseOp_le_sum_coordInf_sq_rpow hρ0 hρ1 hg
      rw [← hW_eq] at hmart
      have hWV_eq : W ^ θ * V ^ (2 * ρ ^ 2 / (1 + ρ ^ 2)) = V * (W / V) ^ θ := by
        have h1mθ : 2 * ρ ^ 2 / (1 + ρ ^ 2) = 1 - θ := by dsimp [θ]; field_simp; ring
        rw [h1mθ, Real.div_rpow hW_pos.le hV_pos.le, Real.rpow_sub hV_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hV_pos θ).ne']
      have hWV_le : (W / V) ^ θ ≤ 2 / 3 := by
        rw [Real.rpow_def_of_pos (div_pos hW_pos hV_pos)]
        have hexp_arg : Real.log (W / V) * θ ≤ -(1 / 2 : ℝ) := by
          have hlog_neg : Real.log (W / V) = -L := by
            dsimp [L]; rw [Real.log_div hW_pos.ne' hV_pos.ne', Real.log_div hV_pos.ne' hW_pos.ne']
            ring
          have h1 : 1 / 2 ≤ θ * L := by
            calc (1 / 2 : ℝ) = (1 / (2 * L)) * L := by field_simp [hL_pos.ne']
              _ ≤ θ * L := mul_le_mul_of_nonneg_right hθ_ge hL_pos.le
          rw [hlog_neg]; linarith
        exact (Real.exp_le_exp.mpr hexp_arg).trans exp_neg_half_le_two_thirds
      have hvar_t : cubeVar (noiseOp ρ g) ≤ (2 / 3) * V := by
        rw [hWV_eq] at hmart
        exact hmart.trans ((mul_le_mul_of_nonneg_left hWV_le hV_pos.le).trans_eq (mul_comm _ _))
      have hdecay := IsBoolValued.cubeVar_sub_cubeVar_noiseOp_le hρ0.le hρ1.le hg
      simp only [hsens_eq, show 1 - ρ ^ 2 = ε by rw [hρ2]; ring,
        show 2 * ε = 2 / L by dsimp [ε]; ring] at hdecay
      have hthird : (1 / 3 : ℝ) * V ≤ Real.sqrt (2 / L) * S := by linarith
      have hlog_3L : Real.log (2 + Real.exp 1 / W) ≤ 3 * L := by linarith
      have hsqrt_log : Real.sqrt (Real.log (2 + Real.exp 1 / W)) ≤ Real.sqrt 3 * Real.sqrt L :=
        (Real.sqrt_le_sqrt hlog_3L).trans_eq (Real.sqrt_mul (by norm_num) L)
      have hprod_sqrt : Real.sqrt (2 / L) * Real.sqrt 3 * Real.sqrt L = Real.sqrt 6 := by
        rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / L)]
        congr 1; field_simp [hL_pos.ne']; norm_num
      have hsqrt9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h6_le : Real.sqrt 6 ≤ 3 :=
        (Real.sqrt_le_sqrt (by norm_num : (6 : ℝ) ≤ 9)).trans_eq hsqrt9
      have h1_16 : (1 / 16 : ℝ) ≤ 1 / (3 * Real.sqrt 6) := by
        rw [one_div_le_one_div (by norm_num) (by positivity)]; linarith
      calc (1 / 16 : ℝ) * V * Real.sqrt (Real.log (2 + Real.exp 1 / W))
          ≤ (1 / (3 * Real.sqrt 6)) * V * (Real.sqrt 3 * Real.sqrt L) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1_16 hV_pos.le) hsqrt_log
              (Real.sqrt_nonneg _) (by positivity)
        _ = (1 / Real.sqrt 6) * ((1 / 3) * V) * (Real.sqrt 3 * Real.sqrt L) := by ring
        _ ≤ (1 / Real.sqrt 6) * (Real.sqrt (2 / L) * S) * (Real.sqrt 3 * Real.sqrt L) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hthird (by positivity)) (by positivity)
        _ = ((Real.sqrt (2 / L) * Real.sqrt 3 * Real.sqrt L) / Real.sqrt 6) * S := by ring
        _ = S := by rw [hprod_sqrt, div_self (by positivity), one_mul]

end EldanGrossProof

end BooleanFunction

end
