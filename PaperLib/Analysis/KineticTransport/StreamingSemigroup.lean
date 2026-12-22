/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Kinetic Free-Streaming Semigroup, KT-Admissibility, and Weighted Strichartz Transfer

Reusable foundations under standard Lean axioms for the kinetic free-transport equation
$(\partial_t + v \cdot \nabla_x) u = F$ on $\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d$:
free-streaming propagator $U(t)$, measure-preserving phase-space shear, $L^a$ isometry, $L^2$
duality, strong $L^a$ continuity, Japanese-bracket velocity-weight commutation with $U(t)$ and
retarded Duhamel integration $W(t)$, Castella--Perthame / Ovcharov / BBGL KT-admissibility,
`ℝ≥0∞`-valued mixed $L^q_t L^r_x L^p_v$ norms, weighted Strichartz transfer, and admissibility
witnesses.

## Main declarations

- Free streaming: `KineticTransport.kineticStream`, `KineticTransport.kineticStream_def`,
  `KineticTransport.kineticStream_apply`, `KineticTransport.kineticStream_zero`,
  `KineticTransport.kineticStream_add`, `KineticTransport.kineticStream_comp_neg`,
  `KineticTransport.kineticStreamEquiv`, `KineticTransport.measurePreserving_kineticStream`,
  `KineticTransport.eLpNorm_kineticStream`, `KineticTransport.memLp_kineticStream_iff`,
  `KineticTransport.integral_kineticStream_mul_eq`,
  `KineticTransport.tendsto_eLpNorm_kineticStream_sub`.
- Weights & Duhamel: `KineticTransport.velWeightMul`, `KineticTransport.velWeightMul_def`,
  `KineticTransport.velWeightMul_apply`, `KineticTransport.velWeightMul_zero`,
  `KineticTransport.velWeightMul_add`, `KineticTransport.velWeightMul_kineticStream`,
  `KineticTransport.velWeightMul_kineticStream_neg`, `KineticTransport.kineticDuhamel`,
  `KineticTransport.kineticDuhamel_def`, `KineticTransport.kineticDuhamel_apply`,
  `KineticTransport.velWeightMul_kineticDuhamel`.
- KT-admissibility & Strichartz: `KineticTransport.kineticHM`, `KineticTransport.kineticPStar`,
  `KineticTransport.kineticRStar`, `KineticTransport.IsKtAdmissible`,
  `KineticTransport.IsKtEndpoint`, `KineticTransport.lpNormENN`,
  `KineticTransport.mixedSpacetimeELpNorm`, `KineticTransport.mixedSpacetimeELpNorm_const_smul`,
  `KineticTransport.mixedSpacetimeELpNorm_mono_set`,
  `KineticTransport.mixedSpacetimeELpNorm_velWeightMul`,
  `KineticTransport.SatisfiesKineticStrichartz`,
  `KineticTransport.SatisfiesKineticStrichartz.weighted_homogeneous`,
  `KineticTransport.SatisfiesKineticStrichartz.weighted_inhomogeneous`,
  `KineticTransport.SatisfiesKineticStrichartz.weighted_mild`,
  `KineticTransport.satisfiesKineticStrichartz_iff_weighted`,
  `KineticTransport.isKtAdmissible_three_dim_witness_zero`,
  `KineticTransport.isKtAdmissible_three_dim_witness_small`,
  `KineticTransport.not_isKtAdmissible_three_dim_witness_large`,
  `KineticTransport.satisfiesKineticStrichartz_top_one`,
  `KineticTransport.not_satisfiesKineticStrichartz_one_Ici`.

## References

* Ling-Bing He, Jin-Cheng Jiang, Hung-Wen Kuo, Meng-Hao Liang, *The $L^p$ estimate for the gain
  term of the Boltzmann collision operator and its application*, arXiv:2404.05517 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace KineticTransport

/-! ### 1. Free-streaming propagator, shear isometry, duality, and strong continuity -/

section FreeStreaming

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The kinetic free-streaming propagator $(U(t) f)(x, v) = f(x - t v, v)$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
def kineticStream (t : ℝ) (f : E × E → ℝ) (p : E × E) : ℝ := f (p.1 - t • p.2, p.2)

theorem kineticStream_def (t : ℝ) (f : E × E → ℝ) (p : E × E) :
    kineticStream t f p = f (p.1 - t • p.2, p.2) := rfl

@[simp, grind =]
theorem kineticStream_apply (t : ℝ) (f : E × E → ℝ) (p : E × E) :
    kineticStream t f p = f (p.1 - t • p.2, p.2) := rfl

@[simp, grind =]
theorem kineticStream_zero (f : E × E → ℝ) : kineticStream 0 f = f := by ext ⟨x, v⟩; simp

/-- Group law $U(s) (U(t) f) = U(s + t) f$ for the kinetic free-streaming propagator. -/
theorem kineticStream_add (s t : ℝ) (f : E × E → ℝ) :
    kineticStream s (kineticStream t f) = kineticStream (s + t) f := by
  ext ⟨x, v⟩; simp only [kineticStream_apply, sub_sub, ← add_smul]

@[simp, grind =]
theorem kineticStream_comp_neg (t : ℝ) (f : E × E → ℝ) :
    kineticStream (-t) (kineticStream t f) = f := by
  rw [kineticStream_add, neg_add_cancel, kineticStream_zero]

@[simp, grind =]
theorem kineticStream_neg_comp (t : ℝ) (f : E × E → ℝ) :
    kineticStream t (kineticStream (-t) f) = f := by
  rw [kineticStream_add, add_neg_cancel, kineticStream_zero]

@[simp]
theorem kineticStream_smul (t c : ℝ) (f : E × E → ℝ) :
    kineticStream t (fun p ↦ c * f p) = fun p ↦ c * kineticStream t f p := rfl

@[simp]
theorem kineticStream_fun_add (t : ℝ) (f g : E × E → ℝ) :
    kineticStream t (fun p ↦ f p + g p) =
      fun p ↦ kineticStream t f p + kineticStream t g p := rfl

/-- The phase-space free-streaming shear $(x, v) \mapsto (x - t v, v)$ as a measurable
equivalence. -/
def kineticStreamEquiv (t : ℝ) : (E × E) ≃ᵐ (E × E) where
  toFun p := (p.1 - t • p.2, p.2)
  invFun p := (p.1 + t • p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := Measurable.prodMk (measurable_fst.sub (measurable_snd.const_smul t))
    measurable_snd
  measurable_invFun := Measurable.prodMk (measurable_fst.add (measurable_snd.const_smul t))
    measurable_snd

theorem kineticStreamEquiv_def (t : ℝ) (p : E × E) :
    kineticStreamEquiv t p = (p.1 - t • p.2, p.2) := rfl

@[simp, grind =]
theorem kineticStreamEquiv_apply (t : ℝ) (p : E × E) :
    kineticStreamEquiv t p = (p.1 - t • p.2, p.2) := rfl

@[simp, grind =]
theorem kineticStreamEquiv_symm_apply (t : ℝ) (p : E × E) :
    (kineticStreamEquiv t).symm p = (p.1 + t • p.2, p.2) := rfl

@[simp, grind =]
theorem kineticStreamEquiv_symm (t : ℝ) :
    (kineticStreamEquiv (d := d) t).symm = kineticStreamEquiv (-t) := by
  ext ⟨x, v⟩ <;> simp [sub_eq_add_neg, neg_smul]

/-- The kinetic shear map $(x, v) \mapsto (x - t v, v)$ preserves product Lebesgue measure. -/
theorem measurePreserving_kineticStream (t : ℝ) :
    MeasurePreserving (kineticStreamEquiv (d := d) t) volume volume := by
  have hswap : MeasurePreserving (@Prod.swap E E) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hskew : MeasurePreserving (fun q : E × E ↦ (q.1, q.2 - t • q.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure E)).skew_product (by fun_prop)
      (Eventually.of_forall fun v ↦ (measurePreserving_sub_right volume (t • v)).map_eq)
  exact hswap.comp (hskew.comp hswap)

/-- Exact $L^a(\mathbb{R}^d \times \mathbb{R}^d)$ isometry of `kineticStream` for
$0 \le a \le \infty$. -/
theorem eLpNorm_kineticStream (t : ℝ) (a : ℝ≥0∞) (f : E × E → ℝ) :
    eLpNorm (kineticStream t f) a volume = eLpNorm f a volume := by
  have hcomp : kineticStream t f = f ∘ kineticStreamEquiv t := rfl
  rw [hcomp, ← (kineticStreamEquiv t).measurableEmbedding.eLpNorm_map_measure,
    (measurePreserving_kineticStream t).map_eq]

@[simp]
theorem memLp_kineticStream_iff (t : ℝ) (a : ℝ≥0∞) (f : E × E → ℝ) :
    MemLp (kineticStream t f) a volume ↔ MemLp f a volume := by
  have hcomp : kineticStream t f = f ∘ kineticStreamEquiv t := rfl
  have hinv : f = (kineticStream t f) ∘ (kineticStreamEquiv t).symm := by
    ext ⟨x, v⟩; simp [kineticStream_apply]
  have hmp_symm : MeasurePreserving (kineticStreamEquiv (d := d) t).symm volume volume := by
    rw [kineticStreamEquiv_symm]; exact measurePreserving_kineticStream (-t)
  exact ⟨fun hf ↦ hinv ▸ hf.comp_measurePreserving hmp_symm,
    fun hf ↦ hcomp ▸ hf.comp_measurePreserving (measurePreserving_kineticStream t)⟩

/-- $L^2$ adjoint duality $U(t)^* = U(-t)$ on phase space. -/
theorem integral_kineticStream_mul_eq (t : ℝ) (f g : E × E → ℝ) :
    ∫ p : E × E, kineticStream t f p * g p = ∫ p : E × E, f p * kineticStream (-t) g p := by
  have hmp := measurePreserving_kineticStream (d := d) (-t)
  rw [← hmp.integral_comp' (f := kineticStreamEquiv (-t))
    (g := fun p ↦ kineticStream t f p * g p)]
  congr 1; ext ⟨x, v⟩
  simp [kineticStream_apply, kineticStreamEquiv_apply, sub_eq_add_neg, neg_smul]

/-- Strong continuity of $U(t)$ in $L^a(\mathbb{R}^d \times \mathbb{R}^d)$ for
$1 \le a < \infty$. -/
theorem tendsto_eLpNorm_kineticStream_sub {a : ℝ≥0∞} (ha1 : 1 ≤ a) (haTop : a ≠ ∞)
    {f : E × E → ℝ} (hf : MemLp f a volume) (t₀ : ℝ) :
    Tendsto
      (fun t : ℝ ↦ eLpNorm (fun p ↦ kineticStream t f p - kineticStream t₀ f p) a volume)
      (𝓝 t₀) (𝓝 0) := by
  have hFact : Fact (1 ≤ a) := ⟨ha1⟩
  let Φ : ℝ → C(E × E, E × E) := fun t ↦
    ⟨fun p : E × E ↦ (p.1 - t • p.2, p.2), by fun_prop⟩
  have hΦ_cont : Continuous Φ := ContinuousMap.continuous_of_continuous_uncurry Φ <| by
    change Continuous (fun q : ℝ × (E × E) ↦ (q.2.1 - q.1 • q.2.2, q.2.2)); fun_prop
  have hmp : ∀ t : ℝ, MeasurePreserving (Φ t) volume volume := fun t ↦
    measurePreserving_kineticStream t
  have htend_lp : Tendsto (fun t : ℝ ↦ Lp.compMeasurePreserving (Φ t) (hmp t) (hf.toLp f))
      (𝓝 t₀) (𝓝 (Lp.compMeasurePreserving (Φ t₀) (hmp t₀) (hf.toLp f))) :=
    (continuous_const.compMeasurePreservingLp hΦ_cont hmp haTop).tendsto t₀
  have hcoe (t : ℝ) :
      (Lp.compMeasurePreserving (Φ t) (hmp t) (hf.toLp f) : E × E → ℝ) =ᵐ[volume]
        kineticStream t f :=
    (Lp.coeFn_compMeasurePreserving (hf.toLp f) (hmp t)).trans
      ((hmp t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  refine (tendsto_iff_edist_tendsto_0.mp htend_lp).congr fun t ↦ ?_
  rw [Lp.edist_def]; refine eLpNorm_congr_ae ?_
  filter_upwards [hcoe t, hcoe t₀] with p hpt hpt₀
  change (Lp.compMeasurePreserving (Φ t) (hmp t) (hf.toLp f) : E × E → ℝ) p -
      (Lp.compMeasurePreserving (Φ t₀) (hmp t₀) (hf.toLp f) : E × E → ℝ) p =
    kineticStream t f p - kineticStream t₀ f p
  rw [hpt, hpt₀]

end FreeStreaming

/-! ### 2. Velocity-weight multiplication, Duhamel operator, and exact commutation -/

section WeightAndDuhamel

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Pointwise multiplication by $\langle v \rangle^\ell = (1 + \|v\|^2)^{\ell / 2}$. -/
def velWeightMul (ℓ : ℝ) (f : E × E → ℝ) (p : E × E) : ℝ :=
  (1 + ‖p.2‖ ^ 2) ^ (ℓ / 2) * f p

theorem velWeightMul_def (ℓ : ℝ) (f : E × E → ℝ) (p : E × E) :
    velWeightMul ℓ f p = (1 + ‖p.2‖ ^ 2) ^ (ℓ / 2) * f p := rfl

@[simp, grind =]
theorem velWeightMul_apply (ℓ : ℝ) (f : E × E → ℝ) (p : E × E) :
    velWeightMul ℓ f p = (1 + ‖p.2‖ ^ 2) ^ (ℓ / 2) * f p := rfl

@[simp, grind =]
theorem velWeightMul_zero (f : E × E → ℝ) : velWeightMul 0 f = f := by ext p; simp

/-- Composition of velocity weights adds exponents. -/
theorem velWeightMul_add (ℓ₁ ℓ₂ : ℝ) (f : E × E → ℝ) :
    velWeightMul ℓ₁ (velWeightMul ℓ₂ f) = velWeightMul (ℓ₁ + ℓ₂) f := by
  ext p; have hpos : (0 : ℝ) < 1 + ‖p.2‖ ^ 2 := by positivity
  simp only [velWeightMul_apply, ← mul_assoc, ← Real.rpow_add hpos]; congr 2; ring

@[simp, grind =]
theorem velWeightMul_neg_comp (ℓ : ℝ) (f : E × E → ℝ) :
    velWeightMul (-ℓ) (velWeightMul ℓ f) = f := by
  rw [velWeightMul_add, neg_add_cancel, velWeightMul_zero]

@[simp, grind =]
theorem velWeightMul_comp_neg (ℓ : ℝ) (f : E × E → ℝ) :
    velWeightMul ℓ (velWeightMul (-ℓ) f) = f := by
  rw [velWeightMul_add, add_neg_cancel, velWeightMul_zero]

/-- Exact commutation $\langle v \rangle^\ell U(t) f = U(t) (\langle v \rangle^\ell f)$. -/
theorem velWeightMul_kineticStream (ℓ t : ℝ) (f : E × E → ℝ) :
    velWeightMul ℓ (kineticStream t f) = kineticStream t (velWeightMul ℓ f) := rfl

/-- Exact commutation with backward free streaming $U(-t)$. -/
theorem velWeightMul_kineticStream_neg (ℓ t : ℝ) (f : E × E → ℝ) :
    velWeightMul ℓ (kineticStream (-t) f) = kineticStream (-t) (velWeightMul ℓ f) := rfl

@[simp]
theorem velWeightMul_fun_add (ℓ : ℝ) (f g : E × E → ℝ) :
    velWeightMul ℓ (fun p ↦ f p + g p) =
      fun p ↦ velWeightMul ℓ f p + velWeightMul ℓ g p := by ext p; simp [mul_add]

/-- Retarded kinetic Duhamel operator $(W(t) F)(x, v) = \int_{[0, t]} (U(t - s) F(s))(x, v)\,ds$. -/
def kineticDuhamel (F : ℝ → E × E → ℝ) (t : ℝ) (p : E × E) : ℝ :=
  ∫ s in Set.Icc 0 t, kineticStream (t - s) (F s) p

theorem kineticDuhamel_def (F : ℝ → E × E → ℝ) (t : ℝ) (p : E × E) :
    kineticDuhamel F t p = ∫ s in Set.Icc 0 t, kineticStream (t - s) (F s) p := rfl

@[simp, grind =]
theorem kineticDuhamel_apply (F : ℝ → E × E → ℝ) (t : ℝ) (p : E × E) :
    kineticDuhamel F t p = ∫ s in Set.Icc 0 t, kineticStream (t - s) (F s) p := rfl

@[simp]
theorem kineticDuhamel_zero (t : ℝ) :
    kineticDuhamel (d := d) (fun _ _ ↦ 0) t = fun _ ↦ 0 := by ext p; simp

/-- Exact commutation $\langle v \rangle^\ell W(t) F = W(t) (\langle v \rangle^\ell F)$. -/
theorem velWeightMul_kineticDuhamel (ℓ : ℝ) (F : ℝ → E × E → ℝ) (t : ℝ) :
    velWeightMul ℓ (kineticDuhamel F t) =
      kineticDuhamel (fun s ↦ velWeightMul ℓ (F s)) t := by
  ext p; simp only [velWeightMul_apply, kineticDuhamel_apply, ← integral_const_mul]; rfl

end WeightAndDuhamel

/-! ### 3. KT-admissibility, mixed $L^q_t L^r_x L^p_v$ norm, and weighted Strichartz transfer -/

section StrichartzFramework

/-- Harmonic mean $\mathrm{HM}(p, r) = 2 / (p^{-1} + r^{-1})$ in `ℝ≥0∞`. -/
def kineticHM (p r : ℝ≥0∞) : ℝ≥0∞ := 2 / (p⁻¹ + r⁻¹)

theorem kineticHM_def (p r : ℝ≥0∞) : kineticHM p r = 2 / (p⁻¹ + r⁻¹) := rfl

theorem kineticHM_comm (p r : ℝ≥0∞) : kineticHM p r = kineticHM r p := by
  rw [kineticHM_def, kineticHM_def, add_comm]

@[simp, grind =]
theorem kineticHM_self (a : ℝ≥0∞) : kineticHM a a = a := by
  rw [kineticHM_def, ← two_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), inv_inv,
    mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- Exact lower bound $p^*(a)$ for the velocity exponent in KT-admissibility (`d = 0 ↦ 1`). -/
def kineticPStar (d : ℕ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  if d = 0 then 1
  else if ((d : ℝ≥0∞) + 1) / d ≤ a then (d : ℝ≥0∞) * a / (d + 1)
  else 1

theorem kineticPStar_def (d : ℕ) (a : ℝ≥0∞) :
    kineticPStar d a = if d = 0 then 1
      else if ((d : ℝ≥0∞) + 1) / d ≤ a then (d : ℝ≥0∞) * a / (d + 1)
      else 1 := rfl

theorem kineticPStar_of_ge {d : ℕ} (hd : 1 ≤ d) {a : ℝ≥0∞}
    (ha : ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞) ≤ a) :
    kineticPStar d a = (d : ℝ≥0∞) * a / ((d : ℝ≥0∞) + 1) := by
  have hd0 : d ≠ 0 := by omega
  simp [kineticPStar_def, hd0, ha]

theorem kineticPStar_of_lt {d : ℕ} {a : ℝ≥0∞}
    (ha : a < ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞)) : kineticPStar d a = 1 := by
  rw [kineticPStar_def]; split_ifs with hd0 hge
  · rfl
  · exact absurd (hge.trans_lt ha) (lt_irrefl _)
  · rfl

/-- Exact upper bound $r^*(a)$ for the spatial exponent in KT-admissibility (`d = 0 ↦ ∞`). -/
def kineticRStar (d : ℕ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  if d = 0 then ∞
  else if ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞) ≤ a then
    if d = 1 then ∞ else (d : ℝ≥0∞) * a / ((d : ℝ≥0∞) - 1)
  else a / (2 - a)

theorem kineticRStar_def (d : ℕ) (a : ℝ≥0∞) :
    kineticRStar d a = if d = 0 then ∞
      else if ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞) ≤ a then
        if d = 1 then ∞ else (d : ℝ≥0∞) * a / ((d : ℝ≥0∞) - 1)
      else a / (2 - a) := rfl

theorem kineticRStar_of_ge {d : ℕ} (hd : 2 ≤ d) {a : ℝ≥0∞}
    (ha : ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞) ≤ a) :
    kineticRStar d a = (d : ℝ≥0∞) * a / ((d : ℝ≥0∞) - 1) := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  simp [kineticRStar_def, hd0, hd1, ha]

theorem kineticRStar_of_lt {d : ℕ} (hd : 1 ≤ d) {a : ℝ≥0∞}
    (ha : a < ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞)) : kineticRStar d a = a / (2 - a) := by
  have hd0 : d ≠ 0 := by omega
  rw [kineticRStar_def]; simp only [hd0, ↓reduceIte, not_le.mpr ha]

/-- Kinetic transport (KT) admissibility of $(q, r, p) \in [1, \infty]^3$ in dimension $d \ge 1$,
excluding the finite-exponent 1D endpoint $(d, q, r, p) = (1, a, \infty, a / 2)$ ($a < \infty$). -/
def IsKtAdmissible (d : ℕ) (q r p : ℝ≥0∞) : Prop :=
  let a := kineticHM p r
  1 ≤ d ∧ 1 ≤ q ∧ 1 ≤ r ∧ 1 ≤ p ∧ 1 ≤ a ∧
    q⁻¹ + ((d : ℝ≥0∞) / 2) * r⁻¹ = ((d : ℝ≥0∞) / 2) * p⁻¹ ∧
    kineticPStar d a ≤ p ∧ p ≤ a ∧ a ≤ r ∧ r ≤ kineticRStar d a ∧
    ¬ (d = 1 ∧ a < ∞ ∧ q = a ∧ r = ∞ ∧ p = a / 2)

@[simp, grind =]
theorem isKtAdmissible_iff (d : ℕ) (q r p : ℝ≥0∞) :
    IsKtAdmissible d q r p ↔
      let a := kineticHM p r
      1 ≤ d ∧ 1 ≤ q ∧ 1 ≤ r ∧ 1 ≤ p ∧ 1 ≤ a ∧
        q⁻¹ + ((d : ℝ≥0∞) / 2) * r⁻¹ = ((d : ℝ≥0∞) / 2) * p⁻¹ ∧
        kineticPStar d a ≤ p ∧ p ≤ a ∧ a ≤ r ∧ r ≤ kineticRStar d a ∧
        ¬ (d = 1 ∧ a < ∞ ∧ q = a ∧ r = ∞ ∧ p = a / 2) := Iff.rfl

/-- Endpoint triplet $(q, r, p) = (a, r^*(a), p^*(a))$ for $\frac{d + 1}{d} \le a < \infty$. -/
def IsKtEndpoint (d : ℕ) (q r p : ℝ≥0∞) : Prop :=
  let a := kineticHM p r
  1 ≤ d ∧ ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞) ≤ a ∧ a < ∞ ∧
    q = a ∧ r = kineticRStar d a ∧ p = kineticPStar d a

@[simp, grind =]
theorem isKtEndpoint_iff (d : ℕ) (q r p : ℝ≥0∞) :
    IsKtEndpoint d q r p ↔
      let a := kineticHM p r
      1 ≤ d ∧ ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞) ≤ a ∧ a < ∞ ∧
        q = a ∧ r = kineticRStar d a ∧ p = kineticPStar d a := Iff.rfl

/-- The diagonal triplet $(\infty, a, a)$ is KT-admissible for every $d \ge 1$ and $1 \le a$. -/
theorem isKtAdmissible_top_diag {d : ℕ} (hd : 1 ≤ d) {a : ℝ≥0∞} (ha : 1 ≤ a) :
    IsKtAdmissible d ∞ a a := by
  have hd0 : d ≠ 0 := by omega
  have hd_ne : (d : ℝ≥0∞) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hpStar_le : kineticPStar d a ≤ a := by
    rw [kineticPStar_def]; simp only [hd0, ↓reduceIte]; split_ifs with hge
    · rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by finiteness))]
      calc (d : ℝ≥0∞) * a ≤ ((d : ℝ≥0∞) + 1) * a := by gcongr; exact le_self_add
        _ = a * ((d : ℝ≥0∞) + 1) := mul_comm _ _
    · exact ha
  have ha_le_rStar : a ≤ kineticRStar d a := by
    rw [kineticRStar_def]; simp only [hd0, ↓reduceIte]; split_ifs with hge hd1
    · exact le_top
    · have h1lt : (1 : ℝ≥0∞) < d := by exact_mod_cast (by omega : 1 < d)
      rw [ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt h1lt).ne') (Or.inl (by finiteness)),
        mul_comm (d : ℝ≥0∞) a]
      gcongr; exact tsub_le_self
    · have hlt2 : a < 2 := by
        refine lt_of_lt_of_le (not_le.mp hge) ?_
        rw [ENNReal.div_le_iff_le_mul (Or.inl hd_ne) (Or.inl hd_top)]
        have h1d : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast hd
        calc (d : ℝ≥0∞) + 1 ≤ (d : ℝ≥0∞) + d := add_le_add_right h1d _
          _ = 2 * d := (two_mul _).symm
      rw [ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hlt2).ne') (Or.inl (by finiteness))]
      have h2a_le1 : 2 - a ≤ 1 := by
        rw [tsub_le_iff_right]
        calc (2 : ℝ≥0∞) = 1 + 1 := one_add_one_eq_two.symm
          _ ≤ 1 + a := by gcongr
      calc a * (2 - a) ≤ a * 1 := by gcongr
        _ = a := mul_one a
  refine ⟨hd, le_top, ha, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [kineticHM_self] using ha
  · simp
  · simpa only [kineticHM_self] using hpStar_le
  · simp only [kineticHM_self, le_rfl]
  · simp only [kineticHM_self, le_rfl]
  · simpa only [kineticHM_self] using ha_le_rStar
  · rintro ⟨_, ha_lt, hq, _, _⟩
    rw [kineticHM_self] at ha_lt hq; exact absurd (hq ▸ ha_lt) (lt_irrefl ∞)

/-- A diagonal triplet $(\infty, a, a)$ is never an endpoint triplet. -/
theorem not_isKtEndpoint_top_diag (d : ℕ) (a : ℝ≥0∞) : ¬ IsKtEndpoint d ∞ a a := by
  rintro ⟨_, _, ha_lt, hq, _, _⟩
  rw [kineticHM_self] at ha_lt hq; exact absurd (hq ▸ ha_lt) (lt_irrefl ∞)

/-- `ℝ≥0∞`-valued $L^p(\mu)$ seminorm using `essSup` at $p = \infty$ without `.toReal`
truncation. -/
def lpNormENN {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) (p : ℝ≥0∞)
    (μ : Measure α) : ℝ≥0∞ :=
  if p = 0 then 0
  else if p = ∞ then essSup f μ
  else (∫⁻ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal)

theorem lpNormENN_def {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) (p : ℝ≥0∞)
    (μ : Measure α) : lpNormENN f p μ = if p = 0 then 0 else if p = ∞ then essSup f μ
      else (∫⁻ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal) := rfl

@[simp, grind =]
theorem lpNormENN_zero_exp {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞)
    (μ : Measure α) : lpNormENN f 0 μ = 0 := by simp [lpNormENN_def]

@[simp, grind =]
theorem lpNormENN_top_exp {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞)
    (μ : Measure α) : lpNormENN f ∞ μ = essSup f μ := by simp [lpNormENN_def]

theorem lpNormENN_of_ne_zero_ne_top {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ∞) (μ : Measure α) :
    lpNormENN f p μ = (∫⁻ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  simp [lpNormENN_def, hp0, hpTop]

@[simp]
theorem lpNormENN_zero_fun {α : Type*} [MeasurableSpace α] (p : ℝ≥0∞) (μ : Measure α) :
    lpNormENN (fun _ : α ↦ (0 : ℝ≥0∞)) p μ = 0 := by
  rw [lpNormENN_def]; split_ifs with hp0 hpTop
  · rfl
  · simp [← bot_eq_zero', essSup_const_bot]
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    simp only [ENNReal.zero_rpow_of_pos hpos, lintegral_zero]
    exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)

theorem lpNormENN_congr {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞}
    (h : ∀ x, f x = g x) (p : ℝ≥0∞) (μ : Measure α) :
    lpNormENN f p μ = lpNormENN g p μ := by rw [show f = g from funext h]

theorem lpNormENN_mono {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞}
    (h : ∀ x, f x ≤ g x) (p : ℝ≥0∞) (μ : Measure α) :
    lpNormENN f p μ ≤ lpNormENN g p μ := by
  rw [lpNormENN_def, lpNormENN_def]; split_ifs with hp0 hpTop
  · exact le_rfl
  · exact essSup_mono_ae (Eventually.of_forall h)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    exact ENNReal.rpow_le_rpow
      (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (h x) hpos.le) (by positivity)

theorem lpNormENN_mono_measure {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞)
    (p : ℝ≥0∞) {ν μ : Measure α} (hνμ : ν ≤ μ) :
    lpNormENN f p ν ≤ lpNormENN f p μ := by
  rw [lpNormENN_def, lpNormENN_def]; split_ifs with hp0 hpTop
  · exact le_rfl
  · exact essSup_mono_measure (Measure.absolutelyContinuous_of_le hνμ)
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    exact ENNReal.rpow_le_rpow (lintegral_mono' hνμ le_rfl) (by positivity)

/-- Positive homogeneity of `lpNormENN` for finite constants $c < \infty$ and $p \ne 0$. -/
theorem lpNormENN_const_mul {α : Type*} [MeasurableSpace α] {c : ℝ≥0∞} (hcTop : c ≠ ∞)
    (f : α → ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (μ : Measure α) :
    lpNormENN (fun x ↦ c * f x) p μ = c * lpNormENN f p μ := by
  by_cases hpTop : p = ∞
  · subst hpTop; simp [lpNormENN_top_exp, ENNReal.essSup_const_mul]
  · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    rw [lpNormENN_of_ne_zero_ne_top _ hp0 hpTop, lpNormENN_of_ne_zero_ne_top _ hp0 hpTop]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpos.le hcTop),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpos.ne', ENNReal.rpow_one]

/-- Comparison of `lpNormENN (‖f ·‖ₑ)` with `eLpNorm f p μ`. -/
theorem lpNormENN_enorm_eq_eLpNorm {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    {p : ℝ≥0∞} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    lpNormENN (fun x ↦ ‖f x‖ₑ) p μ = eLpNorm f p μ := by
  by_cases hp0 : p = 0
  · subst hp0; simp [eLpNorm_exponent_zero hf]
  by_cases hpTop : p = ∞
  · subst hpTop; simp [eLpNorm_exponent_top hf, eLpNormEssSup_eq_essSup_eNorm]
  rw [lpNormENN_of_ne_zero_ne_top _ hp0 hpTop, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hf]

section MixedNorm

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Mixed spacetime-velocity norm $\|u\|_{L^q_t(I; L^r_x L^p_v)}$ valued in `ℝ≥0∞`. -/
def mixedSpacetimeELpNorm (q r p : ℝ≥0∞) (I : Set ℝ)
    (u : ℝ → E × E → ℝ) : ℝ≥0∞ :=
  lpNormENN
    (fun t ↦ lpNormENN (fun x ↦ lpNormENN (fun v ↦ ‖u t (x, v)‖ₑ) p volume) r volume)
    q (volume.restrict I)

theorem mixedSpacetimeELpNorm_def (q r p : ℝ≥0∞) (I : Set ℝ) (u : ℝ → E × E → ℝ) :
    mixedSpacetimeELpNorm q r p I u = lpNormENN
      (fun t ↦ lpNormENN (fun x ↦ lpNormENN (fun v ↦ ‖u t (x, v)‖ₑ) p volume) r volume)
      q (volume.restrict I) := rfl

@[simp]
theorem mixedSpacetimeELpNorm_zero (q r p : ℝ≥0∞) (I : Set ℝ) :
    mixedSpacetimeELpNorm (d := d) q r p I (fun _ _ ↦ 0) = 0 := by
  simp [mixedSpacetimeELpNorm_def]

theorem mixedSpacetimeELpNorm_congr (q r p : ℝ≥0∞) (I : Set ℝ)
    {u₁ u₂ : ℝ → E × E → ℝ} (h : ∀ t x v, u₁ t (x, v) = u₂ t (x, v)) :
    mixedSpacetimeELpNorm q r p I u₁ = mixedSpacetimeELpNorm q r p I u₂ := by
  simp only [mixedSpacetimeELpNorm_def]
  exact lpNormENN_congr (fun t ↦ lpNormENN_congr (fun x ↦ lpNormENN_congr (fun v ↦ by
    rw [h t x v]) p volume) r volume) q _

theorem mixedSpacetimeELpNorm_const_smul {q r p : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0)
    (hp : p ≠ 0) (I : Set ℝ) (c : ℝ) (u : ℝ → E × E → ℝ) :
    mixedSpacetimeELpNorm q r p I (fun t z ↦ c * u t z) =
      ‖c‖ₑ * mixedSpacetimeELpNorm q r p I u := by
  simp only [mixedSpacetimeELpNorm_def, eNorm_mul]
  let g := fun t x ↦ lpNormENN (fun v ↦ ‖u t (x, v)‖ₑ) p volume
  have h1 : ∀ t x,
      lpNormENN (fun v ↦ ‖c‖ₑ * ‖u t (x, v)‖ₑ) p volume = ‖c‖ₑ * g t x :=
    fun t x ↦ lpNormENN_const_mul eNorm_ne_top _ hp volume
  have h2 : ∀ t, lpNormENN (fun x ↦ ‖c‖ₑ * g t x) r volume =
      ‖c‖ₑ * lpNormENN (g t) r volume :=
    fun t ↦ lpNormENN_const_mul eNorm_ne_top _ hr volume
  simp_rw [h1, h2]; exact lpNormENN_const_mul eNorm_ne_top _ hq (volume.restrict I)

theorem mixedSpacetimeELpNorm_mono_set (q r p : ℝ≥0∞) {I₁ I₂ : Set ℝ}
    (hI : I₁ ⊆ I₂) (u : ℝ → E × E → ℝ) :
    mixedSpacetimeELpNorm q r p I₁ u ≤ mixedSpacetimeELpNorm q r p I₂ u :=
  lpNormENN_mono_measure _ q (Measure.restrict_mono hI le_rfl)

theorem mixedSpacetimeELpNorm_mono (q r p : ℝ≥0∞) (I : Set ℝ)
    {u₁ u₂ : ℝ → E × E → ℝ} (h : ∀ t z, |u₁ t z| ≤ |u₂ t z|) :
    mixedSpacetimeELpNorm q r p I u₁ ≤ mixedSpacetimeELpNorm q r p I u₂ := by
  simp only [mixedSpacetimeELpNorm_def]
  refine lpNormENN_mono (fun t ↦ lpNormENN_mono (fun x ↦ lpNormENN_mono (fun v ↦ ?_) p volume)
    r volume) q _
  simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (h t (x, v))

theorem mixedSpacetimeELpNorm_velWeightMul (q r p : ℝ≥0∞) (I : Set ℝ) (ℓ : ℝ)
    (f : E × E → ℝ) :
    mixedSpacetimeELpNorm q r p I (fun t ↦ velWeightMul ℓ (kineticStream t f)) =
      mixedSpacetimeELpNorm q r p I (fun t ↦ kineticStream t (velWeightMul ℓ f)) :=
  mixedSpacetimeELpNorm_congr q r p I fun t x v ↦
    congrFun (velWeightMul_kineticStream ℓ t f) (x, v)

theorem mixedSpacetimeELpNorm_velWeightMul_duhamel (q r p : ℝ≥0∞) (I : Set ℝ) (ℓ : ℝ)
    (F : ℝ → E × E → ℝ) :
    mixedSpacetimeELpNorm q r p I (fun t ↦ velWeightMul ℓ (kineticDuhamel F t)) =
      mixedSpacetimeELpNorm q r p I
        (fun t ↦ kineticDuhamel (fun s ↦ velWeightMul ℓ (F s)) t) :=
  mixedSpacetimeELpNorm_congr q r p I fun t x v ↦
    congrFun (velWeightMul_kineticDuhamel ℓ F t) (x, v)

private theorem mixedSpacetimeELpNorm_velWeightMul_mild (q r p : ℝ≥0∞) (I : Set ℝ)
    (ℓ : ℝ) (u₀ : E × E → ℝ) (F : ℝ → E × E → ℝ) :
    mixedSpacetimeELpNorm q r p I
        (fun t ↦ velWeightMul ℓ (fun z ↦ kineticStream t u₀ z + kineticDuhamel F t z)) =
      mixedSpacetimeELpNorm q r p I
        (fun t z ↦ kineticStream t (velWeightMul ℓ u₀) z +
          kineticDuhamel (fun s ↦ velWeightMul ℓ (F s)) t z) := by
  refine mixedSpacetimeELpNorm_congr q r p I fun t x v ↦ ?_
  rw [congrFun (velWeightMul_fun_add ℓ (kineticStream t u₀) (kineticDuhamel F t)) (x, v),
    congrFun (velWeightMul_kineticStream ℓ t u₀) (x, v),
    congrFun (velWeightMul_kineticDuhamel ℓ F t) (x, v)]

private theorem measurable_velWeightMul (ℓ : ℝ) {f : E × E → ℝ} (hf : Measurable f) :
    Measurable (velWeightMul ℓ f) :=
  ((Continuous.rpow_const (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2))
    fun p ↦ Or.inl (by change 1 + ‖p.2‖ ^ 2 ≠ 0; positivity)).measurable).mul hf

private theorem measurable_uncurry_velWeightMul (ℓ : ℝ) {F : ℝ → E × E → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun s ↦ velWeightMul ℓ (F s)) :=
  ((Continuous.rpow_const (continuous_const.add
    ((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 2))
    fun q ↦ Or.inl (by change 1 + ‖q.2.2‖ ^ 2 ≠ 0; positivity)).measurable).mul hF

/-- Unweighted kinetic Strichartz estimate predicate on a time set $I \subseteq \mathbb{R}$ for
measurable initial data $u_0$ and jointly measurable forcing $F$. -/
def SatisfiesKineticStrichartz (d : ℕ) (q r p q' r' p' a : ℝ≥0∞) (I : Set ℝ)
    (C : ℝ≥0∞) : Prop :=
  (∀ u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ →
    mixedSpacetimeELpNorm q r p I (fun t ↦ kineticStream t u₀) ≤
      C * eLpNorm u₀ a volume) ∧
  (∀ F : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
    Measurable (Function.uncurry F) →
    mixedSpacetimeELpNorm q r p I (fun t ↦ kineticDuhamel F t) ≤
      C * mixedSpacetimeELpNorm q' r' p' I F) ∧
  (∀ (u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
     (F : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ),
    Measurable u₀ → Measurable (Function.uncurry F) →
    mixedSpacetimeELpNorm q r p I (fun t z ↦ kineticStream t u₀ z + kineticDuhamel F t z) ≤
      C * (eLpNorm u₀ a volume + mixedSpacetimeELpNorm q' r' p' I F))

@[simp, grind =]
theorem satisfiesKineticStrichartz_iff (d : ℕ) (q r p q' r' p' a : ℝ≥0∞) (I : Set ℝ)
    (C : ℝ≥0∞) :
    SatisfiesKineticStrichartz d q r p q' r' p' a I C ↔
      (∀ u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ, Measurable u₀ →
        mixedSpacetimeELpNorm q r p I (fun t ↦ kineticStream t u₀) ≤
          C * eLpNorm u₀ a volume) ∧
      (∀ F : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable (Function.uncurry F) →
        mixedSpacetimeELpNorm q r p I (fun t ↦ kineticDuhamel F t) ≤
          C * mixedSpacetimeELpNorm q' r' p' I F) ∧
      (∀ (u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
         (F : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable u₀ → Measurable (Function.uncurry F) →
        mixedSpacetimeELpNorm q r p I
            (fun t z ↦ kineticStream t u₀ z + kineticDuhamel F t z) ≤
          C * (eLpNorm u₀ a volume + mixedSpacetimeELpNorm q' r' p' I F)) := Iff.rfl

/-- **Weighted homogeneous kinetic Strichartz transfer** for any $\ell \in \mathbb{R}$. -/
theorem SatisfiesKineticStrichartz.weighted_homogeneous {q r p q' r' p' a : ℝ≥0∞}
    {I : Set ℝ} {C : ℝ≥0∞} (hS : SatisfiesKineticStrichartz d q r p q' r' p' a I C)
    (ℓ : ℝ) {u₀ : E × E → ℝ} (hu₀ : Measurable u₀) :
    mixedSpacetimeELpNorm q r p I (fun t ↦ velWeightMul ℓ (kineticStream t u₀)) ≤
      C * eLpNorm (velWeightMul ℓ u₀) a volume := by
  rw [mixedSpacetimeELpNorm_velWeightMul]
  exact hS.1 (velWeightMul ℓ u₀) (measurable_velWeightMul ℓ hu₀)

/-- **Weighted inhomogeneous kinetic Strichartz transfer** for any $\ell \in \mathbb{R}$. -/
theorem SatisfiesKineticStrichartz.weighted_inhomogeneous {q r p q' r' p' a : ℝ≥0∞}
    {I : Set ℝ} {C : ℝ≥0∞} (hS : SatisfiesKineticStrichartz d q r p q' r' p' a I C)
    (ℓ : ℝ) {F : ℝ → E × E → ℝ} (hF : Measurable (Function.uncurry F)) :
    mixedSpacetimeELpNorm q r p I (fun t ↦ velWeightMul ℓ (kineticDuhamel F t)) ≤
      C * mixedSpacetimeELpNorm q' r' p' I (fun s ↦ velWeightMul ℓ (F s)) := by
  rw [mixedSpacetimeELpNorm_velWeightMul_duhamel]
  exact hS.2.1 (fun s ↦ velWeightMul ℓ (F s)) (measurable_uncurry_velWeightMul ℓ hF)

/-- **Weighted mild-solution kinetic Strichartz transfer** for every $\ell \in \mathbb{R}$. -/
theorem SatisfiesKineticStrichartz.weighted_mild {q r p q' r' p' a : ℝ≥0∞} {I : Set ℝ}
    {C : ℝ≥0∞} (hS : SatisfiesKineticStrichartz d q r p q' r' p' a I C) (ℓ : ℝ)
    {u₀ : E × E → ℝ} {F : ℝ → E × E → ℝ}
    (hu₀ : Measurable u₀) (hF : Measurable (Function.uncurry F)) :
    mixedSpacetimeELpNorm q r p I
        (fun t ↦ velWeightMul ℓ (fun z ↦ kineticStream t u₀ z + kineticDuhamel F t z)) ≤
      C * (eLpNorm (velWeightMul ℓ u₀) a volume +
        mixedSpacetimeELpNorm q' r' p' I (fun s ↦ velWeightMul ℓ (F s))) := by
  rw [mixedSpacetimeELpNorm_velWeightMul_mild]
  exact hS.2.2 (velWeightMul ℓ u₀) (fun s ↦ velWeightMul ℓ (F s))
    (measurable_velWeightMul ℓ hu₀) (measurable_uncurry_velWeightMul ℓ hF)

/-- **Equivalence between weighted and unweighted kinetic Strichartz estimates**. -/
theorem satisfiesKineticStrichartz_iff_weighted {q r p q' r' p' a : ℝ≥0∞} {I : Set ℝ}
    {C : ℝ≥0∞} (ℓ : ℝ) :
    SatisfiesKineticStrichartz d q r p q' r' p' a I C ↔
      (∀ u₀ : E × E → ℝ, Measurable u₀ →
        mixedSpacetimeELpNorm q r p I (fun t ↦ velWeightMul ℓ (kineticStream t u₀)) ≤
          C * eLpNorm (velWeightMul ℓ u₀) a volume) ∧
      (∀ F : ℝ → E × E → ℝ, Measurable (Function.uncurry F) →
        mixedSpacetimeELpNorm q r p I (fun t ↦ velWeightMul ℓ (kineticDuhamel F t)) ≤
          C * mixedSpacetimeELpNorm q' r' p' I (fun s ↦ velWeightMul ℓ (F s))) ∧
      (∀ (u₀ : E × E → ℝ) (F : ℝ → E × E → ℝ),
        Measurable u₀ → Measurable (Function.uncurry F) →
        mixedSpacetimeELpNorm q r p I
            (fun t ↦ velWeightMul ℓ
              (fun z ↦ kineticStream t u₀ z + kineticDuhamel F t z)) ≤
          C * (eLpNorm (velWeightMul ℓ u₀) a volume +
            mixedSpacetimeELpNorm q' r' p' I (fun s ↦ velWeightMul ℓ (F s)))) := by
  refine ⟨fun hS ↦ ⟨fun _ ↦ hS.weighted_homogeneous ℓ, fun _ ↦ hS.weighted_inhomogeneous ℓ,
    fun _ _ ↦ hS.weighted_mild ℓ⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩; refine ⟨fun u₀ hu₀ ↦ ?_, fun F hF ↦ ?_, fun u₀ F hu₀ hF ↦ ?_⟩
  · have h := h1 (velWeightMul (-ℓ) u₀) (measurable_velWeightMul (-ℓ) hu₀)
    rwa [mixedSpacetimeELpNorm_velWeightMul, velWeightMul_comp_neg] at h
  · have h := h2 (fun s ↦ velWeightMul (-ℓ) (F s)) (measurable_uncurry_velWeightMul (-ℓ) hF)
    rw [mixedSpacetimeELpNorm_velWeightMul_duhamel] at h; simpa only [velWeightMul_comp_neg] using h
  · have h := h3 (velWeightMul (-ℓ) u₀) (fun s ↦ velWeightMul (-ℓ) (F s))
      (measurable_velWeightMul (-ℓ) hu₀) (measurable_uncurry_velWeightMul (-ℓ) hF)
    rw [mixedSpacetimeELpNorm_velWeightMul_mild] at h; simpa only [velWeightMul_comp_neg] using h

end MixedNorm
end StrichartzFramework

/-! ### 4. Concrete KT-admissibility and Strichartz positive and negative witnesses -/

section Witnesses

private theorem ennreal_ofNat_div_coe (a b : ℕ) (hb : b ≠ 0) :
    ((a : ℝ≥0∞) / (b : ℝ≥0∞)) = (((a / b : ℝ≥0)) : ℝ≥0∞) := by
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr hb)]; rfl

private theorem ennreal_ofNat_div_le (a b c d : ℕ) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (a : ℝ≥0∞) / b ≤ (c : ℝ≥0∞) / d := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl (ENNReal.natCast_ne_top b)),
    mul_comm ((c : ℝ≥0∞) / d) _, ← mul_div_assoc, mul_comm (b : ℝ≥0∞) c,
    ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top d))]
  exact_mod_cast h

private theorem kineticHM_of_nnreal {p r a : ℝ≥0} (hp : p ≠ 0) (hr : r ≠ 0)
    (h : 2 / (p⁻¹ + r⁻¹) = a) : kineticHM (p : ℝ≥0∞) r = a := by
  have hsum : p⁻¹ + r⁻¹ ≠ 0 := add_ne_zero.mpr (Or.inl (inv_ne_zero hp))
  rw [kineticHM_def, ← ENNReal.coe_inv hp, ← ENNReal.coe_inv hr, ← ENNReal.coe_add,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_div hsum, h]

private theorem scale_three_of_nnreal {q r p : ℝ≥0} (hq : q ≠ 0) (hr : r ≠ 0)
    (hp : p ≠ 0) (h : q⁻¹ + (3 / 2 : ℝ≥0) * r⁻¹ = (3 / 2 : ℝ≥0) * p⁻¹) :
    (q : ℝ≥0∞)⁻¹ + (3 / 2 : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ =
      (3 / 2 : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
  have h32 : (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h32, ← ENNReal.coe_inv hq, ← ENNReal.coe_inv hr, ← ENNReal.coe_inv hp,
    ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, h]

private theorem three_dim_ge : ((3 : ℝ≥0∞) + 1) / 3 ≤ 3 := by
  simpa [show (3 : ℝ≥0∞) + 1 = 4 by norm_num] using
    ennreal_ofNat_div_le 4 3 3 1 (by norm_num) (by norm_num) (by norm_num)

private theorem three_dim_pStar : kineticPStar 3 3 = 9 / 4 := by
  rw [kineticPStar_of_ge (d := 3) (by omega) three_dim_ge]
  norm_num [ENNReal.coe_div]

private theorem three_dim_rStar : kineticRStar 3 3 = 9 / 2 := by
  rw [kineticRStar_of_ge (d := 3) (by omega) three_dim_ge]
  have h31 : ((3 : ℕ) : ℝ≥0∞) - 1 = 2 := by
    rw [show ((3 : ℕ) : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) from rfl,
      show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_sub,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_inj,
      ← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]; norm_num
  rw [h31]; norm_num [ENNReal.coe_div]

/-- Explicit 3D KT-admissible endpoint witness $(3, 9 / 2, 9 / 4)$ with $\mathrm{HM} = 3$. -/
theorem isKtAdmissible_three_dim_witness_zero :
    let q : ℝ≥0∞ := 3; let r : ℝ≥0∞ := 9 / 2; let p : ℝ≥0∞ := 9 / 4
    kineticHM p r = 3 ∧ IsKtAdmissible 3 q r p ∧ IsKtEndpoint 3 q r p := by
  intro q r p
  have hr : r = ((9 / 2 : ℝ≥0) : ℝ≥0∞) := ennreal_ofNat_div_coe 9 2 (by norm_num)
  have hp : p = ((9 / 4 : ℝ≥0) : ℝ≥0∞) := ennreal_ofNat_div_coe 9 4 (by norm_num)
  have hHM : kineticHM p r = 3 := by
    rw [hp, hr]; exact kineticHM_of_nnreal (by norm_num) (by norm_num) (by norm_num)
  have hscale : q⁻¹ + (3 / 2 : ℝ≥0∞) * r⁻¹ = (3 / 2 : ℝ≥0∞) * p⁻¹ := by
    rw [show q = ((3 : ℝ≥0) : ℝ≥0∞) from rfl, hr, hp]
    exact scale_three_of_nnreal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hHM, ?_, ?_⟩
  · rw [isKtAdmissible_iff]; dsimp only; rw [hHM, three_dim_pStar, three_dim_rStar]
    refine ⟨by omega, by norm_num [q], ?_, ?_, by norm_num, hscale, le_rfl, ?_, ?_, le_rfl,
      by omega⟩
    all_goals first
      | simpa using ennreal_ofNat_div_le 1 1 9 2 (by norm_num) (by norm_num) (by norm_num)
      | simpa using ennreal_ofNat_div_le 1 1 9 4 (by norm_num) (by norm_num) (by norm_num)
      | simpa using ennreal_ofNat_div_le 9 4 3 1 (by norm_num) (by norm_num) (by norm_num)
      | simpa using ennreal_ofNat_div_le 3 1 9 2 (by norm_num) (by norm_num) (by norm_num)
  · rw [isKtEndpoint_iff]; dsimp only; rw [hHM, three_dim_pStar, three_dim_rStar]
    exact ⟨by omega, three_dim_ge, by norm_num, rfl, rfl, rfl⟩

/-- Explicit non-endpoint 3D KT-admissible witness $(4, 4, 12 / 5)$ with $\mathrm{HM} = 3$. -/
theorem isKtAdmissible_three_dim_witness_small :
    let q : ℝ≥0∞ := 4; let r : ℝ≥0∞ := 4; let p : ℝ≥0∞ := 12 / 5
    kineticHM p r = 3 ∧ IsKtAdmissible 3 q r p ∧ ¬ IsKtEndpoint 3 q r p := by
  intro q r p
  have hp : p = ((12 / 5 : ℝ≥0) : ℝ≥0∞) := ennreal_ofNat_div_coe 12 5 (by norm_num)
  have hHM : kineticHM p r = 3 := by
    rw [hp, show r = ((4 : ℝ≥0) : ℝ≥0∞) from rfl]
    exact kineticHM_of_nnreal (by norm_num) (by norm_num) (by norm_num)
  have hscale : q⁻¹ + (3 / 2 : ℝ≥0∞) * r⁻¹ = (3 / 2 : ℝ≥0∞) * p⁻¹ := by
    rw [show q = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
      show r = ((4 : ℝ≥0) : ℝ≥0∞) from rfl, hp]
    exact scale_three_of_nnreal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hHM, ?_, ?_⟩
  · rw [isKtAdmissible_iff]; dsimp only; rw [hHM, three_dim_pStar, three_dim_rStar]
    refine ⟨by omega, by norm_num [q], by norm_num [r], ?_, by norm_num, hscale, ?_, ?_, ?_, ?_,
      by omega⟩
    · simpa using ennreal_ofNat_div_le 1 1 12 5 (by norm_num) (by norm_num) (by norm_num)
    · simpa using ennreal_ofNat_div_le 9 4 12 5 (by norm_num) (by norm_num) (by norm_num)
    · simpa using ennreal_ofNat_div_le 12 5 3 1 (by norm_num) (by norm_num) (by norm_num)
    · norm_num [r]
    · simpa using ennreal_ofNat_div_le 4 1 9 2 (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨_, _, _, hq3, _, _⟩; rw [hHM] at hq3; norm_num [q] at hq3

/-- Negative 3D KT-admissibility witness $(18 / 7, 18 / 5)$ failing $p \le a = 3$. -/
theorem not_isKtAdmissible_three_dim_witness_large (q : ℝ≥0∞) :
    let r : ℝ≥0∞ := 18 / 7; let p : ℝ≥0∞ := 18 / 5
    kineticHM p r = 3 ∧ ¬ IsKtAdmissible 3 q r p := by
  intro r p
  have hr : r = ((18 / 7 : ℝ≥0) : ℝ≥0∞) := ennreal_ofNat_div_coe 18 7 (by norm_num)
  have hp : p = ((18 / 5 : ℝ≥0) : ℝ≥0∞) := ennreal_ofNat_div_coe 18 5 (by norm_num)
  have hHM : kineticHM p r = 3 := by
    rw [hp, hr]; exact kineticHM_of_nnreal (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hHM, fun hAdm ↦ ?_⟩
  have hle : (18 : ℝ≥0∞) / 5 ≤ 3 := by simpa only [hHM] using hAdm.2.2.2.2.2.2.2.1
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hle
  norm_num at hle

/-- Negative witness for the forbidden 1D triplet $d = 1$, $(q, r, p) = (2, \infty, 1)$. -/
theorem not_isKtAdmissible_one_dim_forbidden :
    kineticHM 1 ∞ = 2 ∧ ¬ IsKtAdmissible 1 2 ∞ 1 := by
  have hHM : kineticHM 1 ∞ = 2 := by simp [kineticHM_def]
  refine ⟨hHM, fun hAdm ↦ ?_⟩
  refine hAdm.2.2.2.2.2.2.2.2.2.2 ⟨rfl, ?_, hHM.symm, rfl, ?_⟩
  · rw [hHM]; exact ENNReal.ofNat_lt_top
  · rw [hHM, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]

/-- Negative witness showing `1 ≤ d` is necessary in `IsKtAdmissible`. -/
theorem not_isKtAdmissible_zero_dim (q r p : ℝ≥0∞) : ¬ IsKtAdmissible 0 q r p := by
  intro hAdm; have hd : 1 ≤ 0 := hAdm.1; omega

private theorem lpNormENN_one_eq {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) (μ : Measure α) :
    lpNormENN f 1 μ = ∫⁻ x, f x ∂μ := by
  simp [lpNormENN_of_ne_zero_ne_top f one_ne_zero ENNReal.one_ne_top]

private theorem iter_lintegral_enorm_eq_eLpNorm_one {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    lpNormENN (fun x ↦ lpNormENN (fun v ↦ ‖f (x, v)‖ₑ) 1 volume) 1 volume =
      eLpNorm f 1 volume := by
  simp_rw [lpNormENN_one_eq]
  rw [← lintegral_prod _ hf.eNorm.aemeasurable,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  rfl

/-- **Global-in-time $L^\infty_t L^1_{x,v}$ energy Strichartz witness**: for all $d \in \mathbb{N}$,
$(q, r, p) = (\infty, 1, 1)$, $(q', r', p') = (1, 1, 1)$, and $a = 1$ satisfy
`SatisfiesKineticStrichartz` on $[0, \infty)$ with sharp constant $C = 1$. -/
theorem satisfiesKineticStrichartz_top_one (d : ℕ) :
    SatisfiesKineticStrichartz d ∞ 1 1 1 1 1 1 (Set.Ici 0) 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hpt_hom : ∀ (u₀ : E × E → ℝ), Measurable u₀ → ∀ t : ℝ,
      lpNormENN (fun x ↦ lpNormENN (fun v ↦ ‖kineticStream t u₀ (x, v)‖ₑ) 1 volume) 1 volume =
        eLpNorm u₀ 1 volume := fun u₀ hu₀ t ↦ by
    have hm : Measurable (kineticStream t u₀) := hu₀.comp (kineticStreamEquiv t).measurable
    rw [iter_lintegral_enorm_eq_eLpNorm_one hm, eLpNorm_kineticStream]
  have hpt_inhom : ∀ (F : ℝ → E × E → ℝ), Measurable (Function.uncurry F) → ∀ {t : ℝ}, 0 ≤ t →
      lpNormENN (fun x ↦ lpNormENN (fun v ↦ ‖kineticDuhamel F t (x, v)‖ₑ) 1 volume) 1 volume ≤
        mixedSpacetimeELpNorm 1 1 1 (Set.Ici 0) F := by
    intro F hF t ht
    have hRHS : mixedSpacetimeELpNorm 1 1 1 (Set.Ici 0) F =
        ∫⁻ s in Set.Ici 0, eLpNorm (F s) 1 volume := by
      rw [mixedSpacetimeELpNorm_def, lpNormENN_one_eq]
      exact lintegral_congr fun s ↦ by
        have hs : Measurable (F s) := hF.comp (measurable_const.prodMk measurable_id)
        exact iter_lintegral_enorm_eq_eLpNorm_one hs
    rw [hRHS]; simp_rw [lpNormENN_one_eq]
    have hmeas_int : Measurable (Function.uncurry
        fun s : ℝ ↦ fun z : E × E ↦ ‖kineticStream (t - s) (F s) z‖ₑ) := by
      have hmap : Measurable (fun q : ℝ × (E × E) ↦ (q.1, (q.2.1 - (t - q.1) • q.2.2, q.2.2))) :=
        measurable_fst.prodMk ((measurable_fst.comp measurable_snd |>.sub
          ((measurable_const.sub measurable_fst).smul (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
      exact (hF.comp hmap).eNorm
    have hpt (z : E × E) : ‖kineticDuhamel F t z‖ₑ ≤
        ∫⁻ s in Set.Icc 0 t, ‖kineticStream (t - s) (F s) z‖ₑ := by
      rw [kineticDuhamel_apply]; exact eNorm_integral_le_lintegral_eNorm _
    have h1 : (∫⁻ x : E, ∫⁻ v : E, ‖kineticDuhamel F t (x, v)‖ₑ) ≤
        ∫⁻ z : E × E, ∫⁻ s in Set.Icc 0 t, ‖kineticStream (t - s) (F s) z‖ₑ := by
      calc (∫⁻ x : E, ∫⁻ v : E, ‖kineticDuhamel F t (x, v)‖ₑ)
          ≤ ∫⁻ x : E, ∫⁻ v : E, ∫⁻ s in Set.Icc 0 t, ‖kineticStream (t - s) (F s) (x, v)‖ₑ :=
            lintegral_mono fun x ↦ lintegral_mono fun v ↦ hpt (x, v)
        _ = ∫⁻ z : E × E, ∫⁻ s in Set.Icc 0 t, ‖kineticStream (t - s) (F s) z‖ₑ :=
            (lintegral_prod _
              (hmeas_int.lintegral_prod_left'
                (μ := volume.restrict (Set.Icc 0 t))).aemeasurable).symm
    have hswap := lintegral_lintegral_swap
      (μ := volume.restrict (Set.Icc 0 t)) (ν := (volume : Measure (E × E)))
      (f := fun s z ↦ ‖kineticStream (t - s) (F s) z‖ₑ) hmeas_int.aemeasurable
    calc (∫⁻ x : E, ∫⁻ v : E, ‖kineticDuhamel F t (x, v)‖ₑ)
        ≤ ∫⁻ s in Set.Icc 0 t, ∫⁻ z : E × E, ‖kineticStream (t - s) (F s) z‖ₑ :=
          h1.trans_eq hswap.symm
      _ = ∫⁻ s in Set.Icc 0 t, eLpNorm (F s) 1 volume :=
          lintegral_congr fun s ↦ by
            have hs : Measurable (kineticStream (t - s) (F s)) :=
              (hF.comp (measurable_const.prodMk measurable_id)).comp
                (kineticStreamEquiv (t - s)).measurable
            rw [← eLpNorm_one_eq_lintegral_eNorm hs.aestronglyMeasurable, eLpNorm_kineticStream]
      _ ≤ ∫⁻ s in Set.Ici 0, eLpNorm (F s) 1 volume :=
          lintegral_mono' (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl) le_rfl
  refine ⟨fun u₀ hu₀ ↦ ?_, fun F hF ↦ ?_, fun u₀ F hu₀ hF ↦ ?_⟩
  · rw [one_mul, mixedSpacetimeELpNorm_def, lpNormENN_top_exp]
    exact essSup_le_of_ae_le _ (Eventually.of_forall fun t ↦ (hpt_hom u₀ hu₀ t).le)
  · rw [one_mul, mixedSpacetimeELpNorm_def, lpNormENN_top_exp]
    exact essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦
      hpt_inhom F hF ht)
  · rw [one_mul, mixedSpacetimeELpNorm_def, lpNormENN_top_exp]
    refine essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_)
    have ht1 := (hpt_hom u₀ hu₀ t).le
    have ht2 := hpt_inhom F hF ht
    simp_rw [lpNormENN_one_eq] at ht1 ht2 ⊢
    calc (∫⁻ x : E, ∫⁻ v : E, ‖kineticStream t u₀ (x, v) + kineticDuhamel F t (x, v)‖ₑ)
        ≤ ∫⁻ x : E, ∫⁻ v : E, (‖kineticStream t u₀ (x, v)‖ₑ + ‖kineticDuhamel F t (x, v)‖ₑ) :=
          lintegral_mono fun x ↦ lintegral_mono fun v ↦ eNorm_add_le _ _
      _ ≤ (∫⁻ x : E, ∫⁻ v : E, ‖kineticStream t u₀ (x, v)‖ₑ) +
            (∫⁻ x : E, ∫⁻ v : E, ‖kineticDuhamel F t (x, v)‖ₑ) := by
          have hm1 : ∀ x : E, Measurable (fun v : E ↦ ‖kineticStream t u₀ (x, v)‖ₑ) := fun x ↦
            (hu₀.comp ((kineticStreamEquiv t).measurable.comp
              (measurable_const.prodMk measurable_id))).eNorm
          have hm1_out : Measurable (fun x : E ↦ ∫⁻ v : E, ‖kineticStream t u₀ (x, v)‖ₑ) :=
            ((hu₀.comp (kineticStreamEquiv t).measurable).eNorm).lintegral_prod_right'
          simp_rw [lintegral_add_left (hm1 _), lintegral_add_left hm1_out]
          exact le_rfl
      _ ≤ eLpNorm u₀ 1 volume + mixedSpacetimeELpNorm 1 1 1 (Set.Ici 0) F := add_le_add ht1 ht2

/-- **Negative witness for `SatisfiesKineticStrichartz`**: on $[0, \infty)$, the unscaled
homogeneous $L^1_t([0, \infty); L^1_{x,v})$ bound fails for every finite constant $C < \infty$. -/
theorem not_satisfiesKineticStrichartz_one_Ici (d : ℕ) (q' r' p' : ℝ≥0∞) {C : ℝ≥0∞}
    (hC : C ≠ ∞) :
    ¬ SatisfiesKineticStrichartz d 1 1 1 q' r' p' 1 (Set.Ici 0) C := by
  intro hS
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set (E × E) := Metric.ball 0 1
  let u₀ : E × E → ℝ := B.indicator fun _ ↦ 1
  have hu₀_meas : Measurable u₀ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hvol_pos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt : volume B < ∞ := measure_ball_lt_top
  have heLp : eLpNorm u₀ 1 volume = volume B := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu₀_meas.aestronglyMeasurable]
    have hind : (fun z : E × E ↦ ‖u₀ z‖ₑ) = B.indicator 1 := by
      ext z; by_cases hz : z ∈ B <;> simp [u₀, hz]
    rw [hind, lintegral_indicator_one Metric.isOpen_ball.measurableSet]
  have hLHS : mixedSpacetimeELpNorm 1 1 1 (Set.Ici 0) (fun t ↦ kineticStream t u₀) = ∞ := by
    rw [mixedSpacetimeELpNorm_def]
    have hcongr : ∀ t : ℝ,
        lpNormENN (fun x ↦ lpNormENN (fun v ↦ ‖kineticStream t u₀ (x, v)‖ₑ) 1 volume) 1 volume =
          volume B := fun t ↦ by
      have hm : Measurable (kineticStream t u₀) := hu₀_meas.comp (kineticStreamEquiv t).measurable
      rw [iter_lintegral_enorm_eq_eLpNorm_one hm, eLpNorm_kineticStream, heLp]
    simp_rw [hcongr, lpNormENN_one_eq, lintegral_const]
    have hIci : (volume.restrict (Set.Ici (0 : ℝ))) Set.univ = ∞ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ici]
    rw [hIci, ENNReal.mul_top hvol_pos.ne']
  have hle := hS.1 u₀ hu₀_meas
  rw [hLHS, heLp, top_le_iff] at hle
  exact ENNReal.mul_ne_top hC hvol_lt.ne hle

end Witnesses
end KineticTransport
