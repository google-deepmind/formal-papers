module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Space Sobolev Embeddings and Lions' Vanishing Lemma

Lattice unit-cube coverings of $\mathbb{R}^N$, bounded overlap estimates for lattice balls,
whole-space Sobolev embeddings $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$ in every
dimension $N \ge 1$ up to the critical exponent $2^*(N)$, and Lions' vanishing lemma for bounded
sequences in $H^1(\mathbb{R}^N)$.

## Main declarations

* `TauCeti.kwongUnitCube`: lattice-shifted half-open unit cube $Q_k$.
* `TauCeti.kwongLatticePt`: integer lattice point $k \in \mathbb{Z}^N \subset \mathbb{R}^N$.
* `TauCeti.kwong_memLp_of_le_sobolevCritical`: whole-space Sobolev embedding
  $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$ for $2 \le q \le 2^*(N)$
  (and all $2 \le q < \infty$ when $N \le 2$).
* `TauCeti.kwong_lions_vanishing_exists_cube`: Lions' vanishing lemma extracting a lattice unit
  cube carrying a quantitative lower bound on $\|u\|_{L^2(Q_k)}$.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter Function _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Lattice unit-cube cover and bounded ball overlap -/

section LatticeCover

/-- Lattice-shifted unit half-open cube $Q_k = [k_1, k_1 + 1) \times \dots \times [k_N, k_N + 1)$.
-/
def kwongUnitCube {N : ℕ} (k : Fin N → ℤ) : Set ℝ^[N] :=
  {x : ℝ^[N] | ∀ i : Fin N, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1}

/-- Integer lattice point $k \in \mathbb{Z}^N$ embedded into $\mathbb{R}^N$. -/
def kwongLatticePt {N : ℕ} (k : Fin N → ℤ) : ℝ^[N] :=
  WithLp.toLp 2 fun i : Fin N ↦ (k i : ℝ)

/-- Open ball of radius $\sqrt{N} + 1$ centered at the lattice point $k \in \mathbb{Z}^N$. -/
private def latticeBall {N : ℕ} (k : Fin N → ℤ) : Opens ℝ^[N] :=
  ⟨ball (kwongLatticePt k) (√(N : ℝ) + 1), isOpen_ball⟩

/-- Every lattice unit cube is measurable. -/
lemma kwong_measurableSet_unitCube {N : ℕ} (k : Fin N → ℤ) :
    MeasurableSet (kwongUnitCube k) := by
  have heq : kwongUnitCube k =
      ⋂ i : Fin N, {x : ℝ^[N] | (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1} := by
    ext x; simp [kwongUnitCube]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hmeas : Measurable (fun x : ℝ^[N] ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  exact (measurableSet_le measurable_const hmeas).inter (measurableSet_lt hmeas measurable_const)

private lemma iUnion_unitCube {N : ℕ} : (⋃ k : Fin N → ℤ, kwongUnitCube k) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, kwongUnitCube, mem_ofPred_eq]
  exact ⟨fun i ↦ ⌊x i⌋, fun i ↦ ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩

private lemma pairwise_disjoint_unitCube {N : ℕ} :
    Pairwise (Function.onFun Disjoint (kwongUnitCube (N := N))) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hle1 : k₁ i ≤ k₂ i := Int.lt_add_one_iff.mp (by exact_mod_cast (h1.1.trans_lt h2.2))
  have hle2 : k₂ i ≤ k₁ i := Int.lt_add_one_iff.mp (by exact_mod_cast (h2.1.trans_lt h1.2))
  exact le_antisymm hle1 hle2

/-- Translation characterization of the shifted unit cube $Q_k$. -/
lemma kwong_unitCube_eq_preimage_sub {N : ℕ} (k : Fin N → ℤ) :
    kwongUnitCube k = (fun x : ℝ^[N] ↦ x - kwongLatticePt k) ⁻¹' kwongUnitCube 0 := by
  ext x
  simp only [kwongUnitCube, mem_preimage, mem_ofPred_eq, Pi.zero_apply, Int.cast_zero, zero_add]
  refine forall_congr' fun i ↦ ?_
  have hsub : (x - kwongLatticePt k) i = x i - (k i : ℝ) := by simp [kwongLatticePt]
  rw [hsub]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The closed unit cube at the origin lies inside the open ball of radius $\sqrt{N} + 1$. -/
lemma kwong_unitCube_zero_subset_ball {N : ℕ} :
    closure (kwongUnitCube (0 : Fin N → ℤ)) ⊆ ball (0 : ℝ^[N]) (√(N : ℝ) + 1) := by
  have hsub : kwongUnitCube (0 : Fin N → ℤ) ⊆ closedBall (0 : ℝ^[N]) (√(N : ℝ)) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin N, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hi := hx i
          simp only [Pi.zero_apply, Int.cast_zero, zero_add] at hi
          rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
          nlinarith
      _ = (N : ℝ) := by simp
  exact (closure_minimal hsub isClosed_closedBall).trans (closedBall_subset_ball (by linarith))

private lemma latticePt_zero {N : ℕ} : kwongLatticePt (0 : Fin N → ℤ) = 0 := by
  ext i; simp [kwongLatticePt]

private lemma latticeBall_zero_coe {N : ℕ} :
    (latticeBall (0 : Fin N → ℤ) : Set ℝ^[N]) = ball (0 : ℝ^[N]) (√(N : ℝ) + 1) := by
  simp [latticeBall, latticePt_zero]

private lemma unitCube_subset_ball {N : ℕ} (k : Fin N → ℤ) :
    kwongUnitCube k ⊆ ball (kwongLatticePt k) (√(N : ℝ) + 1) := by
  intro x hx
  have hx0 : x - kwongLatticePt k ∈ kwongUnitCube (0 : Fin N → ℤ) := by
    rwa [kwong_unitCube_eq_preimage_sub] at hx
  have hball := kwong_unitCube_zero_subset_ball (subset_closure hx0)
  simpa [mem_ball, dist_eq_norm] using hball

private lemma tsum_indicator_ball_latticePt_le {N : ℕ} (R : ℝ) (x : ℝ^[N]) :
    (∑' k : Fin N → ℤ, (ball (kwongLatticePt k) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ≤
      ((2 * (Nat.ceil R + 1) + 1) ^ N : ℕ) := by
  set m : ℤ := ((Nat.ceil R + 1 : ℕ) : ℤ)
  let F : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun i : Fin N ↦ Finset.Icc (⌊x i⌋ - m) (⌊x i⌋ + m)
  have hsupp : ∀ k : Fin N → ℤ, k ∉ F →
      (ball (kwongLatticePt k) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    intro k hk
    refine indicator_of_notMem (fun hx ↦ hk ?_) _
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_ball, dist_eq_norm] at hx
    have hcoord : |x i - (k i : ℝ)| < R := by
      have hle : ‖x i - (k i : ℝ)‖ ≤ ‖x - kwongLatticePt k‖ := by
        simpa [kwongLatticePt] using PiLp.norm_apply_le (x - kwongLatticePt k) i
      exact (Real.norm_eq_abs _ ▸ hle).trans_lt hx
    have hRle : R ≤ (m : ℝ) - 1 := by
      have hc : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
      dsimp only [m]; push_cast; linarith
    have hfl1 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
    have hfl2 : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
    rw [abs_lt] at hcoord
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (show ((⌊x i⌋ - m : ℤ) : ℝ) ≤ (k i : ℝ) by push_cast; linarith)
    · exact_mod_cast (show (k i : ℝ) ≤ ((⌊x i⌋ + m : ℤ) : ℝ) by push_cast; linarith)
  rw [tsum_eq_sum hsupp]
  calc ∑ k ∈ F, (ball (kwongLatticePt k) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
      ≤ ∑ _k ∈ F, (1 : ℝ≥0∞) := Finset.sum_le_sum fun k _ ↦ by
        by_cases hx : x ∈ ball (kwongLatticePt k) R <;> simp [hx]
    _ = (F.card : ℝ≥0∞) := by simp
    _ = ((2 * (Nat.ceil R + 1) + 1) ^ N : ℕ) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hcard : ∀ i : Fin N, (Finset.Icc (⌊x i⌋ - m) (⌊x i⌋ + m)).card =
            2 * (Nat.ceil R + 1) + 1 := fun i ↦ by
          rw [Int.card_Icc]
          have hsub : ⌊x i⌋ + m + 1 - (⌊x i⌋ - m) = ((2 * (Nat.ceil R + 1) + 1 : ℕ) : ℤ) := by
            dsimp only [m]; push_cast; ring
          rw [hsub, Int.toNat_natCast]
        simp [hcard]

private lemma tsum_setLIntegral_ball_latticePt_le {N : ℕ} (R : ℝ)
    {g : ℝ^[N] → ℝ≥0∞} (hg : Measurable g) :
    (∑' k : Fin N → ℤ, ∫⁻ x in ball (kwongLatticePt k) R, g x) ≤
      (((2 * (Nat.ceil R + 1) + 1) ^ N : ℕ) : ℝ≥0∞) * ∫⁻ x, g x := by
  have hterm : ∀ k : Fin N → ℤ,
      (∫⁻ x in ball (kwongLatticePt k) R, g x) =
        ∫⁻ x, (ball (kwongLatticePt k) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g x := fun k ↦ by
    rw [← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ ball (kwongLatticePt k) R <;> simp [hx]
  simp_rw [hterm]
  have hmeas_k : ∀ k : Fin N → ℤ,
      AEMeasurable (fun x : ℝ^[N] ↦ (ball (kwongLatticePt k) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
        g x) volume := fun k ↦
    ((measurable_const.indicator isOpen_ball.measurableSet).mul hg).aemeasurable
  rw [← lintegral_tsum hmeas_k, ← lintegral_const_mul _ hg]
  refine lintegral_mono fun x ↦ ?_
  rw [ENNReal.tsum_mul_right]
  have hle := tsum_indicator_ball_latticePt_le R x
  gcongr

private lemma lintegral_enorm_rpow_le_of_cube_ball_bound {N : ℕ} {q : ℝ} {A B : ℝ≥0∞}
    {f : ℝ^[N] → ℝ} {E : ℝ^[N] → ℝ≥0∞} (hE_meas : Measurable E)
    (hE_tot : ∫⁻ x : ℝ^[N], E x = B)
    (hcube : ∀ k : Fin N → ℤ, (∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ q) ≤
      A * ∫⁻ x in ball (kwongLatticePt k) (√(N : ℝ) + 1), E x) :
    (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q) ≤
      A * ((((2 * (Nat.ceil (√(N : ℝ) + 1) + 1) + 1) ^ N : ℕ) : ℝ≥0∞) * B) := by
  have hdecomp : (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q) =
      ∑' k : Fin N → ℤ, ∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ q := by
    rw [← lintegral_iUnion kwong_measurableSet_unitCube pairwise_disjoint_unitCube,
      iUnion_unitCube, Measure.restrict_univ]
  rw [hdecomp]
  calc (∑' k : Fin N → ℤ, ∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ q)
      ≤ ∑' k : Fin N → ℤ, A * ∫⁻ x in ball (kwongLatticePt k) (√(N : ℝ) + 1), E x :=
        tsum_le_tsum hcube
    _ = A * ∑' k : Fin N → ℤ, ∫⁻ x in ball (kwongLatticePt k) (√(N : ℝ) + 1), E x :=
        ENNReal.tsum_mul_left
    _ ≤ A * ((((2 * (Nat.ceil (√(N : ℝ) + 1) + 1) + 1) ^ N : ℕ) : ℝ≥0∞) * B) := by
        have hov := (tsum_setLIntegral_ball_latticePt_le (√(N : ℝ) + 1) hE_meas).trans_eq
          (by rw [hE_tot])
        gcongr

end LatticeCover

/-! ### Whole-space Sobolev embedding $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$ -/

section WholeSpaceSobolev

private lemma norm_restrictL_sq_eq {N : ℕ} (U : Opens ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.restrictL (le_top : U ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))‖ ^ 2 =
      ∫ x in (U : Set ℝ^[N]), ((W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 +
        ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ ^ 2) := by
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  let uU : H¹(U) := W1p.restrictL (le_top : U ≤ ⊤Ω[N]) uH
  have hv_int : IntegrableOn (fun x ↦ (W1p.value uH x) ^ 2) (U : Set ℝ^[N]) volume :=
    ((Lp.memLp (W1p.value uH)).integrable_sq).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)
  have hg_int : IntegrableOn (fun x ↦ ‖W1p.gradient uH x‖ ^ 2) (U : Set ℝ^[N]) volume :=
    ((Lp.memLp (W1p.gradient uH)).integrable_norm_pow two_ne_zero).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)
  have h1 : (∫ x in (U : Set ℝ^[N]), (W1p.value uU x) ^ 2) =
      ∫ x in (U : Set ℝ^[N]), (W1p.value uH x) ^ 2 :=
    integral_congr_ae ((W1p.value_restrictL_ae (le_top : U ≤ ⊤Ω[N]) uH).mono
      fun _ hx ↦ by dsimp only; rw [hx])
  have h2 : (∫ x in (U : Set ℝ^[N]), ‖W1p.gradient uU x‖ ^ 2) =
      ∫ x in (U : Set ℝ^[N]), ‖W1p.gradient uH x‖ ^ 2 :=
    integral_congr_ae ((W1p.gradient_restrictL_ae (le_top : U ≤ ⊤Ω[N]) uH).mono
      fun _ hx ↦ by dsimp only; rw [hx])
  change ‖uU‖ ^ 2 = _
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    h1, h2]
  exact (integral_add hv_int hg_int).symm

private lemma norm_sq_eq_integral_energy {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    ‖u‖ ^ 2 = ∫ x : ℝ^[N], ((W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 +
      ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ ^ 2) := by
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  have hv_int : Integrable (fun x ↦ (W1p.value uH x) ^ 2) volume :=
    (Lp.memLp (W1p.value uH)).integrable_sq.mono_measure (by simp)
  have hg_int : Integrable (fun x ↦ ‖W1p.gradient uH x‖ ^ 2) volume :=
    ((Lp.memLp (W1p.gradient uH)).integrable_norm_pow two_ne_zero).mono_measure (by simp)
  change ‖uH‖ ^ 2 = _
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  simp only [Opens.coe_top, setIntegral_univ]
  exact (integral_add hv_int hg_int).symm

private lemma norm_restrictL_le_norm {N : ℕ} (U : Opens ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.restrictL (le_top : U ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))‖ ≤ ‖u‖ := by
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  have hv_int : Integrable (fun x ↦ (W1p.value uH x) ^ 2) volume :=
    (Lp.memLp (W1p.value uH)).integrable_sq.mono_measure (by simp)
  have hg_int : Integrable (fun x ↦ ‖W1p.gradient uH x‖ ^ 2) volume :=
    ((Lp.memLp (W1p.gradient uH)).integrable_norm_pow two_ne_zero).mono_measure (by simp)
  have hsq : ‖W1p.restrictL (le_top : U ≤ ⊤Ω[N]) uH‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_restrictL_sq_eq U u, norm_sq_eq_integral_energy u]
    exact setIntegral_le_integral (hv_int.add hg_int) (Eventually.of_forall fun _ ↦ by positivity)
  nlinarith [norm_nonneg (W1p.restrictL (le_top : U ≤ ⊤Ω[N]) uH), norm_nonneg u]

private lemma lintegral_energy_eq_norm_sq {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    (∫⁻ x : ℝ^[N], ENNReal.ofReal ((W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 +
      ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ ^ 2)) = ENNReal.ofReal (‖u‖ ^ 2) := by
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  have hsum : Integrable (fun x : ℝ^[N] ↦ (W1p.value uH x) ^ 2 + ‖W1p.gradient uH x‖ ^ 2) volume :=
    ((Lp.memLp (W1p.value uH)).integrable_sq.mono_measure (by simp)).add
      (((Lp.memLp (W1p.gradient uH)).integrable_norm_pow two_ne_zero).mono_measure (by simp))
  rw [norm_sq_eq_integral_energy u]
  exact (ofReal_integral_eq_lintegral_ofReal hsum (Eventually.of_forall fun _ ↦ by positivity)).symm

private lemma norm_restrictL_latticeBall_translate {N : ℕ} (k : Fin N → ℤ) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.restrictL (le_top : latticeBall (0 : Fin N → ℤ) ≤ ⊤Ω[N])
        (W1p0.translateUniv (-kwongLatticePt k) u : H¹(⊤Ω[N]))‖ =
      ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))‖ := by
  let v : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-kwongLatticePt k) u
  let fu : ℝ^[N] → ℝ := W1p.value (u : H¹(⊤Ω[N]))
  let gu : ℝ^[N] → ℝ^[N] := W1p.gradient (u : H¹(⊤Ω[N]))
  let fv : ℝ^[N] → ℝ := W1p.value (v : H¹(⊤Ω[N]))
  let gv : ℝ^[N] → ℝ^[N] := W1p.gradient (v : H¹(⊤Ω[N]))
  have hval_tr : fv =ᵐ[volume] fun x ↦ fu (x + kwongLatticePt k) := by
    simpa only [sub_neg_eq_add] using W1p0.value_translateUniv_ae (-kwongLatticePt k) u
  have hgrad_tr : gv =ᵐ[volume] fun x ↦ gu (x + kwongLatticePt k) := by
    simpa only [sub_neg_eq_add] using W1p0.gradient_translateUniv_ae (-kwongLatticePt k) u
  have hsq : ‖W1p.restrictL (le_top : latticeBall (0 : Fin N → ℤ) ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N]))‖ ^ 2 =
      ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [norm_restrictL_sq_eq (latticeBall 0) v, norm_restrictL_sq_eq (latticeBall k) u,
      latticeBall_zero_coe]
    change ∫ x in ball (0 : ℝ^[N]) (√(N : ℝ) + 1), ((fv x) ^ 2 + ‖gv x‖ ^ 2) =
      ∫ x in ball (kwongLatticePt k) (√(N : ℝ) + 1), ((fu x) ^ 2 + ‖gu x‖ ^ 2)
    have hmp := (measurePreserving_add_right (volume : Measure ℝ^[N]) (kwongLatticePt k)
      ).restrict_preimage_emb (Homeomorph.addRight (kwongLatticePt k)).measurableEmbedding
        (ball (kwongLatticePt k) (√(N : ℝ) + 1))
    have hball_pre : (fun x ↦ x + kwongLatticePt k) ⁻¹' ball (kwongLatticePt k) (√(N : ℝ) + 1) =
        ball 0 (√(N : ℝ) + 1) := by ext x; simp [mem_ball, dist_eq_norm]
    rw [hball_pre] at hmp
    rw [← hmp.integral_comp (Homeomorph.addRight (kwongLatticePt k)).measurableEmbedding
      (fun x ↦ (fu x) ^ 2 + ‖gu x‖ ^ 2)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hval_tr, ae_restrict_of_ae hgrad_tr] with x h1 h2
    rw [h1, h2]
  nlinarith [norm_nonneg (W1p.restrictL (le_top : latticeBall (0 : Fin N → ℤ) ≤ ⊤Ω[N])
      (v : H¹(⊤Ω[N]))),
    norm_nonneg (W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N])))]

/-- Pure `eLpNorm` interpolation between `L²` and `L^∞` (used for dimension `N = 1`). -/
private lemma eLpNorm_rpow_le_of_ae_norm_le {N : ℕ} {q C M : ℝ} (hq2 : 2 ≤ q) (hC : 0 < C)
    (hM : 0 ≤ M) {f : ℝ^[N] → ℝ} (hf_aesm : AEStronglyMeasurable f volume)
    (h2 : ∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((C * M) ^ 2))
    (hinf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * M) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * M) := by
  have hqpos : 0 < q := by linarith
  have hqne0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hlint : ∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q ≤ ENNReal.ofReal ((C * M) ^ q) := by
    calc ∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q
        ≤ ∫⁻ x : ℝ^[N], ENNReal.ofReal ((C * M) ^ (q - 2)) * ‖f x‖ₑ ^ (2 : ℝ) := by
          refine lintegral_mono_ae (hinf.mono fun x hx ↦ ?_)
          have hpow : ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg (q - 2) 2 (by linarith) zero_le_two]; ring_nf
          rw [hpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le hM) (by linarith)]
          have hx' : ‖f x‖ₑ ≤ ENNReal.ofReal (C * M) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx
          gcongr
      _ = ENNReal.ofReal ((C * M) ^ (q - 2)) * ∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((C * M) ^ (q - 2)) * ENNReal.ofReal ((C * M) ^ 2) := by gcongr
      _ = ENNReal.ofReal ((C * M) ^ q) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_two,
            ← Real.rpow_add_of_nonneg (mul_nonneg hC.le hM) (by linarith) zero_le_two]
          ring_nf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 ENNReal.ofReal_ne_top hf_aesm,
    ENNReal.toReal_ofReal hqpos.le]
  calc (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q) ^ (1 / q)
      ≤ (ENNReal.ofReal ((C * M) ^ q)) ^ (1 / q) := ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal (C * M) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le hM) hqpos.le,
          one_div, ENNReal.rpow_rpow_inv hqpos.ne']

/-- Pure `eLpNorm` interpolation between `L²` and `L^{p*}` for `2 ≤ q ≤ p*`. -/
private lemma eLpNorm_interp_le {N : ℕ} {q pstarR B : ℝ} (hq2 : 2 ≤ q) (hqp : q ≤ pstarR)
    (hB : 0 ≤ B) {f : ℝ^[N] → ℝ} (hf_aesm : AEStronglyMeasurable f volume)
    (h2 : eLpNorm f 2 volume ≤ ENNReal.ofReal B)
    (hstar : eLpNorm f (ENNReal.ofReal pstarR) volume ≤ ENNReal.ofReal B) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal B := by
  by_cases hq_eq2 : q = 2
  · subst hq_eq2; simpa using h2
  by_cases hq_eqstar : q = pstarR
  · subst hq_eqstar; exact hstar
  have h2ltq : 2 < q := lt_of_le_of_ne hq2 (Ne.symm hq_eq2)
  have hqltstar : q < pstarR := lt_of_le_of_ne hqp hq_eqstar
  have hpstar_gt2 : 2 < pstarR := h2ltq.trans hqltstar
  have hqpos : 0 < q := by linarith
  have hqne0 : ENNReal.ofReal q ≠ 0 := by positivity
  set θ : ℝ := (q - 2) / (pstarR - 2)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr h2ltq) (sub_pos.mpr hpstar_gt2)
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hpstar_gt2)).mpr (by linarith)
  set a : ℝ := (1 - θ) * 2
  set b : ℝ := θ * pstarR
  have hab : a + b = q := by
    dsimp only [a, b, θ]
    field_simp [(sub_pos.mpr hpstar_gt2).ne']; ring
  have ha0 : 0 < a := mul_pos (sub_pos.mpr hθ1) zero_lt_two
  have hb0 : 0 < b := mul_pos hθ0 (by linarith)
  set r1 : ℝ := 1 / (1 - θ)
  set r2 : ℝ := 1 / θ
  have hconj : Real.HolderConjugate r1 r2 := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · dsimp only [r1]; exact (one_lt_div (sub_pos.mpr hθ1)).mpr (by linarith)
    · dsimp only [r1, r2]; rw [one_div, inv_inv, one_div, inv_inv]; ring
  have hlint : ∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q ≤ ENNReal.ofReal (B ^ q) := by
    have hsplit : (fun x : ℝ^[N] ↦ ‖f x‖ₑ ^ q) = fun x ↦ ‖f x‖ₑ ^ a * ‖f x‖ₑ ^ b := by
      ext x; rw [← hab, ENNReal.rpow_add_of_nonneg a b ha0.le hb0.le]
    rw [hsplit]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (hf_aesm.eNorm.pow_const a) (hf_aesm.eNorm.pow_const b)
    have h1 : (∫⁻ x : ℝ^[N], (‖f x‖ₑ ^ a) ^ r1) ^ (1 / r1) ≤ ENNReal.ofReal B ^ a := by
      have hpeq : ∀ x, (‖f x‖ₑ ^ a) ^ r1 = ‖f x‖ₑ ^ (2 : ℝ) := fun x ↦ by
        rw [← ENNReal.rpow_mul]; congr 1; dsimp only [a, r1]; field_simp [(sub_pos.mpr hθ1).ne']
      simp_rw [hpeq]
      have h2_int : (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal B ^ (2 : ℝ) := by
        have := ENNReal.rpow_le_rpow h2 zero_le_two
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf_aesm] at this
        simpa only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_rpow two_ne_zero] using this
      calc (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / r1)
          ≤ (ENNReal.ofReal B ^ (2 : ℝ)) ^ (1 / r1) := ENNReal.rpow_le_rpow h2_int (by positivity)
        _ = ENNReal.ofReal B ^ a := by
            rw [← ENNReal.rpow_mul]; congr 1; dsimp only [a, r1]; rw [one_div_one_div]; ring
    have h2' : (∫⁻ x : ℝ^[N], (‖f x‖ₑ ^ b) ^ r2) ^ (1 / r2) ≤ ENNReal.ofReal B ^ b := by
      have hpeq : ∀ x, (‖f x‖ₑ ^ b) ^ r2 = ‖f x‖ₑ ^ pstarR := fun x ↦ by
        rw [← ENNReal.rpow_mul]; congr 1; dsimp only [b, r2]; field_simp [hθ0.ne']
      simp_rw [hpeq]
      have hs_int : (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ pstarR) ≤ ENNReal.ofReal B ^ pstarR := by
        have hpstar_pos : 0 < pstarR := by linarith
        have := ENNReal.rpow_le_rpow hstar hpstar_pos.le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hf_aesm,
          ENNReal.toReal_ofReal hpstar_pos.le, one_div,
          ENNReal.rpow_inv_rpow hpstar_pos.ne'] at this
        exact this
      calc (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ pstarR) ^ (1 / r2)
          ≤ (ENNReal.ofReal B ^ pstarR) ^ (1 / r2) := ENNReal.rpow_le_rpow hs_int (by positivity)
        _ = ENNReal.ofReal B ^ b := by
            rw [← ENNReal.rpow_mul]; congr 1; dsimp only [b, r2]; rw [one_div_one_div]; ring
    calc (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ a * ‖f x‖ₑ ^ b)
        ≤ ENNReal.ofReal B ^ a * ENNReal.ofReal B ^ b := hhold.trans (mul_le_mul' h1 h2')
      _ = ENNReal.ofReal (B ^ q) := by
          rw [← ENNReal.rpow_add_of_nonneg a b ha0.le hb0.le, hab,
            ENNReal.ofReal_rpow_of_nonneg hB hqpos.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 ENNReal.ofReal_ne_top hf_aesm,
    ENNReal.toReal_ofReal hqpos.le]
  calc (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q) ^ (1 / q)
      ≤ (ENNReal.ofReal (B ^ q)) ^ (1 / q) := ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hB hqpos.le, one_div, ENNReal.rpow_rpow_inv hqpos.ne']

private lemma transport_morrey {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q)
    {C : ℝ} (h : ∀ w : W1p (volume : Measure ℝ^[1]) ⊤Ω[1] q,
      ∀ᵐ x ∂volume, ‖W1p.value w x‖ ≤ C * ‖w‖) :
    ∀ u : W1p (volume : Measure ℝ^[1]) ⊤Ω[1] p,
      ∀ᵐ x ∂volume, ‖W1p.value u x‖ ≤ C * ‖u‖ := by
  subst hpq; exact h

/-- Morrey `L^∞` bound on `H¹(ℝ)` with `p = 2` directly. -/
private lemma morrey_ae_norm_le_dim_one :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : H¹(⊤Ω[1]), ∀ᵐ x ∂volume, ‖W1p.value u x‖ ≤ C * ‖u‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hlt : (finrank ℝ ℝ^[1] : ℝ≥0) < (2 : ℝ≥0) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  let M := W1p.morreyEmbedding (E := ℝ^[1]) (mu := volume) (p := (2 : ℝ≥0)) hlt
  refine ⟨max 1 ‖M‖, le_max_left _ _,
    transport_morrey (by norm_num : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞)) fun w ↦ ?_⟩
  filter_upwards [W1p.value_ae_eq_morreyEmbedding hlt w] with x hx
  rw [hx]
  have h1 : ‖(M w : ℝ^[1] → ℝ) x‖ ≤ ‖M‖ * ‖w‖ := calc
    ‖(M w : ℝ^[1] → ℝ) x‖ ≤ ‖(M w).toBoundedContinuousFunction‖ := by
      simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
        (M w).toBoundedContinuousFunction.norm_coe_le_norm x
    _ ≤ ‖M w‖ := HolderSpace.norm_toBoundedContinuousFunction_le _
    _ ≤ ‖M‖ * ‖w‖ := M.le_opNorm _
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))

private lemma eLpNorm_bound_dim_one {q : ℝ} (hq2 : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[1]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[1]))) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC1, hCinf⟩ := morrey_ae_norm_le_dim_one
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hCpos, fun u ↦ ?_⟩
  let uH : H¹(⊤Ω[1]) := (u : H¹(⊤Ω[1]))
  let f : ℝ^[1] → ℝ := W1p.value uH
  have hf_aesm : AEStronglyMeasurable f volume :=
    (Lp.aestronglyMeasurable (W1p.value uH)).mono_measure (by simp)
  have hinf : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * ‖u‖ := hCinf uH
  have h2 : ∫⁻ x : ℝ^[1], ‖f x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((C * ‖u‖) ^ 2) := by
    have hval_int : ∫ x : ℝ^[1], (f x) ^ 2 = ‖W1p.value uH‖ ^ 2 := by
      simpa only [Opens.coe_top, setIntegral_univ] using W1p.integral_value_sq_eq_norm_value_sq uH
    have hint_sq : Integrable (fun x : ℝ^[1] ↦ (f x) ^ 2) volume :=
      (Lp.memLp (W1p.value uH)).integrable_sq.mono_measure (by simp)
    have hlint_eq : ∫⁻ x : ℝ^[1], ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x : ℝ^[1], (f x) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two, sq_abs]
    rw [hlint_eq, hval_int]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ‖W1p.value uH‖ ≤ C * ‖u‖ :=
      (W1p.norm_value_le uH).trans (le_mul_of_one_le_left (norm_nonneg u) hC1)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact eLpNorm_rpow_le_of_ae_norm_le hq2 hCpos (norm_nonneg u) hf_aesm h2 hinf

private lemma transport_dim_two_cube {p r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p = r)
    {C : ℝ≥0} (h : ∀ w : W1p (volume : Measure ℝ^[2]) (latticeBall (0 : Fin 2 → ℤ)) r,
      eLpNorm (W1p.value w) s (volume.restrict (kwongUnitCube (0 : Fin 2 → ℤ))) ≤ C * ‖w‖ₑ) :
    ∀ w : W1p (volume : Measure ℝ^[2]) (latticeBall (0 : Fin 2 → ℤ)) p,
      eLpNorm (W1p.value w) s (volume.restrict (kwongUnitCube (0 : Fin 2 → ℤ))) ≤ C * ‖w‖ₑ := by
  subst hpr; exact h

/-- Local `L^q` embedding on `kwongUnitCube 0 ⊂ latticeBall 0` in dimension 2 with `p = 2`. -/
private lemma dim_two_local_cube_bound {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0, ∀ w : H¹(latticeBall (0 : Fin 2 → ℤ)),
      eLpNorm (W1p.value w) (ENNReal.ofReal q) (volume.restrict (kwongUnitCube (0 : Fin 2 → ℤ))) ≤
        C * ‖w‖ₑ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hVc : IsCompact (closure (kwongUnitCube (0 : Fin 2 → ℤ))) :=
    (isCompact_closedBall (0 : ℝ^[2]) (√(2 : ℝ) + 1)).of_isClosed_subset isClosed_closure
      (kwong_unitCube_zero_subset_ball.trans ball_subset_closedBall)
  have hVB : closure (kwongUnitCube (0 : Fin 2 → ℤ)) ⊆
      (latticeBall (0 : Fin 2 → ℤ) : Set ℝ^[2]) := by
    rw [latticeBall_zero_coe]; exact kwong_unitCube_zero_subset_ball
  let sq : ℝ≥0 := ⟨q, by linarith⟩
  have h2sq : (2 : ℝ≥0) ≤ sq := by exact_mod_cast hq
  have hgap : ((2 : ℝ≥0) : ℝ)⁻¹ - (sq : ℝ)⁻¹ < (finrank ℝ ℝ^[2] : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    change (2 : ℝ)⁻¹ - q⁻¹ < (2 : ℝ)⁻¹
    linarith [inv_pos.mpr (show (0 : ℝ) < q by linarith)]
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := volume)
    (Ω := latticeBall (0 : Fin 2 → ℤ)) (q := (2 : ℝ≥0)) (s := sq) h2sq hgap hVc hVB
  have hsq_eq : (sq : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]; rfl
  refine ⟨C, transport_dim_two_cube (by norm_num : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞)) fun w' ↦ ?_⟩
  simpa only [hsq_eq] using hC w'

private lemma eLpNorm_restrict_unitCube_le_of_dim_two {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0, ∀ (k : Fin 2 → ℤ) (u : H₀¹(⊤Ω[2])),
      eLpNorm (W1p.value (u : H¹(⊤Ω[2]))) (ENNReal.ofReal q) (volume.restrict (kwongUnitCube k)) ≤
        C * ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[2]) (u : H¹(⊤Ω[2]))‖ₑ := by
  obtain ⟨C, hC⟩ := dim_two_local_cube_bound hq
  refine ⟨C, fun k u ↦ ?_⟩
  let v : H₀¹(⊤Ω[2]) := W1p0.translateUniv (-kwongLatticePt k) u
  let vB0 : H¹(latticeBall (0 : Fin 2 → ℤ)) :=
    W1p.restrictL (le_top : latticeBall (0 : Fin 2 → ℤ) ≤ ⊤Ω[2]) (v : H¹(⊤Ω[2]))
  let fu : ℝ^[2] → ℝ := W1p.value (u : H¹(⊤Ω[2]))
  let fv : ℝ^[2] → ℝ := W1p.value (v : H¹(⊤Ω[2]))
  let fvB : ℝ^[2] → ℝ := W1p.value vB0
  have hval_tr : fv =ᵐ[volume] fun x ↦ fu (x + kwongLatticePt k) := by
    simpa only [sub_neg_eq_add] using W1p0.value_translateUniv_ae (-kwongLatticePt k) u
  have hres_ae : fvB =ᵐ[volume.restrict (kwongUnitCube (0 : Fin 2 → ℤ))] fv := by
    have hsub : kwongUnitCube (0 : Fin 2 → ℤ) ⊆ (latticeBall (0 : Fin 2 → ℤ) : Set ℝ^[2]) := by
      rw [latticeBall_zero_coe]; exact subset_closure.trans kwong_unitCube_zero_subset_ball
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (W1p.value_restrictL_ae (le_top : latticeBall (0 : Fin 2 → ℤ) ≤ ⊤Ω[2]) (v : H¹(⊤Ω[2])))
  have hmp := (measurePreserving_add_right (volume : Measure ℝ^[2]) (kwongLatticePt k)
    ).restrict_preimage_emb (Homeomorph.addRight (kwongLatticePt k)).measurableEmbedding
      (kwongUnitCube k)
  have hcube_pre : (fun x ↦ x + kwongLatticePt k) ⁻¹' kwongUnitCube k =
      kwongUnitCube (0 : Fin 2 → ℤ) := by
    rw [kwong_unitCube_eq_preimage_sub]; ext x; simp
  rw [hcube_pre] at hmp
  have hfu_aesm : AEStronglyMeasurable fu (volume.restrict (kwongUnitCube k)) :=
    (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  have heLp : eLpNorm fu (ENNReal.ofReal q) (volume.restrict (kwongUnitCube k)) =
      eLpNorm fvB (ENNReal.ofReal q) (volume.restrict (kwongUnitCube (0 : Fin 2 → ℤ))) := by
    rw [eLpNorm_congr_ae hres_ae, eLpNorm_congr_ae (ae_restrict_of_ae hval_tr)]
    exact (eLpNorm_comp_measurePreserving hfu_aesm hmp).symm
  have hnorm_eq : ‖vB0‖ = ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[2]) (u : H¹(⊤Ω[2]))‖ :=
    norm_restrictL_latticeBall_translate k u
  have henorm_eq : ‖vB0‖ₑ = ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[2]) (u : H¹(⊤Ω[2]))‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, hnorm_eq]
  change eLpNorm fu (ENNReal.ofReal q) (volume.restrict (kwongUnitCube k)) ≤ _
  rw [heLp]
  exact (hC vB0).trans_eq (congrArg (fun t : ℝ≥0∞ ↦ (C : ℝ≥0∞) * t) henorm_eq)

private lemma dim_two_cube_alg {q C₀ uNorm nB : ℝ} (hq2 : 2 ≤ q) (hC₀ : 0 ≤ C₀)
    (hnB : 0 ≤ nB) (hle : nB ≤ uNorm) :
    (C₀ * nB) ^ q ≤ ((C₀ + 1) ^ q * uNorm ^ (q - 2)) * nB ^ 2 := by
  have hqpos : 0 < q := by linarith
  rw [Real.mul_rpow hC₀ hnB]
  have hC0le : C₀ ^ q ≤ (C₀ + 1) ^ q := Real.rpow_le_rpow hC₀ (by linarith) hqpos.le
  have hnr_pow : nB ^ q ≤ uNorm ^ (q - 2) * nB ^ 2 := by
    calc nB ^ q = nB ^ ((q - 2) + 2) := by ring_nf
      _ = nB ^ (q - 2) * nB ^ (2 : ℝ) :=
          Real.rpow_add_of_nonneg hnB (by linarith) zero_le_two
      _ ≤ uNorm ^ (q - 2) * nB ^ 2 := by
          rw [Real.rpow_two]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hnB hle (by linarith)) (sq_nonneg _)
  calc C₀ ^ q * nB ^ q
      ≤ (C₀ + 1) ^ q * (uNorm ^ (q - 2) * nB ^ 2) :=
        mul_le_mul hC0le hnr_pow (by positivity) (by positivity)
    _ = ((C₀ + 1) ^ q * uNorm ^ (q - 2)) * nB ^ 2 := by ring

private lemma dim_two_final_eq {q C₀ uNorm : ℝ} {K : ℕ} (hq2 : 2 ≤ q) (hC₀ : 0 ≤ C₀)
    (hu : 0 ≤ uNorm) (hKpos : 0 < K) :
    ENNReal.ofReal ((C₀ + 1) ^ q * uNorm ^ (q - 2)) *
        ((K : ℝ≥0∞) * ENNReal.ofReal (uNorm ^ 2)) =
      ENNReal.ofReal ((((C₀ + 1) * (K : ℝ) ^ (1 / q)) * uNorm) ^ q) := by
  have hqpos : 0 < q := by linarith
  have hKreal : 0 < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hC1 : 0 < C₀ + 1 := by linarith
  have hCpos : 0 < (C₀ + 1) * (K : ℝ) ^ (1 / q) :=
    mul_pos hC1 (Real.rpow_pos_of_pos hKreal _)
  have hpre_nn : 0 ≤ (C₀ + 1) ^ q * uNorm ^ (q - 2) :=
    mul_nonneg (Real.rpow_nonneg hC1.le _) (Real.rpow_nonneg hu _)
  rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K),
    ← ENNReal.ofReal_mul hpre_nn]
  congr 1
  rw [Real.mul_rpow hCpos.le hu, Real.mul_rpow hC1.le (Real.rpow_nonneg hKreal.le _),
    ← Real.rpow_mul hKreal.le, one_div_mul_cancel hqpos.ne', Real.rpow_one]
  have huq : uNorm ^ q = uNorm ^ (q - 2) * uNorm ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hu (by linarith) zero_le_two]
    ring_nf
  rw [huq]
  ring

private lemma eLpNorm_bound_dim_two {q : ℝ} (hq2 : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[2]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[2]))) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * ‖u‖) := by
  have hqpos : 0 < q := by linarith
  have hqne0 : ENNReal.ofReal q ≠ 0 := by positivity
  obtain ⟨C₀, hC₀⟩ := eLpNorm_restrict_unitCube_le_of_dim_two hq2
  let K : ℕ := (2 * (Nat.ceil (√((2 : ℕ) : ℝ) + 1) + 1) + 1) ^ 2
  have hKpos : 0 < K := pow_pos (Nat.succ_pos _) 2
  have hKreal : 0 < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let C : ℝ := ((C₀ : ℝ) + 1) * (K : ℝ) ^ (1 / q)
  have hCpos : 0 < C :=
    mul_pos (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg C₀) zero_lt_one)
      (Real.rpow_pos_of_pos hKreal _)
  refine ⟨C, hCpos, fun u ↦ ?_⟩
  let uH : H¹(⊤Ω[2]) := (u : H¹(⊤Ω[2]))
  let f : ℝ^[2] → ℝ := W1p.value uH
  let g : ℝ^[2] → ℝ^[2] := W1p.gradient uH
  have hf_aesm : AEStronglyMeasurable f volume :=
    (Lp.aestronglyMeasurable (W1p.value uH)).mono_measure (by simp)
  have hfg_int : Integrable (fun x : ℝ^[2] ↦ (f x) ^ 2 + ‖g x‖ ^ 2) volume :=
    ((Lp.memLp (W1p.value uH)).integrable_sq.mono_measure (by simp)).add
      (((Lp.memLp (W1p.gradient uH)).integrable_norm_pow two_ne_zero).mono_measure (by simp))
  have hterm : ∀ k : Fin 2 → ℤ,
      (∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ q) ≤
        ENNReal.ofReal (((C₀ : ℝ) + 1) ^ q * ‖u‖ ^ (q - 2)) *
          ∫⁻ x in ball (kwongLatticePt k) (√((2 : ℕ) : ℝ) + 1),
            ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) := fun k ↦ by
    have hlhs : ∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ q =
        eLpNorm f (ENNReal.ofReal q) (volume.restrict (kwongUnitCube k)) ^ q := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 ENNReal.ofReal_ne_top
        (hf_aesm.mono_measure Measure.restrict_le_self),
        ENNReal.toReal_ofReal hqpos.le, one_div, ENNReal.rpow_inv_rpow hqpos.ne']
    have hpow : ∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ q ≤
        ((C₀ : ℝ≥0∞) * ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[2]) uH‖ₑ) ^ q :=
      hlhs.le.trans (ENNReal.rpow_le_rpow (hC₀ k u) hqpos.le)
    let nB : ℝ := ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[2]) uH‖
    have hnr_le : nB ≤ ‖u‖ := norm_restrictL_le_norm (latticeBall k) u
    have hlint_bk : ∫⁻ x in ball (kwongLatticePt k) (√((2 : ℕ) : ℝ) + 1),
          ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) = ENNReal.ofReal (nB ^ 2) := by
      have hsq : nB ^ 2 = ∫ x in ball (kwongLatticePt k) (√((2 : ℕ) : ℝ) + 1),
          ((f x) ^ 2 + ‖g x‖ ^ 2) := norm_restrictL_sq_eq (latticeBall k) u
      rw [hsq, ofReal_integral_eq_lintegral_ofReal hfg_int.integrableOn
        (Eventually.of_forall fun _ ↦ by positivity)]
    have hpre_nn : 0 ≤ ((C₀ : ℝ) + 1) ^ q * ‖u‖ ^ (q - 2) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [NNReal.coe_nonneg C₀]) _)
        (Real.rpow_nonneg (norm_nonneg u) _)
    rw [hlint_bk, ← ENNReal.ofReal_mul hpre_nn]
    have hrhs_eq : ((C₀ : ℝ≥0∞) * ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[2]) uH‖ₑ) ^ q =
        ENNReal.ofReal (((C₀ : ℝ) * nB) ^ q) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg C₀),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (NNReal.coe_nonneg C₀) (norm_nonneg _)) hqpos.le]
    exact (hpow.trans_eq hrhs_eq).trans (ENNReal.ofReal_le_ofReal
      (dim_two_cube_alg hq2 (NNReal.coe_nonneg C₀) (norm_nonneg _) hnr_le))
  have hmeas_g : Measurable fun x : ℝ^[2] ↦ ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) :=
    (((Lp.stronglyMeasurable (W1p.value uH)).measurable.pow_const 2).add
      ((Lp.stronglyMeasurable (W1p.gradient uH)).measurable.norm.pow_const 2)).ennreal_ofReal
  have htot : ∫⁻ x : ℝ^[2], ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) :=
    lintegral_energy_eq_norm_sq u
  have hlint : ∫⁻ x : ℝ^[2], ‖f x‖ₑ ^ q ≤ ENNReal.ofReal ((C * ‖u‖) ^ q) :=
    (lintegral_enorm_rpow_le_of_cube_ball_bound hmeas_g htot hterm).trans_eq
      (dim_two_final_eq hq2 (NNReal.coe_nonneg C₀) (norm_nonneg u) hKpos)
  change eLpNorm f (ENNReal.ofReal q) volume ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 ENNReal.ofReal_ne_top hf_aesm,
    ENNReal.toReal_ofReal hqpos.le]
  have hrpow_inv : ∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal (x ^ q)) ^ (1 / q) = ENNReal.ofReal x :=
    fun x hx ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg hx hqpos.le, one_div, ENNReal.rpow_rpow_inv hqpos.ne']
  exact (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq
    (hrpow_inv (C * ‖u‖) (mul_nonneg hCpos.le (norm_nonneg u)))

/-- Helper extracting `eLpNorm (h : Lp ℝ r (volume.restrict ↑⊤)) r volume = ENNReal.ofReal ‖h‖`. -/
private lemma eLpNorm_lp_top_eq_ofReal_norm {N : ℕ} {r : ℝ≥0∞}
    (h : Lp ℝ r ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]))) :
    eLpNorm (h : ℝ^[N] → ℝ) r volume = ENNReal.ofReal ‖h‖ := by
  have hvol : (volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N]) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have h1 : eLpNorm (h : ℝ^[N] → ℝ) r ((volume : Measure ℝ^[N]).restrict (⊤Ω[N] : Set ℝ^[N])) =
      ENNReal.ofReal ‖h‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top h)]
  simpa only [hvol] using h1

private lemma eLpNorm_bound_dim_ge_three {N : ℕ} (hN3 : 3 ≤ N) {q : ℝ}
    (hq2 : 2 ≤ q) (hqle : q ≤ sobolevCriticalExp N) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[N]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * ‖u‖) := by
  set pstarR : ℝ := sobolevCriticalExp N
  have hN2pos : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpstar_gt2 : 2 < pstarR := by
    rw [show pstarR = 2 * (N : ℝ) / ((N : ℝ) - 2) from sobolevCriticalExp_def N,
      lt_div_iff₀ hN2pos]
    linarith
  set pstar : ℝ≥0∞ := ENNReal.ofReal pstarR
  have hpstar_ne_top : pstar ≠ ∞ := ENNReal.ofReal_ne_top
  have hexp : pstar⁻¹ + (finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    have h1 : pstar⁻¹ = ENNReal.ofReal (((N : ℝ) - 2) / (2 * (N : ℝ))) := by
      rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < pstarR)]
      congr 1
      rw [show pstarR = 2 * (N : ℝ) / ((N : ℝ) - 2) from sobolevCriticalExp_def N, inv_div]
    have h2 : ((N : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / (N : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hNpos, one_div]
    have h3 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos zero_lt_two, one_div]
    rw [h1, h2, h3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp [hNpos.ne']; ring
  set S : ℝ := max 1 (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℝ^[N]) (2 : ℝ≥0∞).toReal)
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hS1 : 1 ≤ S := le_max_left _ _
  refine ⟨S, hSpos, fun u ↦ ?_⟩
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  let f : ℝ^[N] → ℝ := W1p.value uH
  have hf_aesm : AEStronglyMeasurable f volume :=
    (Lp.aestronglyMeasurable (W1p.value uH)).mono_measure (by simp)
  have hsob_norm : eLpNorm f pstar volume ≤ ENNReal.ofReal (S * ‖u‖) := by
    let emb := W1p.sobolevEmbeddingTopL (mu := volume) (p := 2) hpstar_ne_top hexp uH
    have hcoe : (emb : ℝ^[N] → ℝ) =ᵐ[volume] f := by
      have hc := W1p.coeFn_sobolevEmbeddingTopL (mu := volume) (p := 2) hpstar_ne_top hexp uH
      exact hc.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have hle := W1p.norm_sobolevEmbeddingTopL_le (mu := volume) (p := 2) hpstar_ne_top hexp uH
    rw [← eLpNorm_congr_ae hcoe, eLpNorm_lp_top_eq_ofReal_norm emb]
    refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
    exact mul_le_mul (le_max_right _ _) (W1p.norm_gradient_le uH) (norm_nonneg _) hSpos.le
  have h2_norm : eLpNorm f 2 volume ≤ ENNReal.ofReal (S * ‖u‖) := by
    rw [show eLpNorm f 2 volume = ENNReal.ofReal ‖W1p.value uH‖ from
      eLpNorm_lp_top_eq_ofReal_norm (W1p.value uH)]
    exact ENNReal.ofReal_le_ofReal ((W1p.norm_value_le uH).trans
      (le_mul_of_one_le_left (norm_nonneg u) hS1))
  exact eLpNorm_interp_le hq2 hqle (mul_nonneg hSpos.le (norm_nonneg u)) hf_aesm h2_norm hsob_norm

/-- **Whole-space Sobolev embedding** $H^1(\mathbb{R}^N) \hookrightarrow L^q(\mathbb{R}^N)$ for
every $N \ge 1$ and $2 \le q$ with $q \le 2^*(N)$ when $N \ge 3$. -/
theorem kwong_memLp_of_le_sobolevCritical {N : ℕ} (hN : 1 ≤ N) {q : ℝ}
    (hq2 : 2 ≤ q) (hqstar : 3 ≤ N → q ≤ sobolevCriticalExp N) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[N]),
      MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal q) volume ∧
      Integrable (fun x : ℝ^[N] ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ q) volume ∧
      (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ q) ≤ (C * ‖u‖) ^ q := by
  have hqpos : 0 < q := by linarith
  have hqne0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hbound : ∃ C : ℝ, 0 < C ∧ ∀ u : H₀¹(⊤Ω[N]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * ‖u‖) := by
    by_cases hN1 : N = 1
    · subst hN1; exact eLpNorm_bound_dim_one hq2
    by_cases hN2 : N = 2
    · subst hN2; exact eLpNorm_bound_dim_two hq2
    exact eLpNorm_bound_dim_ge_three (by omega) hq2 (hqstar (by omega))
  obtain ⟨C, hC, hCu⟩ := hbound
  refine ⟨C, hC, fun u ↦ ?_⟩
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  let f : ℝ^[N] → ℝ := W1p.value uH
  have hval_aesm : AEStronglyMeasurable f volume :=
    (Lp.aestronglyMeasurable (W1p.value uH)).mono_measure (by simp)
  have hCu' : eLpNorm f (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * ‖u‖) := hCu u
  have hmem : MemLp f (ENNReal.ofReal q) volume :=
    (memLp_iff_eLpNorm_of_ne_zero hqne0).mpr (hCu'.trans_lt ENNReal.ofReal_lt_top)
  have hint_lint : (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q) ≤ ENNReal.ofReal ((C * ‖u‖) ^ q) := by
    have hpow := ENNReal.rpow_le_rpow hCu' hqpos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 ENNReal.ofReal_ne_top hval_aesm,
      ENNReal.toReal_ofReal hqpos.le, one_div, ENNReal.rpow_inv_rpow hqpos.ne',
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (norm_nonneg u)) hqpos.le] at hpow
    exact hpow
  have hmeas_q : AEStronglyMeasurable (fun x : ℝ^[N] ↦ |f x| ^ q) volume :=
    (hval_aesm.norm.aemeasurable.pow_const q).aestronglyMeasurable
  have hpt : ∀ x : ℝ^[N], ENNReal.ofReal (|f x| ^ q) = ‖f x‖ₑ ^ q := fun x ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le, ← Real.norm_eq_abs, ofReal_norm]
  have hlint_eq : (∫⁻ x : ℝ^[N], ‖|f x| ^ q‖ₑ) = ∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ q :=
    lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), hpt x]
  have hint : Integrable (fun x : ℝ^[N] ↦ |f x| ^ q) volume :=
    ⟨hmeas_q, hlint_eq.trans_lt (hint_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_le : (∫ x : ℝ^[N], |f x| ^ q) ≤ (C * ‖u‖) ^ q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hmeas_q]
    have h1 : (∫⁻ x : ℝ^[N], ENNReal.ofReal (|f x| ^ q)) ≤ ENNReal.ofReal ((C * ‖u‖) ^ q) :=
      (lintegral_congr hpt).trans_le hint_lint
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact ⟨hmem, hint, hint_le⟩

end WholeSpaceSobolev

/-! ### Lions' vanishing lemma -/

section LionsVanishing

private lemma eLpNorm_restrict_unitCube_le_any {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq2 : 2 ≤ q)
    (hqstar : 3 ≤ N → q ≤ sobolevCriticalExp N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin N → ℤ) (u : H₀¹(⊤Ω[N])),
      (∫ x in kwongUnitCube k, |W1p.value (u : H¹(⊤Ω[N])) x| ^ q) ≤
        (C * ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))‖) ^ q := by
  have hVc : IsCompact (closure (kwongUnitCube (0 : Fin N → ℤ))) :=
    (isCompact_closedBall (0 : ℝ^[N]) (√(N : ℝ) + 1)).of_isClosed_subset isClosed_closure
      (kwong_unitCube_zero_subset_ball.trans ball_subset_closedBall)
  have hVB : closure (kwongUnitCube (0 : Fin N → ℤ)) ⊆
      (latticeBall (0 : Fin N → ℤ) : Set ℝ^[N]) := by
    rw [latticeBall_zero_coe]; exact kwong_unitCube_zero_subset_ball
  obtain ⟨U, -, hVU, T, hTrep⟩ :=
    W1p.exists_zeroBoundaryLocalization (μ := volume) (Ω := latticeBall (0 : Fin N → ℤ)) (p := 2)
      ENNReal.ofNat_ne_top hVc hVB
  obtain ⟨Cs, hCs_pos, hCs⟩ := kwong_memLp_of_le_sobolevCritical hN hq2 hqstar
  have hqpos : 0 < q := by linarith
  refine ⟨Cs * (‖T‖ + 1), mul_pos hCs_pos (by positivity), fun k u ↦ ?_⟩
  let v : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-kwongLatticePt k) u
  let vB0 : H¹(latticeBall (0 : Fin N → ℤ)) :=
    W1p.restrictL (le_top : latticeBall (0 : Fin N → ℤ) ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N]))
  let w : H₀¹(⊤Ω[N]) := W1p0.extendByZeroL (le_top : U ≤ ⊤Ω[N]) (T vB0)
  let fu : ℝ^[N] → ℝ := W1p.value (u : H¹(⊤Ω[N]))
  let fv : ℝ^[N] → ℝ := W1p.value (v : H¹(⊤Ω[N]))
  let fvB : ℝ^[N] → ℝ := W1p.value vB0
  let fT : ℝ^[N] → ℝ := W1p.value (T vB0).val
  let fw : ℝ^[N] → ℝ := W1p.value (w : H¹(⊤Ω[N]))
  have hval_tr : fv =ᵐ[volume] fun x ↦ fu (x + kwongLatticePt k) := by
    simpa only [sub_neg_eq_add] using W1p0.value_translateUniv_ae (-kwongLatticePt k) u
  have h1 : fw =ᵐ[volume.restrict (kwongUnitCube (0 : Fin N → ℤ))] fT := by
    have hres := coeFn_extendByZeroLpₗᵢ_restrict (μ := volume) ℝ U.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤Ω[N])) (W1p.value (T vB0).val)
    change (W1p.value (W1p0.extendByZeroL (le_top : U ≤ ⊤Ω[N]) (T vB0) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[_] _
    rw [W1p0.value_extendByZeroL (le_top : U ≤ ⊤Ω[N]) (T vB0)]
    exact ae_restrict_of_ae_restrict_of_subset hVU hres
  have h2 : fT =ᵐ[volume.restrict (kwongUnitCube (0 : Fin N → ℤ))] fvB := hTrep vB0
  have h3 : fvB =ᵐ[volume.restrict (kwongUnitCube (0 : Fin N → ℤ))] fv := by
    have hsub : kwongUnitCube (0 : Fin N → ℤ) ⊆ (latticeBall (0 : Fin N → ℤ) : Set ℝ^[N]) := by
      rw [latticeBall_zero_coe]; exact subset_closure.trans kwong_unitCube_zero_subset_ball
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (W1p.value_restrictL_ae (le_top : latticeBall (0 : Fin N → ℤ) ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N])))
  have hw_ae : fw =ᵐ[volume.restrict (kwongUnitCube (0 : Fin N → ℤ))]
      fun x ↦ fu (x + kwongLatticePt k) :=
    ((h1.trans h2).trans h3).trans (ae_restrict_of_ae hval_tr)
  have hint_eq : (∫ x in kwongUnitCube k, |fu x| ^ q) =
      ∫ x in kwongUnitCube (0 : Fin N → ℤ), |fw x| ^ q := by
    have hmp := (measurePreserving_add_right (volume : Measure ℝ^[N]) (kwongLatticePt k)
      ).restrict_preimage_emb (Homeomorph.addRight (kwongLatticePt k)).measurableEmbedding
        (kwongUnitCube k)
    have hcube_pre : (fun x ↦ x + kwongLatticePt k) ⁻¹' kwongUnitCube k =
        kwongUnitCube (0 : Fin N → ℤ) := by
      rw [kwong_unitCube_eq_preimage_sub]; ext x; simp
    rw [hcube_pre] at hmp
    rw [← hmp.integral_comp (Homeomorph.addRight (kwongLatticePt k)).measurableEmbedding
      (fun x ↦ |fu x| ^ q)]
    exact integral_congr_ae (hw_ae.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hw_norm : ‖w‖ ≤ (‖T‖ + 1) * ‖vB0‖ := by
    have hn : ‖w‖ = ‖T vB0‖ := W1p0.norm_extendByZeroL (le_top : U ≤ ⊤Ω[N]) (T vB0)
    rw [hn]
    exact (T.le_opNorm vB0).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hvB0_norm : ‖vB0‖ = ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))‖ :=
    norm_restrictL_latticeBall_translate k u
  calc (∫ x in kwongUnitCube k, |fu x| ^ q)
      = ∫ x in kwongUnitCube (0 : Fin N → ℤ), |fw x| ^ q := hint_eq
    _ ≤ ∫ x : ℝ^[N], |fw x| ^ q :=
        setIntegral_le_integral (hCs w).2.1 (Eventually.of_forall fun _ ↦ by positivity)
    _ ≤ (Cs * ‖w‖) ^ q := (hCs w).2.2
    _ ≤ (Cs * ((‖T‖ + 1) * ‖vB0‖)) ^ q :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hw_norm hCs_pos.le) hqpos.le
    _ = ((Cs * (‖T‖ + 1)) * ‖vB0‖) ^ q := by congr 1; ring
    _ = ((Cs * (‖T‖ + 1)) *
          ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))‖) ^ q :=
        congrArg (fun t : ℝ ↦ ((Cs * (‖T‖ + 1)) * t) ^ q) hvB0_norm

/-- Elementary Hölder + exponent-splitting bound on a single unit cube for Lions' vanishing lemma.
-/
private lemma lions_cube_bound {N : ℕ} {p q a b C M δ : ℝ} (hp2 : 2 < p) (hqpos : 0 < q)
    (hC : 0 < C) (hδ : 0 < δ) (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b = p)
    (hconj : Real.HolderConjugate (2 / a) (q / b))
    {f : ℝ^[N] → ℝ} {k : Fin N → ℤ} {nB : ℝ} (hnB_nn : 0 ≤ nB) (hnB_le_M : nB ≤ M)
    (hf_aesm : AEStronglyMeasurable f (volume.restrict (kwongUnitCube k)))
    (hint2 : IntegrableOn (fun x ↦ (f x) ^ 2) (kwongUnitCube k) volume)
    (hintq : IntegrableOn (fun x ↦ |f x| ^ q) (kwongUnitCube k) volume)
    (h2_le_B : (∫ x in kwongUnitCube k, (f x) ^ 2) ≤ nB ^ 2)
    (h2_le_δ : (∫ x in kwongUnitCube k, (f x) ^ 2) ≤ δ)
    (hq_le : (∫ x in kwongUnitCube k, |f x| ^ q) ≤ (C * nB) ^ q) :
    (∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ p) ≤
      ENNReal.ofReal (δ ^ (min a (p - 2) / 2) * max (C ^ b * M ^ (b - 2)) (C ^ b) * nB ^ 2) := by
  set n2 : ℝ := √(∫ x in kwongUnitCube k, (f x) ^ 2)
  have hn2_nn : 0 ≤ n2 := Real.sqrt_nonneg _
  have hn2_le_δ : n2 ≤ √δ := Real.sqrt_le_sqrt h2_le_δ
  have hn2_le_nB : n2 ≤ nB := (Real.sqrt_le_sqrt h2_le_B).trans_eq (Real.sqrt_sq hnB_nn)
  set r1 : ℝ := 2 / a
  set r2 : ℝ := q / b
  have hhold : (∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ p) ≤ ENNReal.ofReal (n2 ^ a * (C * nB) ^ b) := by
    have hsplit : (fun x : ℝ^[N] ↦ ‖f x‖ₑ ^ p) = fun x ↦ ‖f x‖ₑ ^ a * ‖f x‖ₑ ^ b := by
      ext x; rw [← hab, ENNReal.rpow_add_of_nonneg a b ha0.le hb0.le]
    rw [hsplit]
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (kwongUnitCube k)) hconj
      (hf_aesm.eNorm.pow_const a) (hf_aesm.eNorm.pow_const b)
    have h1 : (∫⁻ x in kwongUnitCube k, (‖f x‖ₑ ^ a) ^ r1) ^ (1 / r1) =
        ENNReal.ofReal (n2 ^ a) := by
      have hpeq : ∀ x, (‖f x‖ₑ ^ a) ^ r1 = ENNReal.ofReal ((f x) ^ 2) := fun x ↦ by
        rw [← ENNReal.rpow_mul, show a * r1 = 2 by dsimp only [r1]; field_simp [ha0.ne'],
          ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
          Real.rpow_two, sq_abs]
      simp_rw [hpeq]
      rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
        show (1 / r1 : ℝ) = a / 2 by dsimp only [r1]; field_simp [ha0.ne'],
        show n2 ^ a = (∫ x in kwongUnitCube k, (f x) ^ 2) ^ (a / 2) by
          dsimp only [n2]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
          congr 1; ring]
    have h2 : (∫⁻ x in kwongUnitCube k, (‖f x‖ₑ ^ b) ^ r2) ^ (1 / r2) ≤
        ENNReal.ofReal ((C * nB) ^ b) := by
      have hpeq : ∀ x, (‖f x‖ₑ ^ b) ^ r2 = ENNReal.ofReal (|f x| ^ q) := fun x ↦ by
        rw [← ENNReal.rpow_mul, show b * r2 = q by dsimp only [r2]; field_simp [hb0.ne'],
          ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le]
      simp_rw [hpeq]
      rw [← ofReal_integral_eq_lintegral_ofReal hintq (Eventually.of_forall fun _ ↦ by positivity),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1r2 : 1 / r2 = b / q := by dsimp only [r2]; field_simp [hb0.ne']
      rw [h1r2]
      calc (∫ x in kwongUnitCube k, |f x| ^ q) ^ (b / q)
          ≤ ((C * nB) ^ q) ^ (b / q) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hq_le (by positivity)
        _ = (C * nB) ^ b := by
            rw [← Real.rpow_mul (mul_nonneg hC.le hnB_nn), mul_div_cancel₀ _ hqpos.ne']
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hh.trans (mul_le_mul' h1.le h2)
  refine hhold.trans (ENNReal.ofReal_le_ofReal ?_)
  set σ : ℝ := min a (p - 2)
  have hδ_pow_eq : (√δ) ^ σ = δ ^ (σ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]; congr 1; ring
  rcases le_or_gt 2 b with hb2 | hb2
  · have hσ_eq : σ = a := min_eq_left (by linarith)
    have h1 : n2 ^ a ≤ δ ^ (σ / 2) := by
      rw [← hδ_pow_eq, hσ_eq]
      exact Real.rpow_le_rpow hn2_nn hn2_le_δ ha0.le
    have h2 : (C * nB) ^ b ≤ (C ^ b * M ^ (b - 2)) * nB ^ 2 := by
      rw [Real.mul_rpow hC.le hnB_nn, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc nB ^ b = nB ^ ((b - 2) + 2) := by ring_nf
        _ = nB ^ (b - 2) * nB ^ (2 : ℝ) := Real.rpow_add_of_nonneg hnB_nn (by linarith) zero_le_two
        _ ≤ M ^ (b - 2) * nB ^ 2 := by
            rw [Real.rpow_two]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hnB_nn hnB_le_M (by linarith)) (sq_nonneg _)
    calc n2 ^ a * (C * nB) ^ b
        ≤ δ ^ (σ / 2) * ((C ^ b * M ^ (b - 2)) * nB ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ δ ^ (σ / 2) * (max (C ^ b * M ^ (b - 2)) (C ^ b) * nB ^ 2) := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring
  · have hσ_eq : σ = p - 2 := min_eq_right (by linarith)
    have ha_split : a = (p - 2) + (2 - b) := by linarith
    have h1 : n2 ^ (p - 2) ≤ δ ^ (σ / 2) := by
      rw [← hδ_pow_eq, hσ_eq]
      exact Real.rpow_le_rpow hn2_nn hn2_le_δ (sub_pos.mpr hp2).le
    have h2 : n2 ^ (2 - b) * (C * nB) ^ b ≤ C ^ b * nB ^ 2 := by
      rw [Real.mul_rpow hC.le hnB_nn]
      calc n2 ^ (2 - b) * (C ^ b * nB ^ b) = C ^ b * (n2 ^ (2 - b) * nB ^ b) := by ring
        _ ≤ C ^ b * (nB ^ (2 - b) * nB ^ b) := by gcongr
        _ = C ^ b * nB ^ 2 := by
            rw [← Real.rpow_add_of_nonneg hnB_nn (by linarith) hb0.le]; ring_nf; rw [Real.rpow_two]
    calc n2 ^ a * (C * nB) ^ b
        = n2 ^ (p - 2) * (n2 ^ (2 - b) * (C * nB) ^ b) := by
          rw [ha_split, Real.rpow_add_of_nonneg hn2_nn (by linarith) (by linarith)]; ring
      _ ≤ δ ^ (σ / 2) * (C ^ b * nB ^ 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ δ ^ (σ / 2) * (max (C ^ b * M ^ (b - 2)) (C ^ b) * nB ^ 2) := by
          gcongr; exact le_max_right _ _
      _ = _ := by ring

/-- **Lions' vanishing lemma**: if $u \in H^1(\mathbb{R}^N)$ has bounded $H^1$-norm and positive
$L^p$-integral in the energy-subcritical regime, then some lattice unit cube carries a quantitative
lower bound on $\|u\|_{L^2(Q_k)}$. -/
theorem kwong_lions_vanishing_exists_cube {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : H₀¹(⊤Ω[N]), ‖u‖ ≤ M →
      η ≤ (∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) →
      ∃ k : Fin N → ℤ, δ ≤ ∫ x in kwongUnitCube k, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 := by
  obtain ⟨hN, hp2, hpstar⟩ := isEnergySubcritical_iff.mp hp
  let q : ℝ := if 3 ≤ N then sobolevCriticalExp N else p + 1
  have hpltq : p < q := by
    dsimp only [q]
    split_ifs with h3
    · exact hpstar h3
    · linarith
  have hq2 : 2 ≤ q := by linarith
  have hqstar : 3 ≤ N → q ≤ sobolevCriticalExp N := fun h3 ↦ by simp [q, h3]
  have hppos : 0 < p := by linarith
  have hqpos : 0 < q := by linarith
  obtain ⟨C, hC, hCq⟩ := eLpNorm_restrict_unitCube_le_any hN hq2 hqstar
  let θ : ℝ := (1 / 2 - 1 / p) / (1 / 2 - 1 / q)
  have hden_pos : 0 < 1 / 2 - 1 / q :=
    sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two (by linarith))
  have hnum_pos : 0 < 1 / 2 - 1 / p :=
    sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hp2)
  have hθ0 : 0 < θ := div_pos hnum_pos hden_pos
  have hθ1 : θ < 1 :=
    (div_lt_one hden_pos).mpr (by linarith [one_div_lt_one_div_of_lt hppos hpltq])
  let a : ℝ := p * (1 - θ)
  let b : ℝ := p * θ
  have ha0 : 0 < a := mul_pos hppos (sub_pos.mpr hθ1)
  have hb0 : 0 < b := mul_pos hppos hθ0
  have hab : a + b = p := by dsimp only [a, b]; ring
  have hrecip : a / 2 + b / q = 1 := by
    dsimp only [a, b, θ]
    have hden_eq : 1 / 2 - 1 / q = (q - 2) / (2 * q) := by field_simp [hqpos.ne']
    have hnum_eq : 1 / 2 - 1 / p = (p - 2) / (2 * p) := by field_simp [hppos.ne']
    rw [hden_eq, hnum_eq]
    field_simp [hqpos.ne', hppos.ne', (show q - 2 ≠ 0 by linarith)]; ring
  have hconj : Real.HolderConjugate (2 / a) (q / b) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · have ha2 : a / 2 < 1 := by linarith [div_pos hb0 hqpos]
      exact (one_lt_div ha0).mpr (by linarith)
    · rw [inv_div, inv_div]; exact hrecip
  let K : ℕ := (2 * (Nat.ceil (√(N : ℝ) + 1) + 1) + 1) ^ N
  have hKpos : 0 < (K : ℝ) := Nat.cast_pos.mpr (pow_pos (Nat.succ_pos _) N)
  let σ : ℝ := min a (p - 2)
  have hσpos : 0 < σ := lt_min ha0 (sub_pos.mpr hp2)
  let A : ℝ := max (C ^ b * M ^ (b - 2)) (C ^ b) * (K : ℝ) * M ^ 2
  have hmax_pos : 0 < max (C ^ b * M ^ (b - 2)) (C ^ b) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hC b) (le_max_right _ _)
  have hApos : 0 < A := mul_pos (mul_pos hmax_pos hKpos) (pow_pos hM 2)
  let δ : ℝ := (η / (2 * A)) ^ (2 / σ)
  have hδpos : 0 < δ := Real.rpow_pos_of_pos (div_pos hη (mul_pos zero_lt_two hApos)) _
  refine ⟨δ, hδpos, fun u huM huη ↦ ?_⟩
  let uH : H¹(⊤Ω[N]) := (u : H¹(⊤Ω[N]))
  let f : ℝ^[N] → ℝ := W1p.value uH
  let g : ℝ^[N] → ℝ^[N] := W1p.gradient uH
  have hf_int2 : Integrable (fun x : ℝ^[N] ↦ (f x) ^ 2) volume :=
    (Lp.memLp (W1p.value uH)).integrable_sq.mono_measure (by simp)
  have hg_int2 : Integrable (fun x : ℝ^[N] ↦ ‖g x‖ ^ 2) volume :=
    ((Lp.memLp (W1p.gradient uH)).integrable_norm_pow two_ne_zero).mono_measure (by simp)
  have hfg_int : Integrable (fun x : ℝ^[N] ↦ (f x) ^ 2 + ‖g x‖ ^ 2) volume := hf_int2.add hg_int2
  have hf_intq : Integrable (fun x : ℝ^[N] ↦ |f x| ^ q) volume :=
    ((kwong_memLp_of_le_sobolevCritical hN hq2 hqstar).choose_spec.2 u).2.1
  have hf_aesm : AEStronglyMeasurable f volume :=
    (Lp.aestronglyMeasurable (W1p.value uH)).mono_measure (by simp)
  by_contra hnone
  push Not at hnone
  have hcube_bound : ∀ k : Fin N → ℤ,
      (∫⁻ x in kwongUnitCube k, ‖f x‖ₑ ^ p) ≤
        ENNReal.ofReal (δ ^ (σ / 2) * max (C ^ b * M ^ (b - 2)) (C ^ b)) *
          ∫⁻ x in ball (kwongLatticePt k) (√(N : ℝ) + 1),
            ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) := fun k ↦ by
    let nB : ℝ := ‖W1p.restrictL (le_top : latticeBall k ≤ ⊤Ω[N]) uH‖
    have hsq : nB ^ 2 = ∫ x in ball (kwongLatticePt k) (√(N : ℝ) + 1),
        ((f x) ^ 2 + ‖g x‖ ^ 2) := norm_restrictL_sq_eq (latticeBall k) u
    have h2_le_B : (∫ x in kwongUnitCube k, (f x) ^ 2) ≤ nB ^ 2 := by
      rw [hsq]
      calc (∫ x in kwongUnitCube k, (f x) ^ 2)
          ≤ ∫ x in kwongUnitCube k, ((f x) ^ 2 + ‖g x‖ ^ 2) :=
            setIntegral_mono_on hf_int2.integrableOn hfg_int.integrableOn
              (kwong_measurableSet_unitCube k) fun x _ ↦ by linarith [sq_nonneg ‖g x‖]
        _ ≤ ∫ x in ball (kwongLatticePt k) (√(N : ℝ) + 1), ((f x) ^ 2 + ‖g x‖ ^ 2) :=
            setIntegral_mono_set hfg_int.integrableOn
              (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall fun x hx ↦ unitCube_subset_ball k hx)
    have hcb := lions_cube_bound hp2 hqpos hC hδpos ha0 hb0 hab hconj (norm_nonneg _)
      ((norm_restrictL_le_norm (latticeBall k) u).trans huM)
      (hf_aesm.mono_measure Measure.restrict_le_self)
      hf_int2.integrableOn hf_intq.integrableOn h2_le_B (hnone k).le (hCq k u)
    have hlint_bk : ∫⁻ x in ball (kwongLatticePt k) (√(N : ℝ) + 1),
          ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) = ENNReal.ofReal (nB ^ 2) := by
      rw [hsq, ofReal_integral_eq_lintegral_ofReal hfg_int.integrableOn
        (Eventually.of_forall fun _ ↦ by positivity)]
    rw [hlint_bk, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hδpos.le _) hmax_pos.le)]
    exact hcb
  have hmeas_g : Measurable fun x : ℝ^[N] ↦ ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) :=
    (((Lp.stronglyMeasurable (W1p.value uH)).measurable.pow_const 2).add
      ((Lp.stronglyMeasurable (W1p.gradient uH)).measurable.norm.pow_const 2)).ennreal_ofReal
  have htot : ∫⁻ x : ℝ^[N], ENNReal.ofReal ((f x) ^ 2 + ‖g x‖ ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) :=
    lintegral_energy_eq_norm_sq u
  have hlint_all : (∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ p) ≤ ENNReal.ofReal (η / 2) := by
    have hsum := lintegral_enorm_rpow_le_of_cube_ball_bound hmeas_g htot hcube_bound
    refine hsum.trans ?_
    change ENNReal.ofReal (δ ^ (σ / 2) * max (C ^ b * M ^ (b - 2)) (C ^ b)) *
        ((K : ℝ≥0∞) * ENNReal.ofReal (‖u‖ ^ 2)) ≤ ENNReal.ofReal (η / 2)
    rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hδpos.le _) hmax_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hδpow : δ ^ (σ / 2) = η / (2 * A) := by
      dsimp only [δ]
      rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ (by positivity),
        div_self two_ne_zero, Real.rpow_one]
    have hu2 : ‖u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg u) huM 2
    calc δ ^ (σ / 2) * max (C ^ b * M ^ (b - 2)) (C ^ b) * ((K : ℝ) * ‖u‖ ^ 2)
        ≤ δ ^ (σ / 2) * max (C ^ b * M ^ (b - 2)) (C ^ b) * ((K : ℝ) * M ^ 2) := by gcongr
      _ = δ ^ (σ / 2) * A := by dsimp only [A]; ring
      _ = η / 2 := by rw [hδpow]; field_simp [hApos.ne']
  have hreal : (∫ x : ℝ^[N], |f x| ^ p) ≤ η / 2 := by
    have hint_p : Integrable (fun x : ℝ^[N] ↦ |f x| ^ p) volume :=
      ((kwong_memLp_of_le_sobolevCritical hN hp2.le
        (fun h3 ↦ (hpstar h3).le)).choose_spec.2 u).2.1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      hint_p.aestronglyMeasurable]
    have hcongr : (∫⁻ x : ℝ^[N], ENNReal.ofReal (|f x| ^ p)) = ∫⁻ x : ℝ^[N], ‖f x‖ₑ ^ p :=
      lintegral_congr fun x ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hppos.le,
          ← Real.norm_eq_abs, ofReal_norm]
    rw [hcongr]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_all).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  linarith

end LionsVanishing

end TauCeti

end
end
