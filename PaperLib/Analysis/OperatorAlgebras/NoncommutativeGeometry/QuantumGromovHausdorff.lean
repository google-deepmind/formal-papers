module

public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.MetricSpace.GromovHausdorff

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.CStarAlgebra.State.Spectrum

/-!
# Rieffel's Quantum Gromov–Hausdorff Distance and Bridge Splitting

Rieffel's quantum Gromov–Hausdorff distance between compact quantum metric spaces, classical
Lipschitz compact quantum metrics on $C(X, \mathbb{C})$, state-space Gromov–Hausdorff comparison,
and Rieffel's bridge criterion and unital positive splitting estimates. All declarations are proved
under standard Lean axioms.

## Main declarations

* `CStarAlgebra.ExtendedLipSeminorm.IsLipNorm`, `eq_smul_one_of_map_eq_zero`,
  `IsLipNorm.map_eq_zero_iff`, `IsLipNorm.stateSpaceMetricSpace`,
  `isLipNorm_of_finiteDimensional`: Rieffel Lip-norms, kernel scalar rigidity, compact metric
  state spaces, and finite-dimensional criterion.
* `ContinuousMap.lipSeminorm`, `ContinuousMap.isLipNorm_lipSeminorm`: classical Lipschitz
  extended Lip-seminorm on $C(X, \mathbb{C})$ and its compact quantum metric property.
* `CStarAlgebra.prodFstPullback`, `prodSndPullback`, `ExtendedLipSeminorm.IsQuotientInduced`,
  `IsCouplingLipSeminorm`, `quantumGromovHausdorffEDist`, `quantumGromovHausdorffDist`,
  `ghDist_stateSpace_le_quantumGromovHausdorffDist`: couplings, Rieffel's quantum Gromov–Hausdorff
  distance, symmetry, finiteness, and state-space Gromov–Hausdorff comparison.
* `CStarAlgebra.ExtendedLipSeminorm.IsBridge`, `bridgeLipSeminorm`,
  `bridgeLipSeminorm_mem_couplingLipSeminorms`, `surjectiveBridgeSeminorm`,
  `quantumGromovHausdorffEDist_le_of_splitting`, `quantumGromovHausdorffDist_le_of_splitting`,
  `quantumGromovHausdorffEDist_self`, `quantumGromovHausdorffDist_self`: Rieffel bridges, unital
  positive splitting estimates, and reflexivity.

## References

* Tirthankar Bhattacharyya, Sushil Singla, *Sequences of operator algebras converging to odd
  spheres in the quantum Gromov-Hausdorff distance*, arXiv:2211.04321 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter WeakDual
open scoped ENNReal NNReal Topology Uniformity BoundedContinuousFunction ComplexOrder
  ComplexStarModule CStarAlgebra

namespace CStarAlgebra

namespace ExtendedLipSeminorm

section LipNorm
variable {A : Type*} [CStarAlgebra A] [PartialOrder A]
/-- A **Lip-norm** on a unital complex $C^*$-algebra `A` is an extended Lip-seminorm `L` that
vanishes on scalars (`L 1 = 0`), has norm-dense Lipschitz domain, and makes `(A, L)` a compact
quantum metric space. -/
def IsLipNorm (L : ExtendedLipSeminorm A) : Prop :=
  L.VanishesOnScalars ∧ Dense (L.lipschitzSubmodule : Set A) ∧ L.IsCompactQuantumMetric

/-- Definitional characterization of `L.IsLipNorm`. -/
theorem isLipNorm_def (L : ExtendedLipSeminorm A) :
    L.IsLipNorm = (L.VanishesOnScalars ∧ Dense (L.lipschitzSubmodule : Set A) ∧
      L.IsCompactQuantumMetric) := by rfl

/-- Equivalence unfolding `L.IsLipNorm`. -/
@[simp, grind =] theorem isLipNorm_iff {L : ExtendedLipSeminorm A} :
    L.IsLipNorm ↔ L.VanishesOnScalars ∧ Dense (L.lipschitzSubmodule : Set A) ∧
      L.IsCompactQuantumMetric := by rfl

/-- A Lip-norm vanishes on the identity element `1`. -/
theorem IsLipNorm.vanishesOnScalars {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) :
    L.VanishesOnScalars := hL.1

/-- The Lipschitz domain of a Lip-norm is norm-dense. -/
theorem IsLipNorm.dense_lipschitzSubmodule {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) :
    Dense (L.lipschitzSubmodule : Set A) := hL.2.1

/-- A Lip-norm induces a compact quantum metric on `TauCeti.stateSpace A`. -/
theorem IsLipNorm.isCompactQuantumMetric {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) :
    L.IsCompactQuantumMetric := hL.2.2

/-- The `MetricSpace` structure on `TauCeti.stateSpace A` induced by the Monge–Kantorovich metric
of a Lip-norm `L` (exposed as a reducible definition to avoid a topology diamond with the subtype
weak-$*$ topology). -/
@[expose, instance_reducible]
def IsLipNorm.stateSpaceMetricSpace {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) :
    MetricSpace (TauCeti.stateSpace A) :=
  L.stateSpaceMetricSpace hL.isCompactQuantumMetric hL.dense_lipschitzSubmodule

section StarOrdered
variable [StarOrderedRing A]
/-- Equipped with `hL.stateSpaceMetricSpace`, `TauCeti.stateSpace A` is a compact metric space. -/
theorem IsLipNorm.compactSpace_stateSpaceMetricSpace {L : ExtendedLipSeminorm A}
    (hL : L.IsLipNorm) :
    @CompactSpace (TauCeti.stateSpace A)
      hL.stateSpaceMetricSpace.toUniformSpace.toTopologicalSpace := by
  change @CompactSpace (TauCeti.stateSpace A) L.stateSpaceMetricTopology
  rw [hL.isCompactQuantumMetric.2]; exact isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace

/-- Criterion for `IsLipNorm` from norm-total boundedness of a state-centered self-adjoint unit
ball. -/
theorem IsLipNorm.of_totallyBounded {L : ExtendedLipSeminorm A}
    (h1 : L.VanishesOnScalars) (hdense : Dense (L.lipschitzSubmodule : Set A))
    {μ : WeakDual ℂ A} (htb : TotallyBounded (L.centeredSelfAdjointUnitBall μ)) :
    L.IsLipNorm := ⟨h1, hdense, (L.isCompactQuantumMetric_of_totallyBounded hdense htb).1⟩

private lemma norm_sa_eq_zero_of_forall_state_zero {y : A} (hy : IsSelfAdjoint y)
    (h : ∀ φ ∈ TauCeti.stateSpace A, φ y = 0) [Nontrivial A] : y = 0 := by
  have : IsStarNormal y := hy.isStarNormal
  obtain ⟨φ, hφ, hnorm⟩ := TauCeti.exists_mem_stateSpace_norm_apply_eq_norm_of_isStarNormal y
  rw [← norm_eq_zero, ← hnorm, h φ hφ, norm_zero]

/-- **Scalar rigidity of the kernel of a Lip-norm**: on a nontrivial unital $C^*$-algebra `A`,
every element `a : A` with `L a = 0` is a complex scalar multiple of `1`. -/
theorem eq_smul_one_of_map_eq_zero [Nontrivial A] {L : ExtendedLipSeminorm A}
    (hL : L.IsLipNorm) {a : A} (ha : L a = 0) : ∃ c : ℂ, a = c • (1 : A) := by
  obtain ⟨μ, hμ⟩ := TauCeti.stateSpace_nonempty (A := A)
  refine ⟨μ a, sub_eq_zero.mp ?_⟩
  set x : A := a - μ a • (1 : A)
  have hx0 : L x = 0 := by rw [L.map_sub_smul_one hL.vanishesOnScalars a (μ a), ha]
  have hφx : ∀ φ ∈ TauCeti.stateSpace A, φ x = 0 := fun φ hφ ↦
    (L.apply_eq_of_map_eq_zero (hL.isCompactQuantumMetric.1 φ hφ μ hμ) hx0).trans
      (by simp [x, _root_.map_smul, TauCeti.map_one_of_mem_stateSpace hμ])
  have hφ_star : ∀ φ ∈ TauCeti.stateSpace A, φ (star x) = 0 := fun φ hφ ↦ by
    have hstar : φ (star x) = star (φ x) :=
      StarHomClass.map_star (PositiveLinearMap.mk₀ (toStrongDual φ : A →ₗ[ℂ] ℂ) fun _ ↦
        TauCeti.map_nonneg_of_mem_stateSpace hφ) x
    simp [hstar, hφx φ hφ]
  have hre0 : (ℜ x : A) = 0 := norm_sa_eq_zero_of_forall_state_zero (ℜ x).property fun φ hφ ↦ by
    have h1 : (ℜ x : A) = ((2 : ℂ)⁻¹) • (x + star x) := by
      rw [realPart_apply_coe, ← Complex.coe_smul]; push_cast; rfl
    rw [h1, _root_.map_smul, map_add, hφx φ hφ, hφ_star φ hφ]; simp
  have him0 : (ℑ x : A) = 0 := norm_sa_eq_zero_of_forall_state_zero (ℑ x).property fun φ hφ ↦ by
    have h1 : (ℑ x : A) = (-Complex.I) • ((2 : ℂ)⁻¹ • (x - star x)) := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul]; push_cast; rfl
    rw [h1, _root_.map_smul, _root_.map_smul, map_sub, hφx φ hφ, hφ_star φ hφ]; simp
  calc x = (ℜ x : A) + Complex.I • (ℑ x : A) := (realPart_add_I_smul_imaginaryPart x).symm
    _ = 0 := by simp [hre0, him0]

/-- A Lip-norm on a unital $C^*$-algebra `A` vanishes precisely on scalar multiples of `1`. -/
theorem IsLipNorm.map_eq_zero_iff {L : ExtendedLipSeminorm A} (hL : L.IsLipNorm) (a : A) :
    L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A) := by
  refine ⟨fun ha ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ L.map_smul_one_eq_zero hL.vanishesOnScalars c⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨0, by simp [Subsingleton.elim a 0]⟩
  · exact eq_smul_one_of_map_eq_zero hL ha

/-- **Rieffel's finite-dimensional criterion** (Rieffel 1998, Proposition 1.6): on a
finite-dimensional unital $C^*$-algebra `A`, any `L : ExtendedLipSeminorm A` vanishing on
scalars with norm-dense Lipschitz domain and scalar kernel `L a = 0 → a ∈ ℂ • 1` is a
Lip-norm. -/
theorem isLipNorm_of_finiteDimensional [FiniteDimensional ℂ A] (L : ExtendedLipSeminorm A)
    (h1 : L.VanishesOnScalars) (hdense : Dense (L.lipschitzSubmodule : Set A))
    (hker : ∀ a : A, L a = 0 → ∃ c : ℂ, a = c • (1 : A)) : L.IsLipNorm := by
  have hker_iff : ∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A) :=
    fun a ↦ ⟨hker a, fun ⟨c, hc⟩ ↦ hc ▸ L.map_smul_one_eq_zero h1 c⟩
  refine ⟨h1, hdense, ?_⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · have hemp : IsEmpty (TauCeti.stateSpace A) := ⟨fun φ ↦
      absurd (TauCeti.norm_toStrongDual_of_mem_stateSpace φ.property)
        (by simp [Subsingleton.elim (toStrongDual φ.val) 0])⟩
    exact ⟨fun φ hφ ↦ (hemp.false ⟨φ, hφ⟩).elim,
      TopologicalSpace.ext_iff.mpr fun s ↦ by simp [Set.eq_empty_of_isEmpty s]⟩
  obtain ⟨μ, hμ⟩ := TauCeti.stateSpace_nonempty (A := A)
  have hdom_eq : (L.lipschitzSubmodule : Set A) = Set.univ :=
    (Submodule.isClosed_of_finiteDimensional L.lipschitzSubmodule).closure_eq ▸ hdense.closure_eq
  have hfin : ∀ a : A, L a < ⊤ := fun a ↦ by
    have : a ∈ (L.lipschitzSubmodule : Set A) := hdom_eq.symm ▸ Set.mem_univ a
    exact this
  let S : Submodule ℂ A := Submodule.span ℂ {(1 : A)}
  have hS_mem_iff : ∀ a : A, a ∈ S ↔ ∃ c : ℂ, a = c • (1 : A) := fun a ↦ by
    simp [S, Submodule.mem_span_singleton, eq_comm]
  have hL_cong : ∀ a b : A, Submodule.Quotient.mk (p := S) a = Submodule.Quotient.mk b →
      L a = L b := fun a b hab ↦ by
    have hL0 : L (a - b) = 0 :=
      (hker_iff _).mpr ((hS_mem_iff _).mp ((Submodule.Quotient.eq S).mp hab))
    refine le_antisymm ?_ ?_
    · exact (add_sub_cancel b a ▸ L.map_add_le b (a - b)).trans_eq (by rw [hL0, add_zero])
    · exact (add_sub_cancel a b ▸ L.map_add_le a (b - a)).trans_eq
        (by rw [L.map_sub_rev, hL0, add_zero])
  let Lq : A ⧸ S → ℝ := Quotient.lift (fun a : A ↦ (L a).toReal)
    fun a b hab ↦ congrArg ENNReal.toReal (hL_cong a b (Quotient.sound hab))
  have hLq_nonneg : ∀ q : A ⧸ S, 0 ≤ Lq q := Quotient.ind fun _ ↦ ENNReal.toReal_nonneg
  have hLq_zero : ∀ q : A ⧸ S, Lq q = 0 ↔ q = 0 := Quotient.ind fun a ↦ by
    change (L a).toReal = 0 ↔ Submodule.Quotient.mk (p := S) a = 0
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left (hfin a).ne, hker_iff,
      ← hS_mem_iff, Submodule.Quotient.mk_eq_zero]
  have hLq_add : ∀ q₁ q₂ : A ⧸ S, Lq (q₁ + q₂) ≤ Lq q₁ + Lq q₂ := Quotient.ind₂ fun a b ↦ by
    change (L (a + b)).toReal ≤ (L a).toReal + (L b).toReal
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hfin a).ne, (hfin b).ne⟩)
      (L.map_add_le a b)).trans_eq (ENNReal.toReal_add (hfin a).ne (hfin b).ne)
  have hLq_smul : ∀ (c : ℂ) (q : A ⧸ S), Lq (c • q) = ‖c‖ * Lq q := fun c ↦ Quotient.ind fun a ↦ by
    change (L (c • a)).toReal = ‖c‖ * (L a).toReal
    rw [L.map_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]
  have hLq_sub : ∀ q₁ q₂ : A ⧸ S, |Lq q₁ - Lq q₂| ≤ Lq (q₁ - q₂) := fun q₁ q₂ ↦ by
    have hneg : Lq (q₂ - q₁) = Lq (q₁ - q₂) := by
      rw [show q₂ - q₁ = (-1 : ℂ) • (q₁ - q₂) by simp, hLq_smul, norm_neg, norm_one, one_mul]
    rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
    · linarith [show Lq q₁ ≤ Lq q₂ + Lq (q₁ - q₂) by simpa using hLq_add q₂ (q₁ - q₂)]
    · linarith [show Lq q₂ ≤ Lq q₁ + Lq (q₂ - q₁) by simpa using hLq_add q₁ (q₂ - q₁)]
  have hS_closed : IsClosed (S : Set A) := Submodule.isClosed_of_finiteDimensional S
  have : Fact (IsClosed (S : Set A)) := ⟨hS_closed⟩
  let _ : NormedAddCommGroup (A ⧸ S) := Submodule.Quotient.normedAddCommGroup S
  let _ : NormedSpace ℂ (A ⧸ S) := Submodule.Quotient.normedSpace S ℂ
  have : ProperSpace (A ⧸ S) := FiniteDimensional.proper ℂ (A ⧸ S)
  set n : ℕ := Module.finrank ℂ (A ⧸ S)
  let b : Module.Basis (Fin n) ℂ (A ⧸ S) := Module.finBasis ℂ (A ⧸ S)
  have h_quot_le : ∃ C : ℝ, 0 < C ∧ ∀ q : A ⧸ S, ‖q‖ ≤ C * Lq q := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · refine ⟨1, zero_lt_one, fun q ↦ ?_⟩
      have : Subsingleton (Fin n → ℂ) := by rw [hn0]; exact inferInstance
      have hq0 : q = 0 := by
        rw [← b.equivFun.symm_apply_apply q, Subsingleton.elim (b.equivFun q) 0]; simp
      simp [hq0, hLq_nonneg 0]
    · let fC : (A ⧸ S) →L[ℂ] (Fin n → ℂ) :=
        ⟨b.equivFun.toLinearMap, b.equivFun.toLinearMap.continuous_of_finiteDimensional⟩
      let K : ℝ := (∑ i : Fin n, Lq (b i)) * ‖fC‖
      have hK_nonneg : 0 ≤ K :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hLq_nonneg _) (norm_nonneg _)
      have hLq_le : ∀ q : A ⧸ S, Lq q ≤ K * ‖q‖ := fun q ↦ by
        have hsum_le : Lq (∑ i : Fin n, b.equivFun q i • b i) ≤
            ∑ i : Fin n, ‖b.equivFun q i‖ * Lq (b i) := by
          induction (Finset.univ : Finset (Fin n)) using Finset.induction with
          | empty => simp [(hLq_zero 0).mpr rfl]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            exact (hLq_add _ _).trans (add_le_add (by rw [hLq_smul]) ih)
        calc Lq q = Lq (∑ i : Fin n, b.equivFun q i • b i) := congrArg Lq (b.sum_equivFun q).symm
          _ ≤ ∑ i : Fin n, ‖b.equivFun q i‖ * Lq (b i) := hsum_le
          _ ≤ ∑ i : Fin n, (‖fC‖ * ‖q‖) * Lq (b i) := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right
                ((norm_le_pi_norm (b.equivFun q) i).trans (fC.le_opNorm q)) (hLq_nonneg _)
          _ = K * ‖q‖ := by rw [← Finset.mul_sum]; dsimp [K]; ring
      have hLq_cont : Continuous Lq := continuous_iff_continuousAt.mpr fun q ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (K + 1), div_pos hε (by linarith),
          fun {r} hr ↦ by
            rw [Real.dist_eq]
            calc |Lq r - Lq q| ≤ Lq (r - q) := hLq_sub r q
              _ ≤ K * ‖r - q‖ := hLq_le (r - q)
              _ < (K + 1) * (ε / (K + 1)) := by nlinarith [dist_eq_norm r q, norm_nonneg (r - q)]
              _ = ε := mul_div_cancel₀ ε (by linarith)⟩
      let i0 : Fin n := ⟨0, hn_pos⟩
      have hb0_pos : 0 < ‖b i0‖ := norm_pos_iff.mpr (b.ne_zero i0)
      obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := (isCompact_sphere (0 : A ⧸ S) 1).exists_isMinOn
        ⟨(‖b i0‖⁻¹ : ℝ) • b i0, by simp [norm_smul, inv_mul_cancel₀ hb0_pos.ne']⟩
        hLq_cont.continuousOn
      have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ by
        have hnorm : ‖q₀‖ = 1 := by simpa using hq₀_mem
        simp [h0] at hnorm
      have hm_pos : 0 < Lq q₀ :=
        lt_of_le_of_ne (hLq_nonneg _) (Ne.symm fun hm0 ↦ hq₀_ne ((hLq_zero _).mp hm0))
      refine ⟨(Lq q₀)⁻¹, inv_pos.mpr hm_pos, fun q ↦ ?_⟩
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [(hLq_zero 0).mpr rfl]
      · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
        have hm_le : Lq q₀ ≤ Lq ((‖q‖⁻¹ : ℝ) • q) :=
          hq₀_min (by simp [norm_smul, inv_mul_cancel₀ hq_pos.ne'])
        have hLu : Lq ((‖q‖⁻¹ : ℝ) • q) = ‖q‖⁻¹ * Lq q := by
          change Lq (((‖q‖⁻¹ : ℝ) : ℂ) • q) = ‖q‖⁻¹ * Lq q
          rw [hLq_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
        rw [hLu, le_inv_mul_iff₀ hq_pos] at hm_le
        rwa [inv_mul_eq_div, le_div_iff₀ hm_pos]
  obtain ⟨C₂, hC₂, hquot_le⟩ := h_quot_le
  have htb : TotallyBounded (L.centeredSelfAdjointUnitBall μ) := by
    have : ProperSpace A := FiniteDimensional.proper ℂ A
    refine (isCompact_closedBall (0 : A) (2 * (C₂ + 1))).totallyBounded.subset ?_
    rintro b ⟨a, ⟨_, ha_le⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha_real : (L a).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha_le)
    have hq_le : ‖Submodule.Quotient.mk (p := S) a‖ ≤ C₂ :=
      (hquot_le (Submodule.Quotient.mk a)).trans
        ((mul_le_mul_of_nonneg_left ha_real hC₂.le).trans_eq (mul_one C₂))
    obtain ⟨m, hm_eq, hm_lt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := S) a) zero_lt_one
    obtain ⟨c, hc⟩ := (hS_mem_iff (a - m)).mp ((Submodule.Quotient.eq S).mp hm_eq.symm)
    have ha_eq : a = m + c • (1 : A) := by rw [← hc, add_sub_cancel]
    have hb_eq : a - μ a • (1 : A) = m - μ m • (1 : A) := by
      rw [ha_eq, map_add, _root_.map_smul, smul_eq_mul, TauCeti.map_one_of_mem_stateSpace hμ,
        mul_one, add_smul]; abel
    dsimp only; rw [hb_eq]
    calc ‖m - μ m • (1 : A)‖ ≤ ‖m‖ + ‖μ m‖ * ‖(1 : A)‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul])
      _ ≤ ‖m‖ + ‖m‖ * 1 := by
          gcongr
          · exact TauCeti.norm_apply_le_of_mem_stateSpace hμ m
          · exact norm_one.le
      _ ≤ 2 * (C₂ + 1) := by linarith [hm_lt, hq_le]
  exact (L.isCompactQuantumMetric_of_totallyBounded hdense htb).1
end StarOrdered
end LipNorm
end ExtendedLipSeminorm

/-- The discrete two-point seminorm `twoPointLipSeminorm` is a Lip-norm on `ℂ × ℂ`. -/
theorem isLipNorm_twoPointLipSeminorm : twoPointLipSeminorm.IsLipNorm :=
  ⟨vanishesOnScalars_twoPointLipSeminorm, dense_lipschitzSubmodule_twoPointLipSeminorm,
    isCompactQuantumMetric_twoPointLipSeminorm⟩

/-- The zero extended Lip-seminorm on the scalar $C^*$-algebra `ℂ` is a Lip-norm. -/
theorem isLipNorm_zero_complex : (0 : ExtendedLipSeminorm ℂ).IsLipNorm := by
  let μ : WeakDual ℂ ℂ := StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)
  have hdense : Dense (((0 : ExtendedLipSeminorm ℂ).lipschitzSubmodule : Set ℂ)) := by
    rw [dense_iff_closure_eq,
      show ((0 : ExtendedLipSeminorm ℂ).lipschitzSubmodule : Set ℂ) = univ by ext; simp,
      closure_univ]
  refine ExtendedLipSeminorm.IsLipNorm.of_totallyBounded (by simp) hdense (μ := μ)
    ((totallyBounded_singleton (0 : ℂ)).subset ?_)
  rintro _ ⟨z, _, rfl⟩; change z - z • (1 : ℂ) = 0; simp

end CStarAlgebra

namespace ContinuousMap

section ClassicalCQMS
variable {X : Type*} [MetricSpace X]

private lemma lipschitzWith_smul_complex (c : ℂ) {K : ℝ≥0} {f : C(X, ℂ)} (hf : LipschitzWith K f) :
    LipschitzWith (‖c‖₊ * K) ((c • f : C(X, ℂ))) := by
  rw [lipschitzWith_iff_dist_le_mul] at hf ⊢; intro x y
  change dist (c * f x) (c * f y) ≤ (‖c‖₊ * K : ℝ≥0) * dist x y
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x y) (norm_nonneg c)

private lemma lipschitzWith_star_complex {K : ℝ≥0} {f : C(X, ℂ)} (hf : LipschitzWith K f) :
    LipschitzWith K ((star f : C(X, ℂ))) := by
  rw [lipschitzWith_iff_dist_le_mul] at hf ⊢; intro x y
  change dist (star (f x)) (star (f y)) ≤ K * dist x y
  rw [dist_eq_norm, ← star_sub, norm_star, ← dist_eq_norm]; exact hf x y

private lemma iInf_lip_smul_eq (c : ℂ) (f : C(X, ℂ)) :
    (⨅ (K : ℝ≥0) (_ : LipschitzWith K ((c • f : C(X, ℂ)))), (K : ℝ≥0∞)) =
      (‖c‖₊ : ℝ≥0∞) * ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, nnNorm_zero, ENNReal.coe_zero, zero_mul]
    exact le_antisymm (iInf₂_le 0 (by simp)) bot_le
  · have hc_nn : ‖c‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hc
    refine le_antisymm ?_ ?_
    · rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hc_nn) ENNReal.coe_ne_top]
      refine le_iInf fun K ↦ ?_
      by_cases hK : LipschitzWith K f
      · rw [iInf_pos hK, ← ENNReal.coe_mul]
        exact iInf₂_le (‖c‖₊ * K) (lipschitzWith_smul_complex c hK)
      · rw [iInf_neg hK, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc_nn)]; exact le_top
    · refine le_iInf₂ fun K hK ↦ ?_
      have hinv := lipschitzWith_smul_complex c⁻¹ hK
      rw [inv_smul_smul₀ hc f, nnNorm_inv] at hinv
      calc (‖c‖₊ : ℝ≥0∞) * ⨅ (M : ℝ≥0) (_ : LipschitzWith M f), (M : ℝ≥0∞)
          ≤ (‖c‖₊ : ℝ≥0∞) * ((‖c‖₊⁻¹ * K : ℝ≥0) : ℝ≥0∞) :=
            mul_le_mul_right (iInf₂_le (‖c‖₊⁻¹ * K) hinv) _
        _ = (K : ℝ≥0∞) := by
            rw [ENNReal.coe_mul, ENNReal.coe_inv hc_nn, ← mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc_nn) ENNReal.coe_ne_top, one_mul]

variable [CompactSpace X]

/-- The classical Lipschitz extended Lip-seminorm
$L_d(f) = \inf\{K \in \mathbb{R}_{\ge 0} : f \text{ is } K\text{-Lipschitz}\}$ on $C(X, \mathbb{C})$
for a compact metric space $X$. -/
def lipSeminorm : CStarAlgebra.ExtendedLipSeminorm C(X, ℂ) where
  toFun f := ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞)
  map_zero' := le_antisymm (iInf₂_le 0 (by simp)) bot_le
  map_add_le' f g := by
    by_cases hf : ∃ K, LipschitzWith K f
    · by_cases hg : ∃ M, LipschitzWith M g
      · rw [ENNReal.iInf_add]; refine le_iInf fun K ↦ ?_
        by_cases hKf : LipschitzWith K f
        · rw [iInf_pos hKf, ENNReal.add_iInf]; refine le_iInf fun M ↦ ?_
          by_cases hMg : LipschitzWith M g
          · rw [iInf_pos hMg, ← ENNReal.coe_add]; exact iInf₂_le (K + M) (hKf.add hMg)
          · simp [hMg]
        · simp [hKf]
      · push Not at hg; simp [show (⨅ (M : ℝ≥0) (_ : LipschitzWith M g), (M : ℝ≥0∞)) = ⊤ by
          simp [hg]]
    · push Not at hf; simp [show (⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞)) = ⊤ by
        simp [hf]]
  map_smul_eq_mul' c f := iInf_lip_smul_eq c f
  map_star' f := le_antisymm (le_iInf₂ fun K hK ↦ iInf₂_le K (lipschitzWith_star_complex hK))
    (le_iInf₂ fun K hK ↦ iInf₂_le K (by simpa using lipschitzWith_star_complex hK))

/-- Evaluation formula for `ContinuousMap.lipSeminorm`. -/
@[grind =] theorem lipSeminorm_apply (f : C(X, ℂ)) :
    lipSeminorm f = ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞) := by rfl

/-- `lipSeminorm f ≤ K` holds if and only if `f` is `K`-Lipschitz on `X`. -/
@[simp, grind =] theorem lipSeminorm_le_coe_iff {f : C(X, ℂ)} {K : ℝ≥0} :
    lipSeminorm f ≤ (K : ℝ≥0∞) ↔ LipschitzWith K f := by
  refine ⟨fun hle ↦ ?_, fun hK ↦ by rw [lipSeminorm_apply]; exact iInf₂_le K hK⟩
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ≥0 := ⟨ε / (dist x y + 1), div_nonneg hε.le (by positivity)⟩
  have hlt : lipSeminorm f < ((K + δ : ℝ≥0) : ℝ≥0∞) := hle.trans_lt (ENNReal.coe_lt_coe.mpr
    (lt_add_of_pos_right K (NNReal.coe_pos.mp (div_pos hε (by positivity)))))
  rw [lipSeminorm_apply, iInf_lt_iff] at hlt
  obtain ⟨M, hM⟩ := hlt; rw [iInf_lt_iff] at hM; obtain ⟨hMLip, hMlt⟩ := hM
  have hMle : (M : ℝ) ≤ K + δ := mod_cast (ENNReal.coe_lt_coe.mp hMlt).le
  calc dist (f x) (f y) ≤ (M : ℝ) * dist x y := hMLip.dist_le_mul x y
    _ ≤ (K + δ) * dist x y := mul_le_mul_of_nonneg_right hMle dist_nonneg
    _ = K * dist x y + (ε / (dist x y + 1)) * dist x y := by rw [add_mul]; rfl
    _ ≤ K * dist x y + ε := by
        gcongr; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [dist_nonneg (x := x) (y := y)]

/-- General upper-bound characterization `lipSeminorm f ≤ r` in `ℝ≥0∞`. -/
theorem lipSeminorm_le_iff {f : C(X, ℂ)} {r : ℝ≥0∞} :
    lipSeminorm f ≤ r ↔ r = ⊤ ∨ LipschitzWith r.toNNReal f := by
  rcases eq_or_ne r ⊤ with rfl | hr
  · simp
  · rw [← ENNReal.coe_toNNReal hr, lipSeminorm_le_coe_iff]; simp [ENNReal.coe_ne_top]

/-- `lipSeminorm f < ⊤` if and only if `f` is `K`-Lipschitz for some `K : ℝ≥0`. -/
theorem lipSeminorm_lt_top_iff {f : C(X, ℂ)} :
    lipSeminorm f < ⊤ ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  rw [lipSeminorm_apply, iInf_lt_iff]; simp [iInf_lt_iff, ENNReal.coe_lt_top]

/-- Compatibility with `PaperLib.Metric.lipSeminorm` for Lipschitz real-valued continuous
functions `f : C(X, ℝ)` embedded into `C(X, ℂ)`. -/
theorem lipSeminorm_ofReal_comp_of_lipschitzWith {f : C(X, ℝ)} {K₀ : ℝ≥0}
    (hf : LipschitzWith K₀ f) :
    lipSeminorm ((⟨(↑), Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp f) =
      ENNReal.ofReal (PaperLib.Metric.lipSeminorm f) := by
  set F : C(X, ℂ) := (⟨(↑), Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp f
  have hLip_iff : ∀ K : ℝ≥0, LipschitzWith K F ↔ LipschitzWith K f := fun K ↦ by
    simp only [lipschitzWith_iff_dist_le_mul, F, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Complex.dist_eq, Real.dist_eq]
    refine forall₂_congr fun x y ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_antisymm ?_ ?_
  · rw [show ENNReal.ofReal (PaperLib.Metric.lipSeminorm f) =
        (((PaperLib.Metric.lipSeminorm f).toNNReal : ℝ≥0) : ℝ≥0∞) from rfl,
      lipSeminorm_le_coe_iff, hLip_iff]
    obtain ⟨hbdd, hzero, _⟩ := PaperLib.Metric.lipschitzWith_iff_lipSeminorm_le.mp hf
    exact PaperLib.Metric.lipschitzWith_iff_lipSeminorm_le.mpr
      ⟨hbdd, hzero, Real.le_coe_toNNReal (PaperLib.Metric.lipSeminorm f)⟩
  · rw [lipSeminorm_apply]
    refine le_iInf₂ fun K hKF ↦
      (ENNReal.ofReal_le_ofReal
        (PaperLib.Metric.lipSeminorm_le_of_lipschitzWith ((hLip_iff K).mp hKF)))
        |>.trans_eq ENNReal.ofReal_coe_nnreal

/-- `ContinuousMap.lipSeminorm` vanishes on scalar multiples of `1 : C(X, ℂ)`. -/
theorem vanishesOnScalars_lipSeminorm : (lipSeminorm (X := X)).VanishesOnScalars := by
  rw [CStarAlgebra.ExtendedLipSeminorm.vanishesOnScalars_iff, ← nonpos_iff_eq_zero,
    ← ENNReal.coe_zero, lipSeminorm_le_coe_iff]
  exact LipschitzWith.const (1 : ℂ)

/-- `ContinuousMap.lipSeminorm` satisfies the Leibniz inequality on `C(X, ℂ)`. -/
theorem isLeibniz_lipSeminorm : (lipSeminorm (X := X)).IsLeibniz := by
  rw [CStarAlgebra.ExtendedLipSeminorm.isLeibniz_iff]; intro f g
  by_cases hf : lipSeminorm f < ⊤
  · by_cases hg : lipSeminorm g < ⊤
    · set Kf : ℝ≥0 := (lipSeminorm f).toNNReal; set Kg : ℝ≥0 := (lipSeminorm g).toNNReal
      have hKf_eq : (Kf : ℝ≥0∞) = lipSeminorm f := ENNReal.coe_toNNReal hf.ne
      have hKg_eq : (Kg : ℝ≥0∞) = lipSeminorm g := ENNReal.coe_toNNReal hg.ne
      have hKf : LipschitzWith Kf f := lipSeminorm_le_coe_iff.mp hKf_eq.ge
      have hKg : LipschitzWith Kg g := lipSeminorm_le_coe_iff.mp hKg_eq.ge
      rw [← hKf_eq, ← hKg_eq, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
        lipSeminorm_le_coe_iff, lipschitzWith_iff_dist_le_mul]; intro x y
      change dist (f x * g x) (f y * g y) ≤ ((‖f‖₊ * Kg + Kf * ‖g‖₊ : ℝ≥0) : ℝ) * dist x y
      rw [dist_eq_norm, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
      calc ‖f x * (g x - g y) + (f x - f y) * g y‖
          ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
        _ = ‖f x‖ * dist (g x) (g y) + dist (f x) (f y) * ‖g y‖ := by
            rw [norm_mul, norm_mul, dist_eq_norm, dist_eq_norm]
        _ ≤ ‖f‖ * (Kg * dist x y) + (Kf * dist x y) * ‖g‖ :=
            add_le_add (mul_le_mul (f.norm_coe_le_norm x) (hKg.dist_le_mul x y)
              dist_nonneg (norm_nonneg f))
              (mul_le_mul (hKf.dist_le_mul x y) (g.norm_coe_le_norm y)
                (norm_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg))
        _ = ((‖f‖₊ * Kg + Kf * ‖g‖₊ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    · rw [not_lt_top_iff.mp hg]
      rcases eq_or_ne ‖f‖₊ 0 with hf0 | hf0
      · simp [nnNorm_eq_zero.mp hf0]
      · simp [ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hf0)]
  · rw [not_lt_top_iff.mp hf]
    rcases eq_or_ne ‖g‖₊ 0 with hg0 | hg0
    · simp [nnNorm_eq_zero.mp hg0]
    · simp [ENNReal.top_mul (ENNReal.coe_ne_zero.mpr hg0)]

/-- By the Stone–Weierstrass theorem, the Lipschitz domain of `ContinuousMap.lipSeminorm` is
norm-dense in `C(X, ℂ)`. -/
theorem dense_lipschitzSubmodule_lipSeminorm :
    Dense ((lipSeminorm (X := X)).lipschitzSubmodule : Set C(X, ℂ)) := by
  have h1_lt : lipSeminorm (1 : C(X, ℂ)) < ⊤ := by
    rw [CStarAlgebra.ExtendedLipSeminorm.vanishesOnScalars_iff.mp vanishesOnScalars_lipSeminorm]
    exact ENNReal.zero_lt_top
  let S : StarSubalgebra ℂ C(X, ℂ) :=
    (lipSeminorm (X := X)).lipschitzStarSubalgebra isLeibniz_lipSeminorm h1_lt
  have hsep : S.toSubalgebra.SeparatesPoints := by
    intro x y hxy
    let d : C(X, ℂ) := ⟨fun z ↦ ((dist z y : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩
    have hd_lip : LipschitzWith 1 d := by
      rw [lipschitzWith_iff_dist_le_mul]; intro z₁ z₂
      change dist ((dist z₁ y : ℝ) : ℂ) ((dist z₂ y : ℝ) : ℂ) ≤ (1 : ℝ≥0) * dist z₁ z₂
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        NNReal.coe_one, one_mul]; exact abs_dist_sub_le z₁ z₂ y
    have hd_mem : d ∈ S := by
      rw [CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzStarSubalgebra_iff, lipSeminorm_lt_top_iff]
      exact ⟨1, hd_lip⟩
    exact ⟨d, ⟨d, hd_mem, rfl⟩, by simp [d, dist_eq_zero, hxy]⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  rw [dense_iff_closure_eq,
    show ((lipSeminorm (X := X)).lipschitzSubmodule : Set C(X, ℂ)) = (S : Set C(X, ℂ)) by
      ext f; simp [S], ← StarSubalgebra.topologicalClosure_coe, htop]; rfl

/-- **Classical compact metric spaces as compact quantum metric spaces**: for any compact metric
space `X`, `ContinuousMap.lipSeminorm` is a Rieffel Lip-norm on `C(X, ℂ)` (handling empty `X`
without extra hypotheses). -/
theorem isLipNorm_lipSeminorm : (lipSeminorm (X := X)).IsLipNorm := by
  rw [CStarAlgebra.ExtendedLipSeminorm.isLipNorm_iff]
  refine ⟨vanishesOnScalars_lipSeminorm, dense_lipschitzSubmodule_lipSeminorm, ?_⟩
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · have hsub : Subsingleton C(X, ℂ) := ⟨fun f g ↦ by ext x; exact hEmpty.elim x⟩
    have hemp_st : IsEmpty (TauCeti.stateSpace C(X, ℂ)) := ⟨fun φ ↦ by
      have h1 := TauCeti.norm_toStrongDual_of_mem_stateSpace φ.property
      rw [Subsingleton.elim (toStrongDual φ.val) 0, norm_zero] at h1; exact zero_ne_one h1⟩
    rw [CStarAlgebra.ExtendedLipSeminorm.isCompactQuantumMetric_iff]
    exact ⟨fun φ hφ _ _ ↦ (hemp_st.false ⟨φ, hφ⟩).elim,
      TopologicalSpace.ext_nhds fun s ↦ (hemp_st.false s).elim⟩
  · let μ : WeakDual ℂ C(X, ℂ) := StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x₀)
    refine ((lipSeminorm (X := X)).isCompactQuantumMetric_of_totallyBounded
      dense_lipschitzSubmodule_lipSeminorm (μ := μ) ?_).1
    let T := (lipSeminorm (X := X)).centeredSelfAdjointUnitBall μ
    let ι : C(X, ℂ) → (X →ᵇ ℂ) := BoundedContinuousFunction.mkOfCompact
    have hι_iso : Isometry ι := Isometry.of_dist_eq BoundedContinuousFunction.dist_mkOfCompact
    obtain ⟨D, hD⟩ := (isCompact_univ (X := X)).isBounded.subset_closedBall x₀
    let R : ℝ := max D 0
    have hin : ∀ (F : X →ᵇ ℂ) (x : X), F ∈ ι '' T → F x ∈ Metric.closedBall (0 : ℂ) R := by
      rintro _ x ⟨g, hg, rfl⟩
      obtain ⟨f, ⟨_, hf_lip⟩, rfl⟩ :=
        CStarAlgebra.ExtendedLipSeminorm.mem_centeredSelfAdjointUnitBall_iff.mp hg
      have hf1 : LipschitzWith 1 f := by rwa [← ENNReal.coe_one, lipSeminorm_le_coe_iff] at hf_lip
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖f x - f x₀ * 1‖ ≤ R; rw [mul_one, ← dist_eq_norm]
      have hxD : dist x x₀ ≤ D := Metric.mem_closedBall.mp (hD (mem_univ x))
      exact (hf1.dist_le_mul x x₀).trans (by
        rw [NNReal.coe_one, one_mul]; exact hxD.trans (le_max_left D 0))
    have hequi : Equicontinuous ((↑) : (ι '' T) → X → ℂ) := by
      intro x; rw [Metric.equicontinuousAt_iff_pair]; intro ε hε
      refine ⟨Metric.ball x (ε / 2), Metric.ball_mem_nhds x (by positivity), ?_⟩
      rintro y₁ hy₁ y₂ hy₂ ⟨_, ⟨g, hg, rfl⟩⟩
      obtain ⟨f, ⟨_, hf_lip⟩, rfl⟩ :=
        CStarAlgebra.ExtendedLipSeminorm.mem_centeredSelfAdjointUnitBall_iff.mp hg
      have hf1 : LipschitzWith 1 f := by rwa [← ENNReal.coe_one, lipSeminorm_le_coe_iff] at hf_lip
      have hd12 : dist y₁ y₂ < ε :=
        (dist_triangle y₁ x y₂).trans_lt (by rw [dist_comm x y₂]; linarith [hy₁.out, hy₂.out])
      change dist (f y₁ - f x₀ * 1) (f y₂ - f x₀ * 1) < ε
      rw [dist_sub_right]; exact (hf1.dist_le_mul y₁ y₂).trans_lt (by simpa using hd12)
    have hcomp := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) R)
      (ProperSpace.isCompact_closedBall (0 : ℂ) R) (ι '' T) hin hequi
    exact (totallyBounded_image_iff hι_iso.isUniformInducing).mp
      (totallyBounded_closure.mp hcomp.totallyBounded)

end ClassicalCQMS
end ContinuousMap

namespace CStarAlgebra

section Pullbacks
variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B]

/-- Pullback of weak-$*$ functionals along the first coordinate projection `A × B → A`. -/
def prodFstPullback : WeakDual ℂ A →L[ℂ] WeakDual ℂ (A × B) where
  toFun φ := StrongDual.toWeakDual ((toStrongDual φ).comp (ContinuousLinearMap.fst ℂ A B))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.continuous_of_continuous_eval fun p ↦ WeakDual.continuous_eval continuous_id p.1

/-- Pullback of weak-$*$ functionals along the second coordinate projection `A × B → B`. -/
def prodSndPullback : WeakDual ℂ B →L[ℂ] WeakDual ℂ (A × B) where
  toFun ψ := StrongDual.toWeakDual ((toStrongDual ψ).comp (ContinuousLinearMap.snd ℂ A B))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.continuous_of_continuous_eval fun p ↦ WeakDual.continuous_eval continuous_id p.2

/-- Evaluation formula for `prodFstPullback`. -/
@[simp, grind =] theorem prodFstPullback_apply (φ : WeakDual ℂ A) (p : A × B) :
    prodFstPullback φ p = φ p.1 := by rfl

/-- Evaluation formula for `prodSndPullback`. -/
@[simp, grind =] theorem prodSndPullback_apply (ψ : WeakDual ℂ B) (p : A × B) :
    prodSndPullback ψ p = ψ p.2 := by rfl
end Pullbacks

section PullbackStates
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Pulling back a state on `A` along `Prod.fst` yields a state on `A × B`. -/
theorem prodFstPullback_mem_stateSpace {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    prodFstPullback (B := B) φ ∈ TauCeti.stateSpace (A × B) :=
  TauCeti.mem_stateSpace_iff_map_one.mpr
    ⟨fun _ hp ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ hp.1,
      by rw [prodFstPullback_apply, Prod.fst_one, TauCeti.map_one_of_mem_stateSpace hφ]⟩

/-- Pulling back a state on `B` along `Prod.snd` yields a state on `A × B`. -/
theorem prodSndPullback_mem_stateSpace {ψ : WeakDual ℂ B} (hψ : ψ ∈ TauCeti.stateSpace B) :
    prodSndPullback (A := A) ψ ∈ TauCeti.stateSpace (A × B) :=
  TauCeti.mem_stateSpace_iff_map_one.mpr
    ⟨fun _ hp ↦ TauCeti.map_nonneg_of_mem_stateSpace hψ hp.2,
      by rw [prodSndPullback_apply, Prod.snd_one, TauCeti.map_one_of_mem_stateSpace hψ]⟩
end PullbackStates

namespace ExtendedLipSeminorm

section QuotientAndCoupling
variable {E Q : Type*} [NonUnitalSeminormedRing E] [Module ℂ E] [Star E]
  [NonUnitalSeminormedRing Q] [Module ℂ Q] [Star Q]

/-- An extended Lip-seminorm `L_Q` on `Q` is **quotient-induced** from `L` along `π : E → Q` if
`L_Q q = ⨅ x ∈ π ⁻¹' {q}, L x` for every `q : Q`. -/
def IsQuotientInduced (π : E → Q) (L : ExtendedLipSeminorm E) (L_Q : ExtendedLipSeminorm Q) :
    Prop :=
  ∀ q : Q, (⨅ (x : E) (_ : π x = q), L x) = L_Q q

/-- Definitional characterization of `IsQuotientInduced`. -/
theorem isQuotientInduced_def (π : E → Q) (L : ExtendedLipSeminorm E)
    (L_Q : ExtendedLipSeminorm Q) :
    IsQuotientInduced π L L_Q = ∀ q : Q, (⨅ (x : E) (_ : π x = q), L x) = L_Q q := by rfl

/-- Equivalence unfolding `IsQuotientInduced`. -/
@[simp, grind =] theorem isQuotientInduced_iff {π : E → Q} {L : ExtendedLipSeminorm E}
    {L_Q : ExtendedLipSeminorm Q} :
    IsQuotientInduced π L L_Q ↔ ∀ q : Q, (⨅ (x : E) (_ : π x = q), L x) = L_Q q := by rfl
end QuotientAndCoupling

section CouplingDef
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]

/-- An extended Lip-seminorm `L` on `A × B` is an **admissible coupling Lip-norm** between
`(A, L_A)` and `(B, L_B)` if `L` is a Lip-norm on `A × B` whose coordinate quotient seminorms
recover `L_A` and `L_B`. -/
def IsCouplingLipSeminorm (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B)
    (L : ExtendedLipSeminorm (A × B)) : Prop :=
  L.IsLipNorm ∧ (∀ a : A, (⨅ b : B, L (a, b)) = L_A a) ∧
    (∀ b : B, (⨅ a : A, L (a, b)) = L_B b)

/-- Definitional characterization of `IsCouplingLipSeminorm`. -/
theorem isCouplingLipSeminorm_def (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B)
    (L : ExtendedLipSeminorm (A × B)) :
    IsCouplingLipSeminorm L_A L_B L =
      (L.IsLipNorm ∧ (∀ a : A, (⨅ b : B, L (a, b)) = L_A a) ∧
        (∀ b : B, (⨅ a : A, L (a, b)) = L_B b)) := by rfl

/-- Equivalence unfolding `IsCouplingLipSeminorm`. -/
@[simp, grind =] theorem isCouplingLipSeminorm_iff {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)} :
    IsCouplingLipSeminorm L_A L_B L ↔
      L.IsLipNorm ∧ (∀ a : A, (⨅ b : B, L (a, b)) = L_A a) ∧
        (∀ b : B, (⨅ a : A, L (a, b)) = L_B b) := by rfl
end CouplingDef

section PullbackIsometry
variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [Star A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [Star B]

/-- Pullback along a coordinate projection is isometric for `mongeKantorovichEDist` whenever the
marginal infimum condition `(∀ a, ⨅ b, L (a, b) = L_A a)` holds. -/
theorem mongeKantorovichEDist_prodFstPullback {L_A : ExtendedLipSeminorm A}
    {L : ExtendedLipSeminorm (A × B)} (hquot : ∀ a : A, (⨅ b : B, L (a, b)) = L_A a)
    (φ₁ φ₂ : WeakDual ℂ A) :
    L.mongeKantorovichEDist (prodFstPullback φ₁) (prodFstPullback φ₂) =
      L_A.mongeKantorovichEDist φ₁ φ₂ := by
  refine le_antisymm ?_ ?_
  · rw [mongeKantorovichEDist_def]; refine sSup_le ?_
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩; simp only [prodFstPullback_apply]
    exact nnnorm_sub_apply_le_mongeKantorovichEDist
      (mem_closedUnitBall_iff.mpr (by rw [← hquot a]; exact (iInf_le _ b).trans hp))
  · rw [mongeKantorovichEDist_def]; refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩; dsimp only
    rcases eq_or_ne (φ₁ a - φ₂ a) 0 with h0 | hne
    · simp [h0]
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      rcases le_or_gt r 0 with hr0 | _
      · exact (nonpos_iff_eq_zero.mp hr0) ▸ bot_le
      · set t : ℝ≥0 := r.toNNReal / ‖φ₁ a - φ₂ a‖₊
        have hr_coe : (r.toNNReal : ℝ≥0∞) = r :=
          ENNReal.coe_toNNReal (hr.trans_le ENNReal.coe_lt_top.le).ne
        have htn : (‖((t : ℝ) : ℂ)‖₊ : ℝ≥0∞) = t := by congr 1; ext; simp
        have ht_lt_one : (t : ℝ≥0∞) < 1 := by
          rw [ENNReal.coe_div (nnNorm_ne_zero_iff.mpr hne), hr_coe]
          exact ENNReal.div_lt_of_lt_mul (by simpa using hr)
        have hLA_lt : L_A (((t : ℝ) : ℂ) • a) < 1 := by
          rw [L_A.map_smul, htn]
          exact (mul_le_mul_right ha _).trans_lt (by simpa using ht_lt_one)
        rw [← hquot (((t : ℝ) : ℂ) • a), iInf_lt_iff] at hLA_lt
        obtain ⟨b, hb⟩ := hLA_lt
        have hle := L.nnnorm_sub_apply_le_mongeKantorovichEDist
          (φ := prodFstPullback φ₁) (ψ := prodFstPullback φ₂) (a := (((t : ℝ) : ℂ) • a, b)) hb.le
        have hval : (‖prodFstPullback φ₁ (((t : ℝ) : ℂ) • a, b) -
            prodFstPullback φ₂ (((t : ℝ) : ℂ) • a, b)‖₊ : ℝ≥0∞) = r := by
          simp only [prodFstPullback_apply, _root_.map_smul, smul_eq_mul, ← mul_sub,
            nnNorm_mul, ENNReal.coe_mul]
          rw [htn, ENNReal.coe_div (nnNorm_ne_zero_iff.mpr hne), hr_coe]
          exact ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hne))
            ENNReal.coe_ne_top
        exact hval ▸ hle

/-- Pullback along the second coordinate projection is isometric for `mongeKantorovichEDist`
whenever `(∀ b, ⨅ a, L (a, b) = L_B b)` holds. -/
theorem mongeKantorovichEDist_prodSndPullback {L_B : ExtendedLipSeminorm B}
    {L : ExtendedLipSeminorm (A × B)} (hquot : ∀ b : B, (⨅ a : A, L (a, b)) = L_B b)
    (ψ₁ ψ₂ : WeakDual ℂ B) :
    L.mongeKantorovichEDist (prodSndPullback ψ₁) (prodSndPullback ψ₂) =
      L_B.mongeKantorovichEDist ψ₁ ψ₂ := by
  let Lswap : ExtendedLipSeminorm (B × A) :=
    { toFun p := L (p.2, p.1)
      map_zero' := L.map_zero
      map_add_le' p q := L.map_add_le (p.2, p.1) (q.2, q.1)
      map_smul_eq_mul' c p := L.map_smul c (p.2, p.1)
      map_star' p := L.map_star (p.2, p.1) }
  rw [← mongeKantorovichEDist_prodFstPullback (L := Lswap) hquot ψ₁ ψ₂,
    mongeKantorovichEDist_def, mongeKantorovichEDist_def]
  congr 1; ext r; constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact ⟨(b, a), hp, rfl⟩
  · rintro ⟨⟨b, a⟩, hp, rfl⟩; exact ⟨(a, b), hp, rfl⟩
end PullbackIsometry

/-- Continuity equivalence for an everywhere-finite `ExtendedLipSeminorm`: `(N ·).toReal` is
continuous if and only if `N` is bounded by a constant multiple of the norm. -/
theorem continuous_toReal_iff_exists_bound {E : Type*}
    [NonUnitalSeminormedRing E] [NormedSpace ℂ E] [Star E]
    {N : ExtendedLipSeminorm E} (hfin : ∀ x : E, N x < ⊤) :
    Continuous (fun x : E ↦ (N x).toReal) ↔
      ∃ C : ℝ≥0, ∀ x : E, N x ≤ (C : ℝ≥0∞) * (‖x‖₊ : ℝ≥0∞) := by
  let q : Seminorm ℂ E :=
    { toFun x := (N x).toReal
      map_zero' := by simp
      add_le' x y := by
        rw [← ENNReal.toReal_add (hfin x).ne (hfin y).ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hfin x).ne, (hfin y).ne⟩)
          (N.map_add_le x y)
      neg' x := by simp
      smul' c x := by rw [N.map_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm] }
  change Continuous q ↔ _; constructor
  · intro hcont
    obtain ⟨C, hC_pos, hC⟩ := Seminorm.bound_of_continuous_normedSpace q hcont
    let Cnn : ℝ≥0 := ⟨C, hC_pos.le⟩
    refine ⟨Cnn, fun x ↦ ?_⟩; rw [← ENNReal.ofReal_toReal (hfin x).ne]
    calc ENNReal.ofReal (q x) ≤ ENNReal.ofReal (C * ‖x‖) := ENNReal.ofReal_le_ofReal (hC x)
      _ = (Cnn : ℝ≥0∞) * (‖x‖₊ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_mul hC_pos.le, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
          exact congrArg (· * (‖x‖₊ : ℝ≥0∞)) (ENNReal.ofReal_coe_nnreal (p := Cnn))
  · rintro ⟨C, hC⟩
    let pnorm : Seminorm ℂ E := C • normSeminorm ℂ E
    have hp_cont : Continuous pnorm := continuous_const.mul continuous_norm
    refine Seminorm.continuous_of_le hp_cont fun x ↦ ?_
    change (N x).toReal ≤ (C : ℝ) * ‖x‖
    have hcx : N x ≤ ENNReal.ofNNReal (C * ‖x‖₊) := by simpa [ENNReal.coe_mul] using hC x
    simpa [ENNReal.coe_toReal, NNReal.coe_mul] using ENNReal.toReal_mono ENNReal.coe_ne_top hcx

section BridgeDef
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- An extended Lip-seminorm `N` on `A × B` is a **Rieffel bridge** between `(A, L_A)` and
`(B, L_B)` if `N` is everywhere finite and norm-continuous, satisfies `N (1, 1) = 0` and
`N (1, 0) ≠ 0`, and admits `δ`-approximate Lip-lifts in both directions. -/
def IsBridge (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B)
    (N : ExtendedLipSeminorm (A × B)) : Prop :=
  ((∀ p : A × B, N p < ⊤) ∧ Continuous (fun p : A × B ↦ (N p).toReal)) ∧
    (N (1, 1) = 0 ∧ N (1, 0) ≠ 0) ∧
    (∀ a : A, ∀ {δ : ℝ}, 0 < δ → ∃ b : B, max (L_B b) (N (a, b)) ≤ L_A a + ENNReal.ofReal δ) ∧
    (∀ b : B, ∀ {δ : ℝ}, 0 < δ → ∃ a : A, max (L_A a) (N (a, b)) ≤ L_B b + ENNReal.ofReal δ)

/-- Definitional characterization of `IsBridge`. -/
theorem isBridge_def (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B)
    (N : ExtendedLipSeminorm (A × B)) :
    IsBridge L_A L_B N =
      (((∀ p : A × B, N p < ⊤) ∧ Continuous (fun p : A × B ↦ (N p).toReal)) ∧
        (N (1, 1) = 0 ∧ N (1, 0) ≠ 0) ∧
        (∀ a : A, ∀ {δ : ℝ}, 0 < δ → ∃ b : B,
          max (L_B b) (N (a, b)) ≤ L_A a + ENNReal.ofReal δ) ∧
        (∀ b : B, ∀ {δ : ℝ}, 0 < δ → ∃ a : A,
          max (L_A a) (N (a, b)) ≤ L_B b + ENNReal.ofReal δ)) := by rfl

/-- Equivalence unfolding `IsBridge`. -/
@[simp, grind =] theorem isBridge_iff {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    {N : ExtendedLipSeminorm (A × B)} :
    IsBridge L_A L_B N ↔
      ((∀ p : A × B, N p < ⊤) ∧ Continuous (fun p : A × B ↦ (N p).toReal)) ∧
        (N (1, 1) = 0 ∧ N (1, 0) ≠ 0) ∧
        (∀ a : A, ∀ {δ : ℝ}, 0 < δ → ∃ b : B,
          max (L_B b) (N (a, b)) ≤ L_A a + ENNReal.ofReal δ) ∧
        (∀ b : B, ∀ {δ : ℝ}, 0 < δ → ∃ a : A,
          max (L_A a) (N (a, b)) ≤ L_B b + ENNReal.ofReal δ) := by rfl
end BridgeDef
end ExtendedLipSeminorm

@[instance_reducible]
private def mkEDistPseudoEMetric {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E] [Star E]
    (L : ExtendedLipSeminorm E) : PseudoEMetricSpace (WeakDual ℂ E) :=
  PseudoEMetricSpace.ofEDist L.mongeKantorovichEDist L.mongeKantorovichEDist_self
    L.mongeKantorovichEDist_comm L.mongeKantorovichEDist_triangle

section QGHDist
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]

/-- The set of all admissible coupling Lip-norms on `A × B` between `(A, L_A)` and `(B, L_B)`. -/
def couplingLipSeminorms (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B) :
    Set (ExtendedLipSeminorm (A × B)) :=
  {L | ExtendedLipSeminorm.IsCouplingLipSeminorm L_A L_B L}

/-- Definitional characterization of `couplingLipSeminorms`. -/
theorem couplingLipSeminorms_def (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B) :
    couplingLipSeminorms L_A L_B =
      {L | ExtendedLipSeminorm.IsCouplingLipSeminorm L_A L_B L} := by rfl

/-- Membership characterization of `couplingLipSeminorms`. -/
@[simp, grind =] theorem mem_couplingLipSeminorms_iff {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)} :
    L ∈ couplingLipSeminorms L_A L_B ↔
      ExtendedLipSeminorm.IsCouplingLipSeminorm L_A L_B L := by rfl

/-- Hausdorff extended distance between the pulled-back state spaces of `A` and `B` inside
`(WeakDual ℂ (A × B), L.mongeKantorovichEDist)`. -/
def couplingStateHausdorffEDist (L : ExtendedLipSeminorm (A × B)) : ℝ≥0∞ :=
  @Metric.hausdorffEDist (WeakDual ℂ (A × B)) (mkEDistPseudoEMetric L)
    (prodFstPullback '' TauCeti.stateSpace A) (prodSndPullback '' TauCeti.stateSpace B)

/-- **Rieffel's quantum Gromov–Hausdorff extended distance** $\mathrm{dist}_q((A, L_A), (B, L_B))$
valued in `ℝ≥0∞`, defined as the infimum of `couplingStateHausdorffEDist L` over all admissible
coupling Lip-norms `L ∈ couplingLipSeminorms L_A L_B`. -/
def quantumGromovHausdorffEDist (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B) :
    ℝ≥0∞ :=
  ⨅ L ∈ couplingLipSeminorms L_A L_B, couplingStateHausdorffEDist L

/-- Definitional characterization of `quantumGromovHausdorffEDist`. -/
theorem quantumGromovHausdorffEDist_def (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    quantumGromovHausdorffEDist L_A L_B =
      ⨅ L ∈ couplingLipSeminorms L_A L_B, couplingStateHausdorffEDist L := by rfl

/-- **Rieffel's real-valued quantum Gromov–Hausdorff distance**
`dist_q((A, L_A), (B, L_B)) = (quantumGromovHausdorffEDist L_A L_B).toReal`. -/
def quantumGromovHausdorffDist (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B) : ℝ :=
  (quantumGromovHausdorffEDist L_A L_B).toReal

/-- Definitional characterization of `quantumGromovHausdorffDist`. -/
theorem quantumGromovHausdorffDist_def (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    quantumGromovHausdorffDist L_A L_B = (quantumGromovHausdorffEDist L_A L_B).toReal := by rfl

/-- Every admissible coupling `L ∈ couplingLipSeminorms L_A L_B` bounds
`quantumGromovHausdorffEDist L_A L_B` from above. -/
theorem quantumGromovHausdorffEDist_le_of_mem {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)}
    (hL : L ∈ couplingLipSeminorms L_A L_B) :
    quantumGromovHausdorffEDist L_A L_B ≤ couplingStateHausdorffEDist L := by
  rw [quantumGromovHausdorffEDist_def]; exact iInf₂_le L hL

private def swapExtendedLipSeminorm (L : ExtendedLipSeminorm (A × B)) :
    ExtendedLipSeminorm (B × A) where
  toFun p := L (p.2, p.1)
  map_zero' := L.map_zero
  map_add_le' p q := L.map_add_le (p.2, p.1) (q.2, q.1)
  map_smul_eq_mul' c p := L.map_smul c (p.2, p.1)
  map_star' p := L.map_star (p.2, p.1)

private lemma couplingStateHausdorffEDist_swap (L : ExtendedLipSeminorm (A × B)) :
    couplingStateHausdorffEDist (swapExtendedLipSeminorm L) = couplingStateHausdorffEDist L := by
  let pmAB := mkEDistPseudoEMetric L
  let pmBA := mkEDistPseudoEMetric (swapExtendedLipSeminorm L)
  let Φ : WeakDual ℂ (A × B) → WeakDual ℂ (B × A) := fun ω ↦ StrongDual.toWeakDual
    ((toStrongDual ω).comp
      (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℂ B A) (ContinuousLinearMap.fst ℂ B A)))
  have hΦ_iso : @Isometry _ _ pmAB pmBA Φ := fun ω₁ ω₂ ↦ by
    change (swapExtendedLipSeminorm L).mongeKantorovichEDist (Φ ω₁) (Φ ω₂) =
      L.mongeKantorovichEDist ω₁ ω₂
    rw [ExtendedLipSeminorm.mongeKantorovichEDist_def,
      ExtendedLipSeminorm.mongeKantorovichEDist_def]
    congr 1; ext r; constructor
    · rintro ⟨⟨b, a⟩, hp, rfl⟩; exact ⟨(a, b), hp, rfl⟩
    · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact ⟨(b, a), hp, rfl⟩
  have hfst : Φ '' (prodFstPullback '' TauCeti.stateSpace A) =
      prodSndPullback '' TauCeti.stateSpace A := by
    ext η; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact ⟨φ, hφ, DFunLike.ext _ _ fun _ ↦ rfl⟩
    · rintro ⟨φ, hφ, rfl⟩; exact ⟨prodFstPullback φ, ⟨φ, hφ, rfl⟩, DFunLike.ext _ _ fun _ ↦ rfl⟩
  have hsnd : Φ '' (prodSndPullback '' TauCeti.stateSpace B) =
      prodFstPullback '' TauCeti.stateSpace B := by
    ext η; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩; exact ⟨ψ, hψ, DFunLike.ext _ _ fun _ ↦ rfl⟩
    · rintro ⟨ψ, hψ, rfl⟩; exact ⟨prodSndPullback ψ, ⟨ψ, hψ, rfl⟩, DFunLike.ext _ _ fun _ ↦ rfl⟩
  change @Metric.hausdorffEDist _ pmBA _ _ = @Metric.hausdorffEDist _ pmAB _ _
  rw [← hsnd, ← hfst, @Metric.hausdorffEDist_comm _ pmBA,
    @Metric.hausdorffEDist_image _ _ pmAB pmBA _ _ _ hΦ_iso]

section StarOrderedSymm
variable [StarOrderedRing A] [StarOrderedRing B]

private lemma swap_mem_couplingLipSeminorms {L_A : ExtendedLipSeminorm A}
    {L_B : ExtendedLipSeminorm B} {L : ExtendedLipSeminorm (A × B)}
    (hL : L ∈ couplingLipSeminorms L_A L_B) :
    swapExtendedLipSeminorm L ∈ couplingLipSeminorms L_B L_A := by
  rw [mem_couplingLipSeminorms_iff, ExtendedLipSeminorm.isCouplingLipSeminorm_iff] at hL ⊢
  obtain ⟨⟨h1, hdense, hcqms⟩, hqA, hqB⟩ := hL
  have hhdense_BA : Dense ((swapExtendedLipSeminorm L).lipschitzSubmodule : Set (B × A)) := by
    rw [dense_iff_closure_eq]; ext ⟨b, a⟩
    simp only [mem_univ, iff_true, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨⟨a', b'⟩, hp', hd⟩ := Metric.mem_closure_iff.mp
      (hdense.closure_eq ▸ mem_univ (a, b)) ε hε
    refine ⟨(b', a'), hp', ?_⟩; rw [Prod.dist_eq] at hd ⊢; simpa [max_comm] using hd
  refine ⟨⟨?_, hhdense_BA, ?_⟩, hqB, hqA⟩
  · rw [ExtendedLipSeminorm.vanishesOnScalars_iff] at h1 ⊢; exact h1
  · rcases isEmpty_or_nonempty (TauCeti.stateSpace (B × A)) with hemp | ⟨⟨μ, hμ⟩⟩
    · rw [ExtendedLipSeminorm.isCompactQuantumMetric_iff]
      exact ⟨fun φ hφ _ _ ↦ (hemp.false ⟨φ, hφ⟩).elim,
        TopologicalSpace.ext_nhds fun s ↦ (hemp.false s).elim⟩
    · let S : (A × B) ≃ₗᵢ[ℂ] (B × A) :=
        { toFun p := (p.2, p.1), invFun q := (q.2, q.1), left_inv _ := rfl, right_inv _ := rfl,
          map_add' _ _ := rfl, map_smul' _ _ := rfl,
          norm_map' p := by change max ‖p.2‖ ‖p.1‖ = max ‖p.1‖ ‖p.2‖; exact max_comm _ _ }
      let μ' : WeakDual ℂ (A × B) := StrongDual.toWeakDual
        ((toStrongDual μ).comp S.toContinuousLinearEquiv.toContinuousLinearMap)
      have hμ' : μ' ∈ TauCeti.stateSpace (A × B) :=
        TauCeti.mem_stateSpace_iff_map_one.mpr
          ⟨fun p hp ↦ TauCeti.map_nonneg_of_mem_stateSpace hμ ⟨hp.2, hp.1⟩,
            by change μ (1 : B × A) = 1; exact TauCeti.map_one_of_mem_stateSpace hμ⟩
      have htb_AB := L.totallyBounded_of_isCompactQuantumMetric hcqms hμ'
      rw [(swapExtendedLipSeminorm L).isCompactQuantumMetric_iff_totallyBounded hhdense_BA hμ]
      have himg : (swapExtendedLipSeminorm L).centeredSelfAdjointUnitBall μ =
          S '' (L.centeredSelfAdjointUnitBall μ') := by
        ext ⟨b, a⟩; constructor
        · rintro ⟨⟨b₀, a₀⟩, ⟨hsa, hle⟩, hsub⟩
          refine ⟨(a₀, b₀) - μ' (a₀, b₀) • (1 : A × B), ⟨(a₀, b₀), ⟨?_, hle⟩, rfl⟩, ?_⟩
          · exact Prod.ext (congrArg Prod.snd hsa) (congrArg Prod.fst hsa)
          · rw [← hsub]; ext <;> rfl
        · rintro ⟨_, ⟨⟨a₀, b₀⟩, ⟨hsa, hle⟩, rfl⟩, hS⟩
          refine ⟨(b₀, a₀), ⟨?_, hle⟩, ?_⟩
          · exact Prod.ext (congrArg Prod.snd hsa) (congrArg Prod.fst hsa)
          · rw [← hS]; ext <;> rfl
      rw [himg]; exact htb_AB.image S.isometry.uniformContinuous

private lemma quantumGromovHausdorffEDist_comm_le (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    quantumGromovHausdorffEDist L_B L_A ≤ quantumGromovHausdorffEDist L_A L_B :=
  le_iInf₂ fun L hL ↦ by
    rw [← couplingStateHausdorffEDist_swap L]
    exact quantumGromovHausdorffEDist_le_of_mem (swap_mem_couplingLipSeminorms hL)

/-- **Symmetry of Rieffel's quantum Gromov–Hausdorff extended distance**. -/
theorem quantumGromovHausdorffEDist_comm (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    quantumGromovHausdorffEDist L_A L_B = quantumGromovHausdorffEDist L_B L_A :=
  le_antisymm (quantumGromovHausdorffEDist_comm_le L_B L_A)
    (quantumGromovHausdorffEDist_comm_le L_A L_B)

/-- **Symmetry of Rieffel's real-valued quantum Gromov–Hausdorff distance**. -/
theorem quantumGromovHausdorffDist_comm (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) :
    quantumGromovHausdorffDist L_A L_B = quantumGromovHausdorffDist L_B L_A := by
  rw [quantumGromovHausdorffDist_def, quantumGromovHausdorffDist_def,
    quantumGromovHausdorffEDist_comm]
end StarOrderedSymm
end QGHDist

section BridgeSeminorm
variable {A B : Type*} [NonUnitalSeminormedRing A] [Module ℂ A] [Star A]
  [NonUnitalSeminormedRing B] [Module ℂ B] [Star B]

/-- The **bridge Lip-seminorm**
`bridgeLipSeminorm L_A L_B N (a, b) = max (L_A a) (max (L_B b) (N (a, b)))` on `A × B`. -/
def bridgeLipSeminorm (L_A : ExtendedLipSeminorm A) (L_B : ExtendedLipSeminorm B)
    (N : ExtendedLipSeminorm (A × B)) : ExtendedLipSeminorm (A × B) where
  toFun p := max (L_A p.1) (max (L_B p.2) (N p))
  map_zero' := by simp
  map_add_le' p q := max_le
    ((L_A.map_add_le p.1 q.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (max_le ((L_B.map_add_le p.2 q.2).trans
      (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
      ((N.map_add_le p q).trans (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))))
  map_smul_eq_mul' c p := by simp [L_A.map_smul, L_B.map_smul, N.map_smul, mul_max]
  map_star' p := by
    change max (L_A (star p.1)) (max (L_B (star p.2)) (N (star p))) = _
    rw [L_A.map_star, L_B.map_star, N.map_star]

/-- Evaluation formula for `bridgeLipSeminorm`. -/
@[simp, grind =] theorem bridgeLipSeminorm_apply (L_A : ExtendedLipSeminorm A)
    (L_B : ExtendedLipSeminorm B) (N : ExtendedLipSeminorm (A × B)) (p : A × B) :
    bridgeLipSeminorm L_A L_B N p = max (L_A p.1) (max (L_B p.2) (N p)) := by rfl
end BridgeSeminorm

section BridgeAndComparison
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Rieffel's Bridge Theorem**: if `L_A` and `L_B` are Lip-norms on nontrivial unital
$C^*$-algebras `A` and `B` and `N` is a Rieffel bridge between them, then
`bridgeLipSeminorm L_A L_B N` is an admissible coupling Lip-norm on `A × B`. -/
theorem bridgeLipSeminorm_mem_couplingLipSeminorms [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    {N : ExtendedLipSeminorm (A × B)} (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (hN : ExtendedLipSeminorm.IsBridge L_A L_B N) :
    bridgeLipSeminorm L_A L_B N ∈ couplingLipSeminorms L_A L_B := by
  obtain ⟨⟨hN_fin, hN_cont⟩, ⟨hN11, hN10⟩, hAB, hBA⟩ := ExtendedLipSeminorm.isBridge_iff.mp hN
  set L := bridgeLipSeminorm L_A L_B N
  have h1 : L.VanishesOnScalars := by
    rw [ExtendedLipSeminorm.vanishesOnScalars_iff]
    change max (L_A 1) (max (L_B 1) (N (1, 1))) = 0
    rw [ExtendedLipSeminorm.vanishesOnScalars_iff.mp hLA.vanishesOnScalars,
      ExtendedLipSeminorm.vanishesOnScalars_iff.mp hLB.vanishesOnScalars, hN11, max_self, max_self]
  have hdense : Dense (L.lipschitzSubmodule : Set (A × B)) := by
    rw [dense_iff_closure_eq]; ext ⟨a, b⟩
    simp only [mem_univ, iff_true, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨a', ha', had⟩ := Metric.mem_closure_iff.mp
      (hLA.dense_lipschitzSubmodule.closure_eq ▸ mem_univ a) ε hε
    obtain ⟨b', hb', hbd⟩ := Metric.mem_closure_iff.mp
      (hLB.dense_lipschitzSubmodule.closure_eq ▸ mem_univ b) ε hε
    refine ⟨(a', b'), ?_, by rw [Prod.dist_eq]; exact max_lt had hbd⟩
    change L (a', b') < ⊤; rw [bridgeLipSeminorm_apply]
    exact max_lt ha' (max_lt hb' (hN_fin (a', b')))
  have hqA : ∀ a : A, (⨅ b : B, L (a, b)) = L_A a := fun a ↦
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      obtain ⟨b, hb⟩ := hAB a (NNReal.coe_pos.mpr hε); rw [ENNReal.ofReal_coe_nnreal] at hb
      exact (iInf_le _ b).trans (max_le le_self_add hb)) (le_iInf fun _ ↦ le_max_left _ _)
  have hqB : ∀ b : B, (⨅ a : A, L (a, b)) = L_B b := fun b ↦
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      obtain ⟨a, ha⟩ := hBA b (NNReal.coe_pos.mpr hε); rw [ENNReal.ofReal_coe_nnreal] at ha
      exact (iInf_le _ a).trans (max_le ((le_max_left _ _).trans ha)
        (max_le le_self_add ((le_max_right _ _).trans ha))))
      (le_iInf fun _ ↦ (le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨μ_A, hμ_A⟩ := TauCeti.stateSpace_nonempty (A := A)
  obtain ⟨μ_B, hμ_B⟩ := TauCeti.stateSpace_nonempty (A := B)
  have htb_A := L_A.totallyBounded_of_isCompactQuantumMetric hLA.isCompactQuantumMetric hμ_A
  have htb_B := L_B.totallyBounded_of_isCompactQuantumMetric hLB.isCompactQuantumMetric hμ_B
  obtain ⟨R_A, hR_A⟩ := htb_A.isBounded.subset_closedBall (0 : A)
  obtain ⟨R_B, hR_B⟩ := htb_B.isBounded.subset_closedBall (0 : B)
  let R : ℝ := max (max R_A R_B) 0
  obtain ⟨C, hC⟩ := (ExtendedLipSeminorm.continuous_toReal_iff_exists_bound hN_fin).mp hN_cont
  have hc₀ : 0 < (N (1, 0)).toReal := ENNReal.toReal_pos hN10 (hN_fin (1, 0)).ne
  let M : ℝ := ((C : ℝ) * R + 1) / (N (1, 0)).toReal
  let Φ : (A × B × ℂ) →L[ℂ] A × B :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℂ A (B × ℂ))
      ((ContinuousLinearMap.fst ℂ B ℂ).comp (ContinuousLinearMap.snd ℂ A (B × ℂ)) +
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (1 : B)).comp
          ((ContinuousLinearMap.snd ℂ B ℂ).comp (ContinuousLinearMap.snd ℂ A (B × ℂ))))
  have hcomp_A : IsCompact (closure (L_A.centeredSelfAdjointUnitBall μ_A)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_A.closure, isClosed_closure.isComplete⟩
  have hcomp_B : IsCompact (closure (L_B.centeredSelfAdjointUnitBall μ_B)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_B.closure, isClosed_closure.isComplete⟩
  have htb : TotallyBounded (L.centeredSelfAdjointUnitBall (prodFstPullback μ_A)) := by
    have hcomp_prod := hcomp_A.prod (hcomp_B.prod (ProperSpace.isCompact_closedBall (0 : ℂ) M))
    refine (hcomp_prod.totallyBounded.image Φ.uniformContinuous).subset ?_
    rintro _ ⟨⟨a, b⟩, ⟨hsa, hle⟩, rfl⟩
    let a₀ : A := a - μ_A a • (1 : A); let b₀ : B := b - μ_B b • (1 : B)
    let t : ℂ := μ_B b - μ_A a
    have ha₀ : a₀ ∈ L_A.centeredSelfAdjointUnitBall μ_A :=
      ⟨a, ⟨congrArg Prod.fst hsa, (le_max_left _ _).trans hle⟩, rfl⟩
    have hb₀ : b₀ ∈ L_B.centeredSelfAdjointUnitBall μ_B :=
      ⟨b, ⟨congrArg Prod.snd hsa, ((le_max_left _ _).trans (le_max_right _ _)).trans hle⟩, rfl⟩
    have hab₀_norm : ‖(a₀, b₀)‖ ≤ R := max_le
      ((dist_zero_right a₀ ▸ Metric.mem_closedBall.mp (hR_A ha₀)).trans
        ((le_max_left R_A R_B).trans (le_max_left _ 0)))
      ((dist_zero_right b₀ ▸ Metric.mem_closedBall.mp (hR_B hb₀)).trans
        ((le_max_right R_A R_B).trans (le_max_left _ 0)))
    have ht_eq : t • ((1 : A), (0 : B)) = (a₀, b₀) - ((a, b) - μ_B b • (1 : A × B)) := by
      ext
      · change t • (1 : A) = (a - μ_A a • 1) - (a - μ_B b • 1); simp [t, sub_smul]
      · change t • (0 : B) = (b - μ_B b • 1) - (b - μ_B b • 1); simp
    have hN_t : N (t • ((1 : A), (0 : B))) ≤ ENNReal.ofNNReal (C * ‖(a₀, b₀)‖₊) + 1 := by
      rw [ht_eq]
      refine (N.map_sub_le _ _).trans (add_le_add (by simpa [ENNReal.coe_mul] using hC (a₀, b₀)) ?_)
      rw [N.map_sub_smul_one (ExtendedLipSeminorm.vanishesOnScalars_iff.mpr hN11) (a, b) (μ_B b)]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hle
    have ht_real : ‖t‖ * (N (1, 0)).toReal ≤ (C : ℝ) * R + 1 := by
      have h1_real := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩) hN_t
      rw [N.map_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm,
        ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
        ENNReal.coe_toReal, NNReal.coe_mul, coe_nnNorm, ENNReal.toReal_one] at h1_real
      exact h1_real.trans (by gcongr)
    refine ⟨(a₀, b₀, t), ⟨subset_closure ha₀, subset_closure hb₀, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (le_div_iff₀ hc₀).mpr ht_real⟩, ?_⟩
    ext
    · rfl
    · change b₀ + t • (1 : B) = b - μ_A a • (1 : B); simp [b₀, t, sub_smul]
  exact ⟨ExtendedLipSeminorm.IsLipNorm.of_totallyBounded h1 hdense htb, hqA, hqB⟩

private lemma state_map_star {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {φ : WeakDual ℂ C} (hφ : φ ∈ TauCeti.stateSpace C) (x : C) : φ (star x) = star (φ x) :=
  StarHomClass.map_star (PositiveLinearMap.mk₀ (toStrongDual φ : C →ₗ[ℂ] ℂ) fun _ ↦
    TauCeti.map_nonneg_of_mem_stateSpace hφ) x

private def stateDiffSeminorm {μ_A : WeakDual ℂ A} (hμ_A : μ_A ∈ TauCeti.stateSpace A)
    {μ_B : WeakDual ℂ B} (hμ_B : μ_B ∈ TauCeti.stateSpace B) : ExtendedLipSeminorm (A × B) where
  toFun p := (‖μ_A p.1 - μ_B p.2‖₊ : ℝ≥0∞)
  map_zero' := by simp
  map_add_le' p q := mod_cast (by
    simpa [add_sub_add_comm] using nnNorm_add_le (μ_A p.1 - μ_B p.2) (μ_A q.1 - μ_B q.2))
  map_smul_eq_mul' c p := by simp [_root_.map_smul, smul_eq_mul, ← mul_sub, ENNReal.coe_mul]
  map_star' p := congrArg ENNReal.ofNNReal (by
    change ‖μ_A (star p.1) - μ_B (star p.2)‖₊ = _
    rw [state_map_star hμ_A, state_map_star hμ_B, ← star_sub, nnNorm_star])

private lemma isBridge_stateDiffSeminorm {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) {μ_A : WeakDual ℂ A}
    (hμ_A : μ_A ∈ TauCeti.stateSpace A) {μ_B : WeakDual ℂ B} (hμ_B : μ_B ∈ TauCeti.stateSpace B) :
    ExtendedLipSeminorm.IsBridge L_A L_B (stateDiffSeminorm hμ_A hμ_B) := by
  have hval : ∀ p : A × B, stateDiffSeminorm hμ_A hμ_B p = (‖μ_A p.1 - μ_B p.2‖₊ : ℝ≥0∞) :=
    fun _ ↦ rfl
  rw [ExtendedLipSeminorm.isBridge_iff]
  refine ⟨⟨fun _ ↦ ENNReal.coe_lt_top, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hcont : Continuous fun p : A × B ↦ ‖(toStrongDual μ_A) p.1 - (toStrongDual μ_B) p.2‖ :=
      (((toStrongDual μ_A).continuous.comp continuous_fst).sub
        ((toStrongDual μ_B).continuous.comp continuous_snd)).norm
    exact hcont.congr fun p ↦ by rw [hval, ENNReal.coe_toReal, coe_nnNorm]; rfl
  · rw [hval, TauCeti.map_one_of_mem_stateSpace hμ_A, TauCeti.map_one_of_mem_stateSpace hμ_B]; simp
  · rw [hval, TauCeti.map_one_of_mem_stateSpace hμ_A]; simp
  · intro a _ _; refine ⟨μ_A a • (1 : B), max_le ?_ ?_⟩
    · simp [L_B.map_smul_one_eq_zero hLB.vanishesOnScalars]
    · rw [hval, _root_.map_smul, TauCeti.map_one_of_mem_stateSpace hμ_B]; simp
  · intro b _ _; refine ⟨μ_B b • (1 : A), max_le ?_ ?_⟩
    · simp [L_A.map_smul_one_eq_zero hLA.vanishesOnScalars]
    · rw [hval, _root_.map_smul, TauCeti.map_one_of_mem_stateSpace hμ_A]; simp

/-- For any two Lip-norms `L_A` and `L_B` on nontrivial unital $C^*$-algebras, the set of
admissible coupling Lip-norms `couplingLipSeminorms L_A L_B` is nonempty. -/
theorem couplingLipSeminorms_nonempty [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) : (couplingLipSeminorms L_A L_B).Nonempty := by
  obtain ⟨μ_A, hμ_A⟩ := TauCeti.stateSpace_nonempty (A := A)
  obtain ⟨μ_B, hμ_B⟩ := TauCeti.stateSpace_nonempty (A := B)
  exact ⟨_, bridgeLipSeminorm_mem_couplingLipSeminorms hLA hLB
    (isBridge_stateDiffSeminorm hLA hLB hμ_A hμ_B)⟩

private lemma couplingStateHausdorffEDist_lt_top [Nontrivial A] [Nontrivial B]
    {L : ExtendedLipSeminorm (A × B)} (hL : L.IsLipNorm) : couplingStateHausdorffEDist L < ⊤ := by
  obtain ⟨φ₀, hφ₀⟩ := TauCeti.stateSpace_nonempty (A := A)
  obtain ⟨ψ₀, hψ₀⟩ := TauCeti.stateSpace_nonempty (A := B)
  have htb := L.totallyBounded_of_isCompactQuantumMetric hL.isCompactQuantumMetric
    (prodFstPullback_mem_stateSpace (B := B) hφ₀)
  obtain ⟨_, B₀, hB₀⟩ := L.isCompactQuantumMetric_of_totallyBounded hL.dense_lipschitzSubmodule htb
  refine (@Metric.hausdorffEDist_le_of_mem_edist _ (mkEDistPseudoEMetric L) _ _
    (B₀ : ℝ≥0∞) ?_ ?_).trans_lt ENNReal.coe_lt_top
  · rintro _ ⟨φ, hφ, rfl⟩; exact ⟨prodSndPullback ψ₀, mem_image_of_mem _ hψ₀,
      hB₀ _ (prodFstPullback_mem_stateSpace hφ) _ (prodSndPullback_mem_stateSpace hψ₀)⟩
  · rintro _ ⟨ψ, hψ, rfl⟩; exact ⟨prodFstPullback φ₀, mem_image_of_mem _ hφ₀,
      hB₀ _ (prodSndPullback_mem_stateSpace hψ) _ (prodFstPullback_mem_stateSpace hφ₀)⟩

/-- Rieffel's quantum Gromov–Hausdorff extended distance between any two Lip-norms on nontrivial
unital $C^*$-algebras is finite (`< ⊤`). -/
theorem quantumGromovHausdorffEDist_lt_top [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) : quantumGromovHausdorffEDist L_A L_B < ⊤ :=
  let ⟨_, hL⟩ := couplingLipSeminorms_nonempty hLA hLB
  (quantumGromovHausdorffEDist_le_of_mem hL).trans_lt (couplingStateHausdorffEDist_lt_top hL.1)

/-- **State-space Gromov–Hausdorff comparison**: the classical Gromov–Hausdorff distance between
the compact Monge–Kantorovich state spaces of `(A, L_A)` and `(B, L_B)` is bounded above by
Rieffel's quantum Gromov–Hausdorff distance `quantumGromovHausdorffDist L_A L_B`. -/
theorem ghDist_stateSpace_le_quantumGromovHausdorffDist [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm) :
    @GromovHausdorff.ghDist (TauCeti.stateSpace A) (TauCeti.stateSpace B)
      hLA.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        hLA.compactSpace_stateSpaceMetricSpace
      hLB.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        hLB.compactSpace_stateSpaceMetricSpace ≤
      quantumGromovHausdorffDist L_A L_B := by
  set gh := @GromovHausdorff.ghDist (TauCeti.stateSpace A) (TauCeti.stateSpace B)
    hLA.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
      hLA.compactSpace_stateSpaceMetricSpace
    hLB.stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
      hLB.compactSpace_stateSpaceMetricSpace
  rcases lt_or_ge gh 0 with hneg | hgh0
  · exact hneg.le.trans ENNReal.toReal_nonneg
  · have hle_edist : ENNReal.ofReal gh ≤ quantumGromovHausdorffEDist L_A L_B := by
      refine le_iInf₂ fun L hL ↦ ?_
      let Φ : TauCeti.stateSpace A → TauCeti.stateSpace (A × B) :=
        fun φ ↦ ⟨prodFstPullback φ.val, prodFstPullback_mem_stateSpace φ.property⟩
      let Ψ : TauCeti.stateSpace B → TauCeti.stateSpace (A × B) :=
        fun ψ ↦ ⟨prodSndPullback ψ.val, prodSndPullback_mem_stateSpace ψ.property⟩
      have hΦ : @Isometry _ _ hLA.stateSpaceMetricSpace.toPseudoEMetricSpace
          hL.1.stateSpaceMetricSpace.toPseudoEMetricSpace Φ :=
        fun φ₁ φ₂ ↦ ExtendedLipSeminorm.mongeKantorovichEDist_prodFstPullback hL.2.1 φ₁.val φ₂.val
      have hΨ : @Isometry _ _ hLB.stateSpaceMetricSpace.toPseudoEMetricSpace
          hL.1.stateSpaceMetricSpace.toPseudoEMetricSpace Ψ :=
        fun ψ₁ ψ₂ ↦ ExtendedLipSeminorm.mongeKantorovichEDist_prodSndPullback hL.2.2 ψ₁.val ψ₂.val
      have hgh := @GromovHausdorff.ghDist_le_hausdorffDist
        (TauCeti.stateSpace A) hLA.stateSpaceMetricSpace
          hLA.compactSpace_stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        (TauCeti.stateSpace B) hLB.stateSpaceMetricSpace
          hLB.compactSpace_stateSpaceMetricSpace TauCeti.stateSpace_nonempty.to_subtype
        (TauCeti.stateSpace (A × B)) hL.1.stateSpaceMetricSpace Φ Ψ hΦ hΨ
      let pmS := hL.1.stateSpaceMetricSpace.toPseudoEMetricSpace
      have h_edist : @Metric.hausdorffEDist _ pmS (range Φ) (range Ψ) =
          couplingStateHausdorffEDist L := by
        rw [← @Metric.hausdorffEDist_image _ _ pmS (mkEDistPseudoEMetric L) _ _ Subtype.val
          fun _ _ ↦ rfl]
        have hrΦ : Subtype.val '' range Φ = prodFstPullback '' TauCeti.stateSpace A := by
          ext ω; exact ⟨by rintro ⟨_, ⟨φ, rfl⟩, rfl⟩; exact ⟨φ.val, φ.property, rfl⟩,
            by rintro ⟨φ, hφ, rfl⟩; exact ⟨Φ ⟨φ, hφ⟩, ⟨⟨φ, hφ⟩, rfl⟩, rfl⟩⟩
        have hrΨ : Subtype.val '' range Ψ = prodSndPullback '' TauCeti.stateSpace B := by
          ext ω; exact ⟨by rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩; exact ⟨ψ.val, ψ.property, rfl⟩,
            by rintro ⟨ψ, hψ, rfl⟩; exact ⟨Ψ ⟨ψ, hψ⟩, ⟨⟨ψ, hψ⟩, rfl⟩, rfl⟩⟩
        rw [hrΦ, hrΨ]; rfl
      have hgh' : gh ≤ (@Metric.hausdorffEDist _ pmS (range Φ) (range Ψ)).toReal := hgh
      rw [h_edist] at hgh'
      exact (ENNReal.ofReal_le_ofReal hgh').trans_eq
        (ENNReal.ofReal_toReal (couplingStateHausdorffEDist_lt_top hL.1).ne)
    rw [quantumGromovHausdorffDist_def, ← ENNReal.toReal_ofReal hgh0]
    exact ENNReal.toReal_mono (quantumGromovHausdorffEDist_lt_top hLA hLB).ne hle_edist
end BridgeAndComparison

section SurjectiveBridge
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- The Rieffel bridge seminorm `N (a, b) = ENNReal.ofReal (γ⁻¹ * ‖π a - b‖)` associated with a
unital $*$-algebra homomorphism `π : A →⋆ₐ[ℂ] B` and scale `γ : ℝ`. -/
def surjectiveBridgeSeminorm (π : A →⋆ₐ[ℂ] B) (γ : ℝ) : ExtendedLipSeminorm (A × B) where
  toFun p := ENNReal.ofReal (γ⁻¹ * ‖π p.1 - p.2‖)
  map_zero' := by simp
  map_add_le' p q := by
    change ENNReal.ofReal (γ⁻¹ * ‖π (p.1 + q.1) - (p.2 + q.2)‖) ≤ _
    rcases le_or_gt γ 0 with hγ | hγ
    · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hγ)
        (norm_nonneg _))]; exact bot_le
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_add, map_add,
        show π p.1 + π q.1 - (p.2 + q.2) = (π p.1 - p.2) + (π q.1 - q.2) by abel]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  map_smul_eq_mul' c p := by
    change ENNReal.ofReal (γ⁻¹ * ‖π (c • p.1) - c • p.2‖) = _
    rw [map_smul, ← smul_sub, norm_smul]
    rcases le_or_gt γ 0 with hγ | hγ
    · simp [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hγ)
        (by positivity : 0 ≤ ‖c‖ * ‖π p.1 - p.2‖)),
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hγ)
          (norm_nonneg _))]
    · rw [mul_left_comm, ENNReal.ofReal_mul (norm_nonneg c), ← coe_nnNorm,
        ENNReal.ofReal_coe_nnreal]
  map_star' p := by
    change ENNReal.ofReal (γ⁻¹ * ‖π (star p.1) - star p.2‖) = _
    rw [map_star, ← star_sub, norm_star]

/-- Evaluation formula for `surjectiveBridgeSeminorm`. -/
@[simp, grind =] theorem surjectiveBridgeSeminorm_apply (π : A →⋆ₐ[ℂ] B) (γ : ℝ) (p : A × B) :
    surjectiveBridgeSeminorm π γ p = ENNReal.ofReal (γ⁻¹ * ‖π p.1 - p.2‖) := by rfl

/-- `surjectiveBridgeSeminorm π γ` is a Rieffel bridge whenever `γ > 0`, `π` is Lip-contractive,
and elements of `B` admit approximate Lip-lifts along `π`. -/
theorem isBridge_surjectiveBridgeSeminorm [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (π : A →⋆ₐ[ℂ] B) {γ : ℝ} (hγ : 0 < γ) (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a)
    (hlift : ∀ b : B, ∀ {δ : ℝ}, 0 < δ → ∃ a : A, π a = b ∧ L_A a ≤ L_B b + ENNReal.ofReal δ) :
    ExtendedLipSeminorm.IsBridge L_A L_B (surjectiveBridgeSeminorm π γ) := by
  rw [ExtendedLipSeminorm.isBridge_iff]
  refine ⟨⟨fun _ ↦ ENNReal.ofReal_lt_top, ?_⟩, ⟨by simp, by simp [ENNReal.ofReal_eq_zero,
    not_le.mpr hγ]⟩, fun a _ _ ↦ ⟨π a, max_le ((hπ_lip a).trans le_self_add) (by simp)⟩,
    fun b _ hδ ↦ let ⟨a, hπa, hLAa⟩ := hlift b hδ; ⟨a, max_le hLAa (by simp [hπa])⟩⟩
  have hcont : Continuous fun p : A × B ↦ γ⁻¹ * ‖π p.1 - p.2‖ :=
    continuous_const.mul (((map_continuous π).comp continuous_fst).sub continuous_snd).norm
  exact hcont.congr fun p ↦ (ENNReal.toReal_ofReal (by positivity)).symm

/-- When `π : A →⋆ₐ[ℂ] B` is surjective and `L_B` is quotient-induced from `L_A` along `π`,
`surjectiveBridgeSeminorm π γ` is a Rieffel bridge for every `γ > 0`. -/
theorem isBridge_surjectiveBridgeSeminorm_of_quotient [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (π : A →⋆ₐ[ℂ] B) (hπ_surj : Function.Surjective π)
    (hquot : ExtendedLipSeminorm.IsQuotientInduced π L_A L_B) {γ : ℝ} (hγ : 0 < γ) :
    ExtendedLipSeminorm.IsBridge L_A L_B (surjectiveBridgeSeminorm π γ) := by
  refine isBridge_surjectiveBridgeSeminorm π hγ (fun a ↦ ?_) fun b δ hδ ↦ ?_
  · rw [← hquot (π a)]; exact iInf₂_le a (rfl : π a = π a)
  · rcases eq_or_ne (L_B b) ⊤ with htop | hfin
    · obtain ⟨a, ha⟩ := hπ_surj b; exact ⟨a, ha, by simp [htop]⟩
    · have hlt : (⨅ (a : A) (_ : π a = b), L_A a) < L_B b + ENNReal.ofReal δ := by
        rw [hquot b]; exact ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hδ).ne'
      rw [iInf_lt_iff] at hlt; obtain ⟨a, ha⟩ := hlt; rw [iInf_lt_iff] at ha
      exact ⟨a, ha.1, ha.2.le⟩
end SurjectiveBridge

section PositivePullback
variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Pullback of weak-$*$ functionals along a positive linear map `σ : B →ₚ[ℂ] A` between
$C^*$-algebras (using automatic continuity of positive linear maps). -/
def positivePullbackFunctional (σ : B →ₚ[ℂ] A) : WeakDual ℂ A →L[ℂ] WeakDual ℂ B where
  toFun ν := StrongDual.toWeakDual
    ((toStrongDual ν).comp (PositiveContinuousLinearMap.ofClass σ : B →L[ℂ] A))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.continuous_of_continuous_eval (WeakDual.continuous_eval continuous_id <| σ ·)

/-- Evaluation formula for `positivePullbackFunctional`. -/
@[simp, grind =] theorem positivePullbackFunctional_apply (σ : B →ₚ[ℂ] A) (ν : WeakDual ℂ A)
    (b : B) : positivePullbackFunctional σ ν b = ν (σ b) := by rfl
end PositivePullback

section Splitting
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Pulling back states along a unital positive linear map `σ : B →ₚ[ℂ] A` maps
`TauCeti.stateSpace A` into `TauCeti.stateSpace B`. -/
theorem mapsTo_positivePullbackFunctional_stateSpace (σ : B →ₚ[ℂ] A) (hσ_one : σ 1 = 1) :
    MapsTo (positivePullbackFunctional σ) (TauCeti.stateSpace A) (TauCeti.stateSpace B) :=
  fun _ hν ↦ TauCeti.mem_stateSpace_iff_map_one.mpr
    ⟨fun _ hb ↦ TauCeti.map_nonneg_of_mem_stateSpace hν (σ.map_nonneg hb),
      by rw [positivePullbackFunctional_apply, hσ_one, TauCeti.map_one_of_mem_stateSpace hν]⟩

/-- **Unital positive splitting estimate (self-adjoint form)**: if `π : A →⋆ₐ[ℂ] B` admits a unital
positive linear right inverse `σ : B →ₚ[ℂ] A` such that both `π` and `σ` are Lip-contractive and
`‖a - σ (π a)‖ ≤ γ` for every self-adjoint `a` with `L_A a ≤ 1`, then
`quantumGromovHausdorffEDist L_A L_B ≤ ENNReal.ofReal (2 * γ)`. -/
theorem quantumGromovHausdorffEDist_le_of_selfAdjoint_splitting [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (π : A →⋆ₐ[ℂ] B) (σ : B →ₚ[ℂ] A) (hσ_one : σ 1 = 1) (hπσ : ∀ b : B, π (σ b) = b)
    (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a) (hσ_lip : ∀ b : B, L_A (σ b) ≤ L_B b)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, IsSelfAdjoint a → L_A a ≤ 1 → ‖a - σ (π a)‖ ≤ γ) :
    quantumGromovHausdorffEDist L_A L_B ≤ ENNReal.ofReal (2 * γ) := by
  have hbridge : ExtendedLipSeminorm.IsBridge L_A L_B (surjectiveBridgeSeminorm π γ) :=
    isBridge_surjectiveBridgeSeminorm π hγ hπ_lip fun b _ _ ↦
      ⟨σ b, hπσ b, (hσ_lip b).trans le_self_add⟩
  set L := bridgeLipSeminorm L_A L_B (surjectiveBridgeSeminorm π γ)
  refine (quantumGromovHausdorffEDist_le_of_mem
    (bridgeLipSeminorm_mem_couplingLipSeminorms hLA hLB hbridge)).trans ?_
  refine @Metric.hausdorffEDist_le_of_mem_edist _ (mkEDistPseudoEMetric L) _ _
    (ENNReal.ofReal (2 * γ)) ?_ ?_
  · rintro _ ⟨ν, hν, rfl⟩
    let μ := positivePullbackFunctional σ ν
    have hμ : μ ∈ TauCeti.stateSpace B := mapsTo_positivePullbackFunctional_stateSpace σ hσ_one hν
    refine ⟨prodSndPullback μ, mem_image_of_mem _ hμ, ?_⟩
    change L.mongeKantorovichEDist (prodFstPullback ν) (prodSndPullback μ) ≤ ENNReal.ofReal (2 * γ)
    rw [L.mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall
      (prodFstPullback_mem_stateSpace hν) (prodSndPullback_mem_stateSpace hμ)]
    refine sSup_le ?_; rintro _ ⟨⟨a, b⟩, ⟨hsa, hle⟩, rfl⟩
    have hπab : ‖π a - b‖ ≤ γ := by
      simpa using (inv_mul_le_iff₀ hγ).mp (ENNReal.ofReal_le_one.mp
        (((le_max_right _ _).trans (le_max_right _ _)).trans hle))
    have hsplit : ν a - μ b = ν (a - σ (π a)) + μ (π a - b) := by
      change ν a - ν (σ b) = ν (a - σ (π a)) + ν (σ (π a - b)); rw [map_sub, map_sub, map_sub]; ring
    have hnorm : ‖ν a - μ b‖ ≤ 2 * γ := by
      rw [hsplit]
      calc ‖ν (a - σ (π a)) + μ (π a - b)‖
          ≤ ‖ν (a - σ (π a))‖ + ‖μ (π a - b)‖ := norm_add_le _ _
        _ ≤ ‖a - σ (π a)‖ + ‖π a - b‖ := add_le_add
            (TauCeti.norm_apply_le_of_mem_stateSpace hν _)
            (TauCeti.norm_apply_le_of_mem_stateSpace hμ _)
        _ ≤ γ + γ := add_le_add (hrem a (congrArg Prod.fst hsa) ((le_max_left _ _).trans hle)) hπab
        _ = 2 * γ := by ring
    exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal hnorm)
  · rintro _ ⟨ψ, hψ, rfl⟩
    let φ := TauCeti.pullbackFunctional A π ψ
    have hφ : φ ∈ TauCeti.stateSpace A := TauCeti.mapsTo_pullbackFunctional_stateSpace π hψ
    refine ⟨prodFstPullback φ, mem_image_of_mem _ hφ, ?_⟩
    change L.mongeKantorovichEDist (prodSndPullback ψ) (prodFstPullback φ) ≤ ENNReal.ofReal (2 * γ)
    rw [ExtendedLipSeminorm.mongeKantorovichEDist_def]
    refine sSup_le ?_; rintro _ ⟨⟨a, b⟩, hle, rfl⟩
    have hπab : ‖π a - b‖ ≤ γ := by
      simpa using (inv_mul_le_iff₀ hγ).mp (ENNReal.ofReal_le_one.mp
        (((le_max_right _ _).trans (le_max_right _ _)).trans hle))
    have hnorm : ‖ψ b - φ a‖ ≤ 2 * γ := by
      rw [show φ a = ψ (π a) from TauCeti.pullbackFunctional_apply π ψ a, norm_sub_rev, ← map_sub]
      exact (TauCeti.norm_apply_le_of_mem_stateSpace hψ (π a - b)).trans (by linarith)
    exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal hnorm)

/-- **Unital positive splitting estimate for Rieffel's quantum Gromov–Hausdorff extended
distance**: if `π : A →⋆ₐ[ℂ] B` and `σ : B →ₚ[ℂ] A` (`σ 1 = 1`, `π ∘ σ = id`) are Lip-contractive
and satisfy `‖a - σ (π a)‖ ≤ γ * (L_A a).toReal` on the Lipschitz domain of `L_A`, then
`quantumGromovHausdorffEDist L_A L_B ≤ ENNReal.ofReal (2 * γ)`. -/
theorem quantumGromovHausdorffEDist_le_of_splitting [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (π : A →⋆ₐ[ℂ] B) (σ : B →ₚ[ℂ] A) (hσ_one : σ 1 = 1) (hπσ : ∀ b : B, π (σ b) = b)
    (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a) (hσ_lip : ∀ b : B, L_A (σ b) ≤ L_B b)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) :
    quantumGromovHausdorffEDist L_A L_B ≤ ENNReal.ofReal (2 * γ) :=
  quantumGromovHausdorffEDist_le_of_selfAdjoint_splitting hLA hLB π σ hσ_one hπσ hπ_lip hσ_lip hγ
    fun a _ ha1 ↦ (hrem a (ha1.trans_lt ENNReal.one_lt_top)).trans <| by
      have hle : (L_A a).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha1
      nlinarith

/-- **Unital positive splitting estimate for Rieffel's real-valued quantum Gromov–Hausdorff
distance**. -/
theorem quantumGromovHausdorffDist_le_of_splitting [Nontrivial A] [Nontrivial B]
    {L_A : ExtendedLipSeminorm A} {L_B : ExtendedLipSeminorm B}
    (hLA : L_A.IsLipNorm) (hLB : L_B.IsLipNorm)
    (π : A →⋆ₐ[ℂ] B) (σ : B →ₚ[ℂ] A) (hσ_one : σ 1 = 1) (hπσ : ∀ b : B, π (σ b) = b)
    (hπ_lip : ∀ a : A, L_B (π a) ≤ L_A a) (hσ_lip : ∀ b : B, L_A (σ b) ≤ L_B b)
    {γ : ℝ} (hγ : 0 < γ)
    (hrem : ∀ a : A, L_A a < ⊤ → ‖a - σ (π a)‖ ≤ γ * (L_A a).toReal) :
    quantumGromovHausdorffDist L_A L_B ≤ 2 * γ := by
  have hle := quantumGromovHausdorffEDist_le_of_splitting hLA hLB π σ hσ_one hπσ hπ_lip hσ_lip
    hγ hrem
  rw [quantumGromovHausdorffDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
end Splitting

/-- **Reflexivity of Rieffel's quantum Gromov–Hausdorff extended distance**. -/
theorem quantumGromovHausdorffEDist_self {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {L_A : ExtendedLipSeminorm A} (hLA : L_A.IsLipNorm) :
    quantumGromovHausdorffEDist L_A L_A = 0 := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · have hemp_A : TauCeti.stateSpace A = ∅ := eq_empty_of_forall_notMem fun φ hφ ↦
      (zero_ne_one (α := ℝ)) (by simpa [Subsingleton.elim (toStrongDual φ) 0] using
        TauCeti.norm_toStrongDual_of_mem_stateSpace hφ)
    have hemp_AA : IsEmpty (TauCeti.stateSpace (A × A)) := ⟨fun ω ↦
      (zero_ne_one (α := ℝ)) (by simpa [Subsingleton.elim (toStrongDual ω.val) 0] using
        TauCeti.norm_toStrongDual_of_mem_stateSpace ω.property)⟩
    have h0_mem : (0 : ExtendedLipSeminorm (A × A)) ∈ couplingLipSeminorms L_A L_A :=
      ⟨⟨by simp, by
          rw [dense_iff_closure_eq, show ((0 : ExtendedLipSeminorm (A × A)).lipschitzSubmodule :
            Set (A × A)) = univ by ext; simp, closure_univ],
        ExtendedLipSeminorm.isCompactQuantumMetric_iff.mpr
          ⟨fun φ hφ _ _ ↦ (hemp_AA.false ⟨φ, hφ⟩).elim,
            TopologicalSpace.ext_nhds fun s ↦ (hemp_AA.false s).elim⟩⟩,
        fun a ↦ by rw [Subsingleton.elim a 0, L_A.map_zero]; simp,
        fun b ↦ by rw [Subsingleton.elim b 0, L_A.map_zero]; simp⟩
    refine le_antisymm ((quantumGromovHausdorffEDist_le_of_mem h0_mem).trans ?_) bot_le
    simp [couplingStateHausdorffEDist]
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    have hγ : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    have hle := quantumGromovHausdorffEDist_le_of_splitting hLA hLA (StarAlgHom.id ℂ A)
      (PositiveLinearMap.id ℂ A) rfl (fun _ ↦ rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hγ
      fun a _ ↦ by
        change ‖a - a‖ ≤ _; rw [sub_self, norm_zero]
        exact mul_nonneg hγ.le ENNReal.toReal_nonneg
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ), ENNReal.ofReal_coe_nnreal] using hle

/-- **Reflexivity of Rieffel's real-valued quantum Gromov–Hausdorff distance**. -/
theorem quantumGromovHausdorffDist_self {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {L_A : ExtendedLipSeminorm A} (hLA : L_A.IsLipNorm) :
    quantumGromovHausdorffDist L_A L_A = 0 := by
  simp [quantumGromovHausdorffDist_def, quantumGromovHausdorffEDist_self hLA]

/-- Quantitative sanity check between the discrete two-point space `(ℂ × ℂ, twoPointLipSeminorm)`
and the one-point space `(ℂ, 0)`: their quantum Gromov–Hausdorff distance is strictly positive and
finite, lying in `[1 / 2, 2]`. -/
theorem quantumGromovHausdorffDist_twoPoint_complex_mem_Icc :
    quantumGromovHausdorffDist twoPointLipSeminorm (0 : ExtendedLipSeminorm ℂ) ∈
      Set.Icc (1 / 2 : ℝ) 2 := by
  constructor
  · have hle_edist : ENNReal.ofReal (1 / 2 : ℝ) ≤
        quantumGromovHausdorffEDist twoPointLipSeminorm (0 : ExtendedLipSeminorm ℂ) := by
      refine le_iInf₂ fun L hL ↦ ?_
      let pm := mkEDistPseudoEMetric L
      let idState : WeakDual ℂ ℂ := StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)
      have hsnd : prodSndPullback (A := ℂ × ℂ) '' TauCeti.stateSpace ℂ =
          {prodSndPullback idState} := by rw [TauCeti.stateSpace_complex, image_singleton]
      have h1 : @Metric.infEDist _ pm (prodFstPullback fstTwoPointState)
          (prodSndPullback '' TauCeti.stateSpace ℂ) ≤ couplingStateHausdorffEDist L :=
        @Metric.infEDist_le_hausdorffEDist_of_mem _ pm _ _ _
          (mem_image_of_mem _ fstTwoPointState_mem_stateSpace)
      have h2 : @Metric.infEDist _ pm (prodFstPullback sndTwoPointState)
          (prodSndPullback '' TauCeti.stateSpace ℂ) ≤ couplingStateHausdorffEDist L :=
        @Metric.infEDist_le_hausdorffEDist_of_mem _ pm _ _ _
          (mem_image_of_mem _ sndTwoPointState_mem_stateSpace)
      rw [hsnd, @Metric.infEDist_singleton _ pm] at h1 h2
      have htri : (1 : ℝ≥0∞) ≤ 2 * couplingStateHausdorffEDist L := by
        calc (1 : ℝ≥0∞)
            = twoPointLipSeminorm.mongeKantorovichEDist fstTwoPointState sndTwoPointState :=
              mongeKantorovichEDist_twoPointLipSeminorm_fst_snd.symm
          _ = L.mongeKantorovichEDist (prodFstPullback fstTwoPointState)
                (prodFstPullback sndTwoPointState) :=
              (ExtendedLipSeminorm.mongeKantorovichEDist_prodFstPullback hL.2.1 _ _).symm
          _ ≤ L.mongeKantorovichEDist (prodFstPullback fstTwoPointState) (prodSndPullback idState) +
              L.mongeKantorovichEDist (prodSndPullback idState)
                (prodFstPullback sndTwoPointState) := L.mongeKantorovichEDist_triangle _ _ _
          _ = @edist _ pm.toEDist (prodFstPullback fstTwoPointState) (prodSndPullback idState) +
              @edist _ pm.toEDist (prodFstPullback sndTwoPointState) (prodSndPullback idState) := by
              rw [L.mongeKantorovichEDist_comm (prodSndPullback idState)]; rfl
          _ ≤ couplingStateHausdorffEDist L + couplingStateHausdorffEDist L := add_le_add h1 h2
          _ = 2 * couplingStateHausdorffEDist L := (two_mul _).symm
      calc ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
              rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * couplingStateHausdorffEDist L) := by
              simpa [mul_one] using mul_le_mul_right htri (2 : ℝ≥0∞)⁻¹
        _ = couplingStateHausdorffEDist L := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [quantumGromovHausdorffDist_def, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.toReal_mono
      (quantumGromovHausdorffEDist_lt_top isLipNorm_twoPointLipSeminorm isLipNorm_zero_complex).ne
      hle_edist
  · simpa using quantumGromovHausdorffDist_le_of_splitting
      isLipNorm_twoPointLipSeminorm isLipNorm_zero_complex (StarAlgHom.fst ℂ ℂ ℂ)
      (PositiveLinearMap.mk₀ ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).prod LinearMap.id) fun _ hz ↦ ⟨hz, hz⟩)
      rfl (fun _ ↦ rfl) (fun _ ↦ bot_le) (fun z ↦ by change twoPointLipSeminorm (z, z) ≤ 0; simp)
      zero_lt_one fun p _ ↦ by
        change ‖(p.1 - p.1, p.2 - p.1)‖ ≤ 1 * (‖p.1 - p.2‖₊ : ℝ≥0∞).toReal
        simp [Prod.norm_def, norm_sub_rev]
end CStarAlgebra
