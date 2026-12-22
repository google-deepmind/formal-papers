module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Rosenthal's `ℓ¹` Theorem, Weakly Cauchy Sequences, and Combinatorial Independence

This module formalizes Rosenthal's `ℓ¹` dichotomy for bounded sequences in real and complex normed
spaces (without completeness assumptions) together with the general locally convex TVS definitions
of weakly Cauchy sequences and `ℓ¹`-sequences:

1. **Weakly Cauchy sequences (`WeakSpace.IsWeaklyCauchySeq`)**: Cauchyness under every
   `φ : StrongDual 𝕜 E`, equivalence with `toWeakSpace 𝕜 E (x (k n) - x (j n)) → 0` for all
   strictly increasing `k, j`, and invariance under continuous linear maps and subsequences.
2. **`ℓ¹`-sequences (`lp.IsEllOneSeq`)**: isomorphism
   `(Submodule.span 𝕜 (Set.range x)).topologicalClosure ≃L[𝕜] S` onto `S ≤ lp (fun _ : ℕ ↦ 𝕜) 1`
   sending `x n` to `lp.single 1 n 1`, surjectivity `S = ⊤` when `[CompleteSpace E]`, equivalence
   with uniform `ℓ¹` lower norm bounds on bounded sequences in normed spaces, and disjointness from
   weakly Cauchy sequences (including along subsequences).
3. **Rosenthal's combinatorial independent-pairs lemma
   (`Set.exists_subseq_isPairIndependent_or_isPairConvergent`)**: every sequence of subset pairs
   admits a subsequence that is either Boolean independent or pointwise convergent.
4. **Rosenthal's `ℓ¹` theorem (`NormedSpace.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq`)**:
   over `ℝ` or `ℂ`, every bounded sequence in a normed space admits a subsequence that is either
   weakly Cauchy or an `ℓ¹`-sequence, via Dor's ball-pair separation, countable diagonalization,
   and sign/sector separation.
5. **Nontrivial witnesses**: `lp.single 1 · 1` in `lp (fun _ : ℕ ↦ ℝ) 1` and `lp.single 2 · 1` in
   `lp (fun _ : ℕ ↦ ℂ) 2`.

## Main declarations

- `WeakSpace.IsWeaklyCauchySeq`, `WeakSpace.isWeaklyCauchySeq_iff_tendsto_toWeakSpace`,
  `WeakSpace.IsWeaklyCauchySeq.comp_clm`, `WeakSpace.IsWeaklyCauchySeq.comp_strictMono`
- `ContinuousLinearMap.equivRangeOfBound`
- `lp.IsEllOneSeq`, `lp.IsEllOneSeq.submodule_eq_top_of_completeSpace`,
  `lp.IsEllOneSeq.onto_of_completeSpace`, `lp.IsEllOneSeq.comp_strictMono`,
  `lp.isEllOneSeq_iff_exists_lower_bound`, `lp.IsEllOneSeq.not_isWeaklyCauchySeq`
- `Set.IsPairIndependent`, `Set.IsPairConvergent`,
  `Set.exists_subseq_isPairIndependent_or_isPairConvergent`
- `NormedSpace.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq`
- `lp.rosenthal_witness_lp_one_real`, `lp.rosenthal_witness_lp_two_complex`

## References

* Saak Gabriyelyan, *Limited type subsets of locally convex spaces*, arXiv:2403.02016 (2024)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Finset Function Metric Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Weakly Cauchy Sequences in Locally Convex TVSs -/

namespace WeakSpace

section WeaklyCauchy

variable (𝕜 : Type*) {E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A sequence `x : ℕ → E` in a topological vector space over `𝕜 ∈ {ℝ, ℂ}` is *weakly Cauchy* if
`(φ (x n))` is a Cauchy sequence in `𝕜` for every continuous linear functional
`φ : StrongDual 𝕜 E`. -/
def IsWeaklyCauchySeq (x : ℕ → E) : Prop :=
  ∀ φ : StrongDual 𝕜 E, CauchySeq (fun n ↦ φ (x n))

variable {𝕜}

/-- Definitional unfolding of `WeakSpace.IsWeaklyCauchySeq`. -/
theorem isWeaklyCauchySeq_def {x : ℕ → E} :
    IsWeaklyCauchySeq 𝕜 x ↔ ∀ φ : StrongDual 𝕜 E, CauchySeq (fun n ↦ φ (x n)) := Iff.rfl

/-- Logical characterization of `WeakSpace.IsWeaklyCauchySeq`. -/
@[simp, grind =]
theorem isWeaklyCauchySeq_iff {x : ℕ → E} :
    IsWeaklyCauchySeq 𝕜 x ↔ ∀ φ : StrongDual 𝕜 E, CauchySeq (fun n ↦ φ (x n)) := Iff.rfl

private noncomputable def badPairStep {a : ℕ → 𝕜} {ε : ℝ}
    (hfreq : ∀ N : ℕ, ∃ m ≥ N, ∃ p ≥ N, ε ≤ dist (a m) (a p)) : ℕ → ℕ × ℕ
  | 0 => ((hfreq 0).choose, (hfreq 0).choose_spec.2.choose)
  | n + 1 =>
    let p := badPairStep hfreq n
    ((hfreq (max p.1 p.2 + 1)).choose, (hfreq (max p.1 p.2 + 1)).choose_spec.2.choose)

private lemma not_cauchySeq_exists_strictMono_dist {a : ℕ → 𝕜} (ha : ¬ CauchySeq a) :
    ∃ ε > 0, ∃ k j : ℕ → ℕ, StrictMono k ∧ StrictMono j ∧
      ∀ n, ε ≤ dist (a (k n)) (a (j n)) := by
  rw [Metric.cauchySeq_iff] at ha; push Not at ha
  obtain ⟨ε, hε, hfreq⟩ := ha; let s := badPairStep hfreq
  have hs (n : ℕ) : max (s n).1 (s n).2 + 1 ≤ (s (n + 1)).1 ∧
      max (s n).1 (s n).2 + 1 ≤ (s (n + 1)).2 ∧ ε ≤ dist (a (s (n + 1)).1) (a (s (n + 1)).2) :=
    ⟨(hfreq _).choose_spec.1, (hfreq _).choose_spec.2.choose_spec.1,
      (hfreq _).choose_spec.2.choose_spec.2⟩
  refine ⟨ε, hε, fun n ↦ (s n).1, fun n ↦ (s n).2,
    strictMono_nat_of_lt_succ fun n ↦ lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (hs n).1,
    strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (hs n).2.1, fun n ↦ ?_⟩
  cases n with
  | zero => exact (hfreq 0).choose_spec.2.choose_spec.2
  | succ m => exact (hs m).2.2

private lemma cauchySeq_iff_forall_strictMono_tendsto_sub_zero {a : ℕ → 𝕜} :
    CauchySeq a ↔ ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      Tendsto (fun n ↦ a (k n) - a (j n)) atTop (𝓝 0) := by
  refine ⟨fun ha k j hk hj ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha ε hε
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right, ← dist_eq_norm]
    exact hN (k n) (hn.trans (hk.id_le n)) (j n) (hn.trans (hj.id_le n))
  · by_contra hnot
    obtain ⟨ε, hε, k, j, hk, hj, hbound⟩ := not_cauchySeq_exists_strictMono_dist hnot
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 (h k j hk hj)) ε hε)
    have hlt := hN N le_rfl; rw [dist_zero_right, ← dist_eq_norm] at hlt
    exact hlt.not_ge (hbound N)

/-- A sequence in a topological vector space is weakly Cauchy if and only if for all strictly
increasing index sequences `k, j : ℕ → ℕ`, the differences `x (k n) - x (j n)` converge weakly
to `0`. -/
theorem isWeaklyCauchySeq_iff_tendsto_toWeakSpace {x : ℕ → E} :
    IsWeaklyCauchySeq 𝕜 x ↔ ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (x (k n) - x (j n))) atTop (𝓝 0) := by
  have heval (k j : ℕ → ℕ) :
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (x (k n) - x (j n))) atTop (𝓝 0) ↔
        ∀ φ : StrongDual 𝕜 E, Tendsto (fun n ↦ φ (x (k n)) - φ (x (j n))) atTop (𝓝 0) := by
    rw [← map_zero (toWeakSpace 𝕜 E), TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    exact forall_congr' fun φ ↦ by simp [map_sub, map_zero]
  simp_rw [heval, isWeaklyCauchySeq_iff, cauchySeq_iff_forall_strictMono_tendsto_sub_zero]
  exact ⟨fun h k j hk hj φ ↦ h φ k j hk hj, fun h φ k j hk hj ↦ h k j hk hj φ⟩

/-- Continuous linear maps preserve weakly Cauchy sequences. -/
theorem IsWeaklyCauchySeq.comp_clm [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {x : ℕ → E} (hx : IsWeaklyCauchySeq 𝕜 x) (T : E →L[𝕜] F) :
    IsWeaklyCauchySeq 𝕜 (T ∘ x) := fun φ ↦ hx (φ.comp T)

/-- Subsequences of weakly Cauchy sequences are weakly Cauchy. -/
theorem IsWeaklyCauchySeq.comp_strictMono {x : ℕ → E} (hx : IsWeaklyCauchySeq 𝕜 x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsWeaklyCauchySeq 𝕜 (x ∘ φ) := fun ψ ↦
  (hx ψ).comp_tendsto hφ.tendsto_atTop

/-- Every weakly convergent sequence is weakly Cauchy. -/
theorem IsWeaklyCauchySeq.of_tendsto_toWeakSpace {x : ℕ → E} {a : E}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a))) :
    IsWeaklyCauchySeq 𝕜 x := fun φ ↦
  (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx φ).cauchySeq

/-- A sequence in a real or complex seminormed space is weakly Cauchy if and only if `(φ (x n))`
is Cauchy for every `φ` in the closed dual unit ball. -/
theorem isWeaklyCauchySeq_iff_unitBall [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {x : ℕ → F} :
    IsWeaklyCauchySeq 𝕜 x ↔ ∀ φ : StrongDual 𝕜 F, ‖φ‖ ≤ 1 → CauchySeq (fun n ↦ φ (x n)) := by
  refine ⟨fun hx φ _ ↦ hx φ, fun h φ ↦ ?_⟩
  let c : ℝ := max ‖φ‖ 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ₀ : StrongDual 𝕜 F := ((c : 𝕜)⁻¹) • φ
  have hφ₀_norm : ‖φ₀‖ ≤ 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos, inv_mul_le_iff₀ hc_pos, mul_one]
    exact le_max_left _ _
  convert (ContinuousLinearMap.lsmul 𝕜 𝕜 (c : 𝕜)).uniformContinuous.comp_cauchySeq
    (h φ₀ hφ₀_norm) using 1
  ext n; have hc0 : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hc_pos.ne'
  simp [φ₀, ← mul_assoc, mul_inv_cancel₀ hc0]

end WeaklyCauchy

end WeakSpace

/-! ### Section 2: `ℓ¹`-Sequences in Locally Convex TVSs and Normed Spaces -/

namespace ContinuousLinearMap

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A continuous linear map `T : X →L[𝕜] Y` satisfying `c * ‖x‖ ≤ ‖T x‖` (`0 < c`) induces a
continuous linear equivalence `X ≃L[𝕜] LinearMap.range T.toLinearMap` onto its algebraic range,
without requiring completeness of `X` or closedness of the range. -/
noncomputable def equivRangeOfBound (T : X →L[𝕜] Y) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x : X, c * ‖x‖ ≤ ‖T x‖) : X ≃L[𝕜] LinearMap.range T.toLinearMap :=
  let f : X →L[𝕜] LinearMap.range T.toLinearMap :=
    T.codRestrict (LinearMap.range T.toLinearMap) fun x ↦ ⟨x, rfl⟩
  have hinj : Function.Injective f := fun x₁ x₂ hx ↦ by
    have h0 : f (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    have hf0 : ‖(f (x₁ - x₂) : Y)‖ = 0 := by rw [h0]; simp
    have hnx : ‖x₁ - x₂‖ ≤ 0 := nonpos_of_mul_nonpos_right ((hT (x₁ - x₂)).trans_eq hf0) hc
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnx (norm_nonneg (x₁ - x₂))))
  let e₀ : X ≃ₗ[𝕜] LinearMap.range T.toLinearMap :=
    LinearEquiv.ofBijective f.toLinearMap ⟨hinj, fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let invCLM : LinearMap.range T.toLinearMap →L[𝕜] X :=
    e₀.symm.toLinearMap.mkContinuous c⁻¹ fun y ↦ by
      have hbd := hT (e₀.symm y)
      rw [show T (e₀.symm y) = (y : Y) from congrArg Subtype.val (e₀.apply_symm_apply y)] at hbd
      exact (le_inv_mul_iff₀ hc).2 hbd
  ContinuousLinearEquiv.ofContinuousLinearMap f invCLM
    (ContinuousLinearMap.ext fun y ↦ e₀.apply_symm_apply y)
    (ContinuousLinearMap.ext fun x ↦ e₀.symm_apply_apply x)

/-- Forward evaluation of `ContinuousLinearMap.equivRangeOfBound`. -/
@[simp, grind =]
theorem equivRangeOfBound_apply (T : X →L[𝕜] Y) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x : X, c * ‖x‖ ≤ ‖T x‖) (x : X) : (T.equivRangeOfBound hc hT x : Y) = T x := rfl

/-- Inverse evaluation of `ContinuousLinearMap.equivRangeOfBound`. -/
@[simp, grind =]
theorem equivRangeOfBound_symm_apply (T : X →L[𝕜] Y) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x : X, c * ‖x‖ ≤ ‖T x‖) (x : X) :
    (T.equivRangeOfBound hc hT).symm ⟨T x, x, rfl⟩ = x :=
  (T.equivRangeOfBound hc hT).symm_apply_apply x

end ContinuousLinearMap

namespace lp

section SubseqHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma dense_span_single_one :
    Dense (Submodule.span 𝕜 (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) :
      Set (lp (fun _ : ℕ ↦ 𝕜) 1)) := fun y ↦
  mem_closure_of_tendsto (lp.hasSum_single (p := 1) ENNReal.one_ne_top y)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ by
      rw [show lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (y n) =
          y n • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 by rw [← lp.single_smul, smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

variable (𝕜) in
private noncomputable def lpSubseqPull {φ : ℕ → ℕ}
    (hφ : Function.Injective φ) : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨Set.univ.indicator (f ∘ φ), (lp.memℓp f).indicator_comp hφ.injOn⟩
      map_add' := fun f g ↦ by
        ext n
        simp only [lp.coe_mk, Set.indicator_univ, Function.comp_apply, FunLike.coe_add,
          Pi.add_apply]
      map_smul' := fun c f ↦ by ext n; simp [Pi.smul_apply] }
    (1 : ℝ) fun f ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hφ.injOn fun _ ↦ rfl

variable (𝕜) in
private noncomputable def lpSubseqPush {φ : ℕ → ℕ}
    (hφ : Function.Injective φ) : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := by
  classical
  have hginj : (Set.range φ).InjOn (Function.invFun φ) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [Function.leftInverse_invFun hφ a, Function.leftInverse_invFun hφ b] at hab; rw [hab]
  exact LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨(Set.range φ).indicator (g ∘ Function.invFun φ),
        (lp.memℓp g).indicator_comp hginj⟩
      map_add' := fun f g ↦ by
        ext i; simp only [FunLike.coe_add, Pi.add_apply]
        by_cases hi : i ∈ Set.range φ <;> simp [hi, Function.comp_apply, Pi.add_apply]
      map_smul' := fun c g ↦ by ext i; by_cases hi : i ∈ Set.range φ <;> simp [hi, Pi.smul_apply] }
    (1 : ℝ) fun g ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp hginj fun _ ↦ rfl

private lemma lpSubseqPull_single {φ : ℕ → ℕ} (hφ : Function.Injective φ) (n : ℕ) :
    lpSubseqPull 𝕜 hφ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ n) 1) =
      lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 := by
  ext j; simp [lpSubseqPull, lp.single_apply, Pi.single_apply, hφ.eq_iff]

private lemma lpSubseqPush_pull_single {φ : ℕ → ℕ} (hφ : Function.Injective φ) (n : ℕ) :
    lpSubseqPush 𝕜 hφ (lpSubseqPull 𝕜 hφ (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ n) 1)) =
      lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ n) 1 := by
  classical
  rw [lpSubseqPull_single]; ext i
  by_cases hi : i ∈ Set.range φ
  · obtain ⟨m, rfl⟩ := hi
    simp [lpSubseqPush, Function.leftInverse_invFun hφ m, lp.single_apply, Pi.single_apply,
      hφ.eq_iff]
  · simp [lpSubseqPush, hi, lp.single_apply, show φ n ≠ i from fun h ↦ hi ⟨n, h⟩]

end SubseqHelpers

section EllOneTVS

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]

/-- A sequence `x : ℕ → E` in a topological vector space over `𝕜 ∈ {ℝ, ℂ}` is an *`ℓ¹`-sequence*
if its closed linear span is topologically linearly isomorphic to a submodule `S ≤ ℓ¹(ℕ, 𝕜)` via
an isomorphism sending each `x n` to the standard coordinate vector `lp.single 1 n 1`. -/
def IsEllOneSeq (x : ℕ → E) : Prop :=
  ∃ (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
    (e : (Submodule.span 𝕜 (Set.range x)).topologicalClosure ≃L[𝕜] S),
    ∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
        lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1

variable {𝕜}

/-- Definitional unfolding of `lp.IsEllOneSeq`. -/
theorem isEllOneSeq_def {x : ℕ → E} :
    IsEllOneSeq 𝕜 x ↔
      ∃ (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
        (e : (Submodule.span 𝕜 (Set.range x)).topologicalClosure ≃L[𝕜] S),
        ∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range_self n))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
            lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 := Iff.rfl

/-- Logical characterization of `lp.IsEllOneSeq`. -/
@[simp, grind =]
theorem isEllOneSeq_iff {x : ℕ → E} :
    IsEllOneSeq 𝕜 x ↔
      ∃ (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
        (e : (Submodule.span 𝕜 (Set.range x)).topologicalClosure ≃L[𝕜] S),
        ∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range_self n))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
            lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 := Iff.rfl

/-- Subsequences of an `ℓ¹`-sequence in any topological vector space are `ℓ¹`-sequences. -/
theorem IsEllOneSeq.comp_strictMono {x : ℕ → E} (hx : IsEllOneSeq 𝕜 x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsEllOneSeq 𝕜 (x ∘ φ) := by
  classical
  obtain ⟨S, e, he⟩ := hx
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  let Zφ : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range (x ∘ φ))).topologicalClosure
  have hZφ_le : Zφ ≤ Z := Submodule.topologicalClosure_mono
    (Submodule.span_mono fun _ ⟨n, hn⟩ ↦ hn ▸ ⟨φ n, rfl⟩)
  let incl : Zφ →L[𝕜] Z :=
    { toLinearMap := Submodule.inclusion hZφ_le, cont := continuous_subtypeVal.subtype_mk _ }
  let pull := lpSubseqPull 𝕜 hφ.injective; let push := lpSubseqPush 𝕜 hφ.injective
  have hpush_pull_z (z : Zφ) : push (pull (e (incl z) : lp (fun _ : ℕ ↦ 𝕜) 1)) =
      (e (incl z) : lp (fun _ : ℕ ↦ 𝕜) 1) := by
    have hVφ_dense :
        Dense (((Submodule.span 𝕜 (Set.range (x ∘ φ))).comap Zφ.subtype) : Set Zφ) := by
      rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; rintro ⟨y, hy⟩
      rw [mem_closure_iff_nhds]; intro U hU; rw [nhds_subtype_eq_comap] at hU
      obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.1 hU
      obtain ⟨w, hwW, hwspan⟩ := mem_closure_iff_nhds.1 hy W hW
      exact ⟨⟨w, Submodule.le_topologicalClosure _ hwspan⟩, hWU hwW, hwspan⟩
    have hclosed : IsClosed {z : Zφ | push (pull (e (incl z) : lp (fun _ : ℕ ↦ 𝕜) 1)) =
        (e (incl z) : lp (fun _ : ℕ ↦ 𝕜) 1)} :=
      isClosed_eq (push.continuous.comp (pull.continuous.comp
        (S.subtypeL.continuous.comp (e.continuous.comp incl.continuous))))
        (S.subtypeL.continuous.comp (e.continuous.comp incl.continuous))
    refine hclosed.closure_subset_iff.2 (fun z hz ↦ ?_) (hVφ_dense z)
    refine Submodule.span_induction (p := fun y (hy : y ∈ Submodule.span 𝕜 (Set.range (x ∘ φ))) ↦
        push (pull (e ⟨y, hZφ_le (Submodule.le_topologicalClosure _ hy)⟩ :
          lp (fun _ : ℕ ↦ 𝕜) 1)) = (e ⟨y, hZφ_le (Submodule.le_topologicalClosure _ hy)⟩ :
          lp (fun _ : ℕ ↦ 𝕜) 1)) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨n, rfl⟩
      have heq : (e ⟨(x ∘ φ) n, hZφ_le (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨n, rfl⟩))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
          lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ n) 1 := he (φ n)
      rw [heq]; exact lpSubseqPush_pull_single hφ.injective n
    · simp [show (⟨0, hZφ_le (Submodule.le_topologicalClosure _ (Submodule.zero_mem _))⟩ : Z) = 0
        from rfl]
    · intro u v hu hv ihu ihv
      have hcoe : (⟨u + v, hZφ_le (Submodule.le_topologicalClosure _ (add_mem hu hv))⟩ : Z) =
          ⟨u, hZφ_le (Submodule.le_topologicalClosure _ hu)⟩ +
          ⟨v, hZφ_le (Submodule.le_topologicalClosure _ hv)⟩ := rfl
      simp only [hcoe, map_add, Submodule.coe_add]; rw [ihu, ihv]
    · intro c u hu ihu
      have hcoe : (⟨c • u, hZφ_le (Submodule.le_topologicalClosure _
            (Submodule.smul_mem _ c hu))⟩ : Z) =
          c • ⟨u, hZφ_le (Submodule.le_topologicalClosure _ hu)⟩ := rfl
      simp only [hcoe, map_smul, SetLike.val_smul]; rw [ihu]
  let T : Zφ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    pull.comp (S.subtypeL.comp (e.toContinuousLinearMap.comp incl))
  let S' : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := LinearMap.range T.toLinearMap
  let f : Zφ →L[𝕜] S' := T.codRestrict S' fun z ↦ ⟨z, rfl⟩
  have hpush_mem_S (y : S') : push (y : lp (fun _ : ℕ ↦ 𝕜) 1) ∈ S := by
    obtain ⟨z, hz⟩ := y.property; rw [← hz]; change push (pull (e (incl z) : _)) ∈ S
    rw [hpush_pull_z z]; exact (e (incl z)).property
  have he_mem_Zφ (y : S') : (e.symm ⟨push (y : lp (fun _ : ℕ ↦ 𝕜) 1), hpush_mem_S y⟩ : E) ∈ Zφ := by
    obtain ⟨z, hz⟩ := y.property
    rw [show (⟨push (y : lp (fun _ : ℕ ↦ 𝕜) 1), hpush_mem_S y⟩ : S) = e (incl z) from
      Subtype.ext (by change push (y : _) = _; rw [← hz]; exact hpush_pull_z z),
      e.symm_apply_apply]; exact z.property
  let pushS : S' →L[𝕜] S :=
    { toLinearMap :=
      { toFun := fun y ↦ ⟨push (y : lp (fun _ : ℕ ↦ 𝕜) 1), hpush_mem_S y⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (by simp [Submodule.coe_add, map_add])
        map_smul' := fun c y ↦ Subtype.ext (by simp [SetLike.val_smul, map_smul]) }
      cont := Continuous.subtype_mk (push.continuous.comp continuous_subtypeVal) hpush_mem_S }
  let inv : S' →L[𝕜] Zφ :=
    { toLinearMap :=
      { toFun := fun y ↦ ⟨(e.symm (pushS y) : E), he_mem_Zφ y⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun c y ↦ Subtype.ext (by simp [map_smul]) }
      cont := Continuous.subtype_mk
        (continuous_subtypeVal.comp (e.symm.continuous.comp pushS.continuous)) _ }
  refine ⟨S', ContinuousLinearEquiv.ofContinuousLinearMap f inv
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext <| by
      obtain ⟨z, hz⟩ := y.property
      have hinv : inv y = z := Subtype.ext <| by
        change (e.symm (pushS y) : E) = z.val
        rw [show pushS y = e (incl z) from
          Subtype.ext (by change push (y : _) = _; rw [← hz]; exact hpush_pull_z z),
          e.symm_apply_apply]; rfl
      change (T (inv y) : _) = (y : _); rw [hinv]; exact hz)
    (ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
      change (e.symm (pushS (f z)) : E) = z.val
      rw [show pushS (f z) = e (incl z) from Subtype.ext (hpush_pull_z z),
        e.symm_apply_apply]; rfl),
    fun n ↦ ?_⟩
  change pull (e ⟨x (φ n), _⟩ : _) = lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1
  rw [he (φ n)]; exact lpSubseqPull_single hφ.injective n

end EllOneTVS

section EllOneComplete

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousConstSMul 𝕜 E] [CompleteSpace E]

/-- When `E` is complete, any submodule `S ≤ ℓ¹(ℕ, 𝕜)` witnessing `lp.IsEllOneSeq 𝕜 x` equals `⊤`.
-/
theorem IsEllOneSeq.submodule_eq_top_of_completeSpace {x : ℕ → E}
    (S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
    (e : (Submodule.span 𝕜 (Set.range x)).topologicalClosure ≃L[𝕜] S)
    (he : ∀ n, (e ⟨x n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) =
        lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) : S = ⊤ := by
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have : CompleteSpace Z := Submodule.topologicalClosure.completeSpace _
  have : IsUniformAddGroup Z := Z.toAddSubgroup.isUniformAddGroup
  have : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup
  have hS_comp : CompleteSpace S := by
    rw [completeSpace_iff_isComplete_univ, ← e.surjective.range_eq]
    exact (completeSpace_iff_isComplete_range
      e.isUniformEmbedding.isUniformInducing).1 inferInstance
  have hS_closed : IsClosed (S : Set (lp (fun _ : ℕ ↦ 𝕜) 1)) :=
    (completeSpace_coe_iff_isComplete.1 hS_comp).isClosed
  have hspan_le : Submodule.span 𝕜 (Set.range fun n : ℕ ↦
      lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    change lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 ∈ S; rw [← he n]; exact (e _).property
  rw [← SetLike.coe_set_eq, Submodule.top_coe]
  exact hS_closed.closure_eq.symm.trans (dense_span_single_one.mono hspan_le).closure_eq

/-- When `E` is complete and `x : ℕ → E` is an `ℓ¹`-sequence, `(span (range x)).topologicalClosure`
is topologically linearly isomorphic to `lp (fun _ : ℕ ↦ 𝕜) 1` sending `x n` to
`lp.single 1 n 1`. -/
theorem IsEllOneSeq.onto_of_completeSpace {x : ℕ → E} (hx : IsEllOneSeq 𝕜 x) :
    ∃ e : (Submodule.span 𝕜 (Set.range x)).topologicalClosure ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1,
      ∀ n, e ⟨x n, Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_range_self n))⟩ =
          lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 := by
  obtain ⟨S, e, he⟩ := hx
  have hS : S = ⊤ := IsEllOneSeq.submodule_eq_top_of_completeSpace S e he; subst hS
  let topEquivL : (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    { toLinearEquiv := Submodule.topEquiv
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  exact ⟨e.trans topEquivL, fun n ↦ he n⟩

end EllOneComplete

section EllOneNormed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Any `ℓ¹`-sequence in a normed space satisfies a uniform `ℓ¹` lower norm bound. -/
theorem IsEllOneSeq.exists_lower_bound {x : ℕ → E} (hx : IsEllOneSeq 𝕜 x) :
    ∃ δ > 0, ∀ (s : Finset ℕ) (a : ℕ → 𝕜), δ * ∑ n ∈ s, ‖a n‖ ≤ ‖∑ n ∈ s, a n • x n‖ := by
  obtain ⟨S, e, he⟩ := hx
  let eCLM : (Submodule.span 𝕜 (Set.range x)).topologicalClosure →L[𝕜]
      lp (fun _ : ℕ ↦ 𝕜) 1 := S.subtypeL.comp e.toContinuousLinearMap
  have heCLM_pos : 0 < ‖eCLM‖ := by
    by_contra hnot
    have h0 : ‖eCLM‖ = 0 := le_antisymm (not_lt.1 hnot) (norm_nonneg _)
    have hle := eCLM.le_opNorm ⟨x 0, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self 0))⟩
    have hval : ‖eCLM ⟨x 0, Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_range_self 0))⟩‖ = 1 := by
      change ‖(e ⟨x 0, _⟩ : lp (fun _ : ℕ ↦ 𝕜) 1)‖ = 1
      rw [he 0, lp.norm_single zero_lt_one, norm_one]
    rw [h0, zero_mul, hval] at hle; linarith
  refine ⟨‖eCLM‖⁻¹, inv_pos.2 heCLM_pos, fun s a ↦ ?_⟩
  let v : (Submodule.span 𝕜 (Set.range x)).topologicalClosure :=
    ∑ n ∈ s, a n • ⟨x n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self n))⟩
  have hev : eCLM v = ∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (a n) := by
    simp only [v, map_sum, map_smul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    change a n • (e ⟨x n, _⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) = _
    rw [he n, ← lp.single_smul, smul_eq_mul, mul_one]
  have hnorm_ev : ‖eCLM v‖ = ∑ n ∈ s, ‖a n‖ := by
    rw [hev]; simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 1) (by norm_num) a s
  have hbd := eCLM.le_opNorm v
  rw [hnorm_ev, show ‖v‖ = ‖∑ n ∈ s, a n • x n‖ by rw [← Submodule.norm_coe]; simp [v]] at hbd
  rwa [inv_mul_le_iff₀ heCLM_pos]

/-- **Characterization of bounded `ℓ¹`-sequences in normed spaces**: a bounded sequence `x : ℕ → E`
is an `ℓ¹`-sequence if and only if there exists `δ > 0` such that
`δ * ∑ n ∈ s, ‖a n‖ ≤ ‖∑ n ∈ s, a n • x n‖` for all finite scalar combinations. -/
theorem isEllOneSeq_iff_exists_lower_bound {x : ℕ → E}
    (hx : Bornology.IsBounded (Set.range x)) :
    IsEllOneSeq 𝕜 x ↔
      ∃ δ > 0, ∀ (s : Finset ℕ) (a : ℕ → 𝕜), δ * ∑ n ∈ s, ‖a n‖ ≤ ‖∑ n ∈ s, a n • x n‖ := by
  refine ⟨fun h ↦ h.exists_lower_bound, fun ⟨δ, hδ, hlow⟩ ↦ ?_⟩
  obtain ⟨M, hM, hMx⟩ := hx.exists_pos_norm_le
  have hli : LinearIndependent 𝕜 x := by
    rw [linearIndependent_iff']; intro s a ha i hi
    have hsum0 : ∑ n ∈ s, ‖a n‖ = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (by simpa [ha] using hlow s a) hδ)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    exact norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).1 hsum0 i hi)
  let Z : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  let L : (ℕ →₀ 𝕜) →ₗ[𝕜] Submodule.span 𝕜 (Set.range x) :=
    (Finsupp.linearCombination 𝕜 x).codRestrict (Submodule.span 𝕜 (Set.range x)) fun c ↦ by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  let eL : (ℕ →₀ 𝕜) ≃ₗ[𝕜] Submodule.span 𝕜 (Set.range x) := LinearEquiv.ofBijective L
    ⟨fun c₁ c₂ h ↦ sub_eq_zero.1 ((linearIndependent_iff.1 hli) (c₁ - c₂)
      (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val h))),
     fun ⟨_, hv⟩ ↦
       let ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
       ⟨c, Subtype.ext hc⟩⟩
  let L1 := lp (fun _ : ℕ ↦ 𝕜) 1
  let toL1 : (ℕ →₀ 𝕜) →ₗ[𝕜] L1 :=
    Finsupp.linearCombination 𝕜 (fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1)
  have htoL1_norm (c : ℕ →₀ 𝕜) : ‖toL1 c‖ = ∑ n ∈ c.support, ‖c n‖ := by
    change ‖Finsupp.linearCombination 𝕜 (fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) c‖ = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      show ∑ n ∈ c.support, c n • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 =
        ∑ n ∈ c.support, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (c n) from
        Finset.sum_congr rfl fun n _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]]
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 1) (by norm_num) c c.support
  let V : Submodule 𝕜 Z := (Submodule.span 𝕜 (Set.range x)).comap Z.subtype
  let inclV : V →L[𝕜] Z := V.subtypeL
  have hV_dense : DenseRange inclV := Metric.denseRange_iff.2 fun z ε hε ↦ by
    obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.1 z.property ε hε
    exact ⟨⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, hy⟩, by
      simpa [inclV, Subtype.dist_eq, dist_comm] using hyz⟩
  let toSpan : V →ₗ[𝕜] Submodule.span 𝕜 (Set.range x) :=
    { toFun := fun v ↦ ⟨v.val.val, v.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' :=
      fun _ _ ↦ rfl }
  let Φ₀L : V →ₗ[𝕜] L1 := toL1.comp (eL.symm.toLinearMap.comp toSpan)
  have hΦ₀_norm (v : V) : ‖Φ₀L v‖ ≤ δ⁻¹ * ‖v‖ ∧ M⁻¹ * ‖v‖ ≤ ‖Φ₀L v‖ := by
    set c : ℕ →₀ 𝕜 := eL.symm (toSpan v)
    have hLv : (L c : E) = v.val.val := congrArg Subtype.val (eL.apply_symm_apply (toSpan v))
    have hnorm_v : ‖v‖ = ‖∑ n ∈ c.support, c n • x n‖ := by
      rw [← Submodule.norm_coe, ← Submodule.norm_coe, ← hLv]; rfl
    have hΦ_eq : ‖Φ₀L v‖ = ∑ n ∈ c.support, ‖c n‖ := htoL1_norm c
    refine ⟨?_, ?_⟩
    · rw [hΦ_eq, hnorm_v, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]; exact hlow c.support c
    · rw [hΦ_eq, hnorm_v, inv_mul_eq_div, div_le_iff₀ hM, mul_comm]
      calc ‖∑ n ∈ c.support, c n • x n‖
          ≤ ∑ n ∈ c.support, ‖c n • x n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ c.support, ‖c n‖ * M := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hMx _ ⟨n, rfl⟩) (norm_nonneg _)
        _ = M * ∑ n ∈ c.support, ‖c n‖ := by rw [← Finset.sum_mul, mul_comm]
  let Φ₀ : V →L[𝕜] L1 := Φ₀L.mkContinuous δ⁻¹ fun v ↦ (hΦ₀_norm v).1
  let Φ : Z →L[𝕜] L1 := Φ₀.extend inclV
  have hΦ_lower : ∀ z : Z, M⁻¹ * ‖z‖ ≤ ‖Φ z‖ := by
    refine fun z ↦
      (isClosed_le (continuous_const.mul continuous_norm) Φ.continuous.norm).closure_subset_iff.2
        (fun y hy ↦ ?_) (hV_dense.closure_range ▸ mem_univ z)
    obtain ⟨v, rfl⟩ := hy; change M⁻¹ * ‖inclV v‖ ≤ ‖Φ (inclV v)‖
    rw [Φ₀.extend_eq hV_dense isUniformEmbedding_subtypeVal.isUniformInducing]
    exact (hΦ₀_norm v).2
  refine ⟨LinearMap.range Φ.toLinearMap, Φ.equivRangeOfBound (inv_pos.2 hM) hΦ_lower, fun n ↦ ?_⟩
  let vn : V := ⟨⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩,
    Submodule.subset_span ⟨n, rfl⟩⟩
  change Φ (inclV vn) = lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1
  rw [Φ₀.extend_eq hV_dense isUniformEmbedding_subtypeVal.isUniformInducing]
  have hLfn : eL (Finsupp.single n 1) = toSpan vn := Subtype.ext <| by
    change Finsupp.linearCombination 𝕜 x (Finsupp.single n 1) = x n
    simp [Finsupp.linearCombination_single]
  change toL1 (eL.symm (toSpan vn)) = _
  rw [← hLfn, eL.symm_apply_apply]; simp [toL1, Finsupp.linearCombination_single]

/-- Every `ℓ¹`-sequence in a normed space fails to be weakly Cauchy. -/
theorem IsEllOneSeq.not_isWeaklyCauchySeq {x : ℕ → E} (hx : IsEllOneSeq 𝕜 x) :
    ¬ WeakSpace.IsWeaklyCauchySeq 𝕜 x := by
  intro hwc
  obtain ⟨S, e, he⟩ := hx
  let a : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun n ↦ (-1 : 𝕜) ^ n,
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩
  let ψ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top a
  obtain ⟨φ, hφ_ext, -⟩ := exists_extension_norm_eq
    (Submodule.span 𝕜 (Set.range x)).topologicalClosure ((ψ.comp S.subtypeL).comp
      e.toContinuousLinearMap)
  have hval (n : ℕ) : φ (x n) = (-1 : 𝕜) ^ n := by
    have hxZ : x n ∈ (Submodule.span 𝕜 (Set.range x)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))
    change φ (⟨x n, hxZ⟩ : (Submodule.span 𝕜 (Set.range x)).topologicalClosure) = _
    rw [hφ_ext]; change ψ (e ⟨x n, hxZ⟩ : lp (fun _ : ℕ ↦ 𝕜) 1) = _; rw [he n]; simp [ψ, a]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hwc φ) 1 zero_lt_one
  have hdist := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [hval (N + 1), hval N, dist_eq_norm,
    show (-1 : 𝕜) ^ (N + 1) - (-1 : 𝕜) ^ N = (-2 : 𝕜) * (-1 : 𝕜) ^ N by ring,
    norm_mul, norm_pow, show ‖(-1 : 𝕜)‖ = 1 by simp, one_pow, mul_one] at hdist
  have h2 : ‖(-2 : 𝕜)‖ = 2 := by
    rw [show (-2 : 𝕜) = ((-2 : ℝ) : 𝕜) by push_cast; ring, RCLike.norm_ofReal]; norm_num
  linarith

/-- No subsequence of an `ℓ¹`-sequence is weakly Cauchy. -/
theorem IsEllOneSeq.not_isWeaklyCauchySeq_comp_strictMono {x : ℕ → E}
    (hx : IsEllOneSeq 𝕜 x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ WeakSpace.IsWeaklyCauchySeq 𝕜 (x ∘ φ) :=
  (hx.comp_strictMono hφ).not_isWeaklyCauchySeq

end EllOneNormed

end lp

/-! ### Section 3: Rosenthal's Combinatorial Independent-Pairs Lemma -/

namespace Set

section RosenthalCombinatorial

/-- A sequence of pairs `(A n, B n)` of subsets of `α` is *independent* if for all disjoint
finite index sets `I J : Finset ℕ`, the intersection `(⋂ i ∈ I, A i) ∩ (⋂ j ∈ J, B j)` is
nonempty. -/
def IsPairIndependent {α : Type*} (A B : ℕ → Set α) : Prop :=
  ∀ I J : Finset ℕ, Disjoint I J → ((⋂ i ∈ I, A i) ∩ (⋂ j ∈ J, B j)).Nonempty

/-- Definitional unfolding of `Set.IsPairIndependent`. -/
theorem isPairIndependent_def {α : Type*} {A B : ℕ → Set α} :
    IsPairIndependent A B ↔
      ∀ I J : Finset ℕ, Disjoint I J → ((⋂ i ∈ I, A i) ∩ (⋂ j ∈ J, B j)).Nonempty := Iff.rfl

/-- Logical characterization of `Set.IsPairIndependent`. -/
@[simp, grind =]
theorem isPairIndependent_iff {α : Type*} {A B : ℕ → Set α} :
    IsPairIndependent A B ↔
      ∀ I J : Finset ℕ, Disjoint I J → ((⋂ i ∈ I, A i) ∩ (⋂ j ∈ J, B j)).Nonempty := Iff.rfl

/-- A sequence of pairs `(A n, B n)` of subsets of `α` is *pointwise convergent* if no element of
`α` lies in both `A n` for infinitely many `n` and `B n` for infinitely many `n`. -/
def IsPairConvergent {α : Type*} (A B : ℕ → Set α) : Prop :=
  ∀ x : α, (∀ᶠ n in atTop, x ∉ A n) ∨ (∀ᶠ n in atTop, x ∉ B n)

/-- Definitional unfolding of `Set.IsPairConvergent`. -/
theorem isPairConvergent_def {α : Type*} {A B : ℕ → Set α} :
    IsPairConvergent A B ↔ ∀ x : α, (∀ᶠ n in atTop, x ∉ A n) ∨ (∀ᶠ n in atTop, x ∉ B n) := Iff.rfl

/-- Logical characterization of `Set.IsPairConvergent`. -/
@[simp, grind =]
theorem isPairConvergent_iff {α : Type*} {A B : ℕ → Set α} :
    IsPairConvergent A B ↔ ∀ x : α, (∀ᶠ n in atTop, x ∉ A n) ∨ (∀ᶠ n in atTop, x ∉ B n) := Iff.rfl

/-- Pointwise convergence of subset pairs is inherited by subsequences. -/
theorem IsPairConvergent.comp_strictMono {α : Type*} {A B : ℕ → Set α}
    (h : IsPairConvergent A B) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsPairConvergent (A ∘ φ) (B ∘ φ) := fun x ↦
  (h x).imp (fun hA ↦ hφ.tendsto_atTop.eventually hA) (fun hB ↦ hφ.tendsto_atTop.eventually hB)

private def PairNonConvergentOn {α : Type*} (A B : ℕ → Set α) (X : Set α) (M : Set ℕ) : Prop :=
  ∀ N ⊆ M, N.Infinite → ∃ x ∈ X, {n ∈ N | x ∈ A n}.Infinite ∧ {n ∈ N | x ∈ B n}.Infinite

private lemma eventually_not_mem_comp {α : Type*} {C : ℕ → Set α} {N : Set ℕ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hφ_mem : ∀ k, φ k ∈ N) {x : α}
    (hnot : ¬ {n ∈ N | x ∈ C n}.Infinite) : ∀ᶠ k in atTop, x ∉ C (φ k) := by
  have hsub : {k : ℕ | x ∈ C (φ k)}.Finite := Set.Finite.of_finite_image (f := φ)
    ((not_infinite.1 hnot).subset fun _ ⟨k, hxk, hk⟩ ↦ hk ▸ ⟨hφ_mem k, hxk⟩) hφ.injective.injOn
  obtain ⟨K, hK⟩ := hsub.bddAbove
  exact Filter.eventually_atTop.2 ⟨K + 1, fun k hk hxk ↦ Nat.not_succ_le_self K (hk.trans (hK hxk))⟩

private noncomputable def nonConvRec {ι : Type*} (M : Set ℕ)
    (next : ∀ _ : {N : Set ℕ // N ⊆ M ∧ N.Infinite},
      { _p : ℕ × ι × Bool × {N' : Set ℕ // N' ⊆ M ∧ N'.Infinite} // True }) :
    ℕ → {N : Set ℕ // N ⊆ M ∧ N.Infinite} → {N : Set ℕ // N ⊆ M ∧ N.Infinite}
  | 0, T => T
  | k + 1, T => (next (nonConvRec M next k T)).val.2.2.2

private lemma exists_pair_nonConvergent_step {α : Type*} (A B : ℕ → Set α)
    {ι : Type*} [Finite ι] (X : ι → Set α) {M : Set ℕ} (hM : M.Infinite)
    (hX : ∀ i, PairNonConvergentOn A B (X i) M) :
    ∃ n ∈ M, ∃ M' ⊆ M ∩ Set.Ioi n, M'.Infinite ∧
      ∀ i, PairNonConvergentOn A B (X i ∩ A n) M' ∧ PairNonConvergentOn A B (X i ∩ B n) M' := by
  classical
  by_contra hnot; push Not at hnot
  let State := {N : Set ℕ // N ⊆ M ∧ N.Infinite}
  have hex : ∀ T : State, ∃ p : ℕ × ι × Bool × State,
      p.1 ∈ T.val ∧ p.2.2.2.val ⊆ T.val ∩ Set.Ioi p.1 ∧
      ∀ x ∈ X p.2.1 ∩ (if p.2.2.1 then A p.1 else B p.1),
        {m ∈ p.2.2.2.val | x ∈ A m}.Infinite → ¬ {m ∈ p.2.2.2.val | x ∈ B m}.Infinite := by
    intro ⟨N, hNM, hN⟩; obtain ⟨n, hnN⟩ := hN.nonempty; let M' := N ∩ Set.Ioi n
    have hM'_inf : M'.Infinite := by
      refine (hN.sdiff (Set.finite_le_nat n)).mono fun m hm ↦ ?_
      exact ⟨hm.1, Nat.lt_of_not_le hm.2⟩
    obtain ⟨i, hi⟩ := hnot n (hNM hnN) M' (Set.inter_subset_inter_left _ hNM) hM'_inf
    obtain ⟨c, hc⟩ : ∃ c : Bool, ¬ PairNonConvergentOn A B (X i ∩ (if c then A n else B n)) M' :=
      if hA : PairNonConvergentOn A B (X i ∩ A n) M' then ⟨false, fun hB ↦ hi hA hB⟩ else ⟨true, hA⟩
    simp only [PairNonConvergentOn, not_forall, not_exists, not_and] at hc
    obtain ⟨N', hN'M', hN'_inf, hconv⟩ := hc
    exact ⟨(n, i, c, ⟨N', (hN'M'.trans Set.inter_subset_left).trans hNM, hN'_inf⟩),
      hnN, hN'M', hconv⟩
  let next (T : State) : { _p : ℕ × ι × Bool × State // True } := ⟨(hex T).choose, trivial⟩
  let recState (k : ℕ) : State := nonConvRec M next k ⟨M, Subset.rfl, hM⟩
  let n_seq (k : ℕ) : ℕ := (hex (recState k)).choose.1
  let i_seq (k : ℕ) : ι := (hex (recState k)).choose.2.1
  let c_seq (k : ℕ) : Bool := (hex (recState k)).choose.2.2.1
  let N_seq (k : ℕ) : Set ℕ := (hex (recState k)).choose.2.2.2.val
  have hn_mem (k : ℕ) : n_seq k ∈ (recState k).val := (hex (recState k)).choose_spec.1
  have hN_sub (k : ℕ) : N_seq k ⊆ (recState k).val ∩ Set.Ioi (n_seq k) :=
    (hex (recState k)).choose_spec.2.1
  have hn_mono : StrictMono n_seq := strictMono_nat_of_lt_succ fun k ↦ (hN_sub k (hn_mem (k + 1))).2
  have hn_in_N (k t : ℕ) (hkt : k < t) : n_seq t ∈ N_seq k := by
    obtain ⟨d, rfl⟩ : ∃ d, t = k + d + 1 := ⟨t - k - 1, by omega⟩; clear hkt
    have htail : (recState (k + d + 1)).val ⊆ N_seq k := by
      induction d with
      | zero => exact Subset.rfl
      | succ d ih => exact fun m hm ↦ ih (hN_sub (k + d + 1) hm).1
    exact htail (hn_mem (k + d + 1))
  obtain ⟨⟨i₀, c₀⟩, hfib⟩ := Finite.exists_infinite_fiber (fun k ↦ (i_seq k, c_seq k))
  let S_fib : Set ℕ := (fun k ↦ (i_seq k, c_seq k)) ⁻¹' {(i₀, c₀)}
  have : Infinite S_fib := hfib
  let k_sub (t : ℕ) : ℕ := (Nat.Subtype.orderIsoOfNat S_fib t).val
  have hk_mono : StrictMono k_sub := fun _ _ hab ↦ (Nat.Subtype.orderIsoOfNat S_fib).strictMono hab
  have hk_mem (t : ℕ) : i_seq (k_sub t) = i₀ ∧ c_seq (k_sub t) = c₀ :=
    Prod.ext_iff.1 (Nat.Subtype.orderIsoOfNat S_fib t).property
  obtain ⟨x, hxX, hxA, hxB⟩ := hX i₀ (Set.range fun t ↦ n_seq (k_sub t))
    (fun _ ⟨t, ht⟩ ↦ ht ▸ (recState (k_sub t)).property.1 (hn_mem (k_sub t)))
    (Set.infinite_range_of_injective (hn_mono.comp hk_mono).injective)
  have hpull_inf {C : ℕ → Set α}
      (hC : {n ∈ Set.range (fun t ↦ n_seq (k_sub t)) | x ∈ C n}.Infinite) :
      {t : ℕ | x ∈ C (n_seq (k_sub t))}.Infinite := by
    have himg : ((fun t ↦ n_seq (k_sub t)) '' {t : ℕ | x ∈ C (n_seq (k_sub t))}).Infinite := by
      refine hC.mono fun m hm ↦ ?_; obtain ⟨t, rfl⟩ := hm.1; exact ⟨t, hm.2, rfl⟩
    exact himg.of_image
  have hxA_t := hpull_inf hxA; have hxB_t := hpull_inf hxB
  obtain ⟨r, hr⟩ :
      {t : ℕ | x ∈ (if c₀ then A (n_seq (k_sub t)) else B (n_seq (k_sub t)))}.Nonempty := by
    cases c₀ <;> [exact hxB_t.nonempty; exact hxA_t.nonempty]
  have hx_cond : x ∈ X (i_seq (k_sub r)) ∩
      (if c_seq (k_sub r) then A (n_seq (k_sub r)) else B (n_seq (k_sub r))) := by
    rw [(hk_mem r).1, (hk_mem r).2]; exact ⟨hxX, hr⟩
  have htail_inf {C : ℕ → Set α} (hCt : {t : ℕ | x ∈ C (n_seq (k_sub t))}.Infinite) :
      {m ∈ N_seq (k_sub r) | x ∈ C m}.Infinite := by
    refine ((hCt.sdiff (Set.finite_le_nat r)).image
      ((hn_mono.comp hk_mono).injective.injOn)).mono fun m hm ↦ ?_
    obtain ⟨t, ht_mem, rfl⟩ := hm
    exact ⟨hn_in_N (k_sub r) (k_sub t) (hk_mono (Nat.lt_of_not_le ht_mem.2)), ht_mem.1⟩
  exact (hex (recState (k_sub r))).choose_spec.2.2 x hx_cond (htail_inf hxA_t) (htail_inf hxB_t)

private noncomputable def pairStepNext {α : Type*} (A B : ℕ → Set α) (k : ℕ)
    (s : { p : (Fin k → ℕ) × Set ℕ // p.2.Infinite ∧ StrictMono p.1 ∧
      (∀ i, ∀ m ∈ p.2, p.1 i < m) ∧ ∀ ε : Fin k → Bool,
        PairNonConvergentOn A B (⋂ i, if ε i then A (p.1 i) else B (p.1 i)) p.2 }) :
    { p : (Fin (k + 1) → ℕ) × Set ℕ // p.2.Infinite ∧ StrictMono p.1 ∧
      (∀ i, ∀ m ∈ p.2, p.1 i < m) ∧ ∀ ε : Fin (k + 1) → Bool,
        PairNonConvergentOn A B (⋂ i, if ε i then A (p.1 i) else B (p.1 i)) p.2 } :=
  let X : (Fin k → Bool) → Set α := fun ε ↦ ⋂ i, if ε i then A (s.val.1 i) else B (s.val.1 i)
  let h := exists_pair_nonConvergent_step A B X s.property.1 s.property.2.2.2
  let n := h.choose; let M' := h.choose_spec.2.choose
  let v' : Fin (k + 1) → ℕ := fun i ↦ if hi : i.val < k then s.val.1 ⟨i.val, hi⟩ else n
  ⟨(v', M'), h.choose_spec.2.choose_spec.2.1,
    fun i j hij ↦ by
      dsimp only [v']; have hj_lt : i.val < j.val := hij; split_ifs with hi hj
      · exact s.property.2.1 (Fin.mk_lt_mk.2 hj_lt)
      · exact s.property.2.2.1 ⟨i.val, hi⟩ n h.choose_spec.1
      · omega
      · omega,
    fun i m hm ↦ by
      dsimp only [v']; split_ifs with hi
      · exact s.property.2.2.1 ⟨i.val, hi⟩ m (h.choose_spec.2.choose_spec.1 hm).1
      · exact (h.choose_spec.2.choose_spec.1 hm).2,
    fun ε ↦ by
      let ε₀ : Fin k → Bool := fun i ↦ ε ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have heq : (⋂ i : Fin (k + 1), if ε i then A (v' i) else B (v' i)) =
          X ε₀ ∩ (if ε ⟨k, Nat.lt_succ_self k⟩ then A n else B n) := by
        ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, X, ε₀]
        refine ⟨fun hx ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hx0, hxn⟩ i ↦ ?_⟩
        · simpa only [v', i.isLt, ↓reduceDIte] using hx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        · simpa only [v', lt_irrefl k, ↓reduceDIte] using hx ⟨k, Nat.lt_succ_self k⟩
        · by_cases hi : i.val < k
          · simpa only [v', hi, ↓reduceDIte] using hx0 ⟨i.val, hi⟩
          · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (le_antisymm
              (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
            subst hik; simpa only [v', lt_irrefl k, ↓reduceDIte] using hxn
      rw [heq]; cases ε ⟨k, Nat.lt_succ_self k⟩
      · exact (h.choose_spec.2.choose_spec.2.2 ε₀).2
      · exact (h.choose_spec.2.choose_spec.2.2 ε₀).1⟩

private noncomputable def pairTreeSeq {α : Type*} (A B : ℕ → Set α)
    (h0 : PairNonConvergentOn A B Set.univ Set.univ) :
    ∀ k : ℕ, { p : (Fin k → ℕ) × Set ℕ // p.2.Infinite ∧ StrictMono p.1 ∧
      (∀ i, ∀ m ∈ p.2, p.1 i < m) ∧ ∀ ε : Fin k → Bool,
        PairNonConvergentOn A B (⋂ i, if ε i then A (p.1 i) else B (p.1 i)) p.2 }
  | 0 => ⟨(Fin.elim0, Set.univ), Set.infinite_univ, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun _ ↦ by simpa using h0⟩
  | k + 1 => pairStepNext A B k (pairTreeSeq A B h0 k)

/-- **Rosenthal's Combinatorial Independent-Pairs Lemma**: every sequence of pairs `(A n, B n)` of
subsets of `α` admits a subsequence `(A ∘ φ, B ∘ φ)` (`StrictMono φ`) that is either independent or
pointwise convergent. -/
theorem exists_subseq_isPairIndependent_or_isPairConvergent {α : Type*} (A B : ℕ → Set α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (IsPairIndependent (A ∘ φ) (B ∘ φ) ∨ IsPairConvergent (A ∘ φ) (B ∘ φ)) := by
  classical
  by_cases h0 : PairNonConvergentOn A B Set.univ Set.univ
  · let seq := pairTreeSeq A B h0
    let φ : ℕ → ℕ := fun k ↦ (seq (k + 1)).val.1 ⟨k, Nat.lt_succ_self k⟩
    have hseq_cast (k j : ℕ) (hjk : j < k) :
        (seq (k + 1)).val.1 ⟨j, Nat.lt_succ_of_lt hjk⟩ = (seq k).val.1 ⟨j, hjk⟩ := by
      change (if hi : j < k then (seq k).val.1 ⟨j, hi⟩ else _) = _; simp [hjk]
    have hseq_eq (k j : ℕ) (hjk : j < k) : (seq k).val.1 ⟨j, hjk⟩ = φ j := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hj : j = k
        · subst hj; rfl
        · exact (hseq_cast k j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hjk) hj)).trans
            (ih (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hjk) hj))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      have hlt : (seq (k + 2)).val.1 ⟨k, by omega⟩ < (seq (k + 2)).val.1 ⟨k + 1, by omega⟩ :=
        (seq (k + 2)).property.2.1 (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
      rwa [hseq_cast (k + 1) k (Nat.lt_succ_self k)] at hlt
    refine ⟨φ, hφ_mono, Or.inl fun I J hIJ ↦ ?_⟩
    let K : ℕ := (I ∪ J).sup id + 1
    let ε : Fin K → Bool := fun i ↦ if i.val ∈ I then true else false
    obtain ⟨x, hx, _⟩ := (seq K).property.2.2.2 ε (seq K).val.2 Subset.rfl (seq K).property.1
    refine ⟨x, ?_, ?_⟩
    · simp only [Set.mem_iInter, Function.comp_apply]; intro i hiI
      have hiK : i < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left J hiI))
      have hxi := Set.mem_iInter.1 hx ⟨i, hiK⟩
      rw [show ε ⟨i, hiK⟩ = true by simp [ε, hiI], hseq_eq K i hiK] at hxi; simpa using hxi
    · simp only [Set.mem_iInter, Function.comp_apply]; intro j hjJ
      have hjK : j < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right I hjJ))
      have hxj := Set.mem_iInter.1 hx ⟨j, hjK⟩
      have hjI : j ∉ I := Finset.disjoint_right.1 hIJ hjJ
      rw [show ε ⟨j, hjK⟩ = false by simp [ε, hjI], hseq_eq K j hjK] at hxj; simpa using hxj
  · simp only [PairNonConvergentOn, not_forall, not_exists, not_and] at h0
    obtain ⟨N, -, hN_inf, hconv⟩ := h0
    have : Infinite N := hN_inf.to_subtype
    let φ : ℕ → ℕ := fun k ↦ (Nat.Subtype.orderIsoOfNat N k).val
    have hφ_mono : StrictMono φ := fun _ _ hab ↦ (Nat.Subtype.orderIsoOfNat N).strictMono hab
    have hφ_mem (k : ℕ) : φ k ∈ N := (Nat.Subtype.orderIsoOfNat N k).property
    refine ⟨φ, hφ_mono, Or.inr fun x ↦ ?_⟩
    by_cases hA : {n ∈ N | x ∈ A n}.Infinite
    · exact Or.inr (eventually_not_mem_comp hφ_mono hφ_mem (hconv x trivial hA))
    · exact Or.inl (eventually_not_mem_comp hφ_mono hφ_mem hA)

end RosenthalCombinatorial

end Set

/-! ### Section 4: Ball-Pair Separation, Sign/Sector Separation, and Rosenthal's `ℓ¹` Theorem -/

namespace NormedSpace

section QDense

private def qDense (𝕜 : Type*) [RCLike 𝕜] (p : ℚ × ℚ) : 𝕜 := (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I

private lemma exists_qDense_near (𝕜 : Type*) [RCLike 𝕜] (w : 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℚ × ℚ, ‖qDense 𝕜 p - w‖ < ε := by
  obtain ⟨a, ha₁, ha₂⟩ :=
    exists_rat_btwn (show RCLike.re w - ε / 2 < RCLike.re w + ε / 2 by linarith)
  obtain ⟨b, hb₁, hb₂⟩ :=
    exists_rat_btwn (show RCLike.im w - ε / 2 < RCLike.im w + ε / 2 by linarith)
  refine ⟨(a, b), ?_⟩
  have hdiff : qDense 𝕜 (a, b) - w =
      (((a : ℝ) - RCLike.re w : ℝ) : 𝕜) + (((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I := by
    calc qDense 𝕜 (a, b) - w
        = ((a : 𝕜) + (b : 𝕜) * RCLike.I) -
            ((RCLike.re w : 𝕜) + (RCLike.im w : 𝕜) * RCLike.I) := by rw [RCLike.re_add_im]; rfl
      _ = (((a : ℝ) - RCLike.re w : ℝ) : 𝕜) +
            (((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I := by
          simp only [RCLike.ofReal_sub, RCLike.ofReal_ratCast]; ring
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  calc ‖qDense 𝕜 (a, b) - w‖
      ≤ ‖(((a : ℝ) - RCLike.re w : ℝ) : 𝕜)‖ +
          ‖(((b : ℝ) - RCLike.im w : ℝ) : 𝕜) * RCLike.I‖ := hdiff ▸ norm_add_le _ _
    _ ≤ |(a : ℝ) - RCLike.re w| + |(b : ℝ) - RCLike.im w| := by
        rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
        gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hI_le
    _ < ε / 2 + ε / 2 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
    _ = ε := add_halves ε

private noncomputable def diagPairRec (hstep : ∀ _ : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ →
    { ψ : ℕ → ℕ // StrictMono ψ }) : ℕ → { φ : ℕ → ℕ // StrictMono φ }
  | 0 => ⟨id, strictMono_id⟩
  | k + 1 =>
    let p := diagPairRec hstep k
    ⟨p.val ∘ (hstep k p.val p.property).val, p.property.comp (hstep k p.val p.property).property⟩

private lemma exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hP_sub : ∀ k {φ ψ : ℕ → ℕ}, P k φ → StrictMono ψ → P k (φ ∘ ψ))
    (hP_shift : ∀ k (φ : ℕ → ℕ), P k (fun n ↦ φ (n + k)) → P k φ)
    (hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k σ := by
  let stepFn (k : ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ) : { ψ : ℕ → ℕ // StrictMono ψ } :=
    ⟨(hstep k φ hφ).choose, (hstep k φ hφ).choose_spec.1⟩
  let recPair := diagPairRec stepFn
  have hrec (k : ℕ) : (recPair (k + 1)).val =
      (recPair k).val ∘ (stepFn k (recPair k).val (recPair k).property).val := rfl
  have hP_rec (k : ℕ) : P k (recPair (k + 1)).val :=
    (hstep k (recPair k).val (recPair k).property).choose_spec.2
  have hcomp (k d : ℕ) : ∃ g : ℕ →
    ℕ, StrictMono g ∧ (recPair (k + d)).val = (recPair k).val ∘ g := by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨g, hg, hgd⟩ := ih
      let ψ := (stepFn (k + d) (recPair (k + d)).val (recPair (k + d)).property).val
      let hψ := (stepFn (k + d) (recPair (k + d)).val (recPair (k + d)).property).property
      exact ⟨g ∘ ψ, hg.comp hψ, (hrec (k + d)).trans (congrArg (· ∘ ψ) hgd)⟩
  let σ : ℕ → ℕ := fun k ↦ (recPair (k + 1)).val k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    change (recPair (k + 1)).val k < (recPair (k + 2)).val (k + 1)
    rw [hrec (k + 1), Function.comp_apply]
    exact (recPair (k + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((stepFn (k + 1) (recPair (k + 1)).val (recPair (k + 1)).property).property.id_le (k + 1)))
  refine ⟨σ, hσ_mono, fun k ↦ ?_⟩
  have hmem (n : ℕ) : ∃ m : ℕ, σ (n + k) = (recPair (k + 1)).val m := by
    obtain ⟨g, -, hgd⟩ := hcomp (k + 1) n; refine ⟨g (n + k), ?_⟩
    change (recPair (n + k + 1)).val (n + k) = _
    rw [show n + k + 1 = k + 1 + n by omega, hgd]; rfl
  choose g hg using hmem
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
    have hlt : σ (n + k) < σ (n + 1 + k) := hσ_mono (by omega)
    rw [hg n, hg (n + 1)] at hlt; exact (recPair (k + 1)).property.lt_iff_lt.1 hlt
  exact hP_shift k σ ((funext hg : (fun n ↦ σ (n + k)) = (recPair (k + 1)).val ∘ g) ▸
    hP_sub k (hP_rec k) hg_mono)

end QDense

section RosenthalTheorem

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma ball_pair_lower_bound_of_isPairIndependent {x : ℕ → E}
    {c₁ c₂ : 𝕜} {ρ : ℝ} (hρ : 4 * ρ < ‖c₁ - c₂‖)
    (hind : Set.IsPairIndependent
      (fun n ↦ {φ : {φ : StrongDual 𝕜 E // ‖φ‖ ≤ 1} | φ.val (x n) ∈ Metric.closedBall c₁ ρ})
      (fun n ↦ {φ : {φ : StrongDual 𝕜 E // ‖φ‖ ≤ 1} | φ.val (x n) ∈ Metric.closedBall c₂ ρ})) :
    ∃ δ > 0, ∀ (s : Finset ℕ) (a : ℕ → 𝕜), δ * ∑ n ∈ s, ‖a n‖ ≤ ‖∑ n ∈ s, a n • x n‖ := by
  let w : 𝕜 := c₁ - c₂; let δ₀ : ℝ := ‖w‖
  have hρ_nonneg : 0 ≤ ρ := by
    obtain ⟨φ, hφ⟩ := hind {0} ∅ (Finset.disjoint_empty_right _)
    exact dist_nonneg.trans (Metric.mem_closedBall.1 (Set.mem_iInter₂.1 hφ.1 0 (by simp)))
  have hδ_pos : 0 < (δ₀ / 2 - 2 * ρ) / 2 := by change 0 < (‖c₁ - c₂‖ / 2 - 2 * ρ) / 2; linarith
  refine ⟨(δ₀ / 2 - 2 * ρ) / 2, hδ_pos, fun s a ↦ ?_⟩
  by_cases hs : s = ∅
  · subst hs; simp
  have hcomp_sum :
      δ₀ * ∑ n ∈ s, ‖a n‖ ≤
        ∑ n ∈ s, |RCLike.re (a n * w)| + ∑ n ∈ s, |RCLike.im (a n * w)| := by
    rw [Finset.mul_sum, show ∑ n ∈ s, δ₀ * ‖a n‖ = ∑ n ∈ s, ‖a n * w‖ from
      Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, mul_comm], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
    calc ‖a n * w‖
        = ‖(RCLike.re (a n * w) : 𝕜) + (RCLike.im (a n * w) : 𝕜) * RCLike.I‖ := by
            rw [RCLike.re_add_im]
      _ ≤ ‖(RCLike.re (a n * w) : 𝕜)‖ + ‖(RCLike.im (a n * w) : 𝕜) * RCLike.I‖ := norm_add_le _ _
      _ ≤ |RCLike.re (a n * w)| + |RCLike.im (a n * w)| := by
            rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
            gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hI_le
  have hdom :
      (δ₀ / 2) * ∑ n ∈ s, ‖a n‖ ≤ ∑ n ∈ s, |RCLike.re (a n * w)| ∨
        (δ₀ / 2) * ∑ n ∈ s, ‖a n‖ ≤ ∑ n ∈ s, |RCLike.im (a n * w)| := by
    by_contra hnot; push Not at hnot; linarith
  have hsector (L : 𝕜 →+ ℝ) (hL_le : ∀ z : 𝕜, L z ≤ ‖z‖)
      (hL_sum : (δ₀ / 2) * ∑ n ∈ s, ‖a n‖ ≤ ∑ n ∈ s, |L (a n * w)|) :
      ((δ₀ / 2 - 2 * ρ) / 2) * ∑ n ∈ s, ‖a n‖ ≤ ‖∑ n ∈ s, a n • x n‖ := by
    let I := s.filter (fun n ↦ 0 ≤ L (a n * w)); let J := s.filter (fun n ↦ L (a n * w) < 0)
    have hdisj : Disjoint I J := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ not_le.2 h2 h1
    have hunion : I ∪ J = s := by
      ext n; simp only [I, J, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hn ↦ (le_or_gt 0 (L (a n * w))).imp
        (fun h ↦ ⟨hn, h⟩) (fun h ↦ ⟨hn, h⟩)⟩
    obtain ⟨φ₁, hφ₁I, hφ₁J⟩ := hind I J hdisj; obtain ⟨φ₂, hφ₂J, hφ₂I⟩ := hind J I hdisj.symm
    let ψ : StrongDual 𝕜 E := φ₁.val - φ₂.val
    have hψ_norm : ‖ψ‖ ≤ 2 :=
      (norm_sub_le φ₁.val φ₂.val).trans (by linarith [φ₁.property, φ₂.property])
    have hψ_diff {d₁ d₂ : 𝕜} {n : ℕ} (h1 : φ₁.val (x n) ∈ Metric.closedBall d₁ ρ)
        (h2 : φ₂.val (x n) ∈ Metric.closedBall d₂ ρ) : ‖ψ (x n) - (d₁ - d₂)‖ ≤ 2 * ρ := by
      have hd1 := dist_eq_norm (φ₁.val (x n)) d₁ ▸ Metric.mem_closedBall.1 h1
      have hd2 := dist_eq_norm (φ₂.val (x n)) d₂ ▸ Metric.mem_closedBall.1 h2
      rw [show ψ (x n) - (d₁ - d₂) = (φ₁.val (x n) - d₁) - (φ₂.val (x n) - d₂) by
        change φ₁.val (x n) - φ₂.val (x n) - (d₁ - d₂) = _; ring]
      exact (norm_sub_le _ _).trans (by linarith)
    have hψI (n : ℕ) (hn : n ∈ I) : ‖ψ (x n) - w‖ ≤ 2 * ρ :=
      hψ_diff (Set.mem_iInter₂.1 hφ₁I n hn) (Set.mem_iInter₂.1 hφ₂I n hn)
    have hψJ (n : ℕ) (hn : n ∈ J) : ‖ψ (x n) + w‖ ≤ 2 * ρ := by
      rw [show ψ (x n) + w = ψ (x n) - (c₂ - c₁) by dsimp [w]; ring]
      exact hψ_diff (Set.mem_iInter₂.1 hφ₁J n hn) (Set.mem_iInter₂.1 hφ₂J n hn)
    let v : E := ∑ n ∈ s, a n • x n
    let main : 𝕜 := ∑ n ∈ I, a n * w - ∑ n ∈ J, a n * w
    let err : 𝕜 := ∑ n ∈ I, a n * (ψ (x n) - w) + ∑ n ∈ J, a n * (ψ (x n) + w)
    have hψv : ψ v = main + err := by
      have hsplit : ψ v = ∑ n ∈ I, a n * ψ (x n) + ∑ n ∈ J, a n * ψ (x n) := by
        simp only [v, map_sum, map_smul, smul_eq_mul]; rw [← hunion, Finset.sum_union hdisj]
      rw [hsplit]; simp only [main, err, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]; abel
    have hmain_eq : L main = ∑ n ∈ s, |L (a n * w)| := by
      simp only [main, map_sub, map_sum]
      rw [Finset.sum_congr rfl (fun n hn ↦ (abs_of_nonneg (Finset.mem_filter.1 hn).2).symm),
        sub_eq_add_neg, ← Finset.sum_neg_distrib,
        Finset.sum_congr rfl (fun n hn ↦ (abs_of_neg (Finset.mem_filter.1 hn).2).symm),
        ← Finset.sum_union hdisj, hunion]
    have herr_le : ‖err‖ ≤ (2 * ρ) * ∑ n ∈ s, ‖a n‖ := by
      calc ‖err‖
          ≤ ‖∑ n ∈ I, a n * (ψ (x n) - w)‖ + ‖∑ n ∈ J, a n * (ψ (x n) + w)‖ := norm_add_le _ _
        _ ≤ ∑ n ∈ I, ‖a n‖ * (2 * ρ) + ∑ n ∈ J, ‖a n‖ * (2 * ρ) := add_le_add
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hψI n hn) (norm_nonneg _)))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hψJ n hn) (norm_nonneg _)))
        _ = (2 * ρ) * ∑ n ∈ s, ‖a n‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
              ← Finset.sum_union hdisj, hunion, mul_comm]
    have hL_err : -L err ≤ ‖err‖ := by simpa [map_neg] using hL_le (-err)
    have hL_ψv : (δ₀ / 2 - 2 * ρ) * ∑ n ∈ s, ‖a n‖ ≤ L (ψ v) := by
      rw [hψv, map_add, hmain_eq]; linarith
    have hnorm_ψv : L (ψ v) ≤ 2 * ‖v‖ :=
      (hL_le (ψ v)).trans
        ((ψ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg v)))
    linarith
  rcases hdom with hre | him
  · exact hsector { toFun := RCLike.re, map_zero' := map_zero _, map_add' := map_add _ }
      RCLike.re_le_norm hre
  · exact hsector { toFun := RCLike.im, map_zero' := map_zero _, map_add' := map_add _ }
      RCLike.im_le_norm him

/-- **Rosenthal's `ℓ¹` Theorem**: over `ℝ` or `ℂ`, every bounded sequence `x : ℕ → E` in a normed
space (not necessarily complete) admits a subsequence `x ∘ φ` (`StrictMono φ`) that is either
weakly Cauchy or an `ℓ¹`-sequence. -/
theorem exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq {x : ℕ → E}
    (hx : Bornology.IsBounded (Set.range x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (WeakSpace.IsWeaklyCauchySeq 𝕜 (x ∘ φ) ∨ lp.IsEllOneSeq 𝕜 (x ∘ φ)) := by
  classical
  let BallParam := { q : (ℚ × ℚ) × (ℚ × ℚ) × ℚ //
    0 < (q.2.2 : ℝ) ∧ 4 * (q.2.2 : ℝ) < ‖qDense 𝕜 q.1 - qDense 𝕜 q.2.1‖ }
  have : Nonempty BallParam := ⟨⟨((0, 0), (1, 0), 1 / 8), by norm_num, by
    simp [qDense]; norm_num⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat BallParam
  let BUnit := {φ : StrongDual 𝕜 E // ‖φ‖ ≤ 1}
  let A_of (q : BallParam) (n : ℕ) : Set BUnit :=
    {φ : BUnit | φ.val (x n) ∈ Metric.closedBall (qDense 𝕜 q.val.1) (q.val.2.2 : ℝ)}
  let B_of (q : BallParam) (n : ℕ) : Set BUnit :=
    {φ : BUnit | φ.val (x n) ∈ Metric.closedBall (qDense 𝕜 q.val.2.1) (q.val.2.2 : ℝ)}
  by_cases hind : ∃ (q : BallParam) (φ : ℕ → ℕ),
      StrictMono φ ∧ Set.IsPairIndependent (A_of q ∘ φ) (B_of q ∘ φ)
  · obtain ⟨q, φ, hφ, hind_q⟩ := hind; refine ⟨φ, hφ, Or.inr ?_⟩
    rw [lp.isEllOneSeq_iff_exists_lower_bound (hx.subset (Set.range_comp_subset_range φ x))]
    exact ball_pair_lower_bound_of_isPairIndependent q.property.2 hind_q
  · push Not at hind
    let P (k : ℕ) (φ : ℕ → ℕ) : Prop :=
      Set.IsPairConvergent (A_of (enum k) ∘ φ) (B_of (enum k) ∘ φ)
    have hshift_ev {S : ℕ → Set BUnit} {u : BUnit} {k : ℕ} {φ : ℕ → ℕ}
        (h : ∀ᶠ n in atTop, u ∉ S (φ (n + k))) : ∀ᶠ m in atTop, u ∉ S (φ m) := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
      exact Filter.eventually_atTop.2 ⟨N + k, fun m hm ↦ by
        simpa only [Nat.sub_add_cancel (by omega : k ≤ m)] using hN (m - k) (by omega)⟩
    obtain ⟨σ, hσ_mono, hPσ⟩ := exists_diagonal_subseq (P := P)
      (fun _ _ _ h hψ ↦ h.comp_strictMono hψ)
      (fun _ _ h u ↦ (h u).imp hshift_ev hshift_ev) fun k φ hφ ↦ by
      obtain ⟨ψ, hψ, hor⟩ := Set.exists_subseq_isPairIndependent_or_isPairConvergent
        (A_of (enum k) ∘ φ) (B_of (enum k) ∘ φ)
      exact hor.elim (fun hind' ↦ (hind (enum k) (φ ∘ ψ) (hφ.comp hψ) hind').elim)
        fun hconv' ↦ ⟨ψ, hψ, hconv'⟩
    refine ⟨σ, hσ_mono, Or.inl ?_⟩
    rw [WeakSpace.isWeaklyCauchySeq_iff_unitBall]; intro φ hφ_norm; by_contra hnot
    obtain ⟨M, -, hMx⟩ := hx.exists_pos_norm_le
    obtain ⟨ε, hε, k, j, hk, hj, hbound⟩ := WeakSpace.not_cauchySeq_exists_strictMono_dist hnot
    have hmem_ball (n : ℕ) : φ (x n) ∈ Metric.closedBall (0 : 𝕜) M := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (φ.le_opNorm (x n)).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ_norm).trans
        (hMx _ (Set.mem_range_self n)))
    have hcomp : IsCompact (Metric.closedBall (0 : 𝕜) M) := isCompact_closedBall (0 : 𝕜) M
    obtain ⟨w₁, -, τ₁, hτ₁_mono, hτ₁_lim⟩ := hcomp.isSeqCompact fun n ↦ hmem_ball (σ (k n))
    obtain ⟨w₂, -, τ₂, hτ₂_mono, hτ₂_lim⟩ := hcomp.isSeqCompact fun n ↦ hmem_ball (σ (j (τ₁ n)))
    have hk_lim : Tendsto (fun n ↦ φ (x (σ (k (τ₁ (τ₂ n)))))) atTop (𝓝 w₁) :=
      hτ₁_lim.comp hτ₂_mono.tendsto_atTop
    have hdist_w : ε ≤ dist w₁ w₂ := le_of_tendsto_of_tendsto'
      tendsto_const_nhds (hk_lim.dist hτ₂_lim) fun n ↦ hbound (τ₁ (τ₂ n))
    have hd_pos : 0 < ‖w₁ - w₂‖ := by rw [← dist_eq_norm]; exact hε.trans_le hdist_w
    obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_rat_btwn (show (0 : ℝ) < ‖w₁ - w₂‖ / 10 by positivity)
    obtain ⟨p₁, hp₁⟩ := exists_qDense_near 𝕜 w₁ (show (0 : ℝ) < (ρ : ℝ) / 2 by linarith)
    obtain ⟨p₂, hp₂⟩ := exists_qDense_near 𝕜 w₂ (show (0 : ℝ) < (ρ : ℝ) / 2 by linarith)
    have hsep : 4 * (ρ : ℝ) < ‖qDense 𝕜 p₁ - qDense 𝕜 p₂‖ := by
      have htri : ‖w₁ - w₂‖ ≤
          ‖w₁ - qDense 𝕜 p₁‖ + ‖qDense 𝕜 p₁ - qDense 𝕜 p₂‖ + ‖qDense 𝕜 p₂ - w₂‖ := by
        calc ‖w₁ - w₂‖
            = ‖(w₁ - qDense 𝕜 p₁) + ((qDense 𝕜 p₁ - qDense 𝕜 p₂) + (qDense 𝕜 p₂ - w₂))‖ := by
              ring_nf
          _ ≤ ‖w₁ - qDense 𝕜 p₁‖ + (‖qDense 𝕜 p₁ - qDense 𝕜 p₂‖ + ‖qDense 𝕜 p₂ - w₂‖) :=
              (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ = _ := by ring
      rw [norm_sub_rev w₁ (qDense 𝕜 p₁)] at htri; linarith
    let q : BallParam := ⟨(p₁, p₂, ρ), hρ₁, hsep⟩
    obtain ⟨m₀, hm₀⟩ := henum q
    have hev_ball {w : 𝕜} {p : ℚ × ℚ} (hp : ‖qDense 𝕜 p - w‖ < (ρ : ℝ) / 2)
        {idx : ℕ → ℕ} (hlim : Tendsto (fun n ↦ φ (x (idx n))) atTop (𝓝 w)) :
        ∀ᶠ n in atTop, dist (φ (x (idx n))) (qDense 𝕜 p) ≤ ρ := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ((ρ : ℝ) / 2) (by linarith)
      refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      calc dist (φ (x (idx n))) (qDense 𝕜 p)
          ≤ dist (φ (x (idx n))) w + dist w (qDense 𝕜 p) := dist_triangle _ _ _
        _ ≤ (ρ : ℝ) / 2 + (ρ : ℝ) / 2 := by
            gcongr
            · exact (hN n hn).le
            · rw [dist_comm, dist_eq_norm]; exact hp.le
        _ = ρ := add_halves _
    have hconv_m₀ : Set.IsPairConvergent (A_of (enum m₀) ∘ σ) (B_of (enum m₀) ∘ σ) := hPσ m₀
    rcases (hm₀ ▸ hconv_m₀) ⟨φ, hφ_norm⟩ with hnotA | hnotB
    · obtain ⟨n, hn1, hn2⟩ := (((hk.comp (hτ₁_mono.comp hτ₂_mono)).tendsto_atTop.eventually
        hnotA).and (hev_ball hp₁ hk_lim)).exists
      exact hn1 hn2
    · obtain ⟨n, hn1, hn2⟩ := (((hj.comp (hτ₁_mono.comp hτ₂_mono)).tendsto_atTop.eventually
        hnotB).and (hev_ball hp₂ hτ₂_lim)).exists
      exact hn1 hn2

end RosenthalTheorem

end NormedSpace

/-! ### Section 5: Nontrivial Witnesses -/

namespace lp

section Witnesses

/-- Over any `𝕜 ∈ {ℝ, ℂ}`, the standard coordinate basis of `ℓ¹(ℕ, 𝕜)` is an `ℓ¹`-sequence. -/
theorem isEllOneSeq_single_one (𝕜 : Type*) [RCLike 𝕜] :
    IsEllOneSeq 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) := by
  let Z : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    (Submodule.span 𝕜 (Set.range fun n : ℕ ↦
      lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1)).topologicalClosure
  have hZ : Z = ⊤ := Submodule.dense_iff_topologicalClosure_eq_top.1 dense_span_single_one
  let e : Z ≃L[𝕜] (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) :=
    { toLinearEquiv := LinearEquiv.ofEq Z ⊤ hZ
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  exact ⟨⊤, e, fun _ ↦ rfl⟩

/-- Over any `𝕜 ∈ {ℝ, ℂ}`, the standard coordinate basis of `ℓ¹(ℕ, 𝕜)` is not weakly Cauchy. -/
theorem not_isWeaklyCauchySeq_single_one (𝕜 : Type*) [RCLike 𝕜] :
    ¬ WeakSpace.IsWeaklyCauchySeq 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1) :=
  (isEllOneSeq_single_one 𝕜).not_isWeaklyCauchySeq

/-- Over any `𝕜 ∈ {ℝ, ℂ}`, the standard coordinate basis of `ℓ²(ℕ, 𝕜)` is weakly Cauchy. -/
theorem isWeaklyCauchySeq_single_two (𝕜 : Type*) [RCLike 𝕜] :
    WeakSpace.IsWeaklyCauchySeq 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1) := by
  intro φ
  let a : lp (fun _ : ℕ ↦ 𝕜) 2 := (lp.dualEquiv 𝕜 ℕ 2 2 (by norm_num)).symm φ
  have ha (n : ℕ) : a n = φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1) :=
    lp.dualEquiv_symm_apply (by norm_num) φ n
  have htend_sq : Tendsto (fun n ↦ ‖a n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      ((lp.memℓp a).summable (by norm_num)).tendsto_atTop_zero
  have htend : Tendsto (fun n ↦ φ (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [dist_zero_right, ← ha n]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  exact htend.cauchySeq

/-- Over any `𝕜 ∈ {ℝ, ℂ}`, the standard coordinate basis of `ℓ²(ℕ, 𝕜)` is not an
`ℓ¹`-sequence. -/
theorem not_isEllOneSeq_single_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsEllOneSeq 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n 1) :=
  fun h ↦ h.not_isWeaklyCauchySeq (isWeaklyCauchySeq_single_two 𝕜)

/-- **Concrete nontrivial `ℓ¹` witness**: `lp (fun _ : ℕ ↦ ℝ) 1` is nontrivial, and its
standard coordinate basis `lp.single 1 · 1` is `IsEllOneSeq` and not `IsWeaklyCauchySeq`. -/
theorem rosenthal_witness_lp_one_real :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      IsEllOneSeq ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) ∧
      ¬ WeakSpace.IsWeaklyCauchySeq ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1) :=
  ⟨⟨⟨lp.single 1 0 1, 0, fun h ↦ by
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f 0) h; simp at h0⟩⟩,
    isEllOneSeq_single_one ℝ, not_isWeaklyCauchySeq_single_one ℝ⟩

/-- **Concrete nontrivial weakly Cauchy witness**: `lp (fun _ : ℕ ↦ ℂ) 2` is nontrivial, and
its standard coordinate basis `lp.single 2 · 1` is `IsWeaklyCauchySeq` and not `IsEllOneSeq`. -/
theorem rosenthal_witness_lp_two_complex :
    Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      WeakSpace.IsWeaklyCauchySeq ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) ∧
      ¬ IsEllOneSeq ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) :=
  ⟨⟨⟨lp.single 2 0 1, 0, fun h ↦ by
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h; simp at h0⟩⟩,
    isWeaklyCauchySeq_single_two ℂ, not_isEllOneSeq_single_two ℂ⟩

end Witnesses

end lp
