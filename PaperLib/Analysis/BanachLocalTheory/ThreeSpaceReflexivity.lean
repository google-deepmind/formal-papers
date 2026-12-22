module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# The Three-Space Property of Banach-Space Reflexivity

A real or complex normed space is reflexive—meaning that the canonical evaluation map
`NormedSpace.inclusionInDoubleDual` into the continuous bidual is surjective—whenever a
submodule `S` and the corresponding quotient `E ⧸ S` are both reflexive. Together with the
hereditary results for closed subspaces and quotients in
`TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule`, this establishes the complete
three-space equivalence of reflexivity for closed submodules, contrapositive criteria for
transferring non-reflexivity across quotients and linear isometries, finite-dimensional and
finite-product characterizations, and a concrete sharpness witness in `ℓ²(ℕ, 𝕜)` showing that
closedness of `S` cannot be omitted in the equivalence.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Three-space property and equivalence**:
  `Submodule.surjective_inclusionInDoubleDual_of_quotient`,
  `Submodule.surjective_inclusionInDoubleDual_iff_quotient`.
- **Contrapositive non-reflexivity transfers**:
  `Submodule.not_surjective_inclusionInDoubleDual_quotient_of_not_surjective`,
  `Submodule.not_surjective_inclusionInDoubleDual_of_not_surjective_of_quotient`,
  `Submodule.surjective_inclusionInDoubleDual_of_linearIsometry`,
  `Submodule.not_surjective_inclusionInDoubleDual_of_linearIsometry`.
- **Finite-dimensional subspace and codimension reductions**:
  `Submodule.surjective_inclusionInDoubleDual_iff_quotient_of_finiteDimensional`,
  `Submodule.surjective_inclusionInDoubleDual_iff_of_finiteDimensional_quotient`.
- **Binary and finite-product characterizations**:
  `Prod.surjective_inclusionInDoubleDual_iff`,
  `Pi.surjective_inclusionInDoubleDual`,
  `Pi.surjective_inclusionInDoubleDual_iff`.
- **Sharpness of closedness**:
  `Submodule.exists_not_isClosed_not_surjective_inclusionInDoubleDual`.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, Graduate Texts in Mathematics,
  vol. 183, Springer, 1998, Theorem 1.11.16 and §2.6.
* Alan Stoneham, *Constructing Well-bounded Operators not of type (B) on a Class of Inductive
  Limits*, arXiv:2208.08633 (2022) (source licensed under CC BY 4.0).
-/

public section

open Function NormedSpace
open scoped ENNReal

namespace Submodule

section ThreeSpace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Three-space property of reflexivity**: if a submodule `S` of a real or complex seminormed
space `E` and the quotient `E ⧸ S` both have surjective canonical maps into their continuous
biduals, then so does `E`. Neither completeness of `E` nor closedness of `S` is needed as an
explicit assumption. -/
theorem surjective_inclusionInDoubleDual_of_quotient (S : Submodule 𝕜 E)
    (hS : Surjective (inclusionInDoubleDual 𝕜 S))
    (hQ : Surjective (inclusionInDoubleDual 𝕜 (E ⧸ S))) :
    Surjective (inclusionInDoubleDual 𝕜 E) := by
  intro Φ
  obtain ⟨q, hq⟩ := hQ (Φ.comp (ContinuousLinearMap.precomp 𝕜 S.mkQL))
  obtain ⟨x₀, rfl⟩ := S.mkQ_surjective q
  let Ψ : StrongDual 𝕜 (StrongDual 𝕜 E) := Φ - inclusionInDoubleDual 𝕜 E x₀
  let A : Submodule 𝕜 (StrongDual 𝕜 E) := S.orthogonalBilin (topDualPairing 𝕜 E).flip
  have hΨA : A ≤ LinearMap.ker Ψ.toLinearMap := by
    intro h hh
    have hh' : h ∈ (ContinuousLinearMap.precomp 𝕜 S.mkQL).range := by
      rw [S.range_precomp_mkQL]
      exact hh
    obtain ⟨g, rfl⟩ := hh'
    have hqg := DFunLike.congr_fun hq g
    change Ψ (g.comp S.mkQL) = 0
    simp only [Ψ, sub_apply, dual_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply] at hqg ⊢
    exact sub_eq_zero.mpr hqg.symm
  let ΨQ : StrongDual 𝕜 (StrongDual 𝕜 E ⧸ A) := A.liftQL Ψ hΨA
  let ΨS : StrongDual 𝕜 (StrongDual 𝕜 S) :=
    ΨQ.comp S.quotientAnnihilatorEquivDual.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨y₀, hy₀⟩ := hS ΨS
  refine ⟨x₀ + y₀, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hyf := DFunLike.congr_fun hy₀ (f.comp S.subtypeL)
  simp only [ΨS, ΨQ, Ψ, dual_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    quotientAnnihilatorEquivDual_symm_comp_subtypeL, liftQL_apply, liftQ_apply,
    ContinuousLinearMap.coe_coe, sub_apply, subtypeL_apply] at hyf
  rw [dual_def, map_add, hyf, add_sub_cancel]

/-- **Three-space equivalence of reflexivity**: for a closed submodule `S` of a real or complex
seminormed space `E`, `E` is reflexive if and only if both `S` and `E ⧸ S` are reflexive. -/
theorem surjective_inclusionInDoubleDual_iff_quotient (S : Submodule 𝕜 E)
    (hS : IsClosed (S : Set E)) :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔
      Surjective (inclusionInDoubleDual 𝕜 S) ∧
        Surjective (inclusionInDoubleDual 𝕜 (E ⧸ S)) :=
  ⟨fun hE ↦ ⟨S.surjective_inclusionInDoubleDual hS hE,
      S.surjective_inclusionInDoubleDual_quotient hE⟩,
    fun ⟨hSr, hQr⟩ ↦ S.surjective_inclusionInDoubleDual_of_quotient hSr hQr⟩

/-- Contrapositive quotient transfer of non-reflexivity: if `S` is reflexive and `E` is not
reflexive, then `E ⧸ S` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_quotient_of_not_surjective (S : Submodule 𝕜 E)
    (hS : Surjective (inclusionInDoubleDual 𝕜 S))
    (hE : ¬ Surjective (inclusionInDoubleDual 𝕜 E)) :
    ¬ Surjective (inclusionInDoubleDual 𝕜 (E ⧸ S)) :=
  fun hQ ↦ hE (S.surjective_inclusionInDoubleDual_of_quotient hS hQ)

/-- Contrapositive subspace transfer of non-reflexivity: if `E ⧸ S` is reflexive and `E` is not
reflexive, then `S` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_of_not_surjective_of_quotient (S : Submodule 𝕜 E)
    (hQ : Surjective (inclusionInDoubleDual 𝕜 (E ⧸ S)))
    (hE : ¬ Surjective (inclusionInDoubleDual 𝕜 E)) :
    ¬ Surjective (inclusionInDoubleDual 𝕜 S) :=
  fun hS ↦ hE (S.surjective_inclusionInDoubleDual_of_quotient hS hQ)

end ThreeSpace

section LinearIsometryAndFiniteDim

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If a complete space `F` embeds linearly and isometrically into a reflexive normed space `E`,
then `F` is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_linearIsometry [CompleteSpace F]
    (j : F →ₗᵢ[𝕜] E) (hE : Surjective (inclusionInDoubleDual 𝕜 E)) :
    Surjective (inclusionInDoubleDual 𝕜 F) := by
  let e := (LinearIsometry.equivRange j).toContinuousLinearEquiv
  have hrange : ((LinearIsometry.toLinearMap j).range : Set E) = Set.range j := by
    ext x
    simp
  have hclosed : IsClosed ((LinearIsometry.toLinearMap j).range : Set E) := by
    rw [hrange]
    exact j.isometry.isUniformInducing.isComplete_range.isClosed
  exact e.surjective_inclusionInDoubleDual_iff.mpr
    ((LinearIsometry.toLinearMap j).range.surjective_inclusionInDoubleDual hclosed hE)

/-- Contrapositive isometric embedding criterion for non-reflexivity: if a complete space `F` is
not reflexive and admits a linear isometry `j : F →ₗᵢ[𝕜] E`, then `E` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_of_linearIsometry [CompleteSpace F]
    (j : F →ₗᵢ[𝕜] E) (hF : ¬ Surjective (inclusionInDoubleDual 𝕜 F)) :
    ¬ Surjective (inclusionInDoubleDual 𝕜 E) :=
  fun hE ↦ hF (surjective_inclusionInDoubleDual_of_linearIsometry j hE)

/-- Quotienting a normed space by a finite-dimensional submodule preserves both reflexivity and
non-reflexivity. -/
theorem surjective_inclusionInDoubleDual_iff_quotient_of_finiteDimensional
    (S : Submodule 𝕜 E) [FiniteDimensional 𝕜 S] :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔
      Surjective (inclusionInDoubleDual 𝕜 (E ⧸ S)) := by
  rw [S.surjective_inclusionInDoubleDual_iff_quotient S.isClosed_of_finiteDimensional]
  exact and_iff_right TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- A closed finite-codimensional submodule of a normed space is reflexive if and only if the
ambient space is reflexive. -/
theorem surjective_inclusionInDoubleDual_iff_of_finiteDimensional_quotient
    (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)] :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔
      Surjective (inclusionInDoubleDual 𝕜 S) := by
  let _ : IsClosed (S : Set E) := hS
  rw [S.surjective_inclusionInDoubleDual_iff_quotient hS]
  exact and_iff_left TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

end LinearIsometryAndFiniteDim

section Sharpness

/-- **Sharpness of closedness in the three-space equivalence**: in the reflexive Hilbert sequence
space `ℓ²(ℕ, 𝕜)`, there exists a non-closed (dense) submodule `S` such that both `ℓ²(ℕ, 𝕜)` and
the quotient `ℓ²(ℕ, 𝕜) ⧸ S` have surjective bidual inclusions, whereas `S` itself does not. -/
theorem exists_not_isClosed_not_surjective_inclusionInDoubleDual
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2),
      ¬ IsClosed (S : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      Surjective (inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      Surjective (inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2 ⧸ S)) ∧
      ¬ Surjective (inclusionInDoubleDual 𝕜 S) := by
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hE : Surjective (inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    lp.surjective_inclusionInDoubleDual hp1 hp_top
  let b := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp_top
  let S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := Submodule.span 𝕜 (Set.range b)
  have hfin : ∀ y ∈ S, ∃ N : ℕ, ∀ n ≥ N, (y : ∀ _ : ℕ, 𝕜) n = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      rw [lp.unconditionalBasis_apply]
      have hne : n ≠ k := Nat.ne_of_gt hn
      simp [lp.single_apply, hne]
    · exact ⟨0, fun _ _ ↦ rfl⟩
    · rintro u v _ _ ⟨Nu, hNu⟩ ⟨Nv, hNv⟩
      refine ⟨max Nu Nv, fun n hn ↦ ?_⟩
      simp [hNu n ((le_max_left _ _).trans hn), hNv n ((le_max_right _ _).trans hn)]
    · rintro c u _ ⟨Nu, hNu⟩
      exact ⟨Nu, fun n hn ↦ by simp [hNu n hn]⟩
  have hmem : Memℓp (fun n : ℕ ↦ ((2 : 𝕜)⁻¹) ^ n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hnorm : (fun n : ℕ ↦ ‖((2 : 𝕜)⁻¹) ^ n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n := by
      ext n
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_inv, RCLike.norm_ofNat, ← pow_mul',
        pow_mul]
      norm_num
    rw [hnorm]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  let z : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun n : ℕ ↦ ((2 : 𝕜)⁻¹) ^ n, hmem⟩
  have hz_not_mem : z ∉ S := by
    intro hzS
    obtain ⟨N, hN⟩ := hfin z hzS
    have h0 : ((2 : 𝕜)⁻¹) ^ N = 0 := hN N le_rfl
    exact pow_ne_zero N (inv_ne_zero (two_ne_zero' 𝕜)) h0
  have hnot_closed : ¬ IsClosed (S : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    intro hcl
    have hmemS : (z : lp (fun _ : ℕ ↦ 𝕜) 2) ∈ (S : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
      rw [← hcl.closure_eq, b.dense_span.closure_eq]
      trivial
    exact hz_not_mem hmemS
  have hnot_refl : ¬ Surjective (inclusionInDoubleDual 𝕜 S) := by
    intro hSr
    have hcomp : CompleteSpace S := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hSr
    exact hnot_closed (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
  exact ⟨S, hnot_closed, hE, S.surjective_inclusionInDoubleDual_quotient hE, hnot_refl⟩

end Sharpness

end Submodule

section Products

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A binary product `E × F` of seminormed spaces is reflexive if and only if both factors `E` and
`F` are reflexive. -/
theorem Prod.surjective_inclusionInDoubleDual_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] :
    Surjective (inclusionInDoubleDual 𝕜 (E × F)) ↔
      Surjective (inclusionInDoubleDual 𝕜 E) ∧ Surjective (inclusionInDoubleDual 𝕜 F) := by
  constructor
  · intro hEF
    constructor
    · intro Φ
      obtain ⟨⟨x, y⟩, hxy⟩ :=
        hEF (Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.inl 𝕜 E F)))
      refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
      have hf := DFunLike.congr_fun hxy (f.comp (ContinuousLinearMap.fst 𝕜 E F))
      have hcomp :
          (f.comp (ContinuousLinearMap.fst 𝕜 E F)).comp (ContinuousLinearMap.inl 𝕜 E F) = f := by
        ext u
        rfl
      simpa only [dual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.coe_fst', hcomp] using hf
    · intro Ψ
      obtain ⟨⟨x, y⟩, hxy⟩ :=
        hEF (Ψ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.inr 𝕜 E F)))
      refine ⟨y, ContinuousLinearMap.ext fun g ↦ ?_⟩
      have hg := DFunLike.congr_fun hxy (g.comp (ContinuousLinearMap.snd 𝕜 E F))
      have hcomp :
          (g.comp (ContinuousLinearMap.snd 𝕜 E F)).comp (ContinuousLinearMap.inr 𝕜 E F) = g := by
        ext v
        rfl
      simpa only [dual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.coe_snd', hcomp] using hg
  · rintro ⟨hE, hF⟩ Φ
    obtain ⟨x, hx⟩ := hE (Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.fst 𝕜 E F)))
    obtain ⟨y, hy⟩ := hF (Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.snd 𝕜 E F)))
    refine ⟨(x, y), ContinuousLinearMap.ext fun h ↦ ?_⟩
    have hsplit : h = (h.comp (ContinuousLinearMap.inl 𝕜 E F)).comp
        (ContinuousLinearMap.fst 𝕜 E F) +
        (h.comp (ContinuousLinearMap.inr 𝕜 E F)).comp (ContinuousLinearMap.snd 𝕜 E F) := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      simpa only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add] using
        congrArg h (Prod.fst_add_snd (u, v)).symm
    have hx' := DFunLike.congr_fun hx (h.comp (ContinuousLinearMap.inl 𝕜 E F))
    have hy' := DFunLike.congr_fun hy (h.comp (ContinuousLinearMap.inr 𝕜 E F))
    simp only [dual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.inl_apply] at hx'
    simp only [dual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.inr_apply] at hy'
    calc inclusionInDoubleDual 𝕜 (E × F) (x, y) h
        = h (x, 0) + h (0, y) := by
          rw [dual_def, ← map_add]
          simp
      _ = Φ ((h.comp (ContinuousLinearMap.inl 𝕜 E F)).comp (ContinuousLinearMap.fst 𝕜 E F)) +
          Φ ((h.comp (ContinuousLinearMap.inr 𝕜 E F)).comp (ContinuousLinearMap.snd 𝕜 E F)) := by
          rw [hx', hy']
      _ = Φ h := by rw [← map_add, ← hsplit]

/-- A finite `L∞`-product `∀ i : ι, E i` of reflexive seminormed spaces is reflexive. -/
theorem Pi.surjective_inclusionInDoubleDual {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (hE : ∀ i, Surjective (inclusionInDoubleDual 𝕜 (E i))) :
    Surjective (inclusionInDoubleDual 𝕜 (∀ i, E i)) := by
  classical
  intro Φ
  have hex : ∀ i : ι, ∃ x : E i,
      inclusionInDoubleDual 𝕜 (E i) x =
        Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.proj i)) :=
    fun i ↦ hE i _
  choose x hx using hex
  refine ⟨x, ContinuousLinearMap.ext fun h ↦ ?_⟩
  have hsplit : h = ∑ i : ι,
      (h.comp (ContinuousLinearMap.single 𝕜 E i)).comp (ContinuousLinearMap.proj i) := by
    ext v
    have hv : v = ∑ i : ι, Pi.single i (v i) := by
      ext j
      simp [Finset.sum_apply]
    conv_lhs => rw [hv, map_sum]
    simp
  have hterm : ∀ i : ι, h (Pi.single i (x i)) =
      Φ ((h.comp (ContinuousLinearMap.single 𝕜 E i)).comp (ContinuousLinearMap.proj i)) := by
    intro i
    simpa only [dual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.single_apply] using
      DFunLike.congr_fun (hx i) (h.comp (ContinuousLinearMap.single 𝕜 E i))
  have hx_sum : x = ∑ i : ι, Pi.single i (x i) := by
    ext j
    simp [Finset.sum_apply]
  calc inclusionInDoubleDual 𝕜 (∀ i, E i) x h
      = ∑ i : ι, h (Pi.single i (x i)) := by
        rw [dual_def]
        conv_lhs => rw [hx_sum, map_sum]
    _ = ∑ i : ι,
        Φ ((h.comp (ContinuousLinearMap.single 𝕜 E i)).comp (ContinuousLinearMap.proj i)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = Φ h := by rw [← map_sum, ← hsplit]

/-- A finite `L∞`-product `∀ i : ι, E i` of seminormed spaces is reflexive if and only if every
factor `E i` is reflexive. -/
theorem Pi.surjective_inclusionInDoubleDual_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] :
    Surjective (inclusionInDoubleDual 𝕜 (∀ i, E i)) ↔
      ∀ i, Surjective (inclusionInDoubleDual 𝕜 (E i)) := by
  refine ⟨fun hPi i Ψ ↦ ?_, Pi.surjective_inclusionInDoubleDual⟩
  classical
  obtain ⟨x, hx⟩ :=
    hPi (Ψ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.single 𝕜 E i)))
  refine ⟨x i, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf := DFunLike.congr_fun hx (f.comp (ContinuousLinearMap.proj i))
  have hcomp :
      (f.comp (ContinuousLinearMap.proj i)).comp (ContinuousLinearMap.single 𝕜 E i) = f := by
    ext y
    simp
  simpa only [dual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.proj_apply, hcomp] using hf

end Products
