module

public import PaperLib.LinearAlgebra.BilinearForm.Reflexive
public import PaperLib.LinearAlgebra.BilinearMap.Multilinear
public import PaperLib.LinearAlgebra.SymmetricPower.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spencer $\delta$-Sequences, Algebraic Curvature Spaces, and Planar Ricci Contraction

Low-degree homological algebra of the Spencer $\delta$-complex on multilinear maps, algebraic
curvature spaces, and planar Ricci trace contractions following D. C. Spencer, *Bull. Amer. Math.
Soc.* 75 (1969), 179–239, H. Goldschmidt, *Ann. of Math.* 86 (1967), 246–270, and J.-F. Pommaret,
*Systems of Partial Differential Equations and Lie Pseudogroups* (Gordon and Breach, 1978).

## Main declarations

- `LinearMap.spencerDelta2`, `LinearMap.ker_spencerDelta2_eq_symmSubmodule`,
  `LinearMap.exact_subtype_spencerDelta2`, `LinearMap.spencerDelta2_surjective`,
  `LinearMap.BilinMap.finrank_symmSubmodule`,
  `LinearMap.BilinMap.finrank_bilinForm_eq_alt_add_symm`,
  `LinearMap.BilinMap.finrank_bilinForm_spencer_of_finrank_eq_two`: degree-2 Spencer sequence on
  bilinear forms, splitting bridge, and dimension counts.
- `MultilinearMap.spencerDelta2Vec`, `MultilinearMap.mem_symmetricSubmodule_finTwo_iff`,
  `MultilinearMap.finrank_symmetricSubmodule_finTwo`: vector-valued degree-2 Spencer sequence.
- `MultilinearMap.covSymTwoSubmodule`, `MultilinearMap.skewTwoCovOneSubmodule`,
  `MultilinearMap.spencerDelta31`, `MultilinearMap.spencerDelta32`, `MultilinearMap.spencerDelta33`,
  `MultilinearMap.algCurvatureSubmodule`, `MultilinearMap.finrank_symmetricSubmodule_finThree`,
  `MultilinearMap.finrank_algCurvatureSubmodule`: degree-3 Spencer complex and algebraic curvature.
- `MultilinearMap.ricciTraceSwap`, `MultilinearMap.skewTwoCovOneEquivBilinForm`,
  `MultilinearMap.skewTwoCovOneSpencerDecompEquiv`: planar ($n = 2$) Ricci trace contraction.

## References

* J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*,
  arXiv:2105.15126 (2021) (source licensed under CC BY 4.0).
-/

section PrivateHelpers

private lemma nat_two_mul_choose_succ_two (n : ℕ) : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hs : Nat.choose (k + 2) 2 = Nat.choose (k + 1) 1 + Nat.choose (k + 1) 2 :=
      Nat.choose_succ_succ (k + 1) 1
    rw [Nat.choose_one_right] at hs; nlinarith

private lemma nat_six_mul_choose_three (n : ℕ) :
    6 * Nat.choose (n + 2) 3 = (n + 2) * (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hs : Nat.choose (k + 3) 3 = Nat.choose (k + 2) 2 + Nat.choose (k + 2) 3 :=
      Nat.choose_succ_succ (k + 2) 2
    have h2 := nat_two_mul_choose_succ_two (k + 1); nlinarith

private lemma nat_choose_two_add_choose_succ_two (n : ℕ) :
    Nat.choose n 2 + Nat.choose (n + 1) 2 = n * n := by
  rcases n with _ | k
  · rfl
  · have h1 := nat_two_mul_choose_succ_two k
    have h2 := nat_two_mul_choose_succ_two (k + 1); nlinarith

private lemma nat_spencer_three_euler_identity (n : ℕ) :
    n * Nat.choose (n + 1) 2 + Nat.choose n 3 =
      Nat.choose n 2 * n + Nat.choose (n + 2) 3 := by
  rcases n with _ | _ | k
  · rfl
  · rfl
  · have h1 := nat_two_mul_choose_succ_two (k + 2)
    have h2 := nat_six_mul_choose_three k
    have h3 := nat_two_mul_choose_succ_two (k + 1)
    have h4 := nat_six_mul_choose_three (k + 2); nlinarith

private lemma nat_symThree_le_covSymTwo (n : ℕ) :
    Nat.choose (n + 2) 3 ≤ n * Nat.choose (n + 1) 2 := by
  rcases n with _ | k
  · simp
  · have h1 := nat_two_mul_choose_succ_two (k + 1)
    have h2 := nat_six_mul_choose_three (k + 1); nlinarith

private lemma nat_three_mul_curv_self (n : ℕ) :
    3 * (n * Nat.choose (n + 1) 2 * n - Nat.choose (n + 2) 3 * n) = n ^ 2 * (n ^ 2 - 1) := by
  rcases n with _ | _ | k
  · rfl
  · rfl
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    have h1 := nat_two_mul_choose_succ_two (k + 2)
    have h2 := nat_six_mul_choose_three (k + 2)
    have hle : (k + 4).choose 3 * (k + 2) ≤ (k + 2) * (k + 3).choose 2 * (k + 2) :=
      Nat.mul_le_mul_right (k + 2) (nat_symThree_le_covSymTwo (k + 2))
    have h6a : 6 * ((k + 2) * (k + 3).choose 2 * (k + 2)) =
        3 * (k + 2) * (k + 2) * ((k + 3) * (k + 2)) := by nlinarith
    have h6b : 6 * ((k + 4).choose 3 * (k + 2)) = (k + 4) * (k + 3) * (k + 2) * (k + 2) := by
      nlinarith
    have hlhs : 2 * (3 * ((k + 2) * (k + 3).choose 2 * (k + 2) - (k + 4).choose 3 * (k + 2))) =
        6 * ((k + 2) * (k + 3).choose 2 * (k + 2)) - 6 * ((k + 4).choose 3 * (k + 2)) := by omega
    rw [hlhs, h6a, h6b]
    have hsq : 1 ≤ (k + 2) ^ 2 := by nlinarith
    have hsub : (k + 4) * (k + 3) * (k + 2) * (k + 2) ≤
        3 * (k + 2) * (k + 2) * ((k + 3) * (k + 2)) := by nlinarith
    zify [hsq, hsub]; ring

private lemma alternating_swap_fin2 {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ω : AlternatingMap K V W (Fin 2)) (u v : V) :
    ω ![v, u] = -ω ![u, v] := by
  have h : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := by funext i; fin_cases i <;> rfl
  rw [← h]; exact ω.map_swap ![u, v] (by decide)

private lemma alternating_fin2_eta {V : Type*} (u : Fin 2 → V) : ![u 0, u 1] = u := by
  funext i; fin_cases i <;> rfl

private lemma alternating_fin3_eta {V : Type*} (u : Fin 3 → V) : ![u 0, u 1, u 2] = u := by
  funext i; fin_cases i <;> rfl

private lemma snoc_pair_eq_vec3 {V : Type*} (u v w : V) : Fin.snoc ![u, v] w = ![u, v, w] := by
  funext i; fin_cases i <;> rfl

private lemma update_vec3_one {V : Type*} (w v u y : V) :
    Function.update ![w, v, u] 1 y = ![w, y, u] := by
  funext k; fin_cases k <;> rfl

private lemma perm_fin_three_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert σ; decide

private lemma finrank_alternatingMap_fin {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (k : ℕ) :
    Module.finrank K (AlternatingMap K V W (Fin k)) =
      Nat.choose (Module.finrank K V) k * Module.finrank K W := by
  rw [(exteriorPower.alternatingMapLinearEquiv (R := K) (M := V) (N := W) (n := k)).finrank_eq,
    Module.finrank_linearMap, exteriorPower.finrank_eq]

private lemma finite_alternatingMap_fin {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (k : ℕ) :
    Module.Finite K (AlternatingMap K V W (Fin k)) :=
  Module.Finite.equiv
    (exteriorPower.alternatingMapLinearEquiv (R := K) (M := V) (N := W) (n := k)).symm

private lemma finite_multilinearMap_fin {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (k : ℕ) :
    Module.Finite K (MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ V) W) :=
  Module.Finite.of_basis
    (Basis.multilinearMap (fun _ : Fin k ↦ Module.finBasis K V) (Module.finBasis K W))

end PrivateHelpers

public section

/-! ### 1. Degree-2 Spencer $\delta$-sequence and splitting on bilinear forms -/

namespace LinearMap

section BilinFormCommRing

variable (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]

/-- The degree-2 Spencer $\delta$-map sending `B : BilinForm K V` to the alternating 2-form
`u ↦ B (u 0) (u 1) - B (u 1) (u 0)`. -/
def spencerDelta2 : LinearMap.BilinForm K V →ₗ[K] AlternatingMap K V K (Fin 2) where
  toFun B :=
    { toFun := fun u ↦ B (u 0) (u 1) - B (u 1) (u 0)
      map_update_add' := fun u i x y ↦ by fin_cases i <;> simp <;> abel
      map_update_smul' := fun u i c x ↦ by fin_cases i <;> simp [mul_sub]
      map_eq_zero_of_eq' := fun u i j h hij ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  map_add' B₁ B₂ := by ext u; simp; abel
  map_smul' c B := by ext u; simp [mul_sub]

/-- Definitional unfolding of `LinearMap.spencerDelta2`. -/
theorem spencerDelta2_def (B : LinearMap.BilinForm K V) (u : Fin 2 → V) :
    spencerDelta2 K V B u = B (u 0) (u 1) - B (u 1) (u 0) := by rfl

variable {K V} in
/-- Pointwise evaluation of `LinearMap.spencerDelta2`. -/
@[simp, grind =] theorem spencerDelta2_apply (B : LinearMap.BilinForm K V) (u : Fin 2 → V) :
    spencerDelta2 K V B u = B (u 0) (u 1) - B (u 1) (u 0) := by rfl

/-- The kernel of `LinearMap.spencerDelta2 K V` is `LinearMap.BilinMap.symmSubmodule K V K`. -/
theorem ker_spencerDelta2_eq_symmSubmodule :
    LinearMap.ker (spencerDelta2 K V) = LinearMap.BilinMap.symmSubmodule K V K := by
  ext B
  simp only [LinearMap.mem_ker, AlternatingMap.ext_iff, spencerDelta2_apply, zero_apply,
    LinearMap.BilinMap.mem_symmSubmodule_iff]
  refine ⟨fun h x y ↦ sub_eq_zero.mp (by simpa using h ![x, y]), fun h u ↦ ?_⟩
  rw [h (u 0) (u 1), sub_self]

/-- Exactness at `LinearMap.BilinForm K V` of the degree-2 Spencer sequence from
`LinearMap.BilinMap.symmSubmodule K V K` to `AlternatingMap K V K (Fin 2)`. -/
theorem exact_subtype_spencerDelta2 :
    Function.Exact (LinearMap.BilinMap.symmSubmodule K V K).subtype (spencerDelta2 K V) := by
  rw [LinearMap.exact_iff, ker_spencerDelta2_eq_symmSubmodule, Submodule.range_subtype]

end BilinFormCommRing

section BilinFormField

variable (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Over a characteristic-zero field, `spencerDelta2 K V` is surjective onto alternating 2-forms. -/
theorem spencerDelta2_surjective :
    Function.Surjective (spencerDelta2 K V) := by
  intro ω
  refine ⟨(1 / 2 : K) • ω.toMultilinearMap.toBilinMap, ?_⟩
  ext u; rw [spencerDelta2_apply]
  simp only [LinearMap.smul_apply, MultilinearMap.toBilinMap_apply,
    AlternatingMap.coe_multilinearMap, smul_eq_mul]
  rw [alternating_swap_fin2 ω (u 0) (u 1), alternating_fin2_eta u]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  field_simp; ring

variable {K V} in
/-- Under `LinearMap.BilinMap.symmProdAltEquivOfIsUnit` and `AlternatingMap.altBilinSubmoduleEquiv`,
the alternating component of `B : BilinForm K V` is `(1 / 2 : K) • spencerDelta2 K V B`. -/
theorem altBilinSubmoduleEquiv_symm_symmProdAltEquiv_snd (B : LinearMap.BilinForm K V) :
    (AlternatingMap.altBilinSubmoduleEquiv K V K).symm
        ((LinearMap.BilinMap.symmProdAltEquivOfIsUnit V K
          (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0))).symm B).2 =
      (1 / 2 : K) • spencerDelta2 K V B := by
  ext u
  rw [AlternatingMap.altBilinSubmoduleEquiv_symm_apply, LinearMap.IsAlt.toAlternatingMap_apply]
  rw [LinearMap.BilinMap.coe_symmProdAltEquivOfIsUnit_symm_apply_snd,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec, one_div]
  simp [spencerDelta2_apply]

end BilinFormField

end LinearMap

/-! ### 1b. Vector-valued degree-2 Spencer $\delta$-sequence -/

namespace MultilinearMap

section Degree2VectorValued

section CommRing

variable (K V W : Type*) [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {K V W} in
/-- Membership in `MultilinearMap.symmetricSubmodule K (Fin 2) V W` is characterized by
`M ![u, v] = M ![v, u]`. -/
theorem mem_symmetricSubmodule_finTwo_iff
    {M : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) W} :
    M ∈ symmetricSubmodule K (Fin 2) V W ↔ ∀ u v : V, M ![u, v] = M ![v, u] := by
  rw [mem_symmetricSubmodule, ← toBilinMap_mem_symmSubmodule_iff,
    LinearMap.BilinMap.mem_symmSubmodule_iff]
  simp only [MultilinearMap.toBilinMap_apply]

/-- The vector-valued degree-2 Spencer $\delta$-map sending `M : MultilinearMap K (Fin 2 → V) W`
to the alternating 2-map `u ↦ M ![u 0, u 1] - M ![u 1, u 0]`. -/
def spencerDelta2Vec :
    MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) W →ₗ[K] AlternatingMap K V W (Fin 2) where
  toFun M :=
    { toMultilinearMap := M - M.domDomCongr (Equiv.swap (0 : Fin 2) 1)
      map_eq_zero_of_eq' := fun u i j h hij ↦ by
        have h01 : u 0 = u 1 := by fin_cases i <;> fin_cases j <;> simp_all
        have hswap : (fun k : Fin 2 ↦ u (Equiv.swap (0 : Fin 2) 1 k)) = u := by
          funext k; fin_cases k <;> simp [h01]
        simp [MultilinearMap.domDomCongr_apply, hswap] }
  map_add' M₁ M₂ := by
    ext u; simp only [AlternatingMap.coe_mk, sub_apply, add_apply, domDomCongr_apply]; abel
  map_smul' c M := by ext u; simp [MultilinearMap.domDomCongr_apply, smul_sub]

/-- Definitional unfolding of `MultilinearMap.spencerDelta2Vec`. -/
theorem spencerDelta2Vec_def
    (M : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) W) (u : Fin 2 → V) :
    spencerDelta2Vec K V W M u = M u - M (fun i ↦ u (Equiv.swap (0 : Fin 2) 1 i)) := by rfl

variable {K V W} in
/-- Pointwise evaluation of `MultilinearMap.spencerDelta2Vec` on `![u, v]`. -/
@[simp, grind =] theorem spencerDelta2Vec_apply_vec
    (M : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) W) (u v : V) :
    spencerDelta2Vec K V W M ![u, v] = M ![u, v] - M ![v, u] := by
  rw [spencerDelta2Vec_def]; congr 2; funext i; fin_cases i <;> rfl

/-- The kernel of `MultilinearMap.spencerDelta2Vec K V W` equals
`symmetricSubmodule K (Fin 2) V W`. -/
theorem ker_spencerDelta2Vec_eq_symmetricSubmodule :
    LinearMap.ker (spencerDelta2Vec K V W) = symmetricSubmodule K (Fin 2) V W := by
  ext M
  simp only [LinearMap.mem_ker, AlternatingMap.ext_iff, zero_apply,
    mem_symmetricSubmodule_finTwo_iff]
  refine ⟨fun h u v ↦ sub_eq_zero.mp (by simpa using h ![u, v]), fun h u ↦ ?_⟩
  rw [← alternating_fin2_eta u, spencerDelta2Vec_apply_vec, h (u 0) (u 1), sub_self]

/-- Exactness at `MultilinearMap K (fun _ : Fin 2 ↦ V) W` of the vector-valued degree-2 Spencer
sequence from `symmetricSubmodule K (Fin 2) V W` to `AlternatingMap K V W (Fin 2)`. -/
theorem exact_subtype_spencerDelta2Vec :
    Function.Exact (symmetricSubmodule K (Fin 2) V W).subtype (spencerDelta2Vec K V W) := by
  rw [LinearMap.exact_iff, ker_spencerDelta2Vec_eq_symmetricSubmodule, Submodule.range_subtype]

end CommRing

section Field

variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- When `V` and `W` are finite-dimensional over `K`, `symmetricSubmodule K (Fin k) V W` is
`Module.Finite`. -/
theorem finite_symmetricSubmodule [FiniteDimensional K V] [FiniteDimensional K W] (k : ℕ) :
    Module.Finite K (symmetricSubmodule K (Fin k) V W) := by
  have : Module.Finite K (MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ V) W) :=
    finite_multilinearMap_fin k
  infer_instance

variable [CharZero K]

/-- Over a characteristic-zero field, `MultilinearMap.spencerDelta2Vec K V W` is surjective. -/
theorem spencerDelta2Vec_surjective : Function.Surjective (spencerDelta2Vec K V W) := by
  intro ω
  refine ⟨(1 / 2 : K) • ω.toMultilinearMap, ?_⟩
  ext u; rw [← alternating_fin2_eta u, spencerDelta2Vec_apply_vec]
  simp only [smul_apply, AlternatingMap.coe_multilinearMap]
  rw [alternating_swap_fin2 ω (u 0) (u 1), smul_neg, sub_neg_eq_add, ← two_smul K, smul_smul,
    one_div, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- The `K`-dimension of `MultilinearMap.symmetricSubmodule K (Fin 2) V W` is
`Nat.choose (finrank K V + 1) 2 * finrank K W`. -/
theorem finrank_symmetricSubmodule_finTwo [FiniteDimensional K V] [FiniteDimensional K W] :
    Module.finrank K (symmetricSubmodule K (Fin 2) V W) =
      Nat.choose (Module.finrank K V + 1) 2 * Module.finrank K W := by
  have : Module.Finite K (MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) W) :=
    finite_multilinearMap_fin 2
  have hrn := LinearMap.finrank_range_add_finrank_ker (spencerDelta2Vec K V W)
  rw [LinearMap.range_eq_top.mpr (spencerDelta2Vec_surjective K V W), finrank_top,
    ker_spencerDelta2Vec_eq_symmetricSubmodule, finrank_alternatingMap_fin 2,
    (bilinMapEquiv K V W).finrank_eq, Module.finrank_linearMap, Module.finrank_linearMap,
    ← mul_assoc] at hrn
  have hmul :
      (Nat.choose (Module.finrank K V) 2 + Nat.choose (Module.finrank K V + 1) 2) *
          Module.finrank K W =
        Module.finrank K V * Module.finrank K V * Module.finrank K W := by
    rw [nat_choose_two_add_choose_succ_two]
  linarith [add_mul (Nat.choose (Module.finrank K V) 2)
    (Nat.choose (Module.finrank K V + 1) 2) (Module.finrank K W)]

end Field

end Degree2VectorValued

end MultilinearMap

namespace LinearMap.BilinMap

section FinrankMap

variable (K V W : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- The `K`-dimension of `LinearMap.BilinMap.symmSubmodule K V W` is
`Nat.choose (finrank K V + 1) 2 * finrank K W`. -/
theorem finrank_symmSubmodule :
    Module.finrank K (symmSubmodule K V W) =
      Nat.choose (Module.finrank K V + 1) 2 * Module.finrank K W := by
  rw [← (MultilinearMap.symmBilinSubmoduleEquiv K V W).finrank_eq,
    MultilinearMap.finrank_symmetricSubmodule_finTwo]

end FinrankMap

section FinrankForm

variable (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Dimension decomposition of `LinearMap.BilinForm K V` into alternating and symmetric forms. -/
theorem finrank_bilinForm_eq_alt_add_symm :
    Module.finrank K (LinearMap.BilinForm K V) =
      Module.finrank K (AlternatingMap K V K (Fin 2)) +
        Module.finrank K (symmSubmodule K V K) := by
  have : Module.Finite K (AlternatingMap K V K (Fin 2)) := finite_alternatingMap_fin 2
  have h2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr two_ne_zero
  have heq := (symmProdAltEquivOfIsUnit V K h2).symm.trans
    ((LinearEquiv.refl K _).prodCongr (AlternatingMap.altBilinSubmoduleEquiv K V K).symm)
  change Module.finrank K (LinearMap.BilinMap K V K) = _
  rw [heq.finrank_eq, Module.finrank_prod, add_comm]

/-- Planar (`finrank K V = 2`) dimension decomposition `4 = 1 + 3` for `LinearMap.BilinForm K V`. -/
theorem finrank_bilinForm_spencer_of_finrank_eq_two (hV : Module.finrank K V = 2) :
    Module.finrank K (LinearMap.BilinForm K V) = 4 ∧
      Module.finrank K (AlternatingMap K V K (Fin 2)) = 1 ∧
      Module.finrank K (symmSubmodule K V K) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_self, hV]
  · rw [finrank_alternatingMap_fin 2, Module.finrank_self, hV]; decide
  · rw [finrank_symmSubmodule, Module.finrank_self, hV]; decide

end FinrankForm

end LinearMap.BilinMap

namespace MultilinearMap

/-! ### 2. Degree-3 vector-valued Spencer $\delta$-sequence and algebraic curvature space -/

section Degree3CommRing

variable (K V W : Type*) [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {K V W} in
/-- Membership characterization for `MultilinearMap.symmetricSubmodule K (Fin 3) V W` via the
adjacent transpositions `(0 1)` and `(1 2)`. -/
theorem mem_symmetricSubmodule_finThree_iff
    {M : MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W} :
    M ∈ symmetricSubmodule K (Fin 3) V W ↔
      ∀ u v w : V, M ![u, v, w] = M ![v, u, w] ∧ M ![u, v, w] = M ![u, w, v] := by
  rw [mem_symmetricSubmodule, isSymmetric_iff]
  constructor
  · intro h u v w
    have h01 : (![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1) = ![v, u, w] := by
      funext i; fin_cases i <;> rfl
    have h12 : (![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2) = ![u, w, v] := by
      funext i; fin_cases i <;> rfl
    exact ⟨(congrArg M h01.symm).trans (h (Equiv.swap 0 1) ![u, v, w]) |>.symm,
      (congrArg M h12.symm).trans (h (Equiv.swap 1 2) ![u, v, w]) |>.symm⟩
  · intro h σ v
    have hs01 : ∀ x : Fin 3 → V, M (x ∘ Equiv.swap (0 : Fin 3) 1) = M x := fun x ↦ by
      have hx : x = ![x 0, x 1, x 2] := (alternating_fin3_eta x).symm
      have hswap : (x ∘ Equiv.swap (0 : Fin 3) 1) = ![x 1, x 0, x 2] := by
        funext i; fin_cases i <;> rfl
      rw [hswap]; conv_rhs => rw [hx]
      exact (h (x 0) (x 1) (x 2)).1.symm
    have hs12 : ∀ x : Fin 3 → V, M (x ∘ Equiv.swap (1 : Fin 3) 2) = M x := fun x ↦ by
      have hx : x = ![x 0, x 1, x 2] := (alternating_fin3_eta x).symm
      have hswap : (x ∘ Equiv.swap (1 : Fin 3) 2) = ![x 0, x 2, x 1] := by
        funext i; fin_cases i <;> rfl
      rw [hswap]; conv_rhs => rw [hx]
      exact (h (x 0) (x 1) (x 2)).2.symm
    have hmul : ∀ (σ₁ σ₂ : Equiv.Perm (Fin 3)),
        (∀ x : Fin 3 → V, M (x ∘ σ₁) = M x) → (∀ x : Fin 3 → V, M (x ∘ σ₂) = M x) →
        ∀ x : Fin 3 → V, M (x ∘ ⇑(σ₁ * σ₂)) = M x := fun σ₁ σ₂ h₁ h₂ x ↦ by
      change M ((x ∘ σ₁) ∘ σ₂) = M x
      rw [h₂ (x ∘ σ₁), h₁ x]
    rcases perm_fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hs01 v
    · exact hs12 v
    · exact hmul (Equiv.swap 0 1) (Equiv.swap 1 2) hs01 hs12 v
    · exact hmul (Equiv.swap 1 2) (Equiv.swap 0 1) hs12 hs01 v
    · exact hmul (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 1)
        (hmul (Equiv.swap 0 1) (Equiv.swap 1 2) hs01 hs12) hs01 v

/-- The `K`-submodule of `W`-valued 3-multilinear maps symmetric in slots 1 and 2
($V^* \otimes S_2 V^* \otimes W$). -/
@[expose] def covSymTwoSubmodule :
    Submodule K (MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W) where
  carrier := { M | ∀ u v w : V, M ![u, v, w] = M ![u, w, v] }
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ u v w := by simp [h₁ u v w, h₂ u v w]
  smul_mem' c _ h u v w := by simp [h u v w]

/-- Definitional carrier identity for `MultilinearMap.covSymTwoSubmodule`. -/
theorem covSymTwoSubmodule_def :
    (covSymTwoSubmodule K V W : Set (MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W)) =
      { M | ∀ u v w : V, M ![u, v, w] = M ![u, w, v] } := by rfl

/-- The `K`-submodule of `W`-valued 3-multilinear maps alternating in slots 0 and 1
($\Lambda^2 V^* \otimes V^* \otimes W$). -/
@[expose] def skewTwoCovOneSubmodule :
    Submodule K (MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W) where
  carrier := { M | ∀ u w : V, M ![u, u, w] = 0 }
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ u w := by simp [h₁ u w, h₂ u w]
  smul_mem' c _ h u w := by simp [h u w]

/-- Definitional carrier identity for `MultilinearMap.skewTwoCovOneSubmodule`. -/
theorem skewTwoCovOneSubmodule_def :
    (skewTwoCovOneSubmodule K V W : Set (MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W)) =
      { M | ∀ u w : V, M ![u, u, w] = 0 } := by rfl

variable {K V W}

/-- Membership characterization for `MultilinearMap.covSymTwoSubmodule`. -/
@[simp, grind =] theorem mem_covSymTwoSubmodule_iff
    {M : MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W} :
    M ∈ covSymTwoSubmodule K V W ↔ ∀ u v w : V, M ![u, v, w] = M ![u, w, v] := Iff.rfl

/-- Membership characterization for `MultilinearMap.skewTwoCovOneSubmodule`. -/
@[simp, grind =] theorem mem_skewTwoCovOneSubmodule_iff
    {M : MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W} :
    M ∈ skewTwoCovOneSubmodule K V W ↔ ∀ u w : V, M ![u, u, w] = 0 := Iff.rfl

variable (K V W) in
/-- The degree-3 Spencer inclusion
$\delta_{3,1} : S_3 V^* \otimes W \to V^* \otimes S_2 V^* \otimes W$. -/
def spencerDelta31 : symmetricSubmodule K (Fin 3) V W →ₗ[K] covSymTwoSubmodule K V W where
  toFun C := ⟨C.val, fun u v w ↦ ((mem_symmetricSubmodule_finThree_iff.mp C.property) u v w).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `MultilinearMap.spencerDelta31`. -/
theorem spencerDelta31_def (C : symmetricSubmodule K (Fin 3) V W) :
    spencerDelta31 K V W C =
      ⟨C.val, fun u v w ↦ ((mem_symmetricSubmodule_finThree_iff.mp C.property) u v w).2⟩ := by rfl

/-- Underlying multilinear map of `MultilinearMap.spencerDelta31 K V W C`. -/
@[simp, grind =] theorem coe_spencerDelta31_apply (C : symmetricSubmodule K (Fin 3) V W) :
    (spencerDelta31 K V W C : MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W) = C.val := by rfl

variable (K V W) in
/-- The degree-3 Spencer map `spencerDelta31 K V W` is injective. -/
theorem spencerDelta31_injective : Function.Injective (spencerDelta31 K V W) := by
  intro C₁ C₂ h; apply Subtype.ext
  exact congrArg (fun x : covSymTwoSubmodule K V W ↦ x.val) h

/-- Every element of `skewTwoCovOneSubmodule K V W` is skew-symmetric in its first two arguments. -/
theorem skewTwoCovOneSubmodule_swap_apply (R : skewTwoCovOneSubmodule K V W) (u v w : V) :
    R.val ![v, u, w] = -R.val ![u, v, w] := by
  let B := R.val.curryRight.toBilinMap
  have hB : ∀ x y : V, B x y w = R.val ![x, y, w] := fun x y ↦ by
    rw [MultilinearMap.toBilinMap_apply, MultilinearMap.curryRight_apply, snoc_pair_eq_vec3]
  have hdiag : ∀ x : V, B x x w = 0 := fun x ↦ (hB x x).trans (R.property x w)
  have hsum : B (u + v) (u + v) w = 0 := hdiag (u + v)
  simp only [map_add, LinearMap.add_apply, hdiag u, hdiag v, zero_add, add_zero, hB] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

variable (K V W)

/-- The degree-3 Spencer $\delta$-map $\delta_{3,2} : V^* \otimes S_2 V^* \otimes W \to
\Lambda^2 V^* \otimes V^* \otimes W$ sending `A` to `![u, v, w] ↦ A ![u, v, w] - A ![v, u, w]`. -/
def spencerDelta32 : covSymTwoSubmodule K V W →ₗ[K] skewTwoCovOneSubmodule K V W where
  toFun A :=
    ⟨A.val - A.val.domDomCongr (Equiv.swap (0 : Fin 3) 1), fun u w ↦ by
      have hswap : (fun i : Fin 3 ↦ ![u, u, w] (Equiv.swap (0 : Fin 3) 1 i)) = ![u, u, w] := by
        funext i; fin_cases i <;> rfl
      simp [MultilinearMap.domDomCongr_apply, hswap]⟩
  map_add' A₁ A₂ := by
    ext u; simp only [Submodule.coe_add, sub_apply, add_apply, domDomCongr_apply]; abel
  map_smul' c A := by ext u; simp [MultilinearMap.domDomCongr_apply, smul_sub]

/-- Definitional unfolding of `MultilinearMap.spencerDelta32`. -/
theorem spencerDelta32_def (A : covSymTwoSubmodule K V W) (u : Fin 3 → V) :
    (spencerDelta32 K V W A).val u =
      A.val u - A.val (fun i ↦ u (Equiv.swap (0 : Fin 3) 1 i)) := by rfl

variable {K V W} in
/-- Pointwise evaluation of `MultilinearMap.spencerDelta32` on `![u, v, w]`. -/
@[simp, grind =] theorem spencerDelta32_apply_vec (A : covSymTwoSubmodule K V W) (u v w : V) :
    (spencerDelta32 K V W A).val ![u, v, w] = A.val ![u, v, w] - A.val ![v, u, w] := by
  rw [spencerDelta32_def]; congr 2; funext i; fin_cases i <;> rfl

/-- Exactness of the degree-3 Spencer complex at `covSymTwoSubmodule K V W`:
`range (spencerDelta31 K V W) = ker (spencerDelta32 K V W)`. -/
theorem range_spencerDelta31_eq_ker_spencerDelta32 :
    LinearMap.range (spencerDelta31 K V W) = LinearMap.ker (spencerDelta32 K V W) := by
  ext A; rw [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff, MultilinearMap.ext_iff]
  constructor
  · rintro ⟨C, hC⟩ m
    have hAC : A.val = C.val := congrArg Subtype.val hC.symm
    rw [ZeroMemClass.coe_zero, zero_apply, ← alternating_fin3_eta m, spencerDelta32_apply_vec,
      hAC, ((mem_symmetricSubmodule_finThree_iff.mp C.property) (m 0) (m 1) (m 2)).1, sub_self]
  · intro h
    refine ⟨⟨A.val, mem_symmetricSubmodule_finThree_iff.mpr fun u v w ↦
      ⟨sub_eq_zero.mp ?_, A.property u v w⟩⟩, rfl⟩
    simpa [spencerDelta32_apply_vec] using h ![u, v, w]

variable {K V W} in
/-- Alternating property of the first Bianchi cyclic sum on `skewTwoCovOneSubmodule K V W`. -/
theorem spencerDelta33_map_eq_zero_of_eq (R : skewTwoCovOneSubmodule K V W) (m : Fin 3 → V)
    (i j : Fin 3) (hm : m i = m j) (hij : i ≠ j) :
    (R.val + R.val.domDomCongr (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) +
      R.val.domDomCongr (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm) m = 0 := by
  let cyc : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
  set u := m 0; set v := m 1; set w := m 2
  have h0 : m = ![u, v, w] := (alternating_fin3_eta m).symm
  have h1 : (fun k : Fin 3 ↦ m (cyc k)) = ![v, w, u] := by funext k; fin_cases k <;> rfl
  have h2 : (fun k : Fin 3 ↦ m (cyc.symm k)) = ![w, u, v] := by funext k; fin_cases k <;> rfl
  change R.val m + R.val (fun k ↦ m (cyc k)) + R.val (fun k ↦ m (cyc.symm k)) = 0
  rw [h1, h2, h0]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have hEq : u = v :=
      hm; rw [hEq, R.property v w, skewTwoCovOneSubmodule_swap_apply R v w v]; abel
  · have hEq : u = w :=
      hm; rw [hEq, R.property w v, skewTwoCovOneSubmodule_swap_apply R w v w]; abel
  · have hEq : v = u :=
      hm; rw [hEq, R.property u w, skewTwoCovOneSubmodule_swap_apply R u w u]; abel
  · exact absurd rfl hij
  · have hEq : v = w :=
      hm; rw [hEq, R.property w u, skewTwoCovOneSubmodule_swap_apply R u w w]; abel
  · have hEq : w = u :=
      hm; rw [hEq, R.property u v, skewTwoCovOneSubmodule_swap_apply R u v u]; abel
  · have hEq : w = v :=
      hm; rw [hEq, R.property v u, skewTwoCovOneSubmodule_swap_apply R u v v]; abel
  · exact absurd rfl hij

/-- The degree-3 Spencer $\delta$-map $\delta_{3,3} : \Lambda^2 V^* \otimes V^* \otimes W \to
\Lambda^3 V^* \otimes W$ given by the first Bianchi cyclic sum
`R ![u, v, w] + R ![v, w, u] + R ![w, u, v]`. -/
def spencerDelta33 : skewTwoCovOneSubmodule K V W →ₗ[K] AlternatingMap K V W (Fin 3) where
  toFun R :=
    { toMultilinearMap :=
        R.val + R.val.domDomCongr (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) +
          R.val.domDomCongr (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm
      map_eq_zero_of_eq' := spencerDelta33_map_eq_zero_of_eq R }
  map_add' R₁ R₂ := by
    ext m; simp only [AlternatingMap.coe_mk, add_apply, Submodule.coe_add, domDomCongr_apply]; abel
  map_smul' c R := by ext m; simp [MultilinearMap.domDomCongr_apply, smul_add]

/-- Definitional unfolding of `MultilinearMap.spencerDelta33` on `![u, v, w]`. -/
theorem spencerDelta33_def (R : skewTwoCovOneSubmodule K V W) (u v w : V) :
    spencerDelta33 K V W R ![u, v, w] = R.val ![u, v, w] + R.val ![v, w, u] + R.val ![w, u, v] := by
  let cyc : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
  have h1 : (fun k : Fin 3 ↦ ![u, v, w] (cyc k)) = ![v, w, u] := by funext k; fin_cases k <;> rfl
  have h2 : (fun k : Fin 3 ↦ ![u, v, w] (cyc.symm k)) = ![w, u, v] := by
    funext k; fin_cases k <;> rfl
  change R.val ![u, v, w] + R.val (fun k ↦ ![u, v, w] (cyc k)) +
    R.val (fun k ↦ ![u, v, w] (cyc.symm k)) = _
  rw [h1, h2]

variable {K V W} in
/-- Pointwise evaluation of `MultilinearMap.spencerDelta33` on `![u, v, w]`. -/
@[simp, grind =] theorem spencerDelta33_apply_vec (R : skewTwoCovOneSubmodule K V W) (u v w : V) :
    spencerDelta33 K V W R ![u, v, w] = R.val ![u, v, w] + R.val ![v, w, u] + R.val ![w, u, v] :=
  spencerDelta33_def K V W R u v w

/-- The space of `W`-valued algebraic curvature tensors on `V`, `ker (spencerDelta33 K V W)`. -/
@[expose] def algCurvatureSubmodule : Submodule K (skewTwoCovOneSubmodule K V W) :=
  LinearMap.ker (spencerDelta33 K V W)

/-- Definitional unfolding of `MultilinearMap.algCurvatureSubmodule`. -/
theorem algCurvatureSubmodule_def :
    algCurvatureSubmodule K V W = LinearMap.ker (spencerDelta33 K V W) := by rfl

variable {K V W} in
/-- Membership in `MultilinearMap.algCurvatureSubmodule K V W`. -/
@[simp, grind =] theorem mem_algCurvatureSubmodule_iff {R : skewTwoCovOneSubmodule K V W} :
    R ∈ algCurvatureSubmodule K V W ↔ spencerDelta33 K V W R = 0 := Iff.rfl

variable {K V W} in
/-- Pointwise Bianchi identity characterization of `MultilinearMap.algCurvatureSubmodule`. -/
theorem mem_algCurvatureSubmodule_iff_forall {R : skewTwoCovOneSubmodule K V W} :
    R ∈ algCurvatureSubmodule K V W ↔
      ∀ u v w : V, R.val ![u, v, w] + R.val ![v, w, u] + R.val ![w, u, v] = 0 := by
  rw [mem_algCurvatureSubmodule_iff, AlternatingMap.ext_iff]
  refine ⟨fun h u v w ↦ by simpa using h ![u, v, w], fun h m ↦ ?_⟩
  rw [← alternating_fin3_eta m, spencerDelta33_apply_vec, zero_apply]; exact h (m 0) (m 1) (m 2)

/-- Canonical `K`-linear equivalence identifying `covSymTwoSubmodule K V W` with
`V →ₗ[K] symmetricSubmodule K (Fin 2) V W` by currying the first slot. -/
def covSymTwoEquivLinearSymTwo :
    covSymTwoSubmodule K V W ≃ₗ[K] (V →ₗ[K] symmetricSubmodule K (Fin 2) V W) where
  toFun A :=
    { toFun := fun u ↦ ⟨A.val.curryLeft u, mem_symmetricSubmodule_finTwo_iff.mpr
        fun v w ↦ by simpa using A.property u v w⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (A.val.curryLeft.map_add u₁ u₂)
      map_smul' := fun c u ↦ Subtype.ext (A.val.curryLeft.map_smul c u) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨LinearMap.uncurryLeft ((symmetricSubmodule K (Fin 2) V W).subtype.comp f),
    fun u v w ↦ by simpa using (mem_symmetricSubmodule_finTwo_iff.mp (f u).property) v w⟩
  left_inv A := Subtype.ext (MultilinearMap.uncurry_curryLeft A.val)
  right_inv f := by ext u m; rfl

variable {K V W} in
/-- Underlying 2-multilinear map of `covSymTwoEquivLinearSymTwo K V W A u`. -/
@[simp, grind =] theorem coe_covSymTwoEquivLinearSymTwo_apply
    (A : covSymTwoSubmodule K V W) (u : V) :
    ((covSymTwoEquivLinearSymTwo K V W A u : symmetricSubmodule K (Fin 2) V W) :
      MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ V) W) = A.val.curryLeft u := by rfl

/-- Canonical `K`-linear equivalence identifying `skewTwoCovOneSubmodule K V W` with
`AlternatingMap K V (V →ₗ[K] W) (Fin 2)` by currying the last slot. -/
def skewTwoCovOneEquivAltLinear :
    skewTwoCovOneSubmodule K V W ≃ₗ[K] AlternatingMap K V (V →ₗ[K] W) (Fin 2) where
  toFun R :=
    { toMultilinearMap := R.val.curryRight
      map_eq_zero_of_eq' := fun m i j hm hij ↦ by
        ext w
        have h01 : m 0 = m 1 := by fin_cases i <;> fin_cases j <;> simp_all
        have hm' : m = ![m 0, m 0] := by funext k; fin_cases k <;> simp [h01]
        have hs : Fin.snoc (α := fun _ : Fin 3 ↦ V) ![m 0, m 0] w = ![m 0, m 0, w] := by
          funext k; fin_cases k <;> rfl
        change (R.val.curryRight m) w = 0
        rw [MultilinearMap.curryRight_apply, hm', hs]; exact R.property (m 0) w }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Ω :=
    ⟨Ω.toMultilinearMap.uncurryRight, fun u w ↦ by
      have hinit : Fin.init ![u, u, w] = ![u, u] := by funext k; fin_cases k <;> rfl
      have h0 : Ω ![u, u] = 0 := Ω.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
      simp [MultilinearMap.uncurryRight_apply, hinit, h0]⟩
  left_inv R := Subtype.ext (MultilinearMap.uncurry_curryRight R.val)
  right_inv Ω := by
    ext m w
    change Ω.toMultilinearMap.uncurryRight (Fin.snoc (α := fun _ : Fin 3 ↦ V) m w) = Ω m w
    rw [MultilinearMap.uncurryRight_apply, Fin.snoc_last, Fin.init_snoc]; rfl

variable {K V W} in
/-- Pointwise evaluation of `skewTwoCovOneEquivAltLinear K V W`. -/
@[simp, grind =] theorem skewTwoCovOneEquivAltLinear_apply
    (R : skewTwoCovOneSubmodule K V W) (m : Fin 2 → V) :
    skewTwoCovOneEquivAltLinear K V W R m = R.val.curryRight m := by rfl

end Degree3CommRing

section Degree3Field

variable (K V W : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Exactness of the degree-3 Spencer complex at `skewTwoCovOneSubmodule K V W` over a
characteristic-zero field: `range (spencerDelta32 K V W) = ker (spencerDelta33 K V W)`. -/
theorem range_spencerDelta32_eq_ker_spencerDelta33 :
    LinearMap.range (spencerDelta32 K V W) = LinearMap.ker (spencerDelta33 K V W) := by
  ext R; rw [LinearMap.mem_range, ← algCurvatureSubmodule_def, mem_algCurvatureSubmodule_iff_forall]
  constructor
  · rintro ⟨A, rfl⟩ u v w
    simp only [spencerDelta32_apply_vec]; rw [A.property u v w, A.property v w u, A.property w u
        v]; abel
  · intro hBianchi
    let H : covSymTwoSubmodule K V W :=
      ⟨(1 / 3 : K) • (R.val + R.val.domDomCongr (Equiv.swap (1 : Fin 3) 2)), fun u v w ↦ by
        have h1 : (fun i : Fin 3 ↦ ![u, v, w] (Equiv.swap (1 : Fin 3) 2 i)) = ![u, w, v] := by
          funext i; fin_cases i <;> rfl
        have h2 : (fun i : Fin 3 ↦ ![u, w, v] (Equiv.swap (1 : Fin 3) 2 i)) = ![u, v, w] := by
          funext i; fin_cases i <;> rfl
        simp only [smul_apply, add_apply, domDomCongr_apply, h1, h2]; rw [add_comm]⟩
    refine ⟨H, Subtype.ext <| MultilinearMap.ext fun m ↦ ?_⟩
    rw [← alternating_fin3_eta m, spencerDelta32_apply_vec]
    set u := m 0; set v := m 1; set w := m 2
    have h1 : (fun i : Fin 3 ↦ ![u, v, w] (Equiv.swap (1 : Fin 3) 2 i)) = ![u, w, v] := by
      funext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 3 ↦ ![v, u, w] (Equiv.swap (1 : Fin 3) 2 i)) = ![v, w, u] := by
      funext i; fin_cases i <;> rfl
    change (1 / 3 : K) • (R.val ![u, v, w] + R.val (fun i ↦ ![u, v, w] (Equiv.swap 1 2 i))) -
      (1 / 3 : K) • (R.val ![v, u, w] + R.val (fun i ↦ ![v, u, w] (Equiv.swap 1 2 i))) =
          R.val ![u, v, w]
    rw [h1, h2, ← smul_sub, skewTwoCovOneSubmodule_swap_apply R w u v,
      skewTwoCovOneSubmodule_swap_apply R u v w]
    have hsum : (R.val ![u, v, w] + -R.val ![w, u, v]) - (-R.val ![u, v, w] + R.val ![v, w, u]) =
        (3 : K) • R.val ![u, v, w] - (R.val ![u, v, w] + R.val ![v, w, u] + R.val ![w, u, v]) := by
      rw [show (3 : K) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]; abel
    have h3 : (3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    rw [hsum, hBianchi u v w, sub_zero, smul_smul, one_div, inv_mul_cancel₀ h3, one_smul]

/-- Over a characteristic-zero field, `spencerDelta33 K V W` is surjective onto
`AlternatingMap K V W (Fin 3)`. -/
theorem spencerDelta33_surjective : Function.Surjective (spencerDelta33 K V W) := by
  intro ω
  refine ⟨(1 / 3 : K) • ⟨ω.toMultilinearMap, fun u w ↦
    ω.map_eq_zero_of_eq ![u, u, w] (i := 0) (j := 1) rfl (by decide)⟩, ?_⟩
  ext m; rw [← alternating_fin3_eta m, spencerDelta33_apply_vec]
  set u := m 0; set v := m 1; set w := m 2
  have hcyc1 : ω ![v, w, u] = ω ![u, v, w] := by
    have hs2 : (![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1) = ![v, u, w] := by
      funext i; fin_cases i <;> rfl
    have hs3 : (![v, u, w] ∘ Equiv.swap (1 : Fin 3) 2) = ![v, w, u] := by
      funext i; fin_cases i <;> rfl
    rw [← hs3, ω.map_swap ![v, u, w] (by decide), ← hs2, ω.map_swap ![u, v, w] (by decide), neg_neg]
  have hcyc2 : ω ![w, u, v] = ω ![u, v, w] := by
    have hs1 : (![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2) = ![u, w, v] := by
      funext i; fin_cases i <;> rfl
    have hs2 : (![u, w, v] ∘ Equiv.swap (0 : Fin 3) 1) = ![w, u, v] := by
      funext i; fin_cases i <;> rfl
    rw [← hs2, ω.map_swap ![u, w, v] (by decide), ← hs1, ω.map_swap ![u, v, w] (by decide), neg_neg]
  change (1 / 3 : K) • ω ![u, v, w] + (1 / 3 : K) • ω ![v, w, u] +
    (1 / 3 : K) • ω ![w, u, v] = ω ![u, v, w]
  have h3 : (3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [hcyc1, hcyc2, ← add_smul, ← add_smul]
  have h1 : (1 / 3 : K) + 1 / 3 + 1 / 3 = 1 := by field_simp; ring
  rw [h1, one_smul]

/-- Canonical `K`-linear equivalence identifying `LinearMap.range (spencerDelta32 K V W)` with
`algCurvatureSubmodule K V W`. -/
def algCurvatureEquivRangeDelta :
    LinearMap.range (spencerDelta32 K V W) ≃ₗ[K] algCurvatureSubmodule K V W :=
  LinearEquiv.ofEq (LinearMap.range (spencerDelta32 K V W)) (algCurvatureSubmodule K V W)
    (range_spencerDelta32_eq_ker_spencerDelta33 K V W)

/-- Definitional unfolding of `MultilinearMap.algCurvatureEquivRangeDelta`. -/
theorem algCurvatureEquivRangeDelta_def :
    algCurvatureEquivRangeDelta K V W =
      LinearEquiv.ofEq (LinearMap.range (spencerDelta32 K V W)) (algCurvatureSubmodule K V W)
        (range_spencerDelta32_eq_ker_spencerDelta33 K V W) := by rfl

variable {K V W} in
/-- Underlying curvature tensor of `algCurvatureEquivRangeDelta K V W x`. -/
@[simp, grind =] theorem coe_algCurvatureEquivRangeDelta_apply
    (x : LinearMap.range (spencerDelta32 K V W)) :
    (algCurvatureEquivRangeDelta K V W x : skewTwoCovOneSubmodule K V W) = x.val := by rfl

variable {K V W} in
/-- Underlying curvature tensor of `(algCurvatureEquivRangeDelta K V W).symm y`. -/
@[simp, grind =] theorem coe_algCurvatureEquivRangeDelta_symm_apply
    (y : algCurvatureSubmodule K V W) :
    ((algCurvatureEquivRangeDelta K V W).symm y : skewTwoCovOneSubmodule K V W) = y.val := by rfl

end Degree3Field

section Degree3Finrank

variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- When `finrank K V = 2`, `AlternatingMap K V W (Fin 3)` is a subsingleton. -/
theorem subsingleton_alternatingMap_fin_three_of_finrank_eq_two [FiniteDimensional K V]
    (hV : Module.finrank K V = 2) : Subsingleton (AlternatingMap K V W (Fin 3)) := by
  have hfin : Module.finrank K (⋀[K]^3 V) = 0 := by rw [exteriorPower.finrank_eq, hV]; decide
  have : Subsingleton (⋀[K]^3 V) := Module.finrank_zero_iff.mp hfin
  exact (exteriorPower.alternatingMapLinearEquiv (R := K) (M := V) (N := W) (n := 3)).subsingleton

/-- When `finrank K V = 2`, `algCurvatureSubmodule K V W = ⊤`. -/
theorem algCurvatureSubmodule_eq_top_of_finrank_eq_two [FiniteDimensional K V]
    (hV : Module.finrank K V = 2) : algCurvatureSubmodule K V W = ⊤ := by
  have : Subsingleton (AlternatingMap K V W (Fin 3)) :=
    subsingleton_alternatingMap_fin_three_of_finrank_eq_two K V W hV
  ext R; simp [Subsingleton.elim (spencerDelta33 K V W R) 0]

/-- When `V` and `W` are finite-dimensional over `K`, `skewTwoCovOneSubmodule K V W` is finite. -/
theorem finite_skewTwoCovOneSubmodule [FiniteDimensional K V] [FiniteDimensional K W] :
    Module.Finite K (skewTwoCovOneSubmodule K V W) := by
  have : Module.Finite K (MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W) :=
    finite_multilinearMap_fin 3
  infer_instance

/-- The `K`-dimension of `MultilinearMap.skewTwoCovOneSubmodule K V W`. -/
theorem finrank_skewTwoCovOneSubmodule [FiniteDimensional K V] :
    Module.finrank K (skewTwoCovOneSubmodule K V W) =
      Nat.choose (Module.finrank K V) 2 * Module.finrank K V * Module.finrank K W := by
  rw [(skewTwoCovOneEquivAltLinear K V W).finrank_eq, finrank_alternatingMap_fin 2,
    Module.finrank_linearMap, ← mul_assoc]

section CharZeroFinrank

variable [CharZero K] [FiniteDimensional K V] [FiniteDimensional K W]

/-- The `K`-dimension of `MultilinearMap.covSymTwoSubmodule K V W`. -/
theorem finrank_covSymTwoSubmodule :
    Module.finrank K (covSymTwoSubmodule K V W) =
      Module.finrank K V * Nat.choose (Module.finrank K V + 1) 2 * Module.finrank K W := by
  have : Module.Finite K (symmetricSubmodule K (Fin 2) V W) := finite_symmetricSubmodule K V W 2
  rw [(covSymTwoEquivLinearSymTwo K V W).finrank_eq, Module.finrank_linearMap,
    finrank_symmetricSubmodule_finTwo, ← mul_assoc]

/-- The `K`-dimension of `MultilinearMap.algCurvatureSubmodule K V W`. -/
theorem finrank_algCurvatureSubmodule :
    Module.finrank K (algCurvatureSubmodule K V W) =
      Module.finrank K V * Nat.choose (Module.finrank K V + 1) 2 * Module.finrank K W -
        Nat.choose (Module.finrank K V + 2) 3 * Module.finrank K W := by
  have : Module.Finite K (skewTwoCovOneSubmodule K V W) := finite_skewTwoCovOneSubmodule K V W
  have hrn := LinearMap.finrank_range_add_finrank_ker (spencerDelta33 K V W)
  rw [LinearMap.range_eq_top.mpr (spencerDelta33_surjective K V W), finrank_top,
    ← algCurvatureSubmodule_def, finrank_alternatingMap_fin 3,
    finrank_skewTwoCovOneSubmodule] at hrn
  set n := Module.finrank K V; set m := Module.finrank K W
  have he := congrArg (· * m) (nat_spencer_three_euler_identity n)
  simp only [add_mul] at he
  have hle : Nat.choose (n + 2) 3 * m ≤ n * Nat.choose (n + 1) 2 * m :=
    Nat.mul_le_mul_right m (nat_symThree_le_covSymTwo n)
  omega

/-- The `K`-dimension of `MultilinearMap.symmetricSubmodule K (Fin 3) V W`. -/
theorem finrank_symmetricSubmodule_finThree :
    Module.finrank K (symmetricSubmodule K (Fin 3) V W) =
      Nat.choose (Module.finrank K V + 2) 3 * Module.finrank K W := by
  have : Module.Finite K (MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) W) :=
    finite_multilinearMap_fin 3
  have hrn := LinearMap.finrank_range_add_finrank_ker (spencerDelta32 K V W)
  have hker : Module.finrank K (LinearMap.ker (spencerDelta32 K V W)) =
      Module.finrank K (symmetricSubmodule K (Fin 3) V W) := by
    rw [← range_spencerDelta31_eq_ker_spencerDelta32,
      LinearMap.finrank_range_of_inj (spencerDelta31_injective K V W)]
  have hran : Module.finrank K (LinearMap.range (spencerDelta32 K V W)) =
      Module.finrank K (algCurvatureSubmodule K V W) :=
    (algCurvatureEquivRangeDelta K V W).finrank_eq
  rw [hker, hran, finrank_algCurvatureSubmodule, finrank_covSymTwoSubmodule] at hrn
  have hle : Nat.choose (Module.finrank K V + 2) 3 * Module.finrank K W ≤
      Module.finrank K V * Nat.choose (Module.finrank K V + 1) 2 * Module.finrank K W :=
    Nat.mul_le_mul_right (Module.finrank K W) (nat_symThree_le_covSymTwo (Module.finrank K V))
  omega

/-- Classical dimension identity `3 * finrank K (algCurvatureSubmodule K V V) = n ^ 2 * (n ^ 2 - 1)`
for endomorphism-valued algebraic curvature tensors. -/
theorem three_mul_finrank_algCurvatureSubmodule_self :
    3 * Module.finrank K (algCurvatureSubmodule K V V) =
      Module.finrank K V ^ 2 * (Module.finrank K V ^ 2 - 1) := by
  rw [finrank_algCurvatureSubmodule]; exact nat_three_mul_curv_self (Module.finrank K V)

/-- When `finrank K V = 2` and `finrank K W = 2`, `algCurvatureSubmodule K V W` has
dimension `4`. -/
theorem finrank_algCurvatureSubmodule_of_finrank_eq_two
    (hV : Module.finrank K V = 2) (hW : Module.finrank K W = 2) :
    Module.finrank K (algCurvatureSubmodule K V W) = 4 := by
  rw [finrank_algCurvatureSubmodule, hV, hW]; decide

end CharZeroFinrank

end Degree3Finrank

/-! ### 3. Dimension-2 Ricci trace contraction equivalence -/

section RicciTrace

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- For a 3-multilinear map `M` on `V` and `u, v : V`, the endomorphism `w ↦ M ![w, v, u]`. -/
def ricciSlotEndo
    (M : MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) V) (u v : V) : V →ₗ[K] V where
  toFun w := M ![w, v, u]
  map_add' w₁ w₂ := M.cons_add ![v, u] w₁ w₂
  map_smul' c w := M.cons_smul ![v, u] c w

/-- Pointwise evaluation of `MultilinearMap.ricciSlotEndo`. -/
@[simp, grind =] theorem ricciSlotEndo_apply
    (M : MultilinearMap (RingHom.id K) (fun _ : Fin 3 ↦ V) V) (u v w : V) :
    ricciSlotEndo M u v w = M ![w, v, u] := by rfl

/-- The Ricci trace contraction `ricciTraceSwap : skewTwoCovOneSubmodule K V V →ₗ[K] BilinForm K V`
sending `R` to `(u, v) ↦ trace (w ↦ R.1 ![w, v, u])`. -/
noncomputable def ricciTraceSwap :
    skewTwoCovOneSubmodule K V V →ₗ[K] LinearMap.BilinForm K V where
  toFun R :=
    LinearMap.mk₂ K (fun u v ↦ LinearMap.trace K V (ricciSlotEndo R.val u v))
      (fun u₁ u₂ v ↦ by
        have h : ricciSlotEndo R.val (u₁ + u₂) v =
            ricciSlotEndo R.val u₁ v + ricciSlotEndo R.val u₂ v := by
          ext w; simpa [snoc_pair_eq_vec3] using R.val.snoc_add ![w, v] u₁ u₂
        rw [h, map_add])
      (fun c u v ↦ by
        have h : ricciSlotEndo R.val (c • u) v = c • ricciSlotEndo R.val u v := by
          ext w; simpa [snoc_pair_eq_vec3] using R.val.snoc_smul ![w, v] c u
        rw [h, map_smul, smul_eq_mul])
      (fun u v₁ v₂ ↦ by
        have h : ricciSlotEndo R.val u (v₁ + v₂) =
            ricciSlotEndo R.val u v₁ + ricciSlotEndo R.val u v₂ := by
          ext w; have hu := R.val.map_update_add ![w, v₁, u] 1 v₁ v₂
          rwa [update_vec3_one, update_vec3_one, update_vec3_one] at hu
        rw [h, map_add])
      (fun c u v ↦ by
        have h : ricciSlotEndo R.val u (c • v) = c • ricciSlotEndo R.val u v := by
          ext w; have hu := R.val.map_update_smul ![w, v, u] 1 c v
          rwa [update_vec3_one, update_vec3_one] at hu
        rw [h, map_smul, smul_eq_mul])
  map_add' R₁ R₂ := by
    ext u v
    have h : ricciSlotEndo (R₁.val + R₂.val) u v =
        ricciSlotEndo R₁.val u v + ricciSlotEndo R₂.val u v := by ext w; rfl
    simp only [LinearMap.add_apply, LinearMap.mk₂_apply]
    change LinearMap.trace K V (ricciSlotEndo (R₁.val + R₂.val) u v) = _; rw [h, map_add]
  map_smul' c R := by
    ext u v
    have h : ricciSlotEndo (c • R.val) u v = c • ricciSlotEndo R.val u v := by ext w; rfl
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, RingHom.id_apply]
    change LinearMap.trace K V (ricciSlotEndo (c • R.val) u v) = _; rw [h, map_smul]

/-- Definitional unfolding of `MultilinearMap.ricciTraceSwap`. -/
theorem ricciTraceSwap_def (R : skewTwoCovOneSubmodule K V V) (u v : V) :
    ricciTraceSwap R u v = LinearMap.trace K V (ricciSlotEndo R.val u v) := by rfl

/-- Pointwise evaluation of `MultilinearMap.ricciTraceSwap`. -/
@[simp, grind =] theorem ricciTraceSwap_apply (R : skewTwoCovOneSubmodule K V V) (u v : V) :
    ricciTraceSwap R u v = LinearMap.trace K V (ricciSlotEndo R.val u v) := by rfl

private lemma ricciTraceSwap_basis_expand (b : Module.Basis (Fin 2) K V)
    (R : skewTwoCovOneSubmodule K V V) (u v : V) :
    ricciTraceSwap R u v = b.repr (R.val ![b 0, v, u]) 0 + b.repr (R.val ![b 1, v, u]) 1 := by
  rw [ricciTraceSwap_apply, LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply]

/-- Evaluation of `ricciTraceSwap R` at `(b 0, b 0)` for `b : Module.Basis (Fin 2) K V`. -/
theorem ricciTraceSwap_basis_zero_zero (b : Module.Basis (Fin 2) K V)
    (R : skewTwoCovOneSubmodule K V V) :
    ricciTraceSwap R (b 0) (b 0) = b.repr (R.val ![b 1, b 0, b 0]) 1 := by
  simp [ricciTraceSwap_basis_expand b, R.property (b 0) (b 0)]

/-- Evaluation of `ricciTraceSwap R` at `(b 0, b 1)` for `b : Module.Basis (Fin 2) K V`. -/
theorem ricciTraceSwap_basis_zero_one (b : Module.Basis (Fin 2) K V)
    (R : skewTwoCovOneSubmodule K V V) :
    ricciTraceSwap R (b 0) (b 1) = b.repr (R.val ![b 0, b 1, b 0]) 0 := by
  simp [ricciTraceSwap_basis_expand b, R.property (b 1) (b 0)]

/-- Evaluation of `ricciTraceSwap R` at `(b 1, b 0)` for `b : Module.Basis (Fin 2) K V`. -/
theorem ricciTraceSwap_basis_one_zero (b : Module.Basis (Fin 2) K V)
    (R : skewTwoCovOneSubmodule K V V) :
    ricciTraceSwap R (b 1) (b 0) = b.repr (R.val ![b 1, b 0, b 1]) 1 := by
  simp [ricciTraceSwap_basis_expand b, R.property (b 0) (b 1)]

/-- Evaluation of `ricciTraceSwap R` at `(b 1, b 1)` for `b : Module.Basis (Fin 2) K V`. -/
theorem ricciTraceSwap_basis_one_one (b : Module.Basis (Fin 2) K V)
    (R : skewTwoCovOneSubmodule K V V) :
    ricciTraceSwap R (b 1) (b 1) = b.repr (R.val ![b 0, b 1, b 1]) 0 := by
  simp [ricciTraceSwap_basis_expand b, R.property (b 1) (b 1)]

end CommRing

section FieldDimTwo

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- When `finrank K V = 2`, the Ricci trace contraction `ricciTraceSwap` is injective. -/
theorem ricciTraceSwap_injective (hV : Module.finrank K V = 2) :
    Function.Injective (ricciTraceSwap (K := K) (V := V)) := by
  apply (LinearMap.ker_eq_bot (f := ricciTraceSwap (K := K) (V := V))).mp
  rw [Submodule.eq_bot_iff]; intro R hR; rw [LinearMap.mem_ker] at hR
  let b : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hV
  have h00 : b.repr (R.val ![b 1, b 0, b 0]) 1 = 0 := by
    rw [← ricciTraceSwap_basis_zero_zero b R, hR]; rfl
  have h01 : b.repr (R.val ![b 0, b 1, b 0]) 0 = 0 := by
    rw [← ricciTraceSwap_basis_zero_one b R, hR]; rfl
  have h10 : b.repr (R.val ![b 1, b 0, b 1]) 1 = 0 := by
    rw [← ricciTraceSwap_basis_one_zero b R, hR]; rfl
  have h11 : b.repr (R.val ![b 0, b 1, b 1]) 0 = 0 := by
    rw [← ricciTraceSwap_basis_one_one b R, hR]; rfl
  have hv0 : R.val ![b 0, b 1, b 0] = 0 := by
    apply b.repr.injective; ext k; rw [b.repr.map_zero, zero_apply]
    fin_cases k
    · exact h01
    · rw [skewTwoCovOneSubmodule_swap_apply R (b 0) (b 1) (b 0)] at h00
      simp only [map_neg, neg_apply, neg_eq_zero] at h00; exact h00
  have hv1 : R.val ![b 0, b 1, b 1] = 0 := by
    apply b.repr.injective; ext k; rw [b.repr.map_zero, zero_apply]
    fin_cases k
    · exact h11
    · rw [skewTwoCovOneSubmodule_swap_apply R (b 0) (b 1) (b 1)] at h10
      simp only [map_neg, neg_apply, neg_eq_zero] at h10; exact h10
  apply Subtype.ext
  refine Module.Basis.ext_multilinear (fun _ : Fin 3 ↦ b) fun idx ↦ ?_
  have hidx : (fun s : Fin 3 ↦ b (idx s)) = ![b (idx 0), b (idx 1), b (idx 2)] := by
    funext s; fin_cases s <;> rfl
  rw [hidx, ZeroMemClass.coe_zero, zero_apply]
  generalize idx 0 = i0, idx 1 = i1, idx 2 = i2
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> dsimp
  · exact R.property (b 0) (b 0)
  · exact R.property (b 0) (b 1)
  · exact hv0
  · exact hv1
  · rw [skewTwoCovOneSubmodule_swap_apply R (b 0) (b 1) (b 0), hv0, neg_zero]
  · rw [skewTwoCovOneSubmodule_swap_apply R (b 0) (b 1) (b 1), hv1, neg_zero]
  · exact R.property (b 1) (b 0)
  · exact R.property (b 1) (b 1)

/-- Equality of dimensions `finrank (skewTwoCovOneSubmodule K V V) = finrank (BilinForm K V)`
when `finrank K V = 2`. -/
theorem finrank_skewTwoCovOneSubmodule_eq_finrank_bilinForm (hV : Module.finrank K V = 2) :
    Module.finrank K (skewTwoCovOneSubmodule K V V) =
      Module.finrank K (LinearMap.BilinForm K V) := by
  rw [finrank_skewTwoCovOneSubmodule, Module.finrank_linearMap, Module.finrank_linearMap,
    Module.finrank_self, hV]; decide

/-- In dimension `finrank K V = 2`, `ricciTraceSwap` upgrades to a `K`-linear equivalence
`skewTwoCovOneSubmodule K V V ≃ₗ[K] LinearMap.BilinForm K V`. -/
noncomputable def skewTwoCovOneEquivBilinForm (hV : Module.finrank K V = 2) :
    skewTwoCovOneSubmodule K V V ≃ₗ[K] LinearMap.BilinForm K V :=
  let _ : Module.Finite K (skewTwoCovOneSubmodule K V V) := finite_skewTwoCovOneSubmodule K V V
  LinearMap.linearEquivOfInjective ricciTraceSwap (ricciTraceSwap_injective hV)
    (finrank_skewTwoCovOneSubmodule_eq_finrank_bilinForm hV)

/-- Definitional evaluation of `MultilinearMap.skewTwoCovOneEquivBilinForm` as `ricciTraceSwap`. -/
theorem skewTwoCovOneEquivBilinForm_def (hV : Module.finrank K V = 2)
    (R : skewTwoCovOneSubmodule K V V) :
    skewTwoCovOneEquivBilinForm hV R = ricciTraceSwap R := by rfl

/-- Pointwise evaluation of `MultilinearMap.skewTwoCovOneEquivBilinForm`. -/
@[simp, grind =] theorem skewTwoCovOneEquivBilinForm_apply (hV : Module.finrank K V = 2)
    (R : skewTwoCovOneSubmodule K V V) :
    skewTwoCovOneEquivBilinForm hV R = ricciTraceSwap R := by rfl

/-- In dimension `finrank K V = 2` over a characteristic-zero field, composing the planar Ricci
trace equivalence with `LinearMap.BilinMap.symmProdAltEquivOfIsUnit` and
`AlternatingMap.altBilinSubmoduleEquiv` decomposes `skewTwoCovOneSubmodule K V V` into
alternating 2-forms and symmetric bilinear forms. -/
noncomputable def skewTwoCovOneSpencerDecompEquiv [CharZero K] (hV : Module.finrank K V = 2) :
    skewTwoCovOneSubmodule K V V ≃ₗ[K]
      AlternatingMap K V K (Fin 2) × LinearMap.BilinMap.symmSubmodule K V K :=
  (skewTwoCovOneEquivBilinForm hV).trans
    ((LinearMap.BilinMap.symmProdAltEquivOfIsUnit V K
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0))).symm.trans
      ((LinearEquiv.prodComm K _ _).trans
        (LinearEquiv.prodCongr (AlternatingMap.altBilinSubmoduleEquiv K V K).symm
          (LinearEquiv.refl K _))))

/-- Definitional unfolding of `MultilinearMap.skewTwoCovOneSpencerDecompEquiv`. -/
theorem skewTwoCovOneSpencerDecompEquiv_def [CharZero K] (hV : Module.finrank K V = 2)
    (R : skewTwoCovOneSubmodule K V V) :
    skewTwoCovOneSpencerDecompEquiv hV R =
      ((1 / 2 : K) • LinearMap.spencerDelta2 K V (ricciTraceSwap R),
        ⟨(1 / 2 : K) • (ricciTraceSwap R + (ricciTraceSwap R).flip),
          LinearMap.BilinMap.mem_symmSubmodule_iff.mpr fun u v ↦ by simp [add_comm]⟩) := by
  let h2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr two_ne_zero
  apply Prod.ext
  · exact LinearMap.altBilinSubmoduleEquiv_symm_symmProdAltEquiv_snd (ricciTraceSwap R)
  · apply Subtype.ext
    change (((LinearMap.BilinMap.symmProdAltEquivOfIsUnit V K h2).symm
      (ricciTraceSwap R)).1 : LinearMap.BilinForm K V) = _
    rw [LinearMap.BilinMap.coe_symmProdAltEquivOfIsUnit_symm_apply_fst,
      Units.val_inv_eq_inv_val, IsUnit.unit_spec, ← one_div]
    rfl

/-- First component of `MultilinearMap.skewTwoCovOneSpencerDecompEquiv hV R`. -/
@[simp, grind =] theorem skewTwoCovOneSpencerDecompEquiv_fst [CharZero K]
    (hV : Module.finrank K V = 2) (R : skewTwoCovOneSubmodule K V V) :
    (skewTwoCovOneSpencerDecompEquiv hV R).1 =
      (1 / 2 : K) • LinearMap.spencerDelta2 K V (ricciTraceSwap R) :=
  congrArg Prod.fst (skewTwoCovOneSpencerDecompEquiv_def hV R)

/-- Second component of `MultilinearMap.skewTwoCovOneSpencerDecompEquiv hV R` coerced to
`LinearMap.BilinForm K V`. -/
@[simp, grind =] theorem coe_skewTwoCovOneSpencerDecompEquiv_snd [CharZero K]
    (hV : Module.finrank K V = 2) (R : skewTwoCovOneSubmodule K V V) :
    ((skewTwoCovOneSpencerDecompEquiv hV R).2 : LinearMap.BilinForm K V) =
      (1 / 2 : K) • (ricciTraceSwap R + (ricciTraceSwap R).flip) :=
  congrArg Subtype.val (congrArg Prod.snd (skewTwoCovOneSpencerDecompEquiv_def hV R))

/-- Evaluation of `ricciTraceSwap ((MultilinearMap.skewTwoCovOneSpencerDecompEquiv hV).symm p)`. -/
@[simp, grind =] theorem ricciTraceSwap_skewTwoCovOneSpencerDecompEquiv_symm [CharZero K]
    (hV : Module.finrank K V = 2)
    (p : AlternatingMap K V K (Fin 2) × LinearMap.BilinMap.symmSubmodule K V K) :
    ricciTraceSwap ((skewTwoCovOneSpencerDecompEquiv hV).symm p) =
      p.1.toMultilinearMap.toBilinMap + p.2.val := by
  have hmem : (1 / 2 : K) • LinearMap.spencerDelta2 K V
      (p.1.toMultilinearMap.toBilinMap + p.2.val) = p.1 := by
    ext m
    simp only [smul_apply, LinearMap.spencerDelta2_apply, LinearMap.add_apply,
      MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap, smul_eq_mul]
    rw [LinearMap.BilinMap.mem_symmSubmodule_iff.mp p.2.property (m 0) (m 1),
      alternating_swap_fin2 p.1 (m 0) (m 1), alternating_fin2_eta m]
    field_simp [two_ne_zero]
    ring
  let R₀ := (skewTwoCovOneEquivBilinForm hV).symm (p.1.toMultilinearMap.toBilinMap + p.2.val)
  have hR₀ : ricciTraceSwap R₀ = p.1.toMultilinearMap.toBilinMap + p.2.val :=
    (skewTwoCovOneEquivBilinForm hV).apply_symm_apply _
  have hdec : skewTwoCovOneSpencerDecompEquiv hV R₀ = p := by
    rw [skewTwoCovOneSpencerDecompEquiv_def]
    apply Prod.ext
    · dsimp only; rw [hR₀, hmem]
    · apply Subtype.ext; ext x y
      change (((1 / 2 : K) • (ricciTraceSwap R₀ + (ricciTraceSwap R₀).flip)) x) y = p.2.val x y
      rw [hR₀]
      simp only [LinearMap.smul_apply, LinearMap.BilinForm.flip_apply, LinearMap.add_apply,
        MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap, smul_eq_mul]
      rw [LinearMap.BilinMap.mem_symmSubmodule_iff.mp p.2.property y x,
        alternating_swap_fin2 p.1 x y]
      field_simp [two_ne_zero]; ring
  have heq : (skewTwoCovOneSpencerDecompEquiv hV).symm p = R₀ :=
    (skewTwoCovOneSpencerDecompEquiv hV).symm_apply_eq.mpr hdec.symm
  rw [heq, hR₀]

/-- Pointwise evaluation of `(MultilinearMap.skewTwoCovOneSpencerDecompEquiv hV).symm`. -/
theorem skewTwoCovOneSpencerDecompEquiv_symm_apply [CharZero K]
    (hV : Module.finrank K V = 2)
    (p : AlternatingMap K V K (Fin 2) × LinearMap.BilinMap.symmSubmodule K V K) (u v : V) :
    ricciTraceSwap ((skewTwoCovOneSpencerDecompEquiv hV).symm p) u v =
      p.1 ![u, v] + p.2.val u v := by
  simp [ricciTraceSwap_skewTwoCovOneSpencerDecompEquiv_symm]

end FieldDimTwo

end RicciTrace

end MultilinearMap
