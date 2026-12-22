module

public import PaperLib.Algebra.Order.RealNullstellensatz

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Archimedean Quadratic Modules and Wörmann, Schmüdgen, and Putinar Positivstellensätze

This module develops Archimedean quadratic modules on `MvPolynomial σ ℝ`, Wörmann's geometric
compactness theorem characterizing Archimedean finitely generated preorderings, Schmüdgen's
Positivstellensatz on compact basic closed semialgebraic sets, Putinar's Positivstellensatz for
Archimedean quadratic modules, and the bivariate Jacobi–Prestel compact non-Archimedean quadratic
module counterexample.

## Main declarations

- `AddSubmonoid.IsArchimedeanQuadraticModule`,
  `AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq`,
  `AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq`,
  `AddSubmonoid.IsArchimedeanQuadraticModule.isCompact_basicClosedSet`: Archimedean quadratic
  modules, coordinate-square and sphere-bound characterizations, and compactness of basic closed
  semialgebraic loci.
- `MvPolynomial.isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure`,
  `MvPolynomial.mem_preorderingClosure_of_isCompact_of_forall_eval_pos`,
  `MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule`,
  `MvPolynomial.isArchimedeanQuadraticModule_iff_isCompact_and_putinar`: Wörmann's compactness
  theorem, Schmüdgen's Positivstellensatz, Putinar's Positivstellensatz, and the
  compactness–Putinar characterization of Archimedean quadratic modules.
- `MvPolynomial.hyperbolaSectorSet`,
  `MvPolynomial.nat_sub_X_notMem_quadraticModuleClosure_hyperbolaSectorSet`,
  `MvPolynomial.isCompact_and_not_isArchimedeanQuadraticModule_hyperbolaSectorSet`: the bivariate
  Jacobi–Prestel hyperbola-sector generator set cutting out a nonempty compact semialgebraic locus
  whose generated quadratic module is not Archimedean and omits strictly positive linear
  polynomials.
-/

@[expose] public section

open MvPolynomial Set
open scoped Matrix

namespace AddSubmonoid

section ArchimedeanQuadraticModule

variable {σ : Type*}

/-- An additive submonoid `M` of `MvPolynomial σ ℝ` is an *Archimedean quadratic module* if `M` is
a quadratic module and every polynomial `f : MvPolynomial σ ℝ` is bounded above in `M` by some
natural number `(k : MvPolynomial σ ℝ) - f ∈ M`. -/
def IsArchimedeanQuadraticModule (M : AddSubmonoid (MvPolynomial σ ℝ)) : Prop :=
  M.IsQuadraticModule ∧ ∀ f : MvPolynomial σ ℝ, ∃ k : ℕ, (k : MvPolynomial σ ℝ) - f ∈ M

/-- Explicit definitional formula for `AddSubmonoid.IsArchimedeanQuadraticModule`. -/
theorem isArchimedeanQuadraticModule_def (M : AddSubmonoid (MvPolynomial σ ℝ)) :
    M.IsArchimedeanQuadraticModule =
      (M.IsQuadraticModule ∧ ∀ f : MvPolynomial σ ℝ, ∃ k : ℕ, (k : MvPolynomial σ ℝ) - f ∈ M) := rfl

/-- Characterization of `AddSubmonoid.IsArchimedeanQuadraticModule`. -/
@[simp, grind =] theorem isArchimedeanQuadraticModule_iff
    {M : AddSubmonoid (MvPolynomial σ ℝ)} :
    M.IsArchimedeanQuadraticModule ↔
      M.IsQuadraticModule ∧ ∀ f : MvPolynomial σ ℝ, ∃ k : ℕ, (k : MvPolynomial σ ℝ) - f ∈ M :=
  Iff.rfl

private lemma C_mem_of_isQuadraticModule {M : AddSubmonoid (MvPolynomial σ ℝ)}
    (hM : M.IsQuadraticModule) {r : ℝ} (hr : 0 ≤ r) : C r ∈ M :=
  (show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 by rw [← map_pow, Real.sq_sqrt hr]) ▸
    hM.sq_mem _

private lemma C_mul_mem_of_isQuadraticModule {M : AddSubmonoid (MvPolynomial σ ℝ)}
    (hM : M.IsQuadraticModule) {r : ℝ} (hr : 0 ≤ r) {x : MvPolynomial σ ℝ} (hx : x ∈ M) :
    C r * x ∈ M :=
  (show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 by rw [← map_pow, Real.sq_sqrt hr]) ▸
    hM.sq_mul_mem _ hx

private def archBoundedSubring {M : AddSubmonoid (MvPolynomial σ ℝ)}
    (hM : M.IsQuadraticModule) : Subring (MvPolynomial σ ℝ) where
  carrier := {f | ∃ k : ℕ, (k : MvPolynomial σ ℝ) - f ∈ M ∧ (k : MvPolynomial σ ℝ) + f ∈ M}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simpa [one_add_one_eq_two] using hM.natCast_mem 2⟩
  add_mem' := fun {f g} ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ ↦ ⟨k₁ + k₂,
    (show ((k₁ + k₂ : ℕ) : MvPolynomial σ ℝ) - (f + g) =
      ((k₁ : MvPolynomial σ ℝ) - f) + ((k₂ : MvPolynomial σ ℝ) - g) by push_cast; ring) ▸
      M.add_mem h1 h3,
    (show ((k₁ + k₂ : ℕ) : MvPolynomial σ ℝ) + (f + g) =
      ((k₁ : MvPolynomial σ ℝ) + f) + ((k₂ : MvPolynomial σ ℝ) + g) by push_cast; ring) ▸
      M.add_mem h2 h4⟩
  neg_mem' := fun {_} ⟨k, h1, h2⟩ ↦
    ⟨k, by simpa [sub_neg_eq_add] using h2, by simpa [← sub_eq_add_neg] using h1⟩
  mul_mem' := by
    have hsq {p : MvPolynomial σ ℝ}
        (hp : ∃ k : ℕ, (k : MvPolynomial σ ℝ) - p ∈ M ∧ (k : MvPolynomial σ ℝ) + p ∈ M) :
        ∃ k : ℕ, (k : MvPolynomial σ ℝ) - p ^ 2 ∈ M ∧ (k : MvPolynomial σ ℝ) + p ^ 2 ∈ M := by
      obtain ⟨N, hp₁, hp₂⟩ := hp
      have h1 : ((N + 1 : ℕ) : MvPolynomial σ ℝ) - p ∈ M :=
        (show ((N + 1 : ℕ) : MvPolynomial σ ℝ) - p =
          ((N : MvPolynomial σ ℝ) - p) + 1 by push_cast; ring) ▸ M.add_mem hp₁ hM.one_mem
      have h2 : ((N + 1 : ℕ) : MvPolynomial σ ℝ) + p ∈ M :=
        (show ((N + 1 : ℕ) : MvPolynomial σ ℝ) + p =
          ((N : MvPolynomial σ ℝ) + p) + 1 by push_cast; ring) ▸ M.add_mem hp₂ hM.one_mem
      refine ⟨2 * (N + 1) ^ 3, ?_, M.add_mem (hM.natCast_mem _) (hM.sq_mem p)⟩
      exact (show ((2 * (N + 1) ^ 3 : ℕ) : MvPolynomial σ ℝ) - p ^ 2 =
          ((((N + 1 : ℕ) : MvPolynomial σ ℝ) - p) ^ 2 * (((N + 1 : ℕ) : MvPolynomial σ ℝ) + p) +
            (((N + 1 : ℕ) : MvPolynomial σ ℝ) + p) ^ 2 *
              (((N + 1 : ℕ) : MvPolynomial σ ℝ) - p)) +
            C (2 * (N : ℝ) + 1) * p ^ 2 by
        rw [map_add, map_mul, map_ofNat, map_natCast, map_one]; push_cast; ring) ▸
        M.add_mem (M.add_mem (hM.sq_mul_mem _ h2) (hM.sq_mul_mem _ h1))
          (C_mul_mem_of_isQuadraticModule hM (by positivity) (hM.sq_mem p))
    intro f g ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩
    obtain ⟨ks, hss, hsa⟩ := hsq (p := f + g) ⟨k₁ + k₂,
      (show ((k₁ + k₂ : ℕ) : MvPolynomial σ ℝ) - (f + g) =
        ((k₁ : MvPolynomial σ ℝ) - f) + ((k₂ : MvPolynomial σ ℝ) - g) by push_cast; ring) ▸
        M.add_mem h1 h3,
      (show ((k₁ + k₂ : ℕ) : MvPolynomial σ ℝ) + (f + g) =
        ((k₁ : MvPolynomial σ ℝ) + f) + ((k₂ : MvPolynomial σ ℝ) + g) by push_cast; ring) ▸
        M.add_mem h2 h4⟩
    obtain ⟨kd, hds, hda⟩ := hsq (p := f - g) ⟨k₁ + k₂,
      (show ((k₁ + k₂ : ℕ) : MvPolynomial σ ℝ) - (f - g) =
        ((k₁ : MvPolynomial σ ℝ) - f) + ((k₂ : MvPolynomial σ ℝ) + g) by push_cast; ring) ▸
        M.add_mem h1 h4,
      (show ((k₁ + k₂ : ℕ) : MvPolynomial σ ℝ) + (f - g) =
        ((k₁ : MvPolynomial σ ℝ) + f) + ((k₂ : MvPolynomial σ ℝ) - g) by push_cast; ring) ▸
        M.add_mem h2 h3⟩
    have hc4 : C (4⁻¹ : ℝ) * 4 = (1 : MvPolynomial σ ℝ) := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    have hfg : f * g = C (4⁻¹ : ℝ) * (4 * (f * g)) := by
      calc f * g = C (4⁻¹ : ℝ) * 4 * (f * g) := by rw [hc4, one_mul]
        _ = C (4⁻¹ : ℝ) * (4 * (f * g)) := by ring
    have hrem : ((ks + kd : ℕ) : MvPolynomial σ ℝ) =
        C (4⁻¹ : ℝ) * ((ks : MvPolynomial σ ℝ) + (kd : MvPolynomial σ ℝ)) +
          C (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) := by
      rw [← map_natCast C (ks + kd), ← map_natCast C ks, ← map_natCast C kd, ← map_add,
        ← map_mul, ← map_add]
      congr 1; push_cast; ring
    have hrem_mem : C (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) ∈ M :=
      C_mem_of_isQuadraticModule hM (by positivity)
    exact ⟨ks + kd,
      (show ((ks + kd : ℕ) : MvPolynomial σ ℝ) - f * g = C (4⁻¹ : ℝ) *
          (((ks : MvPolynomial σ ℝ) - (f + g) ^ 2) + ((kd : MvPolynomial σ ℝ) + (f - g) ^ 2)) +
          C (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) by rw [hrem, hfg]; ring) ▸
        M.add_mem (C_mul_mem_of_isQuadraticModule hM (by positivity) (M.add_mem hss hda)) hrem_mem,
      (show ((ks + kd : ℕ) : MvPolynomial σ ℝ) + f * g = C (4⁻¹ : ℝ) *
          (((ks : MvPolynomial σ ℝ) + (f + g) ^ 2) + ((kd : MvPolynomial σ ℝ) - (f - g) ^ 2)) +
          C (3 * 4⁻¹ * ((ks : ℝ) + (kd : ℝ))) by rw [hrem, hfg]; ring) ▸
        M.add_mem (C_mul_mem_of_isQuadraticModule hM (by positivity) (M.add_mem hsa hds)) hrem_mem⟩

/-- A quadratic module `M` on `MvPolynomial σ ℝ` is Archimedean if and only if each coordinate
square `X i ^ 2` is bounded above in `M` by some natural number. -/
theorem isArchimedeanQuadraticModule_iff_forall_X_sq {M : AddSubmonoid (MvPolynomial σ ℝ)} :
    M.IsArchimedeanQuadraticModule ↔
      M.IsQuadraticModule ∧ ∀ i : σ, ∃ N : ℕ, (N : MvPolynomial σ ℝ) - X i ^ 2 ∈ M := by
  refine ⟨fun ⟨hM, hall⟩ ↦ ⟨hM, fun i ↦ hall (X i ^ 2)⟩, fun ⟨hM, hX⟩ ↦ ⟨hM, fun f ↦ ?_⟩⟩
  let B := archBoundedSubring hM
  have hC_mem : ∀ r : ℝ, C r ∈ B := fun r ↦ ⟨⌈|r|⌉₊,
    (show (⌈|r|⌉₊ : MvPolynomial σ ℝ) - C r = C ((⌈|r|⌉₊ : ℝ) - r) by rw [map_sub, map_natCast]) ▸
      C_mem_of_isQuadraticModule hM (by linarith [Nat.le_ceil |r|, le_abs_self r]),
    (show (⌈|r|⌉₊ : MvPolynomial σ ℝ) + C r = C ((⌈|r|⌉₊ : ℝ) + r) by rw [map_add, map_natCast]) ▸
      C_mem_of_isQuadraticModule hM (by linarith [Nat.le_ceil |r|, neg_le_abs r])⟩
  have hX_mem : ∀ i : σ, X i ∈ B := fun i ↦ by
    obtain ⟨N, hN⟩ := hX i
    have hhalf : (X i : MvPolynomial σ ℝ) = C (2⁻¹ : ℝ) * (2 * X i) := by
      rw [← mul_assoc, ← map_ofNat C 2, ← map_mul]; norm_num
    exact hhalf ▸ B.mul_mem (hC_mem _) ⟨N + 1,
      (show ((N + 1 : ℕ) : MvPolynomial σ ℝ) - 2 * X i =
        ((N : MvPolynomial σ ℝ) - X i ^ 2) + (X i - 1) ^ 2 by push_cast; ring) ▸
        M.add_mem hN (hM.sq_mem (X i - 1)),
      (show ((N + 1 : ℕ) : MvPolynomial σ ℝ) + 2 * X i =
        ((N : MvPolynomial σ ℝ) - X i ^ 2) + (X i + 1) ^ 2 by push_cast; ring) ▸
        M.add_mem hN (hM.sq_mem (X i + 1))⟩
  have hfB : f ∈ B := by
    induction f using MvPolynomial.induction_on with
    | C r => exact hC_mem r
    | add _ _ ihp ihq => exact B.add_mem ihp ihq
    | mul_X _ i ihp => exact B.mul_mem ihp (hX_mem i)
  exact ⟨hfB.choose, hfB.choose_spec.1⟩

/-- Over a finite variable set `[Fintype σ]`, a quadratic module `M` on `MvPolynomial σ ℝ` is
Archimedean if and only if `(N : MvPolynomial σ ℝ) - ∑ i : σ, X i ^ 2 ∈ M` for some `N : ℕ`. -/
theorem isArchimedeanQuadraticModule_iff_sum_X_sq [Fintype σ]
    {M : AddSubmonoid (MvPolynomial σ ℝ)} :
    M.IsArchimedeanQuadraticModule ↔
      M.IsQuadraticModule ∧ ∃ N : ℕ, (N : MvPolynomial σ ℝ) - ∑ i : σ, X i ^ 2 ∈ M := by
  refine ⟨fun ⟨hM, hall⟩ ↦ ⟨hM, hall _⟩, fun ⟨hM, N, hN⟩ ↦
    isArchimedeanQuadraticModule_iff_forall_X_sq.mpr ⟨hM, fun j ↦ ⟨N, ?_⟩⟩⟩
  classical
  exact (show (N : MvPolynomial σ ℝ) - X j ^ 2 =
      ((N : MvPolynomial σ ℝ) - ∑ i : σ, X i ^ 2) + ∑ i ∈ Finset.univ.erase j, X i ^ 2 by
    rw [← Finset.add_sum_erase Finset.univ (fun i : σ ↦ (X i : MvPolynomial σ ℝ) ^ 2)
      (Finset.mem_univ j)]; ring) ▸ M.add_mem hN (hM.mem_of_isSumSq (IsSumSq.sum_sq _ _))

/-- Non-vacuity witness: `⊤` is an Archimedean quadratic module on `MvPolynomial σ ℝ`. -/
theorem isArchimedeanQuadraticModule_top :
    (⊤ : AddSubmonoid (MvPolynomial σ ℝ)).IsArchimedeanQuadraticModule :=
  ⟨isQuadraticModule_top, fun _ ↦ ⟨0, trivial⟩⟩

/-- Proper non-vacuity witness: the unit-interval quadratic module generated by `1 - X 0 ^ 2` in
`MvPolynomial (Fin 1) ℝ` is Archimedean and does not contain `-1`. -/
theorem isArchimedeanQuadraticModule_quadraticModuleClosure_one_sub_sq :
    (AddSubmonoid.quadraticModuleClosure
      {(1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2}).IsArchimedeanQuadraticModule ∧
      (-1 : MvPolynomial (Fin 1) ℝ) ∉
        AddSubmonoid.quadraticModuleClosure {(1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2} := by
  refine ⟨isArchimedeanQuadraticModule_iff_forall_X_sq.mpr
    ⟨isQuadraticModule_quadraticModuleClosure _, fun i ↦ ⟨1, ?_⟩⟩, fun hmem ↦ ?_⟩
  · fin_cases i
    exact subset_quadraticModuleClosure _ (by simp)
  · have h0 : (0 : Fin 1 → ℝ) ∈ basicClosedSet
        (AddSubmonoid.quadraticModuleClosure {(1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2} :
          Set (MvPolynomial (Fin 1) ℝ)) := by
      rw [basicClosedSet_quadraticModuleClosure]
      simp
    have hge := h0 (-1) hmem
    simp at hge
    linarith

/-- Non-tautology witness: on a nonempty variable set `σ`, `AddSubmonoid.sumSq (MvPolynomial σ ℝ)`
is not Archimedean. -/
theorem not_isArchimedeanQuadraticModule_sumSq [Nonempty σ] :
    ¬ (AddSubmonoid.sumSq (MvPolynomial σ ℝ)).IsArchimedeanQuadraticModule := by
  obtain ⟨i₀⟩ := ‹Nonempty σ›; rintro ⟨-, hall⟩; obtain ⟨N, hN⟩ := hall (X i₀)
  have hge := MvPolynomial.isSumSq_eval_nonneg (AddSubmonoid.mem_sumSq.mp hN) (fun _ ↦ (N : ℝ) + 1)
  simp only [map_sub, map_natCast, eval_X] at hge; linarith

/-- For every Archimedean quadratic module `M` on `MvPolynomial σ ℝ`, its basic closed
semialgebraic locus `MvPolynomial.basicClosedSet (M : Set _)` is compact in `σ → ℝ`. -/
theorem IsArchimedeanQuadraticModule.isCompact_basicClosedSet
    {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsArchimedeanQuadraticModule) :
    IsCompact (basicClosedSet (M : Set (MvPolynomial σ ℝ))) := by
  classical
  have hX := (isArchimedeanQuadraticModule_iff_forall_X_sq.mp hM).2
  let B : σ → ℕ := fun i ↦ (hX i).choose
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun i : σ ↦ isCompact_Icc (a := -((B i : ℝ) + 1)) (b := (B i : ℝ) + 1))
    (MvPolynomial.isClosed_basicClosedSet (M : Set (MvPolynomial σ ℝ))) fun x hx i _ ↦ ?_
  have hev := hx _ (hX i).choose_spec
  rw [map_sub, map_natCast, eval_pow, eval_X] at hev
  exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity)

end ArchimedeanQuadraticModule

end AddSubmonoid

namespace MvPolynomial

section WormannSchmudgenPutinar

private lemma quadraticModuleClosure_singleton_eq_preorderingClosure {σ : Type*}
    (u : MvPolynomial σ ℝ) :
    AddSubmonoid.quadraticModuleClosure {u} =
      (Subsemiring.preorderingClosure {u}).toAddSubmonoid := by
  refine le_antisymm ?_ ?_
  · have hqm_pre : (Subsemiring.preorderingClosure {u}).toAddSubmonoid.IsQuadraticModule :=
      AddSubmonoid.isQuadraticModule_iff.mpr ⟨(Subsemiring.preorderingClosure {u}).one_mem,
        fun a _ hx ↦ (Subsemiring.preorderingClosure {u}).mul_mem
          (Subsemiring.sumSq_le_preorderingClosure {u}
            (Subsemiring.mem_sumSq.mpr (IsSquare.sq a).isSumSq)) hx⟩
    exact (AddSubmonoid.quadraticModuleClosure_le_iff hqm_pre).mpr
      (Subsemiring.subset_preorderingClosure {u})
  · let M₁ : AddSubmonoid (MvPolynomial σ ℝ) :=
      { carrier := {p | ∃ s₀ s₁ : MvPolynomial σ ℝ, IsSumSq s₀ ∧ IsSumSq s₁ ∧ p = s₀ + s₁ * u}
        zero_mem' := ⟨0, 0, .zero, .zero, by simp⟩
        add_mem' := fun {p q} ⟨a₀, a₁, ha₀, ha₁, hp⟩ ⟨b₀, b₁, hb₀, hb₁, hq⟩ ↦
          ⟨a₀ + b₀, a₁ + b₁, ha₀.add hb₀, ha₁.add hb₁, by rw [hp, hq]; ring⟩ }
    let S₁ : Subsemiring (MvPolynomial σ ℝ) :=
      { carrier := M₁, zero_mem' := M₁.zero_mem, add_mem' := M₁.add_mem,
        one_mem' := ⟨1, 0, .one, .zero, by simp⟩
        mul_mem' := fun {p q} ⟨a₀, a₁, ha₀, ha₁, hp⟩ ⟨b₀, b₁, hb₀, hb₁, hq⟩ ↦
          ⟨a₀ * b₀ + a₁ * b₁ * u ^ 2, a₀ * b₁ + a₁ * b₀,
            (ha₀.mul hb₀).add ((ha₁.mul hb₁).mul (IsSquare.sq u).isSumSq),
            (ha₀.mul hb₁).add (ha₁.mul hb₀), by rw [hp, hq]; ring⟩ }
    have hS₁ : Subsemiring.preorderingClosure {u} ≤ S₁ :=
      Subsemiring.preorderingClosure_le_iff.mpr
        ⟨fun s hs ↦ ⟨s, 0, Subsemiring.mem_sumSq.mp hs, .zero, by simp⟩,
          fun g hg ↦ ⟨0, 1, .zero, .one, by rw [Set.mem_singleton_iff.mp hg]; ring⟩⟩
    have hM₁_le : M₁ ≤ AddSubmonoid.quadraticModuleClosure {u} := by
      rintro _ ⟨s₀, s₁, hs₀, hs₁, rfl⟩
      have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure {u}
      have hu_mem := AddSubmonoid.subset_quadraticModuleClosure {u} (Set.mem_singleton u)
      have hs₁u : s₁ * u ∈ AddSubmonoid.quadraticModuleClosure {u} := by
        induction hs₁ with
        | zero => simp
        | @sq_add a b _ ih =>
          exact (show (a * a + b) * u = a ^ 2 * u + b * u by ring) ▸
            AddSubmonoid.add_mem _ (hqm.sq_mul_mem a hu_mem) ih
      exact AddSubmonoid.add_mem _ (hqm.mem_of_isSumSq hs₀) hs₁u
    exact fun _ hx ↦ hM₁_le (hS₁ hx)

private lemma mem_of_mul_eq_one_add_of_archimedean {σ : Type*}
    {T : Subsemiring (MvPolynomial σ ℝ)} (hT : .sumSq (MvPolynomial σ ℝ) ≤ T)
    (harch : ∀ g : MvPolynomial σ ℝ, ∃ k : ℕ, (k : MvPolynomial σ ℝ) - g ∈ T)
    {f t₁ t₂ : MvPolynomial σ ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (heq : t₂ * f = 1 + t₁) :
    f ∈ T := by
  have hC_T {r : ℝ} (hr : 0 ≤ r) : C r ∈ T :=
    (show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 by rw [← map_pow, Real.sq_sqrt hr]) ▸
      hT (Subsemiring.mem_sumSq.mpr (IsSquare.sq _).isSumSq)
  obtain ⟨K, hK⟩ := harch (-f); obtain ⟨L₀, hL₀⟩ := harch t₂
  let L : ℝ := (L₀ : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  let c : ℝ := L⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hL_pos.le
  let u : MvPolynomial σ ℝ := C c * t₂
  have hu : u ∈ T := T.mul_mem (hC_T hc) ht₂
  have h1u : 1 - u ∈ T := by
    have hL_sub : C L - t₂ ∈ T :=
      (show C L - t₂ = ((L₀ : MvPolynomial σ ℝ) - t₂) + 1 by
        dsimp [L]; rw [map_add, map_natCast, map_one]; ring) ▸ T.add_mem hL₀ T.one_mem
    exact (show 1 - u = C c * (C L - t₂) by
      dsimp [u, c]; rw [mul_sub, ← map_mul, inv_mul_cancel₀ hL_pos.ne', map_one]) ▸
      T.mul_mem (hC_T hc) hL_sub
  have hfuc : f * u - C c ∈ T :=
    (show f * u - C c = C c * t₁ by
      dsimp [u]; calc f * (C c * t₂) - C c = C c * (t₂ * f - 1) := by ring
        _ = C c * t₁ := by rw [heq]; ring) ▸ T.mul_mem (hC_T hc) ht₁
  let m : ℕ := K * (L₀ + 1)
  let S : MvPolynomial σ ℝ := ∑ j ∈ Finset.range m, (1 - u) ^ j
  have hS : S ∈ T := sum_mem fun j _ ↦ T.pow_mem h1u j
  have htail : S - (m : MvPolynomial σ ℝ) * (1 - u) ^ m ∈ T := by
    have hdiff : ∀ j ∈ Finset.range m, (1 - u) ^ j - (1 - u) ^ m ∈ T := fun j hj ↦
      (show (1 - u) ^ j - (1 - u) ^ m =
          (1 - u) ^ j * (u * ∑ i ∈ Finset.range (m - j), (1 - u) ^ i) by
        rw [show u * ∑ i ∈ Finset.range (m - j), (1 - u) ^ i = 1 - (1 - u) ^ (m - j) by
          simpa [mul_comm] using geom_sum_mul_neg (1 - u) (m - j),
          mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hj).le]) ▸
        T.mul_mem (T.pow_mem h1u j) (T.mul_mem hu (sum_mem fun i _ ↦ T.pow_mem h1u i))
    exact (show ∑ j ∈ Finset.range m, ((1 - u) ^ j - (1 - u) ^ m) =
        S - (m : MvPolynomial σ ℝ) * (1 - u) ^ m by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]) ▸
      sum_mem hdiff
  have hKf : (K : MvPolynomial σ ℝ) + f ∈ T := by simpa [sub_neg_eq_add] using hK
  have hcm : C c * (m : MvPolynomial σ ℝ) = (K : MvPolynomial σ ℝ) := by
    rw [← map_natCast C m, ← map_natCast C K, ← map_mul]
    congr 1; dsimp [c, L, m]; push_cast; field_simp
  have hrew : f = ((K : MvPolynomial σ ℝ) + f) * (1 - u) ^ m + (f * u - C c) * S +
      C c * (S - (m : MvPolynomial σ ℝ) * (1 - u) ^ m) := by
    have huS : u * S = 1 - (1 - u) ^ m := by simpa [S, mul_comm] using geom_sum_mul_neg (1 - u) m
    calc f = f * ((1 - u) ^ m + u * S) := by rw [huS]; ring
      _ = f * (1 - u) ^ m + (f * u - C c) * S + C c * S +
            ((K : MvPolynomial σ ℝ) - C c * (m : MvPolynomial σ ℝ)) * (1 - u) ^ m := by
          rw [hcm, sub_self, zero_mul, add_zero]; ring
      _ = _ := by ring
  exact hrew ▸ T.add_mem (T.add_mem (T.mul_mem hKf (T.pow_mem h1u m)) (T.mul_mem hfuc hS))
    (T.mul_mem (hC_T hc) htail)

/-- **Wörmann's Theorem**: for any finite set of polynomials `G ⊆ MvPolynomial σ ℝ` in finitely
many variables (`[Finite σ]`), `MvPolynomial.basicClosedSet G` is compact if and only if the
generated preordering `(Subsemiring.preorderingClosure G).toAddSubmonoid` is Archimedean. -/
theorem isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure
    {σ : Type*} [Finite σ] {G : Set (MvPolynomial σ ℝ)} (hG : G.Finite) :
    IsCompact (basicClosedSet G) ↔
      (Subsemiring.preorderingClosure G).toAddSubmonoid.IsArchimedeanQuadraticModule := by
  cases nonempty_fintype σ
  let T := Subsemiring.preorderingClosure G
  have hT_qm : T.toAddSubmonoid.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨T.one_mem, fun a _ hx ↦ T.mul_mem (Subsemiring.sumSq_le_preorderingClosure G
      (Subsemiring.mem_sumSq.mpr (IsSquare.sq a).isSumSq)) hx⟩
  refine ⟨fun hK ↦ ?_, fun hArch ↦ basicClosedSet_preorderingClosure G ▸
    hArch.isCompact_basicClosedSet⟩
  let u : MvPolynomial σ ℝ := ∑ i : σ, X i ^ 2
  have huT : u ∈ T := Subsemiring.sumSq_le_preorderingClosure G
    (Subsemiring.mem_sumSq.mpr (IsSumSq.sum_sq Finset.univ X))
  obtain ⟨B, hB⟩ := (hK.image (continuous_eval u)).bddAbove
  let R : ℕ := ⌈B⌉₊ + 1
  have hpos : ∀ x ∈ basicClosedSet G, 0 < eval x ((R : MvPolynomial σ ℝ) - u) := fun x hx ↦ by
    have hxu : eval x u ≤ B := hB ⟨x, hx, rfl⟩
    have hceil : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    rw [map_sub, map_natCast, show (R : ℝ) = (⌈B⌉₊ : ℝ) + 1 by dsimp [R]; push_cast; rfl]
    linarith
  obtain ⟨t₁, ht₁, t₂, ht₂, heq⟩ := (forall_eval_pos_on_basicClosedSet_iff hG _).mp hpos
  let b : MvPolynomial σ ℝ := (R : MvPolynomial σ ℝ) - u
  have hbt₂ : b * t₂ ∈ T := (mul_comm b t₂ ▸ heq) ▸ T.add_mem T.one_mem ht₁
  have hb_arch : (AddSubmonoid.quadraticModuleClosure {b}).IsArchimedeanQuadraticModule :=
    AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
      ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure {b}, R,
        AddSubmonoid.subset_quadraticModuleClosure {b} (Set.mem_singleton b)⟩
  have hmul_t₂ (p : MvPolynomial σ ℝ) : ∃ M : ℕ, ((M : MvPolynomial σ ℝ) - p) * t₂ ∈ T := by
    obtain ⟨M, hM⟩ := hb_arch.2 p
    let M_b : AddSubmonoid (MvPolynomial σ ℝ) :=
      { carrier := {q | q * t₂ ∈ T}, zero_mem' := by simp,
        add_mem' := fun h1 h2 ↦ by change _ * t₂ ∈ T; rw [add_mul]; exact T.add_mem h1 h2 }
    have hMb_qm : M_b.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨by change 1 * t₂ ∈ T; simpa using ht₂, fun a q hq ↦ by
        change (a ^ 2 * q) * t₂ ∈ T; rw [mul_assoc]
        exact T.mul_mem (Subsemiring.sumSq_le_preorderingClosure G
          (Subsemiring.mem_sumSq.mpr (IsSquare.sq a).isSumSq)) hq⟩
    exact ⟨M, (AddSubmonoid.quadraticModuleClosure_le_iff hMb_qm).mpr
      (Set.singleton_subset_iff.mpr hbt₂) hM⟩
  obtain ⟨M, hMt₂⟩ := hmul_t₂ t₂
  let K : ℕ := (M + 1) ^ 2
  have hK_sub : (K : MvPolynomial σ ℝ) - t₂ ∈ T :=
    (show (K : MvPolynomial σ ℝ) - t₂ =
        (((M : MvPolynomial σ ℝ) - t₂) * t₂ + (t₂ - ((M + 1 : ℕ) : MvPolynomial σ ℝ)) ^ 2) +
          ((M + 1 : ℕ) : MvPolynomial σ ℝ) * t₂ by
      simp only [K, Nat.cast_pow, Nat.cast_add, Nat.cast_one]; ring) ▸
      T.add_mem (T.add_mem hMt₂ (hT_qm.sq_mem _)) (T.mul_mem (natCast_mem T _) ht₂)
  have hK2_sub : (K : MvPolynomial σ ℝ) ^ 2 - t₂ ^ 2 ∈ T :=
    (show (K : MvPolynomial σ ℝ) ^ 2 - t₂ ^ 2 =
      ((K : MvPolynomial σ ℝ) - t₂) * ((K : MvPolynomial σ ℝ) + t₂) by ring) ▸
      T.mul_mem hK_sub (T.add_mem (natCast_mem T K) ht₂)
  have hRt₂_sub : (R : MvPolynomial σ ℝ) * t₂ - 1 ∈ T :=
    (show (R : MvPolynomial σ ℝ) * t₂ - 1 = u * t₂ + t₁ by linear_combination heq) ▸
      T.add_mem (T.mul_mem huT ht₂) ht₁
  have hR2_u : (R : MvPolynomial σ ℝ) ^ 2 * u * t₂ ^ 2 - u ∈ T :=
    (show (R : MvPolynomial σ ℝ) ^ 2 * u * t₂ ^ 2 - u =
        u * (((R : MvPolynomial σ ℝ) * t₂ - 1) * ((R : MvPolynomial σ ℝ) * t₂ + 1)) by ring) ▸
      T.mul_mem huT (T.mul_mem hRt₂_sub (T.add_mem (T.mul_mem (natCast_mem T R) ht₂) T.one_mem))
  obtain ⟨L, hLt₂⟩ := hmul_t₂ ((R : MvPolynomial σ ℝ) ^ 2 * u)
  have hLt₂2 : (L : MvPolynomial σ ℝ) * t₂ ^ 2 - (R : MvPolynomial σ ℝ) ^ 2 * u * t₂ ^ 2 ∈ T :=
    (show (L : MvPolynomial σ ℝ) * t₂ ^ 2 - (R : MvPolynomial σ ℝ) ^ 2 * u * t₂ ^ 2 =
      (((L : MvPolynomial σ ℝ) - (R : MvPolynomial σ ℝ) ^ 2 * u) * t₂) * t₂ by ring) ▸
      T.mul_mem hLt₂ ht₂
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr ⟨hT_qm, L * K ^ 2, ?_⟩
  exact (show ((L * K ^ 2 : ℕ) : MvPolynomial σ ℝ) - u =
      ((L : MvPolynomial σ ℝ) * ((K : MvPolynomial σ ℝ) ^ 2 - t₂ ^ 2) +
        ((L : MvPolynomial σ ℝ) * t₂ ^ 2 - (R : MvPolynomial σ ℝ) ^ 2 * u * t₂ ^ 2)) +
        ((R : MvPolynomial σ ℝ) ^ 2 * u * t₂ ^ 2 - u) by push_cast; ring) ▸
    T.add_mem (T.add_mem (T.mul_mem (natCast_mem T L) hK2_sub) hLt₂2) hR2_u

/-- **Schmüdgen's Positivstellensatz**: for a finite set of polynomials `G ⊆ MvPolynomial σ ℝ` in
finitely many variables (`[Finite σ]`), if `MvPolynomial.basicClosedSet G` is compact and
`0 < eval x f` for all `x ∈ basicClosedSet G`, then `f ∈ Subsemiring.preorderingClosure G`. -/
theorem mem_preorderingClosure_of_isCompact_of_forall_eval_pos {σ : Type*} [Finite σ]
    {G : Set (MvPolynomial σ ℝ)} (hG : G.Finite) (hK : IsCompact (basicClosedSet G))
    {f : MvPolynomial σ ℝ} (hf : ∀ x ∈ basicClosedSet G, 0 < eval x f) :
    f ∈ Subsemiring.preorderingClosure G :=
by
  obtain ⟨_, ht₁, _, ht₂, heq⟩ := (forall_eval_pos_on_basicClosedSet_iff hG f).mp hf
  exact mem_of_mul_eq_one_add_of_archimedean (Subsemiring.sumSq_le_preorderingClosure G)
    ((isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure hG).mp hK).2
    ht₁ ht₂ heq

private lemma penalty_eval_le {δ t : ℝ} (hδ : 0 ≤ δ) (ht : t ≤ 1) (k : ℕ) :
    2 * (k : ℝ) * δ * ((1 - t) ^ k) ^ 2 * t ≤ δ := by
  rcases lt_or_ge t 0 with hneg | hnonneg
  · linarith [mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 2 * (k : ℝ) * δ * ((1 - t) ^ k) ^ 2) hneg.le]
  · have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht
    have hbern : 1 + ((2 * k : ℕ) : ℝ) * t ≤ (1 + t) ^ (2 * k) :=
      one_add_mul_le_pow (by linarith) (2 * k)
    have hprod_le : 2 * (k : ℝ) * t * ((1 - t) ^ k) ^ 2 ≤ 1 := by
      have hkt : 2 * (k : ℝ) * t ≤ (1 + t) ^ (2 * k) := by push_cast at hbern; linarith
      have hpow_mul : ((1 - t) ^ k) ^ 2 = (1 - t) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      calc 2 * (k : ℝ) * t * ((1 - t) ^ k) ^ 2
          = 2 * (k : ℝ) * t * (1 - t) ^ (2 * k) := by rw [hpow_mul]
        _ ≤ (1 + t) ^ (2 * k) * (1 - t) ^ (2 * k) :=
            mul_le_mul_of_nonneg_right hkt (pow_nonneg h1t _)
        _ = (1 - t ^ 2) ^ (2 * k) := by rw [← mul_pow]; congr 1; ring
        _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    calc 2 * (k : ℝ) * δ * ((1 - t) ^ k) ^ 2 * t
        = δ * (2 * (k : ℝ) * t * ((1 - t) ^ k) ^ 2) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hprod_le hδ
      _ = δ := mul_one δ

private lemma penalty_eval_neg_ge {δ η t : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (ht : t ≤ -η) (k : ℕ) :
    2 * (k : ℝ) * δ * η ≤ -(2 * (k : ℝ) * δ * ((1 - t) ^ k) ^ 2 * t) := by
  have h1t : 1 ≤ ((1 - t) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
  calc 2 * (k : ℝ) * δ * η = 2 * (k : ℝ) * δ * 1 * η := by ring
    _ ≤ 2 * (k : ℝ) * δ * ((1 - t) ^ k) ^ 2 * (-t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1t (by positivity)) (by linarith) hη.le
          (by positivity)
    _ = -(2 * (k : ℝ) * δ * ((1 - t) ^ k) ^ 2 * t) := by ring

/-- **Putinar's Positivstellensatz**: for an Archimedean quadratic module `M` on `MvPolynomial σ ℝ`
in finitely many variables (`[Finite σ]`), every polynomial `f` satisfying `0 < eval x f` on
`MvPolynomial.basicClosedSet M` belongs to `M`. -/
theorem mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule {σ : Type*} [Finite σ]
    {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsArchimedeanQuadraticModule)
    {f : MvPolynomial σ ℝ}
    (hf : ∀ x ∈ basicClosedSet (M : Set (MvPolynomial σ ℝ)), 0 < eval x f) :
    f ∈ M := by
  cases nonempty_fintype σ; classical
  have hC_mul {r : ℝ} (hr : 0 ≤ r) {x : MvPolynomial σ ℝ} (hx : x ∈ M) : C r * x ∈ M :=
    (show (C r : MvPolynomial σ ℝ) = C (Real.sqrt r) ^ 2 by rw [← map_pow, Real.sq_sqrt hr]) ▸
      hM.1.sq_mul_mem _ hx
  obtain ⟨hM_qm, N, hN⟩ := AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mp hM
  let b₀ : MvPolynomial σ ℝ := (N : MvPolynomial σ ℝ) - ∑ i : σ, X i ^ 2
  let B : Set (σ → ℝ) := basicClosedSet {b₀}
  have hB_compact : IsCompact B := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : σ ↦ isCompact_Icc (a := -((N : ℝ) + 1)) (b := (N : ℝ) + 1))
      (isClosed_basicClosedSet {b₀}) fun x hx i _ ↦ ?_
    have hev : 0 ≤ eval x b₀ := hx b₀ (Set.mem_singleton b₀)
    have hxi : x i ^ 2 ≤ ∑ j : σ, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    simp only [b₀, map_sub, map_natCast, map_sum, eval_pow, eval_X] at hev
    exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity)
  have hZ_compact : IsCompact (B ∩ {x | eval x f ≤ 0}) :=
    hB_compact.inter_right (isClosed_le (continuous_eval f) continuous_const)
  obtain ⟨J, hJ⟩ := hZ_compact.elim_finite_subcover (fun q : M ↦ {x | eval x q.val < 0})
    (fun q ↦ isOpen_lt (continuous_eval q.val) continuous_const) fun x ⟨_, hxf⟩ ↦ by
      by_contra hx_not; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hx_not
      exact (hf x fun q hq ↦ hx_not ⟨q, hq⟩).not_ge hxf
  have hscale (q : M) : ∃ g ∈ M, (∀ x ∈ B, eval x g ≤ 1) ∧
      ∀ x : σ → ℝ, eval x q.val < 0 ↔ eval x g < 0 := by
    obtain ⟨U, hU⟩ := (hB_compact.image (continuous_eval q.val)).bddAbove
    let S : ℝ := max U 0 + 1
    have hS_pos : 0 < S := by dsimp [S]; positivity
    refine ⟨C S⁻¹ * q.val, hC_mul (inv_nonneg.mpr hS_pos.le) q.property, fun x hxB ↦ ?_, fun x ↦ ?_⟩
    · rw [map_mul, eval_C, inv_mul_le_iff₀ hS_pos]
      have hle : eval x q.val ≤ U := hU ⟨x, hxB, rfl⟩; dsimp [S]; linarith [le_max_left U 0]
    · rw [map_mul, eval_C]
      exact ⟨mul_neg_of_pos_of_neg (inv_pos.mpr hS_pos),
        fun hlt ↦ neg_of_mul_neg_right hlt (inv_nonneg.mpr hS_pos.le)⟩
  let m : ℕ := J.card
  let eJ : Fin m ≃ J := J.equivFin.symm
  let g : Fin m → MvPolynomial σ ℝ := fun j ↦ (hscale (eJ j).val).choose
  have hg_mem (j : Fin m) : g j ∈ M := (hscale (eJ j).val).choose_spec.1
  have hg_le1 (j : Fin m) (x : σ → ℝ) (hxB : x ∈ B) : eval x (g j) ≤ 1 :=
    (hscale (eJ j).val).choose_spec.2.1 x hxB
  have hK_pos (x : σ → ℝ) (hxB : x ∈ B) (hall : ∀ j : Fin m, 0 ≤ eval x (g j)) :
      0 < eval x f := by
    by_contra! hxf
    have hxU := hJ ⟨hxB, hxf⟩; simp only [mem_iUnion, mem_ofPred_eq] at hxU
    obtain ⟨q, hqJ, hqx⟩ := hxU
    let j : Fin m := eJ.symm ⟨q, hqJ⟩
    have hj_eq : (eJ j).val = q := congrArg Subtype.val (eJ.apply_symm_apply ⟨q, hqJ⟩)
    have hiff : eval x (eJ j).val.val < 0 ↔ eval x (g j) < 0 :=
        (hscale (eJ j).val).choose_spec.2.2 x
    rw [hj_eq] at hiff; exact (hiff.mp hqx).not_ge (hall j)
  let Kset : Set (σ → ℝ) := B ∩ ⋂ j : Fin m, {x | 0 ≤ eval x (g j)}
  have hK_compact : IsCompact Kset := hB_compact.inter_right
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_eval (g j)))
  obtain ⟨ε, hε_pos, hε_K⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Kset, ε < eval x f := by
    rcases Kset.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, by simp [hemp]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_compact.exists_isMinOn hne (continuous_eval f).continuousOn
      have hx₀_pos : 0 < eval x₀ f := hK_pos x₀ hx₀.1 fun j ↦ mem_iInter.mp hx₀.2 j
      exact ⟨eval x₀ f / 2, half_pos hx₀_pos, fun _ hx ↦
        lt_of_lt_of_le (half_lt_self hx₀_pos) (hmin hx)⟩
  let Bε : Set (σ → ℝ) := B ∩ {x | eval x f ≤ ε}
  have hBε_compact : IsCompact Bε :=
    hB_compact.inter_right (isClosed_le (continuous_eval f) continuous_const)
  obtain ⟨η, hη_pos, hη_Bε⟩ :
      ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Bε, ∃ j : Fin m, eval x (g j) ≤ -η := by
    have hpt (x : Bε) : ∃ η_x : ℝ, 0 < η_x ∧ ∃ j : Fin m, eval x.val (g j) < -η_x := by
      have hnotK : ¬ ∀ j : Fin m, 0 ≤ eval x.val (g j) := fun hall ↦
        (hε_K x.val ⟨x.property.1, mem_iInter.mpr hall⟩).not_ge x.property.2
      push Not at hnotK; obtain ⟨j, hj⟩ := hnotK
      exact ⟨-eval x.val (g j) / 2, by linarith, j, by linarith⟩
    let U_open : Bε → Set (σ → ℝ) := fun x ↦
      {y | eval y (g (hpt x).choose_spec.2.choose) < -(hpt x).choose}
    obtain ⟨F, hF⟩ := hBε_compact.elim_finite_subcover U_open
      (fun _ ↦ isOpen_lt (continuous_eval _) continuous_const)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, (hpt ⟨x, hx⟩).choose_spec.2.choose_spec⟩)
    rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · exact ⟨1, one_pos, fun x hx ↦ by have := hF hx; simp at this⟩
    · let η₀ : ℝ := F.inf' hF_ne fun x ↦ (hpt x).choose
      refine ⟨η₀, (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ (hpt x).choose_spec.1, fun x hx ↦ ?_⟩
      have hxU := hF hx; simp only [mem_iUnion] at hxU
      obtain ⟨z, hzF, hxz⟩ := hxU
      have hle : η₀ ≤ (hpt z).choose := Finset.inf'_le _ hzF
      exact ⟨(hpt z).choose_spec.2.choose, by dsimp [U_open] at hxz; linarith⟩
  obtain ⟨L_f, hLf⟩ := (hB_compact.image (continuous_eval (-f))).bddAbove
  let Mf : ℝ := max L_f 0
  have hf_ge (x : σ → ℝ) (hxB : x ∈ B) : -Mf ≤ eval x f := by
    have hle : eval x (-f) ≤ L_f := hLf ⟨x, hxB, rfl⟩
    rw [map_neg] at hle; linarith [le_max_left L_f 0]
  let δ : ℝ := ε / (2 * ((m : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
  have hmδ : (m : ℝ) * δ ≤ ε / 2 := by
    dsimp [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  let k : ℕ := ⌈(Mf + (m : ℝ) * δ + ε) / (2 * δ * η)⌉₊
  have hk_ge : Mf + (m : ℝ) * δ + ε ≤ 2 * (k : ℝ) * δ * η := by
    have hceil := Nat.le_ceil ((Mf + (m : ℝ) * δ + ε) / (2 * δ * η))
    rw [div_le_iff₀ (by positivity)] at hceil; linarith
  let q_pen : Fin m → MvPolynomial σ ℝ :=
    fun j ↦ C (2 * (k : ℝ) * δ) * ((1 - g j) ^ k) ^ 2 * g j
  have hq_mem (j : Fin m) : q_pen j ∈ M :=
    (show q_pen j = C (2 * (k : ℝ) * δ) * (((1 - g j) ^ k) ^ 2 * g j) by dsimp [q_pen]; ring) ▸
      hC_mul (by positivity) (hM_qm.sq_mul_mem _ (hg_mem j))
  let P : MvPolynomial σ ℝ := f - ∑ j : Fin m, q_pen j
  have hP_pos (x : σ → ℝ) (hxB : x ∈ B) : 0 < eval x P := by
    have hP_ev : eval x P = eval x f - ∑ j : Fin m, eval x (q_pen j) := by simp [P]
    rw [hP_ev]
    have hpen_ev (j : Fin m) : eval x (q_pen j) =
        2 * (k : ℝ) * δ * ((1 - eval x (g j)) ^ k) ^ 2 * eval x (g j) := by simp [q_pen]
    by_cases hfx : eval x f ≤ ε
    · obtain ⟨j₀, hj₀⟩ := hη_Bε x ⟨hxB, hfx⟩
      have hj₀_bound : Mf + (m : ℝ) * δ + ε ≤ -eval x (q_pen j₀) :=
        hpen_ev j₀ ▸ hk_ge.trans (penalty_eval_neg_ge hδ_pos.le hη_pos hj₀ k)
      have hrest : ∑ j ∈ Finset.univ.erase j₀, eval x (q_pen j) ≤ ((m : ℝ) - 1) * δ := by
        have hsum_le : ∑ j ∈ Finset.univ.erase j₀, eval x (q_pen j) ≤
            ∑ _j ∈ Finset.univ.erase j₀, δ :=
          Finset.sum_le_sum fun j _ ↦
            hpen_ev j ▸ penalty_eval_le hδ_pos.le (hg_le1 j x hxB) k
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
          nsmul_eq_mul, Nat.cast_sub (Fin.pos j₀), Nat.cast_one] at hsum_le
        exact hsum_le
      have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ eval x (q_pen j))
        (Finset.mem_univ j₀)).symm
      linarith [hf_ge x hxB]
    · push Not at hfx
      have hsum_le : ∑ j : Fin m, eval x (q_pen j) ≤ (m : ℝ) * δ := by
        calc ∑ j : Fin m, eval x (q_pen j) ≤ ∑ _j : Fin m, δ :=
              Finset.sum_le_sum fun j _ ↦
                hpen_ev j ▸ penalty_eval_le hδ_pos.le (hg_le1 j x hxB) k
          _ = (m : ℝ) * δ := by simp
      linarith
  have hP_pre : P ∈ Subsemiring.preorderingClosure {b₀} :=
    mem_preorderingClosure_of_isCompact_of_forall_eval_pos (Set.finite_singleton b₀)
      hB_compact hP_pos
  have hP_qm : P ∈ AddSubmonoid.quadraticModuleClosure {b₀} := by
    rwa [quadraticModuleClosure_singleton_eq_preorderingClosure]
  exact (show f = P + ∑ j : Fin m, q_pen j by simp [P]) ▸
    M.add_mem (((AddSubmonoid.quadraticModuleClosure_le_iff hM_qm).mpr
      (Set.singleton_subset_iff.mpr hN)) hP_qm) (sum_mem fun j _ ↦ hq_mem j)

/-- **Compactness–Putinar Equivalence**: a quadratic module `M` on `MvPolynomial σ ℝ` in finitely
many variables (`[Finite σ]`) is Archimedean if and only if `basicClosedSet M` is compact and
every polynomial strictly positive on `basicClosedSet M` belongs to `M`. -/
theorem isArchimedeanQuadraticModule_iff_isCompact_and_putinar {σ : Type*} [Finite σ]
    {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsQuadraticModule) :
    M.IsArchimedeanQuadraticModule ↔
      IsCompact (basicClosedSet (M : Set (MvPolynomial σ ℝ))) ∧
        ∀ f : MvPolynomial σ ℝ,
          (∀ x ∈ basicClosedSet (M : Set (MvPolynomial σ ℝ)), 0 < eval x f) → f ∈ M := by
  cases nonempty_fintype σ
  refine ⟨fun hArch ↦ ⟨hArch.isCompact_basicClosedSet,
      fun _ hf ↦ mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch hf⟩,
    fun ⟨hK, hput⟩ ↦ ?_⟩
  let u : MvPolynomial σ ℝ := ∑ i : σ, X i ^ 2
  obtain ⟨B, hB⟩ := (hK.image (continuous_eval u)).bddAbove
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr ⟨hM, ⌈B⌉₊ + 1, hput _ ?_⟩
  intro x hx
  have hxu : eval x u ≤ B := hB ⟨x, hx, rfl⟩
  have hceil : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  change 0 < eval x (((⌈B⌉₊ + 1 : ℕ) : MvPolynomial σ ℝ) - u)
  rw [map_sub, map_natCast, Nat.cast_add, Nat.cast_one]
  linarith

end WormannSchmudgenPutinar

section JacobiPrestelCounterexample

private noncomputable def homogenizeHom :
    MvPolynomial (Fin 2) ℝ →+* Polynomial (MvPolynomial (Fin 2) ℝ) :=
  eval₂Hom (Polynomial.C.comp C) (fun i ↦ Polynomial.C (X i) * Polynomial.X)

private lemma homogenize_isSumSq {s : MvPolynomial (Fin 2) ℝ} (hs : IsSumSq s) :
    ∃ k : ℕ, (homogenizeHom s).natDegree = 2 * k ∧ (homogenizeHom s = 0 → k = 0) ∧
      ∀ m : ℕ, k ≤ m → IsSumSq ((homogenizeHom s).coeff (2 * m)) := by
  classical
  induction hs with
  | zero => exact ⟨0, by simp, fun _ ↦ rfl, fun _ _ ↦ by simp [IsSumSq.zero]⟩
  | @sq_add a b _ ih =>
    obtain ⟨k_b, hdeg_b, hzero_b, hcoeff_b⟩ := ih
    let P := homogenizeHom a
    let Q := homogenizeHom b
    have hmul : homogenizeHom (a * a + b) = P ^ 2 + Q := by simp [P, Q, sq, map_add, map_mul]
    by_cases hP0 : P = 0
    · refine ⟨k_b, ?_, fun h0 ↦ hzero_b ?_, fun m hm ↦ ?_⟩
      · rw [hmul, hP0, zero_pow two_ne_zero, zero_add, hdeg_b]
      · rwa [hmul, hP0, zero_pow two_ne_zero, zero_add] at h0
      · rw [hmul, hP0, zero_pow two_ne_zero, zero_add]; exact hcoeff_b m hm
    · let k_a : ℕ := P.natDegree
      have hP2_deg : (P ^ 2).natDegree = 2 * k_a :=
        Polynomial.natDegree_pow' (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hP0))
      have hP2_top : (P ^ 2).coeff (2 * k_a) = P.coeff k_a ^ 2 := by
        rw [← hP2_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]; rfl
      have hP2_sos : ∀ m : ℕ, k_a ≤ m → IsSumSq ((P ^ 2).coeff (2 * m)) := fun m hm ↦ by
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact hP2_top ▸ (IsSquare.sq _).isSumSq
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact IsSumSq.zero
      by_cases hQ0 : Q = 0
      · refine ⟨k_a, ?_, fun h0 ↦ ?_, fun m hm ↦ ?_⟩
        · rw [hmul, hQ0, add_zero, hP2_deg]
        · exfalso; rw [hmul, hQ0, add_zero] at h0; exact pow_ne_zero 2 hP0 h0
        · rw [hmul, hQ0, add_zero]; exact hP2_sos m hm
      · let K : ℕ := max k_a k_b
        have htop_ne : (P ^ 2 + Q).coeff (2 * K) ≠ 0 := fun h0 ↦ by
          rw [Polynomial.coeff_add] at h0
          have hsP := hP2_sos K (le_max_left _ _); have hsQ := hcoeff_b K (le_max_right _ _)
          have hev (x : Fin 2 → ℝ) : eval x ((P ^ 2).coeff (2 * K)) = 0 ∧
              eval x (Q.coeff (2 * K)) = 0 := by
            have h1 := isSumSq_eval_nonneg hsP x; have h2 := isSumSq_eval_nonneg hsQ x
            have h3 : eval x ((P ^ 2).coeff (2 * K)) + eval x (Q.coeff (2 * K)) = 0 := by
              simpa using congrArg (eval x) h0
            exact ⟨by linarith, by linarith⟩
          have h1 : (P ^ 2).coeff (2 * K) = 0 := MvPolynomial.funext fun x ↦ (hev x).1
          have h2 : Q.coeff (2 * K) = 0 := MvPolynomial.funext fun x ↦ (hev x).2
          rcases le_total k_a k_b with hle | hle
          · have hK : K = k_b := max_eq_right hle
            rw [hK, ← hdeg_b] at h2; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 h2
          · have hK : K = k_a := max_eq_left hle
            rw [hK, hP2_top] at h1
            exact Polynomial.leadingCoeff_ne_zero.mpr hP0 (pow_eq_zero_iff two_ne_zero |>.mp h1)
        have hdeg_le : (P ^ 2 + Q).natDegree ≤ 2 * K :=
          (Polynomial.natDegree_add_le _ _).trans (max_le
            (hP2_deg ▸ Nat.mul_le_mul_left 2 (le_max_left _ _))
            (hdeg_b ▸ Nat.mul_le_mul_left 2 (le_max_right _ _)))
        refine ⟨K, hmul ▸ le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero htop_ne),
          fun h0 ↦ ?_, fun m hm ↦ ?_⟩
        · exfalso; rw [hmul] at h0; simp [h0] at htop_ne
        · rw [hmul, Polynomial.coeff_add]
          exact (hP2_sos m ((le_max_left _ _).trans hm)).add
            (hcoeff_b m ((le_max_right _ _).trans hm))

private lemma eq_zero_of_forall_pos_eval_eq_zero (ε : ℝ) (hε : ε ≠ 0)
    {p : MvPolynomial (Fin 2) ℝ}
    (hp : ∀ u v : ℝ, 0 < u → 0 < v → eval ![u, ε * v] p = 0) : p = 0 := by
  refine MvPolynomial.funext fun y ↦ ?_
  let q : Polynomial ℝ := p.eval₂Hom Polynomial.C ![Polynomial.C (y 0) + Polynomial.X,
    Polynomial.C (y 1) + Polynomial.C ε * Polynomial.X]
  have hq_eval (t : ℝ) : q.eval t = eval ![y 0 + t, y 1 + ε * t] p := by
    have heq : (Polynomial.evalRingHom t).comp
        (eval₂Hom Polynomial.C ![Polynomial.C (y 0) + Polynomial.X,
          Polynomial.C (y 1) + Polynomial.C ε * Polynomial.X]) =
        eval ![y 0 + t, y 1 + ε * t] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp
    exact RingHom.congr_fun heq p
  have hq_zero : q = 0 := by
    by_contra hq_ne
    let B : ℝ := max (-y 0) (-(y 1 / ε)) + 1
    let S : Finset ℝ := (Finset.range (q.natDegree + 1)).image (fun m : ℕ ↦ B + (m : ℝ))
    have hcard : S.card = q.natDegree + 1 :=
      (Finset.card_image_of_injective _ fun a b hab ↦ by
        exact_mod_cast add_left_cancel hab).trans (Finset.card_range _)
    have hsub : S ⊆ q.roots.toFinset := fun t ht ↦ by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, hq_eval]
      have hrew : y 1 + ε * (B + (m : ℝ)) = ε * (y 1 / ε + (B + (m : ℝ))) := by field_simp [hε]
      rw [hrew]
      exact hp _ _ (by dsimp [B]; linarith [le_max_left (-y 0) (-(y 1 / ε)),
          Nat.cast_nonneg (α := ℝ) m])
        (by dsimp [B]; linarith [le_max_right (-y 0) (-(y 1 / ε)), Nat.cast_nonneg (α := ℝ) m])
    have hle : S.card ≤ q.natDegree :=
      (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans q.card_roots')
    omega
  have h0 := hq_eval 0
  rw [hq_zero, Polynomial.eval_zero, add_zero, mul_zero, add_zero] at h0
  have hy : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
  rw [hy] at h0; exact h0.symm

/-- The bivariate Jacobi–Prestel hyperbola-sector generator set
`{X 0 - C (1 / 2), X 1 - C (1 / 2), 1 - X 0 * X 1}` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def hyperbolaSectorSet : Set (MvPolynomial (Fin 2) ℝ) :=
  {X 0 - C (1 / 2), X 1 - C (1 / 2), 1 - X 0 * X 1}

/-- Explicit definitional formula for `MvPolynomial.hyperbolaSectorSet`. -/
theorem hyperbolaSectorSet_def :
    hyperbolaSectorSet =
      ({X 0 - C (1 / 2), X 1 - C (1 / 2), 1 - X 0 * X 1} : Set (MvPolynomial (Fin 2) ℝ)) := rfl

/-- For every natural number `N`, `(N : MvPolynomial (Fin 2) ℝ) - X 0` does not belong to
`AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet`. -/
theorem nat_sub_X_notMem_quadraticModuleClosure_hyperbolaSectorSet (N : ℕ) :
    (N : MvPolynomial (Fin 2) ℝ) - X 0 ∉
      AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet := by
  let M_rep : AddSubmonoid (MvPolynomial (Fin 2) ℝ) :=
    { carrier := {p | ∃ s₀ s₁ s₂ s₃ : MvPolynomial (Fin 2) ℝ,
        IsSumSq s₀ ∧ IsSumSq s₁ ∧ IsSumSq s₂ ∧ IsSumSq s₃ ∧
        p = s₀ + s₁ * (X 0 - C (1 / 2)) + s₂ * (X 1 - C (1 / 2)) + s₃ * (1 - X 0 * X 1)}
      zero_mem' := ⟨0, 0, 0, 0, .zero, .zero, .zero, .zero, by ring⟩
      add_mem' := fun {p q} ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hp⟩
        ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hq⟩ ↦
        ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃,
          ha₀.add hb₀, ha₁.add hb₁, ha₂.add hb₂, ha₃.add hb₃, by rw [hp, hq]; ring⟩ }
  have hM_qm : M_rep.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨⟨1, 0, 0, 0, .one, .zero, .zero, .zero, by ring⟩,
      fun a p ⟨s₀, s₁, s₂, s₃, hs₀, hs₁, hs₂, hs₃, hp⟩ ↦
        ⟨a ^ 2 * s₀, a ^ 2 * s₁, a ^ 2 * s₂, a ^ 2 * s₃,
          (IsSquare.sq a).isSumSq.mul hs₀, (IsSquare.sq a).isSumSq.mul hs₁,
          (IsSquare.sq a).isSumSq.mul hs₂, (IsSquare.sq a).isSumSq.mul hs₃, by rw [hp]; ring⟩⟩
  have hle : AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet ≤ M_rep := by
    rw [AddSubmonoid.quadraticModuleClosure_le_iff hM_qm]
    rintro g (rfl | rfl | rfl)
    · exact ⟨0, 1, 0, 0, .zero, .one, .zero, .zero, by ring⟩
    · exact ⟨0, 0, 1, 0, .zero, .zero, .one, .zero, by ring⟩
    · exact ⟨0, 0, 0, 1, .zero, .zero, .zero, .one, by ring⟩
  intro hmem
  obtain ⟨s₀, s₁, s₂, s₃, hs₀, hs₁, hs₂, hs₃, heq⟩ := hle hmem
  obtain ⟨k₀, hdeg₀, hzero₀, hcoeff₀⟩ := homogenize_isSumSq hs₀
  obtain ⟨k₁, hdeg₁, hzero₁, hcoeff₁⟩ := homogenize_isSumSq hs₁
  obtain ⟨k₂, hdeg₂, hzero₂, hcoeff₂⟩ := homogenize_isSumSq hs₂
  obtain ⟨k₃, hdeg₃, -, hcoeff₃⟩ := homogenize_isSumSq hs₃
  let Q₀ := homogenizeHom s₀; let Q₁ := homogenizeHom s₁
  let Q₂ := homogenizeHom s₂; let Q₃ := homogenizeHom s₃
  classical
  let b₃ : ℕ := if Q₃ = 0 then 0 else k₃ + 1
  let K : ℕ := max k₀ b₃
  let L : ℕ := max k₁ k₂
  have hhom_X (i : Fin 2) : homogenizeHom (X i) = Polynomial.C (X i) * Polynomial.X := by
    simp [homogenizeHom]
  have hhom_C (r : ℝ) : homogenizeHom (C r) = Polynomial.C (C r) := by simp [homogenizeHom]
  have hpoly : Polynomial.C ((N : MvPolynomial (Fin 2) ℝ)) - Polynomial.C (X 0) * Polynomial.X =
      Q₀ + Q₁ * (Polynomial.C (X 0) * Polynomial.X - Polynomial.C (C (1 / 2))) +
        Q₂ * (Polynomial.C (X 1) * Polynomial.X - Polynomial.C (C (1 / 2))) +
        Q₃ * (1 - Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2) := by
    have hX01 : Polynomial.C (X 0 : MvPolynomial (Fin 2) ℝ) * Polynomial.X *
        (Polynomial.C (X 1) * Polynomial.X) = Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2 := by
      rw [Polynomial.C_mul]; ring
    have hhom := congrArg homogenizeHom heq
    rw [map_sub, map_natCast, hhom_X, map_add, map_add, map_add, map_mul, map_sub, hhom_X, hhom_C,
      map_mul, map_sub, hhom_X, hhom_C, map_mul, map_sub, map_one, map_mul, hhom_X, hhom_X,
      hX01] at hhom
    simpa only [Q₀, Q₁, Q₂, Q₃, Polynomial.C_eq_natCast] using hhom
  have hlhs_deg : (Polynomial.C ((N : MvPolynomial (Fin 2) ℝ)) -
      Polynomial.C (X 0) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hKL : K ≤ L := by
    by_contra! hgt
    have hcoeff_lhs : (Polynomial.C ((N : MvPolynomial (Fin 2) ℝ)) -
        Polynomial.C (X 0) * Polynomial.X).coeff (2 * K) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hlhs_deg.trans_lt (by omega))
    have hlin_zero (Q : Polynomial (MvPolynomial (Fin 2) ℝ)) (k : ℕ) (i : Fin 2)
        (hdeg : Q.natDegree = 2 * k) (hkL : k ≤ L) :
        (Q * (Polynomial.C (X i) * Polynomial.X -
          Polynomial.C (C (1 / 2)))).coeff (2 * K) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hd : (Polynomial.C (X i : MvPolynomial (Fin 2) ℝ) * Polynomial.X -
          Polynomial.C (C (1 / 2))).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
      calc (Q * _).natDegree ≤ Q.natDegree + 1 :=
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left hd _)
        _ = 2 * k + 1 := by rw [hdeg]
        _ < 2 * K := by omega
    have hcoeff_eq := congrArg (fun P ↦ P.coeff (2 * K)) hpoly
    rw [hcoeff_lhs, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      hlin_zero Q₁ k₁ 0 hdeg₁ (le_max_left _ _),
      hlin_zero Q₂ k₂ 1 hdeg₂ (le_max_right _ _), add_zero, add_zero] at hcoeff_eq
    have hQ₃_term : (Q₃ * (1 - Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2)).coeff (2 * K) =
        -(Q₃.coeff (2 * (K - 1)) * (X 0 * X 1)) := by
      rw [show Q₃ * (1 - Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2) =
        Q₃ - Polynomial.C (X 0 * X 1) * (Q₃ * Polynomial.X ^ 2) by ring,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hQ₃_hi : Q₃.coeff (2 * K) = 0 := by
        by_cases hQ30 : Q₃ = 0
        · simp [hQ30]
        · have hb3 : k₃ + 1 ≤ K := (by simp [b₃, hQ30] : b₃ = k₃ + 1) ▸ le_max_right k₀ b₃
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (by change (homogenizeHom s₃).natDegree < _; omega)
      rw [hQ₃_hi, zero_sub, show 2 * K = 2 * (K - 1) + 2 by omega,
        Polynomial.coeff_mul_X_pow, mul_comm]
    rw [hQ₃_term] at hcoeff_eq
    have hsH₀ : IsSumSq (Q₀.coeff (2 * K)) := hcoeff₀ K (le_max_left _ _)
    have hsH₃ : IsSumSq (Q₃.coeff (2 * (K - 1))) := by
      by_cases hQ30 : Q₃ = 0
      · simp [hQ30, IsSumSq.zero]
      · have hb3 : k₃ + 1 ≤ K := (by simp [b₃, hQ30] : b₃ = k₃ + 1) ▸ le_max_right k₀ b₃
        exact hcoeff₃ (K - 1) (by omega)
    have hvan (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
        eval ![u, (-1 : ℝ) * v] (Q₀.coeff (2 * K)) = 0 ∧
          eval ![u, (-1 : ℝ) * v] (Q₃.coeff (2 * (K - 1))) = 0 := by
      have hev := congrArg (eval ![u, (-1 : ℝ) * v]) hcoeff_eq
      simp only [map_zero, map_add, map_neg, map_mul, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hev
      have h1 := isSumSq_eval_nonneg hsH₀ ![u, (-1 : ℝ) * v]
      have h2 := isSumSq_eval_nonneg hsH₃ ![u, (-1 : ℝ) * v]
      have huv : 0 < u * v := mul_pos hu hv
      exact ⟨by nlinarith, by nlinarith⟩
    have hH₀_zero := eq_zero_of_forall_pos_eval_eq_zero (-1) (by norm_num)
      fun u v hu hv ↦ (hvan u v hu hv).1
    have hH₃_zero := eq_zero_of_forall_pos_eval_eq_zero (-1) (by norm_num)
      fun u v hu hv ↦ (hvan u v hu hv).2
    rcases le_total k₀ b₃ with hmax | hmax
    · have hK : K = b₃ := max_eq_right hmax
      by_cases hQ30 : Q₃ = 0
      · simp [b₃, hQ30] at hK; omega
      · have hb3 : b₃ = k₃ + 1 := by simp [b₃, hQ30]
        rw [hK, hb3, Nat.add_sub_cancel, ← hdeg₃] at hH₃_zero
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ30 hH₃_zero
    · have hK : K = k₀ := max_eq_left hmax
      have hk0_pos : 0 < k₀ := by omega
      rw [hK, ← hdeg₀] at hH₀_zero
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ hk0_pos.ne' (hzero₀ h0)) hH₀_zero
  have hL0 : L = 0 := by
    by_contra hL_ne
    have hcoeff_lhs : (Polynomial.C ((N : MvPolynomial (Fin 2) ℝ)) -
        Polynomial.C (X 0) * Polynomial.X).coeff (2 * L + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hlhs_deg.trans_lt (by omega))
    have hQ₀_deg : Q₀.coeff (2 * L + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (by change (homogenizeHom s₀).natDegree < _; have : k₀ ≤ K := le_max_left _ _; omega)
    have hQ₃_deg :
        (Q₃ * (1 - Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2)).coeff (2 * L + 1) = 0 := by
      by_cases hQ30 : Q₃ = 0
      · simp [hQ30]
      · have hb3 : k₃ + 1 ≤ K := (by simp [b₃, hQ30] : b₃ = k₃ + 1) ▸ le_max_right k₀ b₃
        rw [show Q₃ * (1 - Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2) =
          Q₃ - Polynomial.C (X 0 * X 1) * (Q₃ * Polynomial.X ^ 2) by ring,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by change (homogenizeHom s₃).natDegree < _; omega),
          zero_sub, show 2 * L + 1 = (2 * L - 1) + 2 by omega, Polynomial.coeff_mul_X_pow,
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by change (homogenizeHom s₃).natDegree < _; omega),
          mul_zero, neg_zero]
    have hlin_coeff (Q : Polynomial (MvPolynomial (Fin 2) ℝ)) (k : ℕ) (i : Fin 2)
        (hdeg : Q.natDegree = 2 * k) (hkL : k ≤ L) :
        (Q * (Polynomial.C (X i) * Polynomial.X -
          Polynomial.C (C (1 / 2)))).coeff (2 * L + 1) = Q.coeff (2 * L) * X i := by
      have hQ_hi : Q.coeff (2 * L + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
      rw [show Q * (Polynomial.C (X i) * Polynomial.X - Polynomial.C (C (1 / 2))) =
        Polynomial.C (X i) * (Q * Polynomial.X) - Polynomial.C (C (1 / 2)) * Q by ring,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul, hQ_hi, mul_zero, sub_zero, mul_comm]
    have hcoeff_eq := congrArg (fun P ↦ P.coeff (2 * L + 1)) hpoly
    rw [hcoeff_lhs, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      hQ₀_deg, hQ₃_deg, zero_add, add_zero,
      hlin_coeff Q₁ k₁ 0 hdeg₁ (le_max_left _ _),
      hlin_coeff Q₂ k₂ 1 hdeg₂ (le_max_right _ _)] at hcoeff_eq
    have hsH₁ : IsSumSq (Q₁.coeff (2 * L)) := hcoeff₁ L (le_max_left _ _)
    have hsH₂ : IsSumSq (Q₂.coeff (2 * L)) := hcoeff₂ L (le_max_right _ _)
    have hvan (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
        eval ![u, (1 : ℝ) * v] (Q₁.coeff (2 * L)) = 0 ∧
          eval ![u, (1 : ℝ) * v] (Q₂.coeff (2 * L)) = 0 := by
      rw [one_mul]
      have hev := congrArg (eval ![u, v]) hcoeff_eq
      simp only [map_zero, map_add, map_mul, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hev
      have h1 := isSumSq_eval_nonneg hsH₁ ![u, v]
      have h2 := isSumSq_eval_nonneg hsH₂ ![u, v]
      exact ⟨by nlinarith, by nlinarith⟩
    have hH₁_zero := eq_zero_of_forall_pos_eval_eq_zero 1 one_ne_zero
      fun u v hu hv ↦ (hvan u v hu hv).1
    have hH₂_zero := eq_zero_of_forall_pos_eval_eq_zero 1 one_ne_zero
      fun u v hu hv ↦ (hvan u v hu hv).2
    rcases le_total k₁ k₂ with hmax | hmax
    · have hL : L = k₂ := max_eq_right hmax
      have hk2_pos : 0 < k₂ := by omega
      rw [hL, ← hdeg₂] at hH₂_zero
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ hk2_pos.ne' (hzero₂ h0)) hH₂_zero
    · have hL : L = k₁ := max_eq_left hmax
      have hk1_pos : 0 < k₁ := by omega
      rw [hL, ← hdeg₁] at hH₁_zero
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ hk1_pos.ne' (hzero₁ h0)) hH₁_zero
  have hb3_0 : b₃ = 0 := by have : b₃ ≤ K := le_max_right _ _; omega
  have hQ3_0 : Q₃ = 0 := by
    by_contra hQ3_ne; have : b₃ = k₃ + 1 := by simp [b₃, hQ3_ne]
    omega
  have heval1 (p : MvPolynomial (Fin 2) ℝ) : (homogenizeHom p).eval 1 = p := by
    have heq : (Polynomial.evalRingHom 1).comp homogenizeHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext <;> intro _ <;> simp [homogenizeHom]
    exact RingHom.congr_fun heq p
  have hs_const {s : MvPolynomial (Fin 2) ℝ} (hs_deg : (homogenizeHom s).natDegree = 0) :
      s = C (eval 0 s) := by
    have hc0 : (homogenizeHom s).coeff 0 = C (eval 0 s) := by
      have heq0 : (Polynomial.evalRingHom 0).comp homogenizeHom = C.comp (eval 0) := by
        apply MvPolynomial.ringHom_ext <;> intro _ <;> simp [homogenizeHom]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using RingHom.congr_fun heq0 s
    have hev1 := heval1 s
    rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg, Polynomial.eval_C, hc0] at hev1
    exact hev1.symm
  have hs0_eq : s₀ = C (eval 0 s₀) := hs_const (by have : k₀ ≤ K := le_max_left _ _; omega)
  have hs1_eq : s₁ = C (eval 0 s₁) := hs_const (by have : k₁ ≤ L := le_max_left _ _; omega)
  have hs2_eq : s₂ = C (eval 0 s₂) := hs_const (by have : k₂ ≤ L := le_max_right _ _; omega)
  have hs3_eq : s₃ = 0 := by
    have hev1 := heval1 s₃; rw [show homogenizeHom s₃ = 0 from hQ3_0, Polynomial.eval_zero] at hev1
    exact hev1.symm
  rw [hs0_eq, hs1_eq, hs2_eq, hs3_eq] at heq
  have hc1_nonneg : 0 ≤ eval 0 s₁ := isSumSq_eval_nonneg hs₁ 0
  have hev_00 := congrArg (eval ![0, 0]) heq
  have hev_20 := congrArg (eval ![2, 0]) heq
  simp only [map_sub, map_add, map_mul, map_natCast, map_zero, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev_00 hev_20
  linarith

/-- **Jacobi–Prestel Compact Non-Archimedean Counterexample**: the finite generator set
`hyperbolaSectorSet` in `MvPolynomial (Fin 2) ℝ` cuts out a nonempty compact semialgebraic locus
`basicClosedSet hyperbolaSectorSet` on which `3 - X 0` is strictly positive, yet
`AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet` is not Archimedean and omits `3 - X 0`
(while `3 - X 0 ∈ Subsemiring.preorderingClosure hyperbolaSectorSet` by Schmüdgen's theorem). -/
theorem isCompact_and_not_isArchimedeanQuadraticModule_hyperbolaSectorSet :
    (basicClosedSet hyperbolaSectorSet).Nonempty ∧
      IsCompact (basicClosedSet hyperbolaSectorSet) ∧
      ¬ (AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet).IsArchimedeanQuadraticModule ∧
      (∀ x ∈ basicClosedSet hyperbolaSectorSet, 0 < eval x (3 - X 0)) ∧
      (3 - X 0 : MvPolynomial (Fin 2) ℝ) ∉
        AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet ∧
      (3 - X 0 : MvPolynomial (Fin 2) ℝ) ∈ Subsemiring.preorderingClosure hyperbolaSectorSet := by
  have hne : ![1, 1] ∈ basicClosedSet hyperbolaSectorSet := by
    rintro g (rfl | rfl | rfl) <;> norm_num
  have hsub_box : basicClosedSet hyperbolaSectorSet ⊆
      Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (1 / 2 : ℝ) 2 := by
    intro x hx i _
    have hx0 : 0 ≤ eval x (X 0 - C (1 / 2)) := hx _ (Or.inl rfl)
    have hx1 : 0 ≤ eval x (X 1 - C (1 / 2)) := hx _ (Or.inr (Or.inl rfl))
    have hx01 : 0 ≤ eval x (1 - X 0 * X 1) := hx _ (Or.inr (Or.inr rfl))
    simp only [map_sub, map_one, map_mul, eval_X, eval_C] at hx0 hx1 hx01
    fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; nlinarith⟩
  have hcompact : IsCompact (basicClosedSet hyperbolaSectorSet) :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      (isClosed_basicClosedSet hyperbolaSectorSet) hsub_box
  have hpos (x : Fin 2 → ℝ) (hx : x ∈ basicClosedSet hyperbolaSectorSet) :
      0 < eval x (3 - X 0) := by
    have hx0 : x 0 ≤ 2 := (hsub_box hx 0 (Set.mem_univ 0)).2
    simp only [map_sub, map_ofNat, eval_X]; linarith
  have hnot_3 : (3 - X 0 : MvPolynomial (Fin 2) ℝ) ∉
      AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet := by
    simpa using nat_sub_X_notMem_quadraticModuleClosure_hyperbolaSectorSet 3
  have hnot_arch :
      ¬ (AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet).IsArchimedeanQuadraticModule :=
    fun hArch ↦ hnot_3 (mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch
      (basicClosedSet_quadraticModuleClosure hyperbolaSectorSet ▸ hpos))
  exact ⟨⟨![1, 1], hne⟩, hcompact, hnot_arch, hpos, hnot_3,
    mem_preorderingClosure_of_isCompact_of_forall_eval_pos
      (((Set.finite_singleton _).insert _).insert _) hcompact hpos⟩

end JacobiPrestelCounterexample

end MvPolynomial
