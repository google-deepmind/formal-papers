module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Nat.Periodic

/-!
# Matrix Power Word Counts, Periodic-Point Trace Formulas, and Mixing of Markov Shifts

`ℕ`-matrix powers, irreducibility, and primitivity (with `@[simp]` bridges to `Matrix.IsIrreducible`
and `Matrix.IsPrimitive`), locally `M`-admissible word counts and language agreement under
essentiality, periodic-point bijections with closed walks and matrix trace formulas, and
characterizations of topological transitivity and mixing of Markov shifts, with `Bool` witnesses.

## Main declarations
* `Matrix.natPow`, `Matrix.IsIrreducibleNat`, `Matrix.IsPrimitiveNat`,
  `Matrix.isIrreducible_map_natCast_iff`, `Matrix.isPrimitive_map_natCast_iff`.
* `SymbolicDynamics.FullShift`: `admissibleWords`, `admissibleWordsBetween`,
  `natCard_admissibleWordsBetween`, `natCard_admissibleWords`,
  `image_prefix_oneSidedMarkovShift_eq_admissibleWords`,
  `image_prefix_twoSidedMarkovShift_eq_admissibleWords`, `sinkMarkovMatrix`, `closedWalks`,
  `oneSidedPeriodicPtsEquivClosedWalks`, `twoSidedPeriodicPtsEquivClosedWalks`,
  `natCard_periodicPts_oneSidedMarkovShift`, `natCard_periodicPts_twoSidedMarkovShift`.
* `Dynamics.isTopologicallyTransitive_iff_pos_preimage`, and in `SymbolicDynamics.FullShift`:
  `isTopologicallyTransitive_oneSidedMarkovShift_iff`,
  `isTopologicallyTransitive_oneSidedMarkovShift_iff_pos_preimage`,
  `isTopologicallyMixing_oneSidedMarkovShift_iff`,
  `isTopologicallyTransitive_twoSidedMarkovShift_iff`,
  `isTopologicallyTransitive_twoSidedMarkovShift_iff_pos_preimage`,
  `isTopologicallyMixing_twoSidedMarkovShift_iff`, `goldenMeanMarkovMatrix`, `swapMarkovMatrix`,
  `not_isIrreducibleNat_one_bool`, `one_bool_markovShifts_not_transitive`.

## References

* Vicente Saavedra-Araya, *Distribution of integers with digit restrictions via Markov chains*,
  arXiv:2411.07418 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Set

namespace Matrix
section IrreduciblePrimitive
variable {A : Type*} [Fintype A]
/-- Natural-number matrix power `M^n` defined without requiring `[DecidableEq A]`. -/
noncomputable def natPow (M : Matrix A A ℕ) : ℕ → Matrix A A ℕ
  | 0 => by classical exact 1
  | n + 1 => natPow M n * M

/-- Zeroth power `M.natPow 0` equals the identity matrix. -/
@[simp] theorem natPow_zero (M : Matrix A A ℕ) : M.natPow 0 = by classical exact 1 := rfl

/-- Successor recurrence `M.natPow (n + 1) = M.natPow n * M`. -/
@[simp] theorem natPow_succ (M : Matrix A A ℕ) (n : ℕ) : M.natPow (n + 1) = M.natPow n * M := rfl

/-- When `[DecidableEq A]` is available, `Matrix.natPow M n` coincides with `M ^ n`. -/
@[simp] theorem natPow_eq_pow [DecidableEq A] (M : Matrix A A ℕ) (n : ℕ) : M.natPow n = M ^ n := by
  induction n with
  | zero => ext i j; simp [natPow, Matrix.one_apply]
  | succ n ih => rw [natPow_succ, ih, pow_succ]

/-- Left-multiplication recurrence `M.natPow (n + 1) = M * M.natPow n`. -/
theorem natPow_succ' (M : Matrix A A ℕ) (n : ℕ) : M.natPow (n + 1) = M * M.natPow n := by
  classical rw [natPow_eq_pow, natPow_eq_pow, pow_succ']

/-- A square `ℕ`-matrix `M` is **irreducible** if `∀ a b, ∃ k ≥ 1, 0 < (M.natPow k) a b`. -/
def IsIrreducibleNat (M : Matrix A A ℕ) : Prop := ∀ a b : A, ∃ k ≥ 1, 0 < (M.natPow k) a b

/-- Definitional expansion of `Matrix.IsIrreducibleNat`. -/
theorem isIrreducibleNat_def (M : Matrix A A ℕ) :
    M.IsIrreducibleNat = ∀ a b : A, ∃ k ≥ 1, 0 < (M.natPow k) a b := rfl

/-- Characterization of `Matrix.IsIrreducibleNat` via positive entries of `M.natPow k`. -/
@[simp, grind =] theorem isIrreducibleNat_iff {M : Matrix A A ℕ} :
    M.IsIrreducibleNat ↔ ∀ a b : A, ∃ k ≥ 1, 0 < (M.natPow k) a b := Iff.rfl

/-- Characterization of `Matrix.IsIrreducibleNat` in terms of `M ^ k` under `[DecidableEq A]`. -/
theorem isIrreducibleNat_iff_pow [DecidableEq A] {M : Matrix A A ℕ} :
    M.IsIrreducibleNat ↔ ∀ a b : A, ∃ k ≥ 1, 0 < (M ^ k) a b := by simp [IsIrreducibleNat]

/-- A square `ℕ`-matrix `M` is **primitive** if `∃ K ≥ 1, ∀ a b, 0 < (M.natPow K) a b`. -/
def IsPrimitiveNat (M : Matrix A A ℕ) : Prop := ∃ K ≥ 1, ∀ a b : A, 0 < (M.natPow K) a b

/-- Definitional expansion of `Matrix.IsPrimitiveNat`. -/
theorem isPrimitiveNat_def (M : Matrix A A ℕ) :
    M.IsPrimitiveNat = ∃ K ≥ 1, ∀ a b : A, 0 < (M.natPow K) a b := rfl

/-- Characterization of `Matrix.IsPrimitiveNat` via a uniformly positive power `M.natPow K`. -/
@[simp, grind =] theorem isPrimitiveNat_iff {M : Matrix A A ℕ} :
    M.IsPrimitiveNat ↔ ∃ K ≥ 1, ∀ a b : A, 0 < (M.natPow K) a b := Iff.rfl

/-- Characterization of `Matrix.IsPrimitiveNat` in terms of `M ^ K` under `[DecidableEq A]`. -/
theorem isPrimitiveNat_iff_pow [DecidableEq A] {M : Matrix A A ℕ} :
    M.IsPrimitiveNat ↔ ∃ K ≥ 1, ∀ a b : A, 0 < (M ^ K) a b := by simp [IsPrimitiveNat]

/-- Every primitive `ℕ`-matrix is irreducible. -/
theorem IsPrimitiveNat.isIrreducibleNat {M : Matrix A A ℕ} (hM : M.IsPrimitiveNat) :
    M.IsIrreducibleNat := fun a b ↦ let ⟨K, hK, hpos⟩ := hM; ⟨K, hK, hpos a b⟩

/-- Positive entries of `M.natPow K` persist for `m ≥ K` when every row of `M` has a positive entry.
-/
theorem natPow_pos_of_le_of_row_pos {M : Matrix A A ℕ} {K : ℕ}
    (hK : ∀ a b : A, 0 < (M.natPow K) a b) (hrow : ∀ a : A, ∃ c : A, 0 < M a c)
    {m : ℕ} (hm : K ≤ m) (a b : A) : 0 < (M.natPow m) a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d generalizing a b with
  | zero => simpa using hK a b
  | succ d ih =>
    obtain ⟨c, hc⟩ := hrow a; rw [Nat.add_succ, natPow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (Nat.mul_pos hc (ih c b))
      (Finset.single_le_sum (f := fun j ↦ M a j * M.natPow (K + d) j b)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))

/-- Layer-1 bridge: `(M.map Nat.cast).IsIrreducible ↔ M.IsIrreducibleNat` over strict ordered rings.
-/
@[simp] theorem isIrreducible_map_natCast_iff {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : Matrix A A ℕ} :
    (M.map (Nat.cast : ℕ → R)).IsIrreducible ↔ M.IsIrreducibleNat := by
  classical
  rw [Matrix.isIrreducible_iff_exists_pow_pos (A := M.map (Nat.cast : ℕ → R))
    (fun i j ↦ Nat.cast_nonneg (M i j)), isIrreducibleNat_iff_pow]
  refine forall₂_congr fun a b ↦ exists_congr fun k ↦ ?_
  rw [gt_iff_lt, ge_iff_le, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero,
    show (M.map (Nat.cast : ℕ → R)) ^ k = (M ^ k).map (Nat.cast : ℕ → R) from
      (Matrix.map_pow M (Nat.castRingHom R) k).symm,
    Matrix.map_apply, Nat.cast_pos]

/-- Layer-1 bridge: `(M.map Nat.cast).IsPrimitive ↔ M.IsPrimitiveNat` over strict ordered rings. -/
@[simp] theorem isPrimitive_map_natCast_iff {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq A] {M : Matrix A A ℕ} :
    (M.map (Nat.cast : ℕ → R)).IsPrimitive ↔ M.IsPrimitiveNat := by
  rw [Matrix.isPrimitive_iff, isPrimitiveNat_iff_pow]
  refine ⟨fun ⟨_, K, hK, hpos⟩ ↦ ⟨K, hK, fun a b ↦ ?_⟩,
    fun ⟨K, hK, hpos⟩ ↦ ⟨fun i j ↦ by simp, K, hK, fun a b ↦ ?_⟩⟩
  · have h := hpos a b
    rwa [show (M.map (Nat.cast : ℕ → R)) ^ K = (M ^ K).map (Nat.cast : ℕ → R) from
      (Matrix.map_pow M (Nat.castRingHom R) K).symm, Matrix.map_apply, Nat.cast_pos] at h
  · rw [show (M.map (Nat.cast : ℕ → R)) ^ K = (M ^ K).map (Nat.cast : ℕ → R) from
      (Matrix.map_pow M (Nat.castRingHom R) K).symm, Matrix.map_apply, Nat.cast_pos]
    exact hpos a b
end IrreduciblePrimitive
end Matrix

namespace Dynamics
/-- On any `T₂` space `X`, a continuous map `f : X → X` satisfies `IsTopologicallyTransitive f`
iff for all nonempty open `U, V ⊆ X` there exists `k ≥ 1` with `(U ∩ f^[k] ⁻¹' V).Nonempty`. -/
theorem isTopologicallyTransitive_iff_pos_preimage {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} (hf : Continuous f) :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ k ≥ 1, (U ∩ f^[k] ⁻¹' V).Nonempty := by
  rw [isTopologicallyTransitive_iff_preimage]
  refine ⟨fun htr U V hU hUne hV hVne ↦ ?_, fun hpos U V hU hUne hV hVne ↦ by
    obtain ⟨k, _, hk⟩ := hpos U V hU hUne hV hVne; exact ⟨k, hk⟩⟩
  by_cases hsub : Subsingleton X
  · rcases hUne with ⟨x, hxU⟩; rcases hVne with ⟨y, hyV⟩
    exact ⟨1, le_rfl, x, hxU, by simpa [Subsingleton.elim (f x) y] using hyV⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_cases hpair : ∃ x ∈ U, ∃ y ∈ V, x ≠ y
    · obtain ⟨x, hxU, y, hyV, hxy⟩ := hpair
      obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hyV₀, hdisj⟩ := t2_separation hxy
      obtain ⟨k, z, hzU, hzV⟩ := htr (U ∩ U₀) (V ∩ V₀)
        (hU.inter hU₀) ⟨x, hxU, hxU₀⟩ (hV.inter hV₀) ⟨y, hyV, hyV₀⟩
      refine ⟨k, by_contra fun hk0 ↦ ?_, z, hzU.1, hzV.1⟩
      have hzV₀ : f^[k] z ∈ V ∩ V₀ := hzV
      rw [show k = 0 by omega] at hzV₀; exact hdisj.le_bot ⟨hzU.2, hzV₀.2⟩
    · rcases hUne with ⟨x, hxU⟩; rcases hVne with ⟨v, hv⟩
      obtain rfl : x = v := by_contra fun hne ↦ hpair ⟨x, hxU, v, hv, hne⟩
      have hU_eq : U = {x} := Subset.antisymm
        (fun u hu ↦ by_contra fun hne ↦ hpair ⟨u, hu, x, hv, hne⟩) (singleton_subset_iff.mpr hxU)
      have hV_eq : V = {x} := Subset.antisymm
        (fun y hy ↦ by_contra fun hne ↦ hpair ⟨x, hxU, y, hy, Ne.symm hne⟩)
        (singleton_subset_iff.mpr hv)
      subst hU_eq hV_eq; obtain ⟨c, hc_ne⟩ := exists_ne x
      have hcompl : IsOpen ({x}ᶜ : Set X) := isClosed_singleton.isOpen_compl
      obtain ⟨m, w, hw_ne, hwm⟩ := htr {x}ᶜ {x} hcompl ⟨c, hc_ne⟩ hU ⟨x, rfl⟩
      let O : Set X := {x}ᶜ ∩ f^[m] ⁻¹' {x}
      obtain ⟨r, u, hu_eq, hur⟩ := htr {x} O hU ⟨x, rfl⟩
        (hcompl.inter (hU.preimage (hf.iterate m))) ⟨w, hw_ne, hwm⟩
      rw [mem_singleton_iff.mp hu_eq] at hur; have hurO : f^[r] x ∈ O := hur
      have hr : 1 ≤ r := by_contra fun hr0 ↦ by rw [show r = 0 by omega] at hurO; exact hurO.1 rfl
      refine ⟨m + r, by omega, x, rfl, ?_⟩
      change f^[m + r] x ∈ ({x} : Set X); rw [Function.iterate_add_apply]; exact hurO.2

/-- Topological transitivity descends along continuous surjective semiconjugacies. -/
theorem IsTopologicallyTransitive.of_semiconjugate {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y} {π : X → Y}
    (htr : IsTopologicallyTransitive f) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hcomm : Function.Semiconj π f g) : IsTopologicallyTransitive g := by
  rw [isTopologicallyTransitive_iff_preimage] at htr ⊢
  intro U V hU ⟨y₁, hy₁⟩ hV ⟨y₂, hy₂⟩; obtain ⟨x₁, rfl⟩ := hsurj y₁; obtain ⟨x₂, rfl⟩ := hsurj y₂
  obtain ⟨n, z, hzU, hzV⟩ := htr (π ⁻¹' U) (π ⁻¹' V) (hU.preimage hπ) ⟨x₁, hy₁⟩
    (hV.preimage hπ) ⟨x₂, hy₂⟩
  exact ⟨n, π z, hzU, by change g^[n] (π z) ∈ V; rw [← hcomm.iterate_right n z]; exact hzV⟩

/-- Topological mixing descends along continuous surjective semiconjugacies. -/
theorem IsTopologicallyMixing.of_semiconjugate {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y} {π : X → Y}
    (hmix : IsTopologicallyMixing f) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hcomm : Function.Semiconj π f g) : IsTopologicallyMixing g := by
  rw [isTopologicallyMixing_iff_preimage] at hmix ⊢
  intro U V hU ⟨y₁, hy₁⟩ hV ⟨y₂, hy₂⟩; obtain ⟨x₁, rfl⟩ := hsurj y₁; obtain ⟨x₂, rfl⟩ := hsurj y₂
  obtain ⟨N, hN⟩ := hmix (π ⁻¹' U) (π ⁻¹' V) (hU.preimage hπ) ⟨x₁, hy₁⟩
    (hV.preimage hπ) ⟨x₂, hy₂⟩
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨z, hzU, hzV⟩ := hN n hn
  exact ⟨π z, hzU, by change g^[n] (π z) ∈ V; rw [← hcomm.iterate_right n z]; exact hzV⟩
end Dynamics

namespace SymbolicDynamics.FullShift
/-! ### Part 1: Locally admissible words, cardinalities, and language agreement -/
section AdmissibleWordsDefs
variable {A : Type*}
/-- The set `W_{n+1}(M)` of **locally `M`-admissible words** of length `n + 1`. -/
def admissibleWords (M : Matrix A A ℕ) (n : ℕ) : Set (Fin (n + 1) → A) :=
  {w | ∀ k : Fin n, M (w k.castSucc) (w k.succ) = 1}

/-- Definitional expansion of `admissibleWords`. -/
theorem admissibleWords_def (M : Matrix A A ℕ) (n : ℕ) :
    admissibleWords M n = {w | ∀ k : Fin n, M (w k.castSucc) (w k.succ) = 1} := rfl

/-- Membership characterization for `admissibleWords M n`. -/
@[simp, grind =] theorem mem_admissibleWords_iff {M : Matrix A A ℕ} {n : ℕ} {w : Fin (n + 1) → A} :
    w ∈ admissibleWords M n ↔ ∀ k : Fin n, M (w k.castSucc) (w k.succ) = 1 := Iff.rfl

/-- The set `W_{n+1}(M; a, b)` of locally `M`-admissible words from `a` to `b`. -/
def admissibleWordsBetween (M : Matrix A A ℕ) (n : ℕ) (a b : A) : Set (Fin (n + 1) → A) :=
  {w | w ∈ admissibleWords M n ∧ w 0 = a ∧ w (Fin.last n) = b}

/-- Definitional expansion of `admissibleWordsBetween`. -/
theorem admissibleWordsBetween_def (M : Matrix A A ℕ) (n : ℕ) (a b : A) :
    admissibleWordsBetween M n a b =
      {w | w ∈ admissibleWords M n ∧ w 0 = a ∧ w (Fin.last n) = b} := rfl

/-- Membership characterization for `admissibleWordsBetween M n a b`. -/
@[simp, grind =] theorem mem_admissibleWordsBetween_iff {M : Matrix A A ℕ} {n : ℕ} {a b : A}
    {w : Fin (n + 1) → A} :
    w ∈ admissibleWordsBetween M n a b ↔
      w ∈ admissibleWords M n ∧ w 0 = a ∧ w (Fin.last n) = b := Iff.rfl

/-- The set `C_p(M)` of **closed `M`-walks** of length `p` (`0 < p`). -/
def closedWalks (M : Matrix A A ℕ) {p : ℕ} (hp : 0 < p) : Set (Fin p → A) :=
  {w | ∀ k : Fin p, M (w k) (w ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩) = 1}

/-- Definitional expansion of `closedWalks`. -/
theorem closedWalks_def (M : Matrix A A ℕ) {p : ℕ} (hp : 0 < p) :
    closedWalks M hp =
      {w | ∀ k : Fin p, M (w k) (w ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩) = 1} := rfl

/-- Membership characterization for `closedWalks M hp`. -/
@[simp, grind =] theorem mem_closedWalks_iff {M : Matrix A A ℕ} {p : ℕ} {hp : 0 < p}
    {w : Fin p → A} :
    w ∈ closedWalks M hp ↔
      ∀ k : Fin p, M (w k) (w ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩) = 1 := Iff.rfl
end AdmissibleWordsDefs
section WordCounts
variable {A : Type*}
private def admissibleWordsStepEquiv (M : Matrix A A ℕ) (n : ℕ) (a b : A) :
    admissibleWordsBetween M (n + 1) a b ≃
      Σ c : A, admissibleWordsBetween M n a c × PLift (M c b = 1) where
  toFun w :=
    ⟨w.val (Fin.castSucc (Fin.last n)),
      ⟨⟨fun i ↦ w.val i.castSucc,
        ⟨fun k ↦ by simpa [← Fin.castSucc_succ] using w.property.1 k.castSucc, w.property.2.1,
            rfl⟩⟩,
       PLift.up (by have hk :=
           w.property.1 (Fin.last n); rwa [Fin.succ_last, w.property.2.2] at hk)⟩⟩
  invFun s :=
    ⟨@Fin.snoc (n + 1) (fun _ ↦ A) s.2.1.val b,
      ⟨fun k ↦ by
        by_cases hk : k.val < n
        · rw [show k = (⟨k.val, hk⟩ : Fin n).castSucc from rfl, ← Fin.castSucc_succ,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact s.2.1.property.1 ⟨k.val, hk⟩
        · obtain rfl : k = Fin.last n := Fin.ext (by simp; omega)
          rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, s.2.1.property.2.2]; exact
              s.2.2.down,
       by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, s.2.1.property.2.1], Fin.snoc_last _ _⟩⟩
  left_inv w := by
    ext i; exact Fin.lastCases (by simp [w.property.2.2]) (fun _ ↦ by simp) i
  right_inv s := by
    rcases s with ⟨c, ⟨⟨u, hu, hu0, hun⟩, ⟨hcb⟩⟩⟩
    have hc : @Fin.snoc (n + 1) (fun _ ↦ A) u b (Fin.castSucc (Fin.last n)) = c := by
      rw [Fin.snoc_castSucc, hun]
    refine Sigma.ext hc ?_; subst hc; refine heq_of_eq (Prod.ext ?_ rfl)
    ext i; simp

private def closedWalksEquivDiagWords (M : Matrix A A ℕ) {p : ℕ} (hp : 0 < p) :
    closedWalks M hp ≃ Σ a : A, admissibleWordsBetween M p a a where
  toFun w :=
    ⟨w.val ⟨0, hp⟩, ⟨@Fin.snoc p (fun _ ↦ A) w.val (w.val ⟨0, hp⟩),
      ⟨fun k ↦ by
        rw [Fin.snoc_castSucc]
        by_cases hk : k.val + 1 < p
        · rw [show k.succ = (⟨k.val + 1, hk⟩ : Fin p).castSucc from rfl, Fin.snoc_castSucc]
          simpa [Nat.mod_eq_of_lt hk] using w.property k
        · have hkeq : k.val + 1 = p := by omega
          rw [show k.succ = Fin.last p from Fin.ext (by simp [hkeq]), Fin.snoc_last]
          simpa [hkeq] using w.property k,
       by rw [show (0 : Fin (p + 1)) = (⟨0, hp⟩ : Fin p).castSucc from rfl, Fin.snoc_castSucc],
       Fin.snoc_last _ _⟩⟩⟩
  invFun s :=
    ⟨fun k ↦ s.2.val k.castSucc, fun k ↦ by
      dsimp only; have hk_adm := s.2.property.1 k
      by_cases hlt : k.val + 1 < p
      · rwa [show (⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p).castSucc = k.succ from
          Fin.ext (by simp [Nat.mod_eq_of_lt hlt])]
      · have hkeq : k.val + 1 = p := by omega
        rw [show (⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p).castSucc = 0 from
          Fin.ext (by simp [hkeq]), s.2.property.2.1]
        rwa [show k.succ = Fin.last p from Fin.ext (by simp [hkeq]), s.2.property.2.2] at hk_adm⟩
  left_inv w := by ext k; simp
  right_inv s := by
    rcases s with ⟨a, ⟨u, hu, hu0, hup⟩⟩
    have ha0 : u (⟨0, hp⟩ : Fin p).castSucc = a := hu0
    refine Sigma.ext ha0 ?_; subst ha0; refine heq_of_eq ?_
    ext i; exact Fin.lastCases (by simp [hup]) (fun _ ↦ by simp) i

variable [Fintype A]
/-- **Matrix-power word count**: for a `{0, 1}`-matrix `M`, `|W_{n+1}(M; a, b)| = (M.natPow n) a b`.
-/
theorem natCard_admissibleWordsBetween {M : Matrix A A ℕ} (hM : M.IsZeroOne) (n : ℕ) (a b : A) :
    Nat.card (admissibleWordsBetween M n a b) = (M.natPow n) a b := by
  classical
  induction n generalizing a b with
  | zero =>
    have heq : Nat.card (admissibleWordsBetween M 0 a b) = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab
        have : Unique (admissibleWordsBetween M 0 a a) :=
          { default := ⟨fun _ ↦ a, ⟨fun k ↦ Fin.elim0 k, rfl, rfl⟩⟩
            uniq := fun w ↦ by ext i; obtain rfl := Fin.eq_zero i; exact w.property.2.1 }
        simp
      · have : IsEmpty (admissibleWordsBetween M 0 a b) :=
          ⟨fun w ↦ hab (w.property.2.1.symm.trans w.property.2.2)⟩
        simp [hab]
    simpa [Matrix.one_apply] using heq
  | succ n ih =>
    rw [Nat.card_congr (admissibleWordsStepEquiv M n a b), Nat.card_sigma, Matrix.natPow_succ,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Nat.card_prod, ih a c]
    rcases hM c b with h0 | h1
    · have : IsEmpty (PLift (M c b = 1)) := ⟨fun ⟨h⟩ ↦ by omega⟩; simp [h0]
    · have : Unique (PLift (M c b = 1)) := ⟨⟨PLift.up h1⟩, fun _ ↦ rfl⟩; simp [h1]

/-- `[DecidableEq A]` specialization of `natCard_admissibleWordsBetween` in terms of `M ^ n`. -/
theorem natCard_admissibleWordsBetween_pow [DecidableEq A] {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (n : ℕ) (a b : A) : Nat.card (admissibleWordsBetween M n a b) = (M ^ n) a b := by
  rw [natCard_admissibleWordsBetween hM, Matrix.natPow_eq_pow]

/-- Total cardinality of `admissibleWords M n`: `|W_{n+1}(M)| = ∑ a, ∑ b, (M.natPow n) a b`. -/
theorem natCard_admissibleWords {M : Matrix A A ℕ} (hM : M.IsZeroOne) (n : ℕ) :
    Nat.card (admissibleWords M n) = ∑ a : A, ∑ b : A, (M.natPow n) a b := by
  classical
  have e : admissibleWords M n ≃ Σ p : A × A, admissibleWordsBetween M n p.1 p.2 :=
    { toFun := fun w ↦ ⟨(w.val 0, w.val (Fin.last n)), ⟨w.val, w.property, rfl, rfl⟩⟩
      invFun := fun s ↦ ⟨s.2.val, s.2.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, ha, hb⟩⟩ ↦ by dsimp only at ha hb; subst ha hb; rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simpa using natCard_admissibleWordsBetween hM n a b

/-- `[DecidableEq A]` specialization of `natCard_admissibleWords` in terms of `M ^ n`. -/
theorem natCard_admissibleWords_pow [DecidableEq A] {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (n : ℕ) : Nat.card (admissibleWords M n) = ∑ a : A, ∑ b : A, (M ^ n) a b := by
  rw [natCard_admissibleWords hM]; simp

/-- `(M.natPow n) a b > 0` if and only if `admissibleWordsBetween M n a b` is nonempty. -/
theorem natPow_pos_iff_admissibleWordsBetween_nonempty {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (n : ℕ) (a b : A) : 0 < (M.natPow n) a b ↔ (admissibleWordsBetween M n a b).Nonempty := by
  rw [← natCard_admissibleWordsBetween hM, Nat.card_pos_iff]
  exact ⟨fun ⟨h, _⟩ ↦ nonempty_subtype.mp h, fun h ↦ ⟨nonempty_subtype.mpr h, inferInstance⟩⟩
end WordCounts
section LanguageAgreement
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
/-- Restricting `oneSidedMarkovShift M` to `{0, …, n}` produces locally `M`-admissible words. -/
theorem image_prefix_oneSidedMarkovShift_subset_admissibleWords (M : Matrix A A ℕ) (n : ℕ) :
    (fun x : ℕ → A ↦ fun i : Fin (n + 1) ↦ x i.val) ''
        (oneSidedMarkovShift M : Set (ℕ → A)) ⊆ admissibleWords M n := by
  rintro _ ⟨x, hx, rfl⟩ k; exact hx k.val

/-- Under **row-essentiality** (`∀ a, ∃ b, M a b = 1`), the length-`(n + 1)` prefixes of
`oneSidedMarkovShift M` coincide with `admissibleWords M n`. -/
theorem image_prefix_oneSidedMarkovShift_eq_admissibleWords {M : Matrix A A ℕ}
    (hrow : ∀ a : A, ∃ b : A, M a b = 1) (n : ℕ) :
    (fun x : ℕ → A ↦ fun i : Fin (n + 1) ↦ x i.val) ''
        (oneSidedMarkovShift M : Set (ℕ → A)) = admissibleWords M n := by
  refine Subset.antisymm (image_prefix_oneSidedMarkovShift_subset_admissibleWords M n) fun w hw ↦ ?_
  choose next hnext using hrow
  let tail : ℕ → A := fun m ↦ next^[m] (w (Fin.last n))
  let x : ℕ → A := fun k ↦ if hk : k ≤ n then w ⟨k, Nat.lt_succ_of_le hk⟩ else tail (k - n)
  refine ⟨x, fun k ↦ ?_, funext fun i ↦ dite_eq_left (Nat.le_of_lt_succ i.isLt)⟩; dsimp only [x]
  by_cases hk : k < n
  · simp only [hk.le, show k + 1 ≤ n from hk, ↓reduceDIte]; exact hw ⟨k, hk⟩
  · by_cases hkn : k = n
    · subst hkn
      simp only [le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceDIte, Nat.add_sub_cancel_left, tail,
        Function.iterate_one]
      exact hnext (w (Fin.last k))
    · simp only [show ¬ k ≤ n by omega, show ¬ k + 1 ≤ n by omega, ↓reduceDIte,
        show k + 1 - n = (k - n) + 1 by omega, tail, Function.iterate_succ_apply']
      exact hnext _

/-- Restricting `twoSidedMarkovShift M` to `{0, …, n}` produces locally `M`-admissible words. -/
theorem image_prefix_twoSidedMarkovShift_subset_admissibleWords (M : Matrix A A ℕ) (n : ℕ) :
    (fun x : ℤ → A ↦ fun i : Fin (n + 1) ↦ x (i.val : ℤ)) ''
        (twoSidedMarkovShift M : Set (ℤ → A)) ⊆ admissibleWords M n := by
  rintro _ ⟨x, hx, rfl⟩ k; simpa using hx (k.val : ℤ)

/-- Continuous shift-commuting projection from `twoSidedMarkovShift M` to `oneSidedMarkovShift M`.
-/
def twoToOneMarkovProj (M : Matrix A A ℕ) (x : twoSidedMarkovShift M) : oneSidedMarkovShift M :=
  ⟨fun n ↦ x.val (n : ℤ), fun n ↦ by simpa using x.property (n : ℤ)⟩

/-- Definitional expansion of `twoToOneMarkovProj`. -/
theorem twoToOneMarkovProj_def (M : Matrix A A ℕ) (x : twoSidedMarkovShift M) :
    (twoToOneMarkovProj M x).val = fun n : ℕ ↦ x.val (n : ℤ) := rfl

/-- Pointwise evaluation of `twoToOneMarkovProj M x` at coordinate `n : ℕ`. -/
@[simp, grind =] theorem coe_twoToOneMarkovProj_apply (M : Matrix A A ℕ)
    (x : twoSidedMarkovShift M) (n : ℕ) : (twoToOneMarkovProj M x).val n = x.val (n : ℤ) := rfl

/-- `twoToOneMarkovProj M` is continuous. -/
@[fun_prop] theorem continuous_twoToOneMarkovProj (M : Matrix A A ℕ) :
    Continuous (twoToOneMarkovProj M) :=
  Continuous.subtype_mk (continuous_pi fun n : ℕ ↦
    (continuous_apply (n : ℤ)).comp (continuous_subtypeVal (p := (· ∈ twoSidedMarkovShift M))))
    (fun x n ↦ by simpa using x.property (n : ℤ))

/-- `twoToOneMarkovProj M` intertwines the unit shifts. -/
theorem twoToOneMarkovProj_restrictShift_one (M : Matrix A A ℕ) :
    Function.Semiconj (twoToOneMarkovProj M) ((twoSidedMarkovShift M).restrictShift 1)
      ((oneSidedMarkovShift M).restrictShift 1) := fun x ↦ by
  apply Subtype.ext; ext n; simp [coe_twoToOneMarkovProj_apply]

/-- Under column-essentiality (`∀ a, ∃ c, M c a = 1`), `twoToOneMarkovProj M` is surjective. -/
theorem surjective_twoToOneMarkovProj {M : Matrix A A ℕ}
    (hcol : ∀ a : A, ∃ c : A, M c a = 1) : Function.Surjective (twoToOneMarkovProj M) := by
  intro y; choose prev hprev using hcol
  let z : ℤ → A := fun m ↦ if 0 ≤ m then y.val m.toNat else prev^[(-m).toNat] (y.val 0)
  refine ⟨⟨z, fun m ↦ ?_⟩, Subtype.ext (funext fun n ↦ by simp [coe_twoToOneMarkovProj_apply, z])⟩
  dsimp only [z]
  by_cases hm : m < -1
  · simp only [show ¬ 0 ≤ m by omega, show ¬ 0 ≤ m + 1 by omega, ↓reduceIte,
      show (-m).toNat = (-(m + 1)).toNat + 1 by omega, Function.iterate_succ_apply']
    exact hprev _
  · by_cases hmeq : m = -1
    · subst hmeq
      simp only [show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte, neg_neg, Int.toNat_one,
        Function.iterate_one, neg_add_cancel, le_refl, Int.toNat_zero]
      exact hprev (y.val 0)
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
      simp only [Int.natCast_nonneg, show (0 : ℤ) ≤ (k : ℤ) + 1 by omega, ↓reduceIte,
        Int.toNat_natCast, show ((k : ℤ) + 1).toNat = k + 1 by omega]
      exact y.property k

/-- Under **row-and-column essentiality**, the `{0, …, n}`-restrictions of `twoSidedMarkovShift M`
coincide with `admissibleWords M n`. -/
theorem image_prefix_twoSidedMarkovShift_eq_admissibleWords {M : Matrix A A ℕ}
    (hess : (∀ a : A, ∃ b : A, M a b = 1) ∧ (∀ a : A, ∃ c : A, M c a = 1)) (n : ℕ) :
    (fun x : ℤ → A ↦ fun i : Fin (n + 1) ↦ x (i.val : ℤ)) ''
        (twoSidedMarkovShift M : Set (ℤ → A)) = admissibleWords M n := by
  refine Subset.antisymm (image_prefix_twoSidedMarkovShift_subset_admissibleWords M n) fun w hw ↦ ?_
  rw [← image_prefix_oneSidedMarkovShift_eq_admissibleWords hess.1 n] at hw
  rcases hw with ⟨y, hy, rfl⟩; obtain ⟨x, hx⟩ := surjective_twoToOneMarkovProj hess.2 ⟨y, hy⟩
  exact ⟨x.val, x.property, funext fun i ↦ by simpa using congrFun (congrArg Subtype.val hx) i.val⟩
end LanguageAgreement
section SinkCounterexample
/-- The `2 × 2` **sink-state `{0, 1}`-matrix** on `Bool` (`false ↦ true`, `true` is a sink). -/
def sinkMarkovMatrix : Matrix Bool Bool ℕ := Matrix.of fun a b ↦ if !a && b then 1 else 0

/-- Definitional expansion of `sinkMarkovMatrix`. -/
theorem sinkMarkovMatrix_def :
    sinkMarkovMatrix = Matrix.of fun a b ↦ if !a && b then 1 else 0 := rfl

/-- Entrywise evaluation of `sinkMarkovMatrix`. -/
@[simp, grind =] theorem sinkMarkovMatrix_apply (a b : Bool) :
    sinkMarkovMatrix a b = if !a && b then 1 else 0 := rfl

/-- `sinkMarkovMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_sinkMarkovMatrix : sinkMarkovMatrix.IsZeroOne :=
  fun a b ↦ by cases a <;> cases b <;> simp

/-- Because `true` has no outgoing transition, `oneSidedMarkovShift sinkMarkovMatrix = ⊥`. -/
@[simp] theorem oneSidedMarkovShift_sinkMarkovMatrix_eq_bot :
    oneSidedMarkovShift sinkMarkovMatrix = ⊥ := by
  ext x; simp only [mem_oneSidedMarkovShift_iff, Subshift.notMem_bot, iff_false, not_forall]
  cases h0 : x 0
  · cases h1 : x 1
    · exact ⟨0, by simp [h0, h1]⟩
    · exact ⟨1, by cases h2 : x 2 <;> simp [h1]⟩
  · exact ⟨0, by cases h1 : x 1 <;> simp [h0]⟩

/-- Without row-essentiality, prefix restrictions of `oneSidedMarkovShift M` can be strictly
contained in `admissibleWords M n`: `(false, true) ∈ W_2(sinkMarkovMatrix)` while `Σ_M^+ = ∅`. -/
theorem image_prefix_oneSidedMarkovShift_sinkMarkovMatrix_ssubset :
    (fun x : ℕ → Bool ↦ fun i : Fin 2 ↦ x i.val) ''
        (oneSidedMarkovShift sinkMarkovMatrix : Set (ℕ → Bool)) ⊂
      admissibleWords sinkMarkovMatrix 1 := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨image_prefix_oneSidedMarkovShift_subset_admissibleWords sinkMarkovMatrix 1, fun hsub ↦ ?_⟩
  have hw : (fun i : Fin 2 ↦ decide (i.val = 1)) ∈ admissibleWords sinkMarkovMatrix 1 :=
    fun k ↦ by fin_cases k; simp
  have hmem := hsub hw
  rw [oneSidedMarkovShift_sinkMarkovMatrix_eq_bot, Subshift.coe_bot, image_empty] at hmem
  exact hmem
end SinkCounterexample

/-! ### Part 2: Closed walks, periodic points, and matrix trace formulas -/
section PeriodicTrace
section Helpers
variable {A : Type*}
/-- Euclidean-remainder periodic extension to `ℤ → A` of `w : Fin p → A` (`0 < p`). -/
def intPeriodicOfWalk {p : ℕ} (hp : 0 < p) (w : Fin p → A) (z : ℤ) : A :=
  w ⟨(z % (p : ℤ)).toNat, by
    have hpz : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
    have h0 := Int.emod_nonneg z hpz.ne'; have hlt := Int.emod_lt_of_pos z hpz; omega⟩

/-- Pointwise evaluation of `intPeriodicOfWalk hp w` at `z : ℤ`. -/
@[simp, grind =] theorem intPeriodicOfWalk_apply {p : ℕ} (hp : 0 < p) (w : Fin p → A) (z : ℤ) :
    intPeriodicOfWalk hp w z = w ⟨(z % (p : ℤ)).toNat, by
      have hpz : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
      have h0 := Int.emod_nonneg z hpz.ne'; have hlt := Int.emod_lt_of_pos z hpz; omega⟩ := rfl

private theorem int_periodic_eq_emod {f : ℤ → A} {p : ℕ} (hp : 0 < p)
    (hper : Function.Periodic f (p : ℤ)) (z : ℤ) :
    f ((z % (p : ℤ)).toNat : ℤ) = f z := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne'),
    ← hper.int_mul (z / (p : ℤ)) (z % (p : ℤ)), Int.cast_id, mul_comm, Int.emod_add_mul_ediv]
end Helpers
section ShiftIter
variable {A : Type*} [TopologicalSpace A] {M : Type*} [AddMonoid M]
private theorem coe_iterate_restrictShift (X : Subshift A M) (g : M) (m : ℕ) (x : X) :
    ((X.restrictShift g)^[m] x).val = shift (m • g) x.val := by
  induction m with
  | zero => ext n; simp
  | succ m ih =>
    ext n; rw [Function.iterate_succ_apply', Subshift.coe_restrictShift, shift_apply, ih,
      shift_apply, shift_apply, succ_nsmul, add_assoc]
end ShiftIter
section EquivsAndCards
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
/-- Canonical bijection between period-`p` fixed points of `oneSidedMarkovShift M` and closed
`M`-walks of length `p` (`0 < p`). -/
def oneSidedPeriodicPtsEquivClosedWalks (M : Matrix A A ℕ) {p : ℕ} (hp : 0 < p) :
    {x : oneSidedMarkovShift M // ((oneSidedMarkovShift M).restrictShift 1)^[p] x = x} ≃
      closedWalks M hp where
  toFun x :=
    ⟨fun k ↦ x.val.val k.val, fun k ↦ by
      have hper0 : x.val.val p = x.val.val 0 := by
        have h := congrFun (congrArg Subtype.val x.property) 0
        rwa [coe_iterate_restrictShift, smul_eq_mul, mul_one, shift_apply, add_zero] at h
      by_cases hlt : k.val + 1 < p
      · simp only [Nat.mod_eq_of_lt hlt]; exact x.val.property k.val
      · have hk : k.val + 1 = p := by omega
        have hstep := x.val.property k.val; rw [hk, hper0] at hstep; simpa [hk] using hstep⟩
  invFun w :=
    ⟨⟨fun n ↦ w.val ⟨n % p, Nat.mod_lt _ hp⟩, fun n ↦ by
        dsimp only
        rw [show (⟨(n + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
          ⟨(n % p + 1) % p, Nat.mod_lt _ hp⟩ by ext; simp [Nat.add_mod]]
        exact w.property ⟨n % p, Nat.mod_lt _ hp⟩⟩,
     by
       apply Subtype.ext; rw [coe_iterate_restrictShift, smul_eq_mul, mul_one]
       ext n; simp [shift_apply, add_comm p n, Nat.add_mod_right]⟩
  left_inv x := by
    ext n; refine Function.Periodic.map_mod_nat (fun m ↦ ?_) n
    have h := congrFun (congrArg Subtype.val x.property) m
    rwa [coe_iterate_restrictShift, smul_eq_mul, mul_one, shift_apply, add_comm] at h
  right_inv w := Subtype.ext (funext fun k ↦ congrArg w.val (Fin.ext (Nat.mod_eq_of_lt k.isLt)))

/-- Forward coordinate evaluation of `oneSidedPeriodicPtsEquivClosedWalks`. -/
@[simp, grind =] theorem coe_oneSidedPeriodicPtsEquivClosedWalks_apply (M : Matrix A A ℕ)
    {p : ℕ} (hp : 0 < p)
    (x : {x : oneSidedMarkovShift M // ((oneSidedMarkovShift M).restrictShift 1)^[p] x = x})
    (k : Fin p) : (oneSidedPeriodicPtsEquivClosedWalks M hp x : Fin p →
        A) k = x.val.val k.val := rfl

/-- Inverse coordinate evaluation of `oneSidedPeriodicPtsEquivClosedWalks`. -/
@[simp, grind =] theorem coe_oneSidedPeriodicPtsEquivClosedWalks_symm_apply (M : Matrix A A ℕ)
    {p : ℕ} (hp : 0 < p) (w : closedWalks M hp) (n : ℕ) :
    (((oneSidedPeriodicPtsEquivClosedWalks M hp).symm w).val : ℕ → A) n =
      w.val ⟨n % p, Nat.mod_lt _ hp⟩ := rfl

/-- Canonical bijection between period-`p` fixed points of `twoSidedMarkovShift M` and closed
`M`-walks of length `p` (`0 < p`). -/
def twoSidedPeriodicPtsEquivClosedWalks (M : Matrix A A ℕ) {p : ℕ} (hp : 0 < p) :
    {x : twoSidedMarkovShift M // ((twoSidedMarkovShift M).restrictShift 1)^[p] x = x} ≃
      closedWalks M hp where
  toFun x :=
    ⟨fun k ↦ x.val.val (k.val : ℤ), fun k ↦ by
      have hper0 : x.val.val (p : ℤ) = x.val.val 0 := by
        have h := congrFun (congrArg Subtype.val x.property) 0
        rwa [coe_iterate_restrictShift, nsmul_one, shift_apply, add_zero] at h
      by_cases hlt : k.val + 1 < p
      · simp only [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]; exact x.val.property
          (k.val : ℤ)
      · have heq : k.val + 1 = p := by omega
        have hk : (k.val : ℤ) + 1 = (p : ℤ) := by exact_mod_cast heq
        have hstep := x.val.property (k.val : ℤ); rw [hk, hper0] at hstep; simpa [heq] using hstep⟩
  invFun w :=
    ⟨⟨intPeriodicOfWalk hp w.val, fun z ↦ by
        simp only [intPeriodicOfWalk_apply]
        have hpz : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
        have h0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hpz.ne'
        let r : ℕ := (z % (p : ℤ)).toNat
        have hzr : z % (p : ℤ) = (r : ℤ) := by omega
        have hnext : ((z + 1) % (p : ℤ)).toNat = (r + 1) % p := by
          have hdiv := Int.emod_add_mul_ediv z (p : ℤ)
          have heq : z + 1 = ((r + 1 : ℕ) : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by push_cast; omega
          rw [heq, Int.add_mul_emod_self_left, ← Int.natCast_emod (r + 1) p, Int.toNat_natCast]
        have hltz : r < p := by
          have := Int.emod_lt_of_pos z hpz; omega
        rw [show (⟨((z + 1) % (p : ℤ)).toNat, _⟩ : Fin p) =
            ⟨(r + 1) % p, Nat.mod_lt _ hp⟩ from Fin.ext hnext]
        exact w.property ⟨r, hltz⟩⟩,
     by
       apply Subtype.ext; rw [coe_iterate_restrictShift, nsmul_one]
       ext z; simp only [shift_apply, intPeriodicOfWalk_apply]
       exact congrArg w.val (Fin.ext (by dsimp only; rw [Int.add_emod_left]))⟩
  left_inv x := by
    ext z; refine int_periodic_eq_emod hp (fun m ↦ ?_) z
    have h := congrFun (congrArg Subtype.val x.property) m
    rwa [coe_iterate_restrictShift, nsmul_one, shift_apply, add_comm] at h
  right_inv w := Subtype.ext (funext fun k ↦ congrArg w.val (Fin.ext (by
    dsimp only
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg k.val)
        (Int.ofNat_lt.mpr k.isLt), Int.toNat_natCast])))

/-- Forward coordinate evaluation of `twoSidedPeriodicPtsEquivClosedWalks`. -/
@[simp, grind =] theorem coe_twoSidedPeriodicPtsEquivClosedWalks_apply (M : Matrix A A ℕ)
    {p : ℕ} (hp : 0 < p)
    (x : {x : twoSidedMarkovShift M // ((twoSidedMarkovShift M).restrictShift 1)^[p] x = x})
    (k : Fin p) :
    (twoSidedPeriodicPtsEquivClosedWalks M hp x : Fin p → A) k = x.val.val (k.val : ℤ) := rfl

/-- Inverse coordinate evaluation of `twoSidedPeriodicPtsEquivClosedWalks`. -/
@[simp, grind =] theorem coe_twoSidedPeriodicPtsEquivClosedWalks_symm_apply (M : Matrix A A ℕ)
    {p : ℕ} (hp : 0 < p) (w : closedWalks M hp) (z : ℤ) :
    (((twoSidedPeriodicPtsEquivClosedWalks M hp).symm w).val : ℤ → A) z =
      intPeriodicOfWalk hp w.val z := rfl
end EquivsAndCards
section TraceCards
variable {A : Type*} [Fintype A]
/-- For a `{0, 1}`-matrix `M` and `0 < p`, `|closedWalks M hp| = Matrix.trace (M.natPow p)`. -/
theorem natCard_closedWalks {M : Matrix A A ℕ} (hM : M.IsZeroOne) {p : ℕ} (hp : 0 < p) :
    Nat.card (closedWalks M hp) = Matrix.trace (M.natPow p) := by
  classical
  rw [Nat.card_congr (closedWalksEquivDiagWords M hp), Nat.card_sigma, Matrix.trace]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simpa [Matrix.diag] using natCard_admissibleWordsBetween hM p a a

variable [TopologicalSpace A] [DiscreteTopology A]
/-- **Periodic-point matrix trace formula** for `oneSidedMarkovShift M` (`0 < p`). -/
theorem natCard_periodicPts_oneSidedMarkovShift {M : Matrix A A ℕ} (hM : M.IsZeroOne) {p : ℕ}
    (hp : 0 < p) :
    Nat.card {x : oneSidedMarkovShift M // ((oneSidedMarkovShift M).restrictShift 1)^[p] x = x} =
      Matrix.trace (M.natPow p) := by
  rw [Nat.card_congr (oneSidedPeriodicPtsEquivClosedWalks M hp), natCard_closedWalks hM hp]

/-- `[DecidableEq A]` specialization of `natCard_periodicPts_oneSidedMarkovShift` via `M ^ p`. -/
theorem natCard_periodicPts_oneSidedMarkovShift_pow [DecidableEq A] {M : Matrix A A ℕ}
    (hM : M.IsZeroOne) {p : ℕ} (hp : 0 < p) :
    Nat.card {x : oneSidedMarkovShift M // ((oneSidedMarkovShift M).restrictShift 1)^[p] x = x} =
      Matrix.trace (M ^ p) := by
  rw [natCard_periodicPts_oneSidedMarkovShift hM hp, Matrix.natPow_eq_pow]

/-- **Periodic-point matrix trace formula** for `twoSidedMarkovShift M` (`0 < p`). -/
theorem natCard_periodicPts_twoSidedMarkovShift {M : Matrix A A ℕ} (hM : M.IsZeroOne) {p : ℕ}
    (hp : 0 < p) :
    Nat.card {x : twoSidedMarkovShift M // ((twoSidedMarkovShift M).restrictShift 1)^[p] x = x} =
      Matrix.trace (M.natPow p) := by
  rw [Nat.card_congr (twoSidedPeriodicPtsEquivClosedWalks M hp), natCard_closedWalks hM hp]

/-- `[DecidableEq A]` specialization of `natCard_periodicPts_twoSidedMarkovShift` via `M ^ p`. -/
theorem natCard_periodicPts_twoSidedMarkovShift_pow [DecidableEq A] {M : Matrix A A ℕ}
    (hM : M.IsZeroOne) {p : ℕ} (hp : 0 < p) :
    Nat.card {x : twoSidedMarkovShift M // ((twoSidedMarkovShift M).restrictShift 1)^[p] x = x} =
      Matrix.trace (M ^ p) := by
  rw [natCard_periodicPts_twoSidedMarkovShift hM hp, Matrix.natPow_eq_pow]
end TraceCards
end PeriodicTrace

/-! ### Part 3: Topological transitivity and mixing of Markov shifts -/
section TransitivityAndMixing
section SpliceHelpers
variable {A : Type*}
private def spliceSeq {s : ℤ} {r : ℕ} (u : ℤ → A) (w : Fin (r + 1) → A) (v : ℤ → A) (m : ℤ) : A :=
  if m < s then u m
  else if hle : m ≤ s + (r : ℤ) then w ⟨(m - s).toNat, by omega⟩
  else v (m - (s + (r : ℤ)))

private theorem spliceSeq_step {M : Matrix A A ℕ} {s b : ℤ} {r : ℕ} (hr : 1 ≤ r)
    {u v : ℤ → A} (hu : ∀ m : ℤ, b ≤ m → m < s → M (u m) (u (m + 1)) = 1)
    (hv : ∀ m : ℤ, 0 ≤ m → M (v m) (v (m + 1)) = 1)
    {w : Fin (r + 1) → A} (hw : w ∈ admissibleWordsBetween M r (u s) (v 0))
    {m : ℤ} (hmb : b ≤ m) :
    M (spliceSeq (s := s) u w v m) (spliceSeq (s := s) u w v (m + 1)) = 1 := by
  dsimp only [spliceSeq]
  by_cases hm1 : m + 1 < s
  · simp only [show m < s by omega, hm1, ↓reduceIte]; exact hu m hmb (by omega)
  · by_cases hm2 : m < s
    · have hmeq : m + 1 = s := by omega
      have hle : m + 1 ≤ s + (r : ℤ) := by omega
      simp only [hm2, hm1, ↓reduceIte, hle, ↓reduceDIte]
      rw [(congrArg w (Fin.ext (by dsimp; omega))).trans hw.2.1, ← hmeq]; exact hu m hmb hm2
    · by_cases hm3 : m < s + (r : ℤ)
      · have hm3' : m + 1 ≤ s + (r : ℤ) := hm3
        simp only [hm2, hm1, ↓reduceIte, hm3.le, hm3', ↓reduceDIte]
        have hstep := hw.1 ⟨(m - s).toNat, by omega⟩
        rwa [show (⟨(m - s).toNat, by omega⟩ : Fin r).succ =
          ⟨(m + 1 - s).toNat, by omega⟩ from Fin.ext (by dsimp; omega)] at hstep
      · by_cases hm4 : m = s + (r : ℤ)
        · subst hm4
          have hnle : ¬ s + (r : ℤ) + 1 ≤ s + (r : ℤ) := by omega
          simp only [hm2, hm1, ↓reduceIte, le_rfl, hnle, ↓reduceDIte]
          rw [(congrArg w (Fin.ext (by dsimp; omega))).trans hw.2.2,
            congrArg v (show s + (r : ℤ) + 1 - (s + (r : ℤ)) = 0 + 1 by omega)]
          exact hv 0 le_rfl
        · simp only [hm2, hm1, ↓reduceIte, show ¬ m ≤ s + (r : ℤ) by omega,
            show ¬ m + 1 ≤ s + (r : ℤ) by omega, ↓reduceDIte]
          rw [congrArg v (show m + 1 - (s + (r : ℤ)) = (m - (s + (r : ℤ))) + 1 by omega)]
          exact hv _ (by omega)

private theorem spliceSeq_left {s : ℤ} {r : ℕ} {u v : ℤ → A} {w : Fin (r + 1) → A}
    (hw0 : w 0 = u s) {m : ℤ} (hm : m ≤ s) : spliceSeq (s := s) u w v m = u m := by
  dsimp only [spliceSeq]
  by_cases hlt : m < s
  · simp [hlt]
  · obtain rfl : m = s := by omega
    have hle : m ≤ m + (r : ℤ) := by omega
    simp only [lt_irrefl, ↓reduceIte, hle, ↓reduceDIte]
    exact (congrArg w (Fin.ext (by simp))).trans hw0

private theorem spliceSeq_right {s : ℤ} {r : ℕ} {u v : ℤ → A} {w : Fin (r + 1) → A}
    (hwr : w (Fin.last r) = v 0) {d : ℤ} (hd : 0 ≤ d) :
    spliceSeq (s := s) u w v (s + (r : ℤ) + d) = v d := by
  dsimp only [spliceSeq]
  by_cases hd0 : d = 0
  · subst hd0; rw [add_zero]
    simp only [show ¬ s + (r : ℤ) < s by omega, ↓reduceIte, le_rfl, ↓reduceDIte]
    exact (congrArg w (Fin.ext (by dsimp; omega))).trans hwr
  · simp only [show ¬ s + (r : ℤ) + d < s by omega, ↓reduceIte,
      show ¬ s + (r : ℤ) + d ≤ s + (r : ℤ) by omega, ↓reduceDIte]
    exact congrArg v (by omega)
end SpliceHelpers
section OpenNeighborhoodHelpers
variable {A : Type*} [TopologicalSpace A]
private theorem exists_prefix_subset_of_isOpen {X : Subshift A ℕ} {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ y : X, (∀ j < n, y.val j = x.val j) → y ∈ U := by
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hW_open x.val hx
  refine ⟨I.sup id + 1, Nat.succ_pos _, fun y hy ↦ hpi fun j hj ↦ ?_⟩
  rw [hy j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))]; exact (hu j hj).2

private theorem exists_symm_window_subset_of_isOpen {X : Subshift A ℤ} {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ L : ℕ, 1 ≤ L ∧
      ∀ y : X, (∀ m : ℤ, -(L : ℤ) ≤ m → m ≤ (L : ℤ) → y.val m = x.val m) → y ∈ U := by
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hW_open x.val hx
  refine ⟨I.sup Int.natAbs + 1, Nat.succ_pos _, fun y hy ↦ hpi fun m hm ↦ ?_⟩
  have habs : m.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hm
  rw [hy m (by omega) (by omega)]; exact (hu m hm).2
end OpenNeighborhoodHelpers
section PosPreimageMarkov
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
/-- Equivalence between `Dynamics.IsTopologicallyTransitive` and `∃ k ≥ 1, (U ∩ σ⁻ᵏ(V)).Nonempty`
on `oneSidedMarkovShift M`. -/
theorem isTopologicallyTransitive_oneSidedMarkovShift_iff_pos_preimage (M : Matrix A A ℕ) :
    Dynamics.IsTopologicallyTransitive ((oneSidedMarkovShift M).restrictShift 1) ↔
      ∀ U V : Set (oneSidedMarkovShift M), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ k ≥ 1, (U ∩ ((oneSidedMarkovShift M).restrictShift 1)^[k] ⁻¹' V).Nonempty :=
  Dynamics.isTopologicallyTransitive_iff_pos_preimage
    ((oneSidedMarkovShift M).continuous_restrictShift 1)

/-- Equivalence between `Dynamics.IsTopologicallyTransitive` and `∃ k ≥ 1, (U ∩ σ⁻ᵏ(V)).Nonempty`
on `twoSidedMarkovShift M`. -/
theorem isTopologicallyTransitive_twoSidedMarkovShift_iff_pos_preimage (M : Matrix A A ℕ) :
    Dynamics.IsTopologicallyTransitive ((twoSidedMarkovShift M).restrictShift 1) ↔
      ∀ U V : Set (twoSidedMarkovShift M), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ k ≥ 1, (U ∩ ((twoSidedMarkovShift M).restrictShift 1)^[k] ⁻¹' V).Nonempty :=
  Dynamics.isTopologicallyTransitive_iff_pos_preimage
    ((twoSidedMarkovShift M).continuous_restrictShift 1)

private theorem oneSidedTimeZeroCylinder_isOpen (M : Matrix A A ℕ) (a : A) :
    IsOpen {x : oneSidedMarkovShift M | x.val 0 = a} := by
  change IsOpen ((fun x : oneSidedMarkovShift M ↦ x.val 0) ⁻¹' ({a} : Set A))
  exact (isOpen_discrete ({a} : Set A)).preimage
    ((continuous_apply (0 : ℕ)).comp continuous_subtypeVal)

private theorem oneSidedTimeZeroCylinder_nonempty {M : Matrix A A ℕ}
    (hrow : ∀ a : A, ∃ b : A, M a b = 1) (a : A) :
    ({x : oneSidedMarkovShift M | x.val 0 = a}).Nonempty := by
  have hw : (fun _ : Fin 1 ↦ a) ∈ admissibleWords M 0 := fun k ↦ Fin.elim0 k
  rw [← image_prefix_oneSidedMarkovShift_eq_admissibleWords hrow 0] at hw
  rcases hw with ⟨x, hx, hxa⟩; exact ⟨⟨x, hx⟩, congrFun hxa 0⟩

private theorem oneSided_splice_mem_of_word {M : Matrix A A ℕ}
    (x y : oneSidedMarkovShift M) {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : 1 ≤ r)
    {w : Fin (r + 1) → A} (hw : w ∈ admissibleWordsBetween M r (x.val (n - 1)) (y.val 0)) :
    ∃ z : oneSidedMarkovShift M,
      (∀ j < n, z.val j = x.val j) ∧
        ((oneSidedMarkovShift M).restrictShift 1)^[n - 1 + r] z = y := by
  let u : ℤ → A := fun m ↦ x.val m.toNat; let v : ℤ → A := fun m ↦ y.val m.toNat
  let s : ℤ := ((n - 1 : ℕ) : ℤ)
  have hw' : w ∈ admissibleWordsBetween M r (u s) (v 0) := by simpa [u, v, s] using hw
  refine ⟨⟨fun j ↦ spliceSeq (s := s) u w v (j : ℤ), fun j ↦ ?_⟩, fun j hj ↦ ?_, ?_⟩
  · simpa [Nat.cast_add, Nat.cast_one] using spliceSeq_step (b := 0) hr
      (fun m hm0 _ ↦ by
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
        simpa [u, show ((k : ℤ) + 1).toNat = k + 1 by omega] using x.property k)
      (fun m hm0 ↦ by
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
        simpa [v, show ((k : ℤ) + 1).toNat = k + 1 by omega] using y.property k)
      hw' (Int.natCast_nonneg j)
  · simpa [u] using spliceSeq_left (v := v) hw'.2.1 (by omega : (j : ℤ) ≤ s)
  · apply Subtype.ext; rw [coe_iterate_restrictShift, smul_eq_mul, mul_one]
    ext m; dsimp only [shift_apply]
    simpa [v, s, Nat.cast_add, add_assoc] using
      spliceSeq_right (u := u) hw'.2.2 (Int.natCast_nonneg m)

private theorem twoSided_splice_mem_of_word {M : Matrix A A ℕ}
    (x y : twoSidedMarkovShift M) {L r : ℕ} (hr : 1 ≤ r)
    {w : Fin (r + 1) → A} (hw : w ∈ admissibleWordsBetween M r (x.val (L : ℤ)) (y.val (-(L : ℤ)))) :
    ∃ z : twoSidedMarkovShift M,
      (∀ m : ℤ, -(L : ℤ) ≤ m → m ≤ (L : ℤ) → z.val m = x.val m) ∧
      ∀ m : ℤ, -(L : ℤ) ≤ m → m ≤ (L : ℤ) →
        (((twoSidedMarkovShift M).restrictShift 1)^[2 * L + r] z).val m = y.val m := by
  let v : ℤ → A := fun d ↦ y.val (d - (L : ℤ))
  have hw' : w ∈ admissibleWordsBetween M r (x.val (L : ℤ)) (v 0) := by simpa [v] using hw
  refine ⟨⟨spliceSeq (s := (L : ℤ)) x.val w v, fun m ↦ spliceSeq_step (b := m) hr
    (fun k _ _ ↦ x.property k)
    (fun d _ ↦ by simpa [v, show d + 1 - (L : ℤ) = (d - (L : ℤ)) + 1 by omega] using y.property _)
    hw' le_rfl⟩, fun m _ hhi ↦ spliceSeq_left hw'.2.1 hhi, fun m hlo _ ↦ ?_⟩
  rw [coe_iterate_restrictShift, nsmul_one, shift_apply]
  have heq : ((2 * L + r : ℕ) : ℤ) + m = (L : ℤ) + (r : ℤ) + (m + (L : ℤ)) := by omega
  dsimp only; rw [heq, spliceSeq_right hw'.2.2 (by omega : 0 ≤ m + (L : ℤ))]
  exact congrArg y.val (by omega)
end PosPreimageMarkov
section FiniteAlphabetMixing
variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
private theorem word_nonempty_of_cylinder_hit {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    {k : ℕ} {a b : A} {z : oneSidedMarkovShift M} (hz0 : z.val 0 = a)
    (hzk : (((oneSidedMarkovShift M).restrictShift 1)^[k] z).val 0 = b) :
    0 < (M.natPow k) a b := by
  rw [coe_iterate_restrictShift, smul_eq_mul, mul_one, shift_apply, add_zero] at hzk
  exact (natPow_pos_iff_admissibleWordsBetween_nonempty hM k a b).mpr
    ⟨fun i ↦ z.val i.val, ⟨fun j ↦ z.property j.val, hz0, hzk⟩⟩

private theorem splice_into_twoSided_windows {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    {U V : Set (twoSidedMarkovShift M)} {x y : twoSidedMarkovShift M} {L : ℕ}
    (hU : ∀ z : twoSidedMarkovShift M,
      (∀ m : ℤ, -(L : ℤ) ≤ m → m ≤ (L : ℤ) → z.val m = x.val m) → z ∈ U)
    (hV : ∀ z : twoSidedMarkovShift M,
      (∀ m : ℤ, -(L : ℤ) ≤ m → m ≤ (L : ℤ) → z.val m = y.val m) → z ∈ V)
    {r : ℕ} (hr : 1 ≤ r) (hpos : 0 < (M.natPow r) (x.val (L : ℤ)) (y.val (-(L : ℤ)))) :
    (U ∩ ((twoSidedMarkovShift M).restrictShift 1)^[2 * L + r] ⁻¹' V).Nonempty := by
  obtain ⟨w, hw⟩ := (natPow_pos_iff_admissibleWordsBetween_nonempty hM r _ _).mp hpos
  obtain ⟨z, hz_U, hz_V⟩ := twoSided_splice_mem_of_word x y hr hw
  exact ⟨z, hU z hz_U, hV _ hz_V⟩

/-- **Topological transitivity characterization of one-sided Markov shifts**: under
row-essentiality (`∀ a, ∃ b, M a b = 1`) and `M.IsZeroOne`, `oneSidedMarkovShift M` is
topologically transitive iff `M.IsIrreducibleNat`. -/
theorem isTopologicallyTransitive_oneSidedMarkovShift_iff {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (hrow : ∀ a : A, ∃ b : A, M a b = 1) :
    Dynamics.IsTopologicallyTransitive ((oneSidedMarkovShift M).restrictShift 1) ↔
      M.IsIrreducibleNat := by
  rw [isTopologicallyTransitive_oneSidedMarkovShift_iff_pos_preimage]
  refine ⟨fun htr a b ↦ ?_, fun hirr U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩ ↦ ?_⟩
  · obtain ⟨k, hk, z, hz0, hzk⟩ := htr _ _
      (oneSidedTimeZeroCylinder_isOpen M a) (oneSidedTimeZeroCylinder_nonempty hrow a)
      (oneSidedTimeZeroCylinder_isOpen M b) (oneSidedTimeZeroCylinder_nonempty hrow b)
    exact ⟨k, hk, word_nonempty_of_cylinder_hit hM hz0 hzk⟩
  · obtain ⟨n, hn, hU_sub⟩ := exists_prefix_subset_of_isOpen hU hxU
    obtain ⟨r, hr, hpos⟩ := hirr (x.val (n - 1)) (y.val 0)
    obtain ⟨w, hw⟩ := (natPow_pos_iff_admissibleWordsBetween_nonempty hM r _ _).mp hpos
    obtain ⟨z, hz_pre, hz_iter⟩ := oneSided_splice_mem_of_word x y hn hr hw
    exact ⟨n - 1 + r, by omega, z, hU_sub z hz_pre, by simpa [hz_iter] using hyV⟩

/-- **Topological mixing characterization of one-sided Markov shifts**: under row-essentiality and
`M.IsZeroOne`, `oneSidedMarkovShift M` is topologically mixing iff `M.IsPrimitiveNat`. -/
theorem isTopologicallyMixing_oneSidedMarkovShift_iff {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (hrow : ∀ a : A, ∃ b : A, M a b = 1) :
    Dynamics.IsTopologicallyMixing ((oneSidedMarkovShift M).restrictShift 1) ↔
      M.IsPrimitiveNat := by
  rw [Dynamics.isTopologicallyMixing_iff_preimage]
  refine ⟨fun hmix ↦ ?_, fun ⟨K, hK, hposK⟩ U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩ ↦ ?_⟩
  · have hpair : ∀ p : A × A, ∃ N : ℕ, ∀ k ≥ N, 0 < (M.natPow k) p.1 p.2 := fun ⟨a, b⟩ ↦ by
      obtain ⟨N, hN⟩ := hmix _ _
        (oneSidedTimeZeroCylinder_isOpen M a) (oneSidedTimeZeroCylinder_nonempty hrow a)
        (oneSidedTimeZeroCylinder_isOpen M b) (oneSidedTimeZeroCylinder_nonempty hrow b)
      exact ⟨N, fun k hk ↦ let ⟨z, hz0, hzk⟩ := hN k hk; word_nonempty_of_cylinder_hit hM hz0 hzk⟩
    choose N_of hN_of using hpair
    refine ⟨Finset.univ.sup N_of + 1, Nat.succ_pos _, fun a b ↦ hN_of (a, b) _ ?_⟩
    exact le_trans (Finset.le_sup (f := N_of) (Finset.mem_univ (a, b))) (Nat.le_succ _)
  · obtain ⟨n, hn, hU_sub⟩ := exists_prefix_subset_of_isOpen hU hxU
    have hrow_pos : ∀ a : A, ∃ c : A, 0 < M a c := fun a ↦ let ⟨c, hc⟩ := hrow a; ⟨c, by omega⟩
    refine ⟨n - 1 + K, fun k hk ↦ ?_⟩; let r : ℕ := k - (n - 1)
    have hpos :=
      Matrix.natPow_pos_of_le_of_row_pos hposK hrow_pos (by omega : K ≤ r) (x.val (n - 1)) (y.val 0)
    obtain ⟨w, hw⟩ := (natPow_pos_iff_admissibleWordsBetween_nonempty hM r _ _).mp hpos
    obtain ⟨z, hz_pre, hz_iter⟩ := oneSided_splice_mem_of_word x y hn (by omega) hw
    rw [show n - 1 + r = k by omega] at hz_iter
    exact ⟨z, hU_sub z hz_pre, by simpa [hz_iter] using hyV⟩

/-- **Topological transitivity characterization of two-sided Markov shifts**: under row-and-column
essentiality and `M.IsZeroOne`, `twoSidedMarkovShift M` is topologically transitive iff
`M.IsIrreducibleNat`. -/
theorem isTopologicallyTransitive_twoSidedMarkovShift_iff {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (hess : (∀ a : A, ∃ b : A, M a b = 1) ∧ (∀ a : A, ∃ c : A, M c a = 1)) :
    Dynamics.IsTopologicallyTransitive ((twoSidedMarkovShift M).restrictShift 1) ↔
      M.IsIrreducibleNat := by
  refine ⟨fun htr ↦ (isTopologicallyTransitive_oneSidedMarkovShift_iff hM hess.1).mp <|
    htr.of_semiconjugate (continuous_twoToOneMarkovProj M) (surjective_twoToOneMarkovProj hess.2)
      (twoToOneMarkovProj_restrictShift_one M), ?_⟩
  rw [isTopologicallyTransitive_twoSidedMarkovShift_iff_pos_preimage]
  intro hirr U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨L₁, hL₁, hU_sub⟩ := exists_symm_window_subset_of_isOpen hU hxU
  obtain ⟨L₂, _, hV_sub⟩ := exists_symm_window_subset_of_isOpen hV hyV
  let L : ℕ := max L₁ L₂; have hL : 1 ≤ L := le_trans hL₁ (le_max_left _ _)
  obtain ⟨r, hr, hpos⟩ := hirr (x.val (L : ℤ)) (y.val (-(L : ℤ)))
  exact ⟨2 * L + r, by omega, splice_into_twoSided_windows hM
    (fun z hz ↦ hU_sub z fun m h1 h2 ↦ hz m (by omega) (by omega))
    (fun z hz ↦ hV_sub z fun m h1 h2 ↦ hz m (by omega) (by omega)) hr hpos⟩

/-- **Topological mixing characterization of two-sided Markov shifts**: under row-and-column
essentiality and `M.IsZeroOne`, `twoSidedMarkovShift M` is topologically mixing iff
`M.IsPrimitiveNat`. -/
theorem isTopologicallyMixing_twoSidedMarkovShift_iff {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (hess : (∀ a : A, ∃ b : A, M a b = 1) ∧ (∀ a : A, ∃ c : A, M c a = 1)) :
    Dynamics.IsTopologicallyMixing ((twoSidedMarkovShift M).restrictShift 1) ↔
      M.IsPrimitiveNat := by
  refine ⟨fun hmix ↦ (isTopologicallyMixing_oneSidedMarkovShift_iff hM hess.1).mp <|
    hmix.of_semiconjugate (continuous_twoToOneMarkovProj M) (surjective_twoToOneMarkovProj hess.2)
      (twoToOneMarkovProj_restrictShift_one M), ?_⟩
  rw [Dynamics.isTopologicallyMixing_iff_preimage]
  rintro ⟨K, hK, hposK⟩ U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨L₁, hL₁, hU_sub⟩ := exists_symm_window_subset_of_isOpen hU hxU
  obtain ⟨L₂, _, hV_sub⟩ := exists_symm_window_subset_of_isOpen hV hyV
  let L : ℕ := max L₁ L₂; have hL : 1 ≤ L := le_trans hL₁ (le_max_left _ _)
  have hrow_pos : ∀ a : A, ∃ c : A, 0 < M a c := fun a ↦ let ⟨c, hc⟩ := hess.1 a; ⟨c, by omega⟩
  refine ⟨2 * L + K, fun k hk ↦ ?_⟩; let r : ℕ := k - 2 * L
  have hhit := splice_into_twoSided_windows hM
    (fun z hz ↦ hU_sub z fun m h1 h2 ↦ hz m (by omega) (by omega))
    (fun z hz ↦ hV_sub z fun m h1 h2 ↦ hz m (by omega) (by omega)) (by omega : 1 ≤ r)
    (Matrix.natPow_pos_of_le_of_row_pos hposK hrow_pos (by omega : K ≤ r)
      (x.val (L : ℤ)) (y.val (-(L : ℤ))))
  rwa [show 2 * L + r = k by omega] at hhit
end FiniteAlphabetMixing
section BoolSeparationWitnesses
/-- The `2 × 2` **golden-mean transition matrix** on `Bool` forbidding `true → true`. -/
def goldenMeanMarkovMatrix : Matrix Bool Bool ℕ := Matrix.of fun a b ↦ if a && b then 0 else 1

/-- Definitional expansion of `goldenMeanMarkovMatrix`. -/
theorem goldenMeanMarkovMatrix_def :
    goldenMeanMarkovMatrix = Matrix.of fun a b ↦ if a && b then 0 else 1 := rfl

/-- Entrywise evaluation of `goldenMeanMarkovMatrix`. -/
@[simp, grind =] theorem goldenMeanMarkovMatrix_apply (a b : Bool) :
    goldenMeanMarkovMatrix a b = if a && b then 0 else 1 := rfl

/-- `goldenMeanMarkovMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_goldenMeanMarkovMatrix : goldenMeanMarkovMatrix.IsZeroOne :=
  fun a b ↦ by cases a <;> cases b <;> simp

/-- `goldenMeanMarkovMatrix` is primitive (`M^2` has strictly positive entries `[2, 1; 1, 1]`). -/
theorem isPrimitiveNat_goldenMeanMarkovMatrix : goldenMeanMarkovMatrix.IsPrimitiveNat := by
  rw [Matrix.isPrimitiveNat_iff_pow]
  refine ⟨2, by omega, fun a b ↦ ?_⟩; cases a <;> cases b <;> decide

/-- Both the one-sided and two-sided golden-mean Markov shifts are topologically mixing. -/
theorem isTopologicallyMixing_goldenMeanMarkovShifts :
    Dynamics.IsTopologicallyMixing
        ((oneSidedMarkovShift goldenMeanMarkovMatrix).restrictShift 1) ∧
      Dynamics.IsTopologicallyMixing
        ((twoSidedMarkovShift goldenMeanMarkovMatrix).restrictShift 1) := by
  have hrow : ∀ a : Bool, ∃ b : Bool, goldenMeanMarkovMatrix a b = 1 :=
    fun a ↦ ⟨false, by cases a <;> simp⟩
  have hcol : ∀ a : Bool, ∃ c : Bool, goldenMeanMarkovMatrix c a = 1 :=
    fun a ↦ ⟨false, by cases a <;> simp⟩
  exact ⟨(isTopologicallyMixing_oneSidedMarkovShift_iff isZeroOne_goldenMeanMarkovMatrix hrow).mpr
      isPrimitiveNat_goldenMeanMarkovMatrix,
    (isTopologicallyMixing_twoSidedMarkovShift_iff isZeroOne_goldenMeanMarkovMatrix
      ⟨hrow, hcol⟩).mpr isPrimitiveNat_goldenMeanMarkovMatrix⟩

/-- The `2 × 2` **swap transition matrix** `[[0, 1], [1, 0]]` on `Bool`, flipping `false ↔ true`. -/
def swapMarkovMatrix : Matrix Bool Bool ℕ := Matrix.of fun a b ↦ if bne a b then 1 else 0

/-- Definitional expansion of `swapMarkovMatrix`. -/
theorem swapMarkovMatrix_def :
    swapMarkovMatrix = Matrix.of fun a b ↦ if bne a b then 1 else 0 := rfl

/-- Entrywise evaluation of `swapMarkovMatrix`. -/
@[simp, grind =] theorem swapMarkovMatrix_apply (a b : Bool) :
    swapMarkovMatrix a b = if bne a b then 1 else 0 := rfl

/-- `swapMarkovMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_swapMarkovMatrix : swapMarkovMatrix.IsZeroOne :=
  fun a b ↦ by cases a <;> cases b <;> simp

/-- `swapMarkovMatrix` is irreducible (`k = 2` connects equal states, `k = 1` swaps states). -/
theorem isIrreducibleNat_swapMarkovMatrix : swapMarkovMatrix.IsIrreducibleNat := by
  rw [Matrix.isIrreducibleNat_iff_pow]; intro a b; cases a <;> cases b
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩
  · exact ⟨2, by omega, by decide⟩

/-- `swapMarkovMatrix` is **not** primitive: `(M^K)_{0,0} = 0` or `(M^K)_{0,1} = 0` for all `K`. -/
theorem not_isPrimitiveNat_swapMarkovMatrix : ¬ swapMarkovMatrix.IsPrimitiveNat := by
  have hentry : ∀ K : ℕ, ((swapMarkovMatrix ^ K) false false = if K % 2 = 0 then 1 else 0) ∧
      ((swapMarkovMatrix ^ K) false true = if K % 2 = 1 then 1 else 0) := fun K ↦ by
    induction K with
    | zero => decide
    | succ K ih =>
      have hm : ∀ b, (swapMarkovMatrix ^ (K + 1)) false b =
          (swapMarkovMatrix ^ K) false false * swapMarkovMatrix false b +
          (swapMarkovMatrix ^ K) false true * swapMarkovMatrix true b := fun b ↦ by
        rw [pow_succ, Matrix.mul_apply, Fintype.sum_bool]; omega
      rw [hm false, hm true, ih.1, ih.2]
      rcases Nat.mod_two_eq_zero_or_one K with h | h <;> simp [h, Nat.add_mod]
  rw [Matrix.isPrimitiveNat_iff_pow]; rintro ⟨K, _, hpos⟩
  have h00 := hpos false false; have h01 := hpos false true
  rw [(hentry K).1] at h00; rw [(hentry K).2] at h01
  rcases Nat.mod_two_eq_zero_or_one K with h | h <;> simp_all

/-- `[Nontrivial]` separation witness on `Bool`: both `oneSidedMarkovShift swapMarkovMatrix` and
`twoSidedMarkovShift swapMarkovMatrix` are topologically transitive yet **not** topologically
mixing. -/
theorem swapMarkovShifts_transitive_and_not_mixing :
    Dynamics.IsTopologicallyTransitive ((oneSidedMarkovShift swapMarkovMatrix).restrictShift 1) ∧
    ¬ Dynamics.IsTopologicallyMixing ((oneSidedMarkovShift swapMarkovMatrix).restrictShift 1) ∧
    Dynamics.IsTopologicallyTransitive ((twoSidedMarkovShift swapMarkovMatrix).restrictShift 1) ∧
    ¬ Dynamics.IsTopologicallyMixing ((twoSidedMarkovShift swapMarkovMatrix).restrictShift 1) := by
  have hrow : ∀ a : Bool, ∃ b : Bool, swapMarkovMatrix a b = 1 :=
    fun a ↦ ⟨!a, by cases a <;> simp⟩
  have hcol : ∀ a : Bool, ∃ c : Bool, swapMarkovMatrix c a = 1 :=
    fun a ↦ ⟨!a, by cases a <;> simp⟩
  refine ⟨(isTopologicallyTransitive_oneSidedMarkovShift_iff isZeroOne_swapMarkovMatrix hrow).mpr
      isIrreducibleNat_swapMarkovMatrix,
    fun h ↦ not_isPrimitiveNat_swapMarkovMatrix
      ((isTopologicallyMixing_oneSidedMarkovShift_iff isZeroOne_swapMarkovMatrix hrow).mp h),
    (isTopologicallyTransitive_twoSidedMarkovShift_iff isZeroOne_swapMarkovMatrix
      ⟨hrow, hcol⟩).mpr isIrreducibleNat_swapMarkovMatrix,
    fun h ↦ not_isPrimitiveNat_swapMarkovMatrix
      ((isTopologicallyMixing_twoSidedMarkovShift_iff isZeroOne_swapMarkovMatrix
        ⟨hrow, hcol⟩).mp h)⟩

/-- Negative `[Nontrivial]` witness on `Bool`: the `2 × 2` identity matrix is **not** irreducible.
-/
theorem not_isIrreducibleNat_one_bool : ¬ (1 : Matrix Bool Bool ℕ).IsIrreducibleNat := by
  rw [Matrix.isIrreducibleNat_iff_pow]
  rintro h
  obtain ⟨k, _, hpos⟩ := h false true
  simp [one_pow] at hpos

/-- Negative `[Nontrivial]` witness on `Bool`: the one-sided and two-sided Markov shifts of the
row-and-column essential `{0, 1}`-matrix `1 : Matrix Bool Bool ℕ` are **not** topologically
transitive. -/
theorem one_bool_markovShifts_not_transitive :
    ¬ Dynamics.IsTopologicallyTransitive
        ((oneSidedMarkovShift (1 : Matrix Bool Bool ℕ)).restrictShift 1) ∧
    ¬ Dynamics.IsTopologicallyTransitive
        ((twoSidedMarkovShift (1 : Matrix Bool Bool ℕ)).restrictShift 1) := by
  have hrow : ∀ a : Bool, ∃ b : Bool, (1 : Matrix Bool Bool ℕ) a b = 1 :=
    fun a ↦ ⟨a, Matrix.one_apply_eq a⟩
  have hcol : ∀ a : Bool, ∃ c : Bool, (1 : Matrix Bool Bool ℕ) c a = 1 :=
    fun a ↦ ⟨a, Matrix.one_apply_eq a⟩
  exact ⟨fun h ↦ not_isIrreducibleNat_one_bool
      ((isTopologicallyTransitive_oneSidedMarkovShift_iff Matrix.IsZeroOne.one hrow).mp h),
    fun h ↦ not_isIrreducibleNat_one_bool
      ((isTopologicallyTransitive_twoSidedMarkovShift_iff Matrix.IsZeroOne.one
        ⟨hrow, hcol⟩).mp h)⟩
end BoolSeparationWitnesses
end TransitivityAndMixing
end SymbolicDynamics.FullShift
