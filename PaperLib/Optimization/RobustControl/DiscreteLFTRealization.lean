module

public import PaperLib.Optimization.RobustControl.DiscreteLFT
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Kalman Realization Theory for Discrete-Time Multidimensional LFTs

Kalman reachability, observability, minimality, reduction, and uniqueness theory for
finite-dimensional discrete-time structured / multidimensional linear fractional transformations
(`DiscreteLFT`), following Beck (1999) and Ball–Groenewald–Malakorn (2005):

1. **Reachability, observability, and finite-horizon stabilization** (`DiscreteLFT.reachSubmodule`,
   `DiscreteLFT.reachSubmoduleUpTo`, `DiscreteLFT.IsReachable`, `DiscreteLFT.unobsSubmodule`,
   `DiscreteLFT.unobsSubmoduleUpTo`, `DiscreteLFT.IsObservable`,
   `DiscreteLFT.reachSubmoduleUpTo_dim`, `DiscreteLFT.unobsSubmoduleUpTo_dim`,
   `DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero`,
   `DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero`).
2. **Blockwise isomorphism, minimality, Kalman reduction, and uniqueness** (`DiscreteLFT.IsIso`,
   `DiscreteLFT.IsMinimal`, `DiscreteLFT.IsIso.formalIO_eq`, `DiscreteLFT.IsIso.isReachable_iff`,
   `DiscreteLFT.IsIso.isObservable_iff`, `DiscreteLFT.IsIso.dim_eq`, `DiscreteLFT.isIso_reindex`,
   `DiscreteLFT.IsIso.kronRight`, `DiscreteLFT.IsReachable.kronRight`,
   `DiscreteLFT.IsObservable.kronRight`, `DiscreteLFT.IsMinimal.dim_le`,
   `DiscreteLFT.exists_kalman_reduction`,
   `DiscreteLFT.card_le_of_isReachable_of_isObservable_of_formalIO_eq`,
   `DiscreteLFT.isMinimal_iff_isReachable_and_isObservable`,
   `DiscreteLFT.isIso_of_isMinimal_of_formalIO_eq`).
3. **Concrete 2-block `ℚ` witnesses** (`exists_minimal_twoBlock_witness`,
   `exists_reducible_twoBlock_witness`).

All declarations are proved under standard Lean axioms.

## References

* Mihály Petreczky, Ziad Alkhoury, Guillaume Mercère, *On the equivalence between functionally
  affine LPV state-space representations and LFT models*, arXiv:2505.14993 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix Kronecker

namespace RobustControl

universe u₁ u₂ u₃ u₄ u₅ u₆

/-! ### 1. Reachability, observability, and finite-horizon stabilization -/

section ReachObs

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄} {R : Type u₅}
variable [DecidableEq ι] [∀ k, DecidableEq (S k)] [Fintype ι] [∀ k, Fintype (S k)]

private lemma pi_eq_sum_single {α K : Type*} [Fintype α] [DecidableEq α] [Semiring K]
    (v : α → K) : v = ∑ a : α, v a • Pi.single a (1 : K) := by
  ext b; simp [Finset.sum_apply, Pi.single_apply]

section Reachability

variable [Fintype U] [CommSemiring R]

/-- The `j`-th Kalman reachable submodule $\mathscr{R}(M, j) \subseteq R^{S_j}$. -/
def DiscreteLFT.reachSubmodule (M : DiscreteLFT ι S U Y R) (j : ι) : Submodule R (S j → R) :=
  ⨆ w : List ι, LinearMap.range (M.reachWord w j).mulVecLin

theorem DiscreteLFT.reachSubmodule_def (M : DiscreteLFT ι S U Y R) (j : ι) :
    M.reachSubmodule j = ⨆ w : List ι, LinearMap.range (M.reachWord w j).mulVecLin := by rfl

/-- The horizon-`N` reachable submodule $\mathscr{R}_N(M, j)$ for words of length `≤ N`. -/
def DiscreteLFT.reachSubmoduleUpTo (M : DiscreteLFT ι S U Y R) (N : ℕ) (j : ι) :
    Submodule R (S j → R) :=
  ⨆ (w : List ι) (_ : w.length ≤ N), LinearMap.range (M.reachWord w j).mulVecLin

theorem DiscreteLFT.reachSubmoduleUpTo_def (M : DiscreteLFT ι S U Y R) (N : ℕ) (j : ι) :
    M.reachSubmoduleUpTo N j =
      ⨆ (w : List ι) (_ : w.length ≤ N), LinearMap.range (M.reachWord w j).mulVecLin := by rfl

private lemma reachWord_mulVec_mem_reachSubmodule (M : DiscreteLFT ι S U Y R) (w : List ι)
    (j : ι) (u : U → R) : M.reachWord w j *ᵥ u ∈ M.reachSubmodule j := by
  rw [DiscreteLFT.reachSubmodule_def]; exact Submodule.mem_iSup_of_mem w ⟨u, rfl⟩

private lemma map_blockA_reachSubmodule_le (M : DiscreteLFT ι S U Y R) (j k : ι) :
    Submodule.map (M.blockA j k).mulVecLin (M.reachSubmodule k) ≤ M.reachSubmodule j := by
  rw [DiscreteLFT.reachSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun w ↦ ?_
  rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← M.reachWord_append_singleton w k j,
    DiscreteLFT.reachSubmodule_def]
  exact le_iSup (fun v ↦ LinearMap.range (M.reachWord v j).mulVecLin) (w ++ [k])

private lemma reachSubmoduleUpTo_mono (M : DiscreteLFT ι S U Y R) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (j : ι) : M.reachSubmoduleUpTo N₁ j ≤ M.reachSubmoduleUpTo N₂ j := by
  rw [DiscreteLFT.reachSubmoduleUpTo_def, DiscreteLFT.reachSubmoduleUpTo_def]
  exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (hw.trans hN) le_rfl

private lemma reachSubmoduleUpTo_le_reachSubmodule (M : DiscreteLFT ι S U Y R) (N : ℕ) (j : ι) :
    M.reachSubmoduleUpTo N j ≤ M.reachSubmodule j := by
  rw [DiscreteLFT.reachSubmoduleUpTo_def, DiscreteLFT.reachSubmodule_def]
  exact iSup₂_le fun w _ ↦ le_iSup (fun v ↦ LinearMap.range (M.reachWord v j).mulVecLin) w

private lemma reachSubmoduleUpTo_succ (M : DiscreteLFT ι S U Y R) (N : ℕ) (j : ι) :
    M.reachSubmoduleUpTo (N + 1) j =
      M.reachSubmoduleUpTo N j ⊔
        ⨆ k : ι, Submodule.map (M.blockA j k).mulVecLin (M.reachSubmoduleUpTo N k) := by
  refine le_antisymm ?_ (sup_le (reachSubmoduleUpTo_mono M (Nat.le_succ N) j) (iSup_le fun k ↦ ?_))
  · rw [DiscreteLFT.reachSubmoduleUpTo_def]
    refine iSup₂_le fun w hw ↦ ?_
    rcases w.eq_nil_or_concat with rfl | ⟨w', k, rfl⟩
    · refine le_sup_of_le_left ?_
      rw [DiscreteLFT.reachSubmoduleUpTo_def]
      exact le_iSup₂_of_le [] (Nat.zero_le N) le_rfl
    · refine le_sup_of_le_right (le_iSup_of_le k ?_)
      rw [List.concat_eq_append, M.reachWord_append_singleton w' k j, Matrix.mulVecLin_mul,
        LinearMap.range_comp]
      refine Submodule.map_mono ?_
      rw [DiscreteLFT.reachSubmoduleUpTo_def]
      exact le_iSup₂_of_le w' (by simpa using hw) le_rfl
  · rw [Submodule.map_le_iff_le_comap, DiscreteLFT.reachSubmoduleUpTo_def]
    refine iSup₂_le fun w hw ↦ ?_
    rw [← Submodule.map_le_iff_le_comap, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul,
      ← M.reachWord_append_singleton w k j, DiscreteLFT.reachSubmoduleUpTo_def]
    exact le_iSup₂_of_le (w ++ [k]) (by simpa using Nat.succ_le_succ hw) le_rfl

/-- A discrete LFT realization `M` is *reachable* if every `M.reachSubmodule j` is `⊤`. -/
def DiscreteLFT.IsReachable (M : DiscreteLFT ι S U Y R) : Prop := ∀ j : ι, M.reachSubmodule j = ⊤

theorem DiscreteLFT.isReachable_def (M : DiscreteLFT ι S U Y R) :
    M.IsReachable = ∀ j : ι, M.reachSubmodule j = ⊤ := by rfl

@[simp] lemma DiscreteLFT.isReachable_iff (M : DiscreteLFT ι S U Y R) :
    M.IsReachable ↔ ∀ j : ι, M.reachSubmodule j = ⊤ := by rfl

end Reachability

section Observability

variable [CommSemiring R]

/-- The `i`-th Kalman unobservable submodule $\mathscr{U}(M, i) \subseteq R^{S_i}$. -/
def DiscreteLFT.unobsSubmodule (M : DiscreteLFT ι S U Y R) (i : ι) : Submodule R (S i → R) :=
  ⨅ w : List ι, LinearMap.ker (M.obsWord i w).mulVecLin

theorem DiscreteLFT.unobsSubmodule_def (M : DiscreteLFT ι S U Y R) (i : ι) :
    M.unobsSubmodule i = ⨅ w : List ι, LinearMap.ker (M.obsWord i w).mulVecLin := by rfl

@[simp] lemma DiscreteLFT.mem_unobsSubmodule_iff (M : DiscreteLFT ι S U Y R) (i : ι)
    (x : S i → R) : x ∈ M.unobsSubmodule i ↔ ∀ w : List ι, M.obsWord i w *ᵥ x = 0 := by
  simp [DiscreteLFT.unobsSubmodule_def]

/-- The horizon-`N` unobservable submodule $\mathscr{U}_N(M, i)$ for words of length `≤ N`. -/
def DiscreteLFT.unobsSubmoduleUpTo (M : DiscreteLFT ι S U Y R) (N : ℕ) (i : ι) :
    Submodule R (S i → R) :=
  ⨅ (w : List ι) (_ : w.length ≤ N), LinearMap.ker (M.obsWord i w).mulVecLin

theorem DiscreteLFT.unobsSubmoduleUpTo_def (M : DiscreteLFT ι S U Y R) (N : ℕ) (i : ι) :
    M.unobsSubmoduleUpTo N i =
      ⨅ (w : List ι) (_ : w.length ≤ N), LinearMap.ker (M.obsWord i w).mulVecLin := by rfl

@[simp] lemma DiscreteLFT.mem_unobsSubmoduleUpTo_iff (M : DiscreteLFT ι S U Y R) (N : ℕ)
    (i : ι) (x : S i → R) :
    x ∈ M.unobsSubmoduleUpTo N i ↔ ∀ w : List ι, w.length ≤ N → M.obsWord i w *ᵥ x = 0 := by
  simp [DiscreteLFT.unobsSubmoduleUpTo_def]

private lemma map_blockA_unobsSubmodule_le (M : DiscreteLFT ι S U Y R) (k i : ι) :
    Submodule.map (M.blockA k i).mulVecLin (M.unobsSubmodule i) ≤ M.unobsSubmodule k := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, M.mem_unobsSubmodule_iff] at hx
  rw [M.mem_unobsSubmodule_iff]
  intro w
  change M.obsWord k w *ᵥ (M.blockA k i *ᵥ x) = 0
  rw [Matrix.mulVec_mulVec, ← M.obsWord_cons i k w]
  exact hx (k :: w)

private lemma unobsSubmoduleUpTo_anti (M : DiscreteLFT ι S U Y R) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (i : ι) : M.unobsSubmoduleUpTo N₂ i ≤ M.unobsSubmoduleUpTo N₁ i := fun _ hx ↦
  (M.mem_unobsSubmoduleUpTo_iff _ _ _).mpr fun w hw ↦
    ((M.mem_unobsSubmoduleUpTo_iff _ _ _).mp hx) w (hw.trans hN)

private lemma unobsSubmodule_le_unobsSubmoduleUpTo (M : DiscreteLFT ι S U Y R) (N : ℕ) (i : ι) :
    M.unobsSubmodule i ≤ M.unobsSubmoduleUpTo N i := fun _ hx ↦
  (M.mem_unobsSubmoduleUpTo_iff _ _ _).mpr fun w _ ↦ ((M.mem_unobsSubmodule_iff _ _).mp hx) w

private lemma unobsSubmoduleUpTo_succ (M : DiscreteLFT ι S U Y R) (N : ℕ) (i : ι) :
    M.unobsSubmoduleUpTo (N + 1) i =
      M.unobsSubmoduleUpTo N i ⊓
        ⨅ k : ι, Submodule.comap (M.blockA k i).mulVecLin (M.unobsSubmoduleUpTo N k) := by
  ext x
  simp only [DiscreteLFT.mem_unobsSubmoduleUpTo_iff, Submodule.mem_inf, Submodule.mem_iInf,
    Submodule.mem_comap, Matrix.mulVecLin_apply]
  refine ⟨fun hx ↦ ⟨fun w hw ↦ hx w (hw.trans (Nat.le_succ N)), fun k w hw ↦ ?_⟩, ?_⟩
  · rw [Matrix.mulVec_mulVec, ← M.obsWord_cons i k w]
    exact hx (k :: w) (by simpa using Nat.succ_le_succ hw)
  · rintro ⟨hx0, hxk⟩ w hw
    cases w with
    | nil => exact hx0 [] (Nat.zero_le N)
    | cons k w' => rw [M.obsWord_cons, ← Matrix.mulVec_mulVec]; exact hxk k w' (by simpa using hw)

/-- A discrete LFT realization `M` is *observable* if every `M.unobsSubmodule i` is `⊥`. -/
def DiscreteLFT.IsObservable (M : DiscreteLFT ι S U Y R) : Prop :=
  ∀ i : ι, M.unobsSubmodule i = ⊥

theorem DiscreteLFT.isObservable_def (M : DiscreteLFT ι S U Y R) :
    M.IsObservable = ∀ i : ι, M.unobsSubmodule i = ⊥ := by rfl

@[simp] lemma DiscreteLFT.isObservable_iff (M : DiscreteLFT ι S U Y R) :
    M.IsObservable ↔ ∀ i : ι, M.unobsSubmodule i = ⊥ := by rfl

/-- Elementwise kernel characterization of observability over any commutative semiring. -/
theorem DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero (M : DiscreteLFT ι S U Y R) :
    M.IsObservable ↔ ∀ (i : ι) (x : S i → R), (∀ w : List ι, M.obsWord i w *ᵥ x = 0) → x = 0 := by
  simp only [DiscreteLFT.isObservable_iff, Submodule.eq_bot_iff, M.mem_unobsSubmodule_iff]

end Observability

section FieldStabilization

variable {K : Type u₅} [Field K]

private lemma exists_le_eq_of_monotone_le {f : ℕ → ℕ} {D : ℕ}
    (hmono : ∀ n, f n ≤ f (n + 1)) (hbd : ∀ n, f n ≤ D) : ∃ n ≤ D, f (n + 1) = f n := by
  by_contra! hne
  have hge : ∀ n ≤ D + 1, n ≤ f n := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (lt_of_le_of_ne (hmono k) (hne k (by omega)).symm))
  have h1 := hge (D + 1) le_rfl; have h2 := hbd (D + 1); omega

private lemma exists_le_eq_of_antitone_le {f : ℕ → ℕ} {D : ℕ}
    (hanti : ∀ n, f (n + 1) ≤ f n) (hbd : f 0 ≤ D) : ∃ n ≤ D, f (n + 1) = f n := by
  by_contra! hne
  have hle : ∀ n ≤ D + 1, f n + n ≤ f 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := lt_of_le_of_ne (hanti k) (hne k (by omega))
      omega
  have h1 := hle (D + 1) le_rfl; omega

/-- Over a field `K`, the blockwise reachable submodules stabilize at horizon `M.dim`. -/
theorem DiscreteLFT.reachSubmoduleUpTo_dim [Fintype U] (M : DiscreteLFT ι S U Y K) (j : ι) :
    M.reachSubmoduleUpTo M.dim j = M.reachSubmodule j := by
  let f : ℕ → ℕ := fun n ↦ ∑ k : ι, Module.finrank K (M.reachSubmoduleUpTo n k)
  obtain ⟨n, hn, hfn⟩ := exists_le_eq_of_monotone_le (f := f) (D := M.dim)
    (fun n ↦ Finset.sum_le_sum fun k _ ↦ Submodule.finrank_mono
      (reachSubmoduleUpTo_mono M (Nat.le_succ n) k))
    (fun n ↦ by
      rw [M.dim_eq_sum_card]
      exact Finset.sum_le_sum fun k _ ↦
        (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K))
  have hstab : ∀ k, M.reachSubmoduleUpTo (n + 1) k = M.reachSubmoduleUpTo n k := fun k ↦
    le_antisymm (by
      by_contra hnot
      have hlt := lt_of_le_not_ge (reachSubmoduleUpTo_mono M (Nat.le_succ n) k) hnot
      have hsum : f n < f (n + 1) := Finset.sum_lt_sum
        (fun m _ ↦ Submodule.finrank_mono (reachSubmoduleUpTo_mono M (Nat.le_succ n) m))
        ⟨k, Finset.mem_univ k, Submodule.finrank_lt_finrank_of_lt hlt⟩
      omega) (reachSubmoduleUpTo_mono M (Nat.le_succ n) k)
  have hall : ∀ m k, M.reachSubmoduleUpTo (n + m) k = M.reachSubmoduleUpTo n k := fun m ↦ by
    induction m with
    | zero => intro k; rfl
    | succ m ih =>
      intro k; rw [← Nat.add_assoc, reachSubmoduleUpTo_succ]; simp_rw [ih]
      rw [← reachSubmoduleUpTo_succ, hstab k]
  rw [show M.dim = n + (M.dim - n) by omega, hall]
  refine le_antisymm (reachSubmoduleUpTo_le_reachSubmodule M n j) ?_
  rw [DiscreteLFT.reachSubmodule_def]
  refine iSup_le fun w ↦ ?_
  rw [← hall w.length j, DiscreteLFT.reachSubmoduleUpTo_def]
  exact le_iSup₂_of_le w (Nat.le_add_left w.length n) le_rfl

/-- Over a field `K`, the blockwise unobservable submodules stabilize at horizon `M.dim`. -/
theorem DiscreteLFT.unobsSubmoduleUpTo_dim (M : DiscreteLFT ι S U Y K) (i : ι) :
    M.unobsSubmoduleUpTo M.dim i = M.unobsSubmodule i := by
  let f : ℕ → ℕ := fun n ↦ ∑ k : ι, Module.finrank K (M.unobsSubmoduleUpTo n k)
  obtain ⟨n, hn, hfn⟩ := exists_le_eq_of_antitone_le (f := f) (D := M.dim)
    (fun n ↦ Finset.sum_le_sum fun k _ ↦ Submodule.finrank_mono
      (unobsSubmoduleUpTo_anti M (Nat.le_succ n) k))
    (by
      rw [M.dim_eq_sum_card]
      exact Finset.sum_le_sum fun k _ ↦
        (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K))
  have hstab : ∀ k, M.unobsSubmoduleUpTo (n + 1) k = M.unobsSubmoduleUpTo n k := fun k ↦
    le_antisymm (unobsSubmoduleUpTo_anti M (Nat.le_succ n) k) (by
      by_contra hnot
      have hlt := lt_of_le_not_ge (unobsSubmoduleUpTo_anti M (Nat.le_succ n) k) hnot
      have hsum : f (n + 1) < f n := Finset.sum_lt_sum
        (fun m _ ↦ Submodule.finrank_mono (unobsSubmoduleUpTo_anti M (Nat.le_succ n) m))
        ⟨k, Finset.mem_univ k, Submodule.finrank_lt_finrank_of_lt hlt⟩
      omega)
  have hall : ∀ m k, M.unobsSubmoduleUpTo (n + m) k = M.unobsSubmoduleUpTo n k := fun m ↦ by
    induction m with
    | zero => intro k; rfl
    | succ m ih =>
      intro k; rw [← Nat.add_assoc, unobsSubmoduleUpTo_succ]; simp_rw [ih]
      rw [← unobsSubmoduleUpTo_succ, hstab k]
  rw [show M.dim = n + (M.dim - n) by omega, hall]
  refine le_antisymm ?_ (unobsSubmodule_le_unobsSubmoduleUpTo M n i)
  intro x hx
  rw [M.mem_unobsSubmodule_iff]
  intro w
  exact (M.mem_unobsSubmoduleUpTo_iff (n + w.length) i x).mp (by rwa [hall w.length i])
    w (Nat.le_add_left w.length n)

private lemma reachSubmodule_induction [Fintype U] [CommSemiring R]
    (M : DiscreteLFT ι S U Y R) (j : ι) {P : (S j → R) → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : R) a, P a → P (c • a))
    (hgen : ∀ (w : List ι) (u : U → R), P (M.reachWord w j *ᵥ u))
    {x : S j → R} (hx : x ∈ M.reachSubmodule j) : P x := by
  let Q : Submodule R (S j → R) :=
    { carrier := { y | P y }
      zero_mem' := h0
      add_mem' := fun ha hb ↦ hadd _ _ ha hb
      smul_mem' := fun c _ ha ↦ hsmul c _ ha }
  have hle : M.reachSubmodule j ≤ Q := by
    rw [DiscreteLFT.reachSubmodule_def]
    exact iSup_le fun w _ ⟨u, hu⟩ ↦ hu ▸ hgen w u
  exact hle hx

/-- Row-annihilation characterization of reachability over a field `K`. -/
theorem DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero [Fintype U]
    (M : DiscreteLFT ι S U Y K) :
    M.IsReachable ↔
      ∀ (j : ι) (v : S j → K), (∀ w : List ι, v ᵥ* M.reachWord w j = 0) → v = 0 := by
  classical
  constructor
  · intro hR j v hv
    have hdot : ∀ x ∈ M.reachSubmodule j, v ⬝ᵥ x = 0 := fun x hx ↦
      reachSubmodule_induction M j (P := fun y ↦ v ⬝ᵥ y = 0) (by simp)
        (fun a b ha hb ↦ by rw [dotProduct_add, ha, hb, add_zero])
        (fun c a ha ↦ by rw [dotProduct_smul, ha, smul_zero])
        (fun w u ↦ by rw [Matrix.dotProduct_mulVec, hv w, zero_dotProduct]) hx
    ext a
    simpa [dotProduct_single] using hdot (Pi.single a 1) (by rw [hR j]; trivial)
  · intro hforall j
    by_contra hne
    obtain ⟨φ, hφ0, hker⟩ := Submodule.exists_le_ker_of_lt_top (M.reachSubmodule j)
      (lt_top_iff_ne_top.mpr hne)
    let v : S j → K := fun a ↦ φ (Pi.single a 1)
    have hφ_eq : ∀ x : S j → K, φ x = v ⬝ᵥ x := fun x ↦ by
      conv_lhs => rw [pi_eq_sum_single x]
      simp [map_sum, map_smul, v, dotProduct, mul_comm]
    have hv0 : v = 0 := hforall j v fun w ↦ funext fun u ↦ by
      have h0 : φ (M.reachWord w j *ᵥ Pi.single u (1 : K)) = 0 :=
        LinearMap.mem_ker.mp (hker (reachWord_mulVec_mem_reachSubmodule M w j _))
      rw [hφ_eq, Matrix.dotProduct_mulVec] at h0
      simpa [dotProduct_single] using h0
    apply hφ0
    exact LinearMap.ext fun x ↦ by simp [hφ_eq x, hv0]

end FieldStabilization

end ReachObs

/-! ### 2. Blockwise isomorphism, minimality, Kalman reduction, and uniqueness -/

section Isomorphism

variable {ι : Type u₁} {U : Type u₃} {Y : Type u₄} {R : Type u₅}

/-- Blockwise isomorphism between realizations `M₁` on `S₁` and `M₂` on `S₂`. -/
def DiscreteLFT.IsIso {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)] [Semiring R]
    (M₁ : DiscreteLFT ι S₁ U Y R) (M₂ : DiscreteLFT ι S₂ U Y R) : Prop :=
  ∃ (T : ∀ i, Matrix (S₂ i) (S₁ i) R) (Tinv : ∀ i, Matrix (S₁ i) (S₂ i) R),
    (∀ i, Tinv i * T i = 1) ∧ (∀ i, T i * Tinv i = 1) ∧
    (∀ i j, T i * M₁.blockA i j = M₂.blockA i j * T j) ∧
    (∀ j, T j * M₁.blockB j = M₂.blockB j) ∧
    (∀ i, M₁.blockC i = M₂.blockC i * T i) ∧ M₁.D = M₂.D

theorem DiscreteLFT.isIso_def {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)] [Semiring R]
    (M₁ : DiscreteLFT ι S₁ U Y R) (M₂ : DiscreteLFT ι S₂ U Y R) :
    M₁.IsIso M₂ =
      ∃ (T : ∀ i, Matrix (S₂ i) (S₁ i) R) (Tinv : ∀ i, Matrix (S₁ i) (S₂ i) R),
        (∀ i, Tinv i * T i = 1) ∧ (∀ i, T i * Tinv i = 1) ∧
        (∀ i j, T i * M₁.blockA i j = M₂.blockA i j * T j) ∧
        (∀ j, T j * M₁.blockB j = M₂.blockB j) ∧
        (∀ i, M₁.blockC i = M₂.blockC i * T i) ∧ M₁.D = M₂.D := by rfl

@[simp]
lemma DiscreteLFT.isIso_iff {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)] [Semiring R]
    (M₁ : DiscreteLFT ι S₁ U Y R) (M₂ : DiscreteLFT ι S₂ U Y R) :
    M₁.IsIso M₂ ↔
      ∃ (T : ∀ i, Matrix (S₂ i) (S₁ i) R) (Tinv : ∀ i, Matrix (S₁ i) (S₂ i) R),
        (∀ i, Tinv i * T i = 1) ∧ (∀ i, T i * Tinv i = 1) ∧
        (∀ i j, T i * M₁.blockA i j = M₂.blockA i j * T j) ∧
        (∀ j, T j * M₁.blockB j = M₂.blockB j) ∧
        (∀ i, M₁.blockC i = M₂.blockC i * T i) ∧ M₁.D = M₂.D := by rfl

theorem DiscreteLFT.isIso_refl {S : ι → Type u₂} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Semiring R] (M : DiscreteLFT ι S U Y R) : M.IsIso M :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Matrix.one_mul _, fun _ ↦ Matrix.one_mul _,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, rfl⟩

theorem DiscreteLFT.isIso_symm {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)] [Semiring R]
    {M₁ : DiscreteLFT ι S₁ U Y R} {M₂ : DiscreteLFT ι S₂ U Y R} (h : M₁.IsIso M₂) :
    M₂.IsIso M₁ := by
  rcases h with ⟨T, Tinv, hL, hR, hA, hB, hC, hD⟩
  refine ⟨Tinv, T, hR, hL, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, hD.symm⟩
  · calc Tinv i * M₂.blockA i j = Tinv i * (M₂.blockA i j * T j * Tinv j) := by
          rw [Matrix.mul_assoc _ (T j), hR j, Matrix.mul_one]
      _ = (Tinv i * T i) * M₁.blockA i j * Tinv j := by
          rw [← hA i j]; simp only [Matrix.mul_assoc]
      _ = M₁.blockA i j * Tinv j := by rw [hL i, Matrix.one_mul]
  · rw [← hB j, ← Matrix.mul_assoc, hL j, Matrix.one_mul]
  · rw [hC i, Matrix.mul_assoc, hR i, Matrix.mul_one]

theorem DiscreteLFT.isIso_trans {S₁ : ι → Type u₂} {S₂ : ι → Type u₆} {S₃ : ι → Type*}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    [∀ i, Fintype (S₃ i)] [∀ i, DecidableEq (S₃ i)] [Semiring R]
    {M₁ : DiscreteLFT ι S₁ U Y R} {M₂ : DiscreteLFT ι S₂ U Y R} {M₃ : DiscreteLFT ι S₃ U Y R}
    (h₁₂ : M₁.IsIso M₂) (h₂₃ : M₂.IsIso M₃) : M₁.IsIso M₃ := by
  rcases h₁₂ with ⟨T₁, T₁inv, hL₁, hR₁, hA₁, hB₁, hC₁, hD₁⟩
  rcases h₂₃ with ⟨T₂, T₂inv, hL₂, hR₂, hA₂, hB₂, hC₂, hD₂⟩
  refine ⟨fun i ↦ T₂ i * T₁ i, fun i ↦ T₁inv i * T₂inv i, fun i ↦ ?_, fun i ↦ ?_,
    fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, hD₁.trans hD₂⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (T₂inv i), hL₂ i, Matrix.one_mul, hL₁ i]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (T₁ i), hR₁ i, Matrix.one_mul, hR₂ i]
  · rw [Matrix.mul_assoc, hA₁ i j, ← Matrix.mul_assoc, hA₂ i j, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hB₁ j, hB₂ j]
  · rw [hC₁ i, hC₂ i, Matrix.mul_assoc]

/-- Reindexing induces a blockwise state-space isomorphism. -/
theorem DiscreteLFT.isIso_reindex {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    [Semiring R] (M : DiscreteLFT ι S₁ U Y R) (e : ∀ i, S₁ i ≃ S₂ i) :
    M.IsIso (M.reindex e) := by
  let T : ∀ i, Matrix (S₂ i) (S₁ i) R := fun i ↦ Matrix.of fun b a ↦ if b = e i a then 1 else 0
  let Tinv : ∀ i, Matrix (S₁ i) (S₂ i) R :=
    fun i ↦ Matrix.of fun a b ↦ if a = (e i).symm b then 1 else 0
  refine ⟨T, Tinv, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, by simp⟩
  · ext a₁ a₂
    rw [Matrix.mul_apply, Fintype.sum_eq_single (e i a₁)]
    · by_cases h : a₁ = a₂ <;> simp [T, Tinv, Matrix.one_apply, h, (e i).injective.eq_iff]
    · intro b hb
      have hne : a₁ ≠ (e i).symm b := fun h ↦ hb (by rw [h, Equiv.apply_symm_apply])
      simp [Tinv, hne]
  · ext b₁ b₂
    rw [Matrix.mul_apply, Fintype.sum_eq_single ((e i).symm b₁)]
    · by_cases h : b₁ = b₂ <;> simp [T, Tinv, Matrix.one_apply, h]
    · intro a ha
      have hne : b₁ ≠ e i a := fun h ↦ ha (by rw [h, Equiv.symm_apply_apply])
      simp [T, hne]
  · rw [DiscreteLFT.reindex_blockA]
    ext b₁ a₂
    rw [Matrix.mul_apply, Fintype.sum_eq_single ((e i).symm b₁)]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single (e j a₂)]
      · simp [T]
      · intro b hb; simp [T, hb]
    · intro a ha
      have hne : b₁ ≠ e i a := fun h ↦ ha (by rw [h, Equiv.symm_apply_apply])
      simp [T, hne]
  · rw [DiscreteLFT.reindex_blockB]
    ext b u
    rw [Matrix.mul_apply, Fintype.sum_eq_single ((e j).symm b)]
    · simp [T]
    · intro a ha
      have hne : b ≠ e j a := fun h ↦ ha (by rw [h, Equiv.symm_apply_apply])
      simp [T, hne]
  · rw [DiscreteLFT.reindex_blockC]
    ext y a
    rw [Matrix.mul_apply, Fintype.sum_eq_single (e i a)]
    · simp [T]
    · intro b hb; simp [T, hb]

/-- Right Kronecker lifting preserves blockwise isomorphism. -/
theorem DiscreteLFT.IsIso.kronRight {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    [CommSemiring R] {M₁ : DiscreteLFT ι S₁ U Y R} {M₂ : DiscreteLFT ι S₂ U Y R}
    (h : M₁.IsIso M₂) (W : Type*) [Fintype W] [DecidableEq W] :
    (M₁.kronRight W).IsIso (M₂.kronRight W) := by
  rcases h with ⟨T, Tinv, hL, hR, hA, hB, hC, hD⟩
  refine ⟨fun i ↦ T i ⊗ₖ (1 : Matrix W W R), fun i ↦ Tinv i ⊗ₖ (1 : Matrix W W R),
    fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [← mul_kronecker_one, hL i, Matrix.one_kronecker_one]
  · rw [← mul_kronecker_one, hR i, Matrix.one_kronecker_one]
  · simp only [DiscreteLFT.kronRight_blockA, ← mul_kronecker_one, hA i j]
  · simp only [DiscreteLFT.kronRight_blockB, ← mul_kronecker_one, hB j]
  · simp only [DiscreteLFT.kronRight_blockC, ← mul_kronecker_one, hC i]
  · simp only [DiscreteLFT.kronRight_D, hD]

/-- Blockwise isomorphic realizations over a nontrivial commutative ring have equal `dim`. -/
theorem DiscreteLFT.IsIso.dim_eq {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [Fintype ι] [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    [CommRing R] [Nontrivial R] {M₁ : DiscreteLFT ι S₁ U Y R} {M₂ : DiscreteLFT ι S₂ U Y R}
    (h : M₁.IsIso M₂) : M₁.dim = M₂.dim := by
  rcases h with ⟨T, Tinv, hL, hR, _, _, _, _⟩
  rw [M₁.dim_eq_sum_card, M₂.dim_eq_sum_card]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : (S₁ i → R) ≃ₗ[R] (S₂ i → R) :=
    { toLinearMap := (T i).mulVecLin
      invFun := (Tinv i).mulVecLin
      left_inv := fun x ↦ by
        change Tinv i *ᵥ (T i *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hL i, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        change T i *ᵥ (Tinv i *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hR i, Matrix.one_mulVec] }
  rw [← Module.finrank_fintype_fun_eq_card R (η := S₁ i),
    ← Module.finrank_fintype_fun_eq_card R (η := S₂ i)]
  exact e.finrank_eq

section IsoInvariance

variable {S₁ : ι → Type u₂} {S₂ : ι → Type u₆} [Fintype ι] [DecidableEq ι]
variable [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
variable [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]

private lemma reachWord_eq_of_iso [Semiring R] {M₁ : DiscreteLFT ι S₁ U Y R}
    {M₂ : DiscreteLFT ι S₂ U Y R} (T : ∀ i, Matrix (S₂ i) (S₁ i) R)
    (hA : ∀ i j, T i * M₁.blockA i j = M₂.blockA i j * T j)
    (hB : ∀ j, T j * M₁.blockB j = M₂.blockB j) (w : List ι) (j : ι) :
    M₂.reachWord w j = T j * M₁.reachWord w j := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [hB j]
  | append_singleton w k ih =>
    rw [DiscreteLFT.reachWord_append_singleton, DiscreteLFT.reachWord_append_singleton,
      ih k, ← Matrix.mul_assoc, ← hA j k, Matrix.mul_assoc]

private lemma obsWord_mul_of_iso [Semiring R] {M₁ : DiscreteLFT ι S₁ U Y R}
    {M₂ : DiscreteLFT ι S₂ U Y R} (T : ∀ i, Matrix (S₂ i) (S₁ i) R)
    (hA : ∀ i j, T i * M₁.blockA i j = M₂.blockA i j * T j)
    (hC : ∀ i, M₁.blockC i = M₂.blockC i * T i) (i : ι) (w : List ι) :
    M₂.obsWord i w * T i = M₁.obsWord i w := by
  induction w generalizing i with
  | nil => simp [hC i]
  | cons k w ih =>
    rw [DiscreteLFT.obsWord_cons, DiscreteLFT.obsWord_cons, Matrix.mul_assoc, ← hA k i,
      ← Matrix.mul_assoc, ih k]

/-- Blockwise isomorphic discrete LFTs have identical formal input-output maps. -/
theorem DiscreteLFT.IsIso.formalIO_eq [Semiring R] {M₁ : DiscreteLFT ι S₁ U Y R}
    {M₂ : DiscreteLFT ι S₂ U Y R} (h : M₁.IsIso M₂) : M₁.formalIO = M₂.formalIO := by
  rcases h with ⟨T, _, _, _, hA, hB, hC, hD⟩
  funext w
  cases w with
  | nil => simpa using hD
  | cons i rest =>
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB,
      DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, ← hB i, ← Matrix.mul_assoc,
      obsWord_mul_of_iso T hA hC i rest]

/-- Blockwise isomorphism preserves reachability. -/
theorem DiscreteLFT.IsIso.isReachable_iff [Fintype U] [CommSemiring R]
    {M₁ : DiscreteLFT ι S₁ U Y R} {M₂ : DiscreteLFT ι S₂ U Y R} (h : M₁.IsIso M₂) :
    M₁.IsReachable ↔ M₂.IsReachable := by
  rcases h with ⟨T, Tinv, hL, hR, hA, hB, _, _⟩
  have hsub : ∀ j, M₂.reachSubmodule j = Submodule.map (T j).mulVecLin (M₁.reachSubmodule j) :=
    fun j ↦ by
      rw [DiscreteLFT.reachSubmodule_def, DiscreteLFT.reachSubmodule_def, Submodule.map_iSup]
      exact iSup_congr fun w ↦ by
        rw [reachWord_eq_of_iso T hA hB w j, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hbij : ∀ j, Function.Bijective (T j).mulVecLin := fun j ↦
    ⟨Function.LeftInverse.injective (g := (Tinv j).mulVecLin) fun x ↦ by
        change Tinv j *ᵥ (T j *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hL j, Matrix.one_mulVec],
      Function.RightInverse.surjective (g := (Tinv j).mulVecLin) fun y ↦ by
        change T j *ᵥ (Tinv j *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hR j, Matrix.one_mulVec]⟩
  simp only [DiscreteLFT.isReachable_iff, hsub]
  refine forall_congr' fun j ↦ ?_
  let e : (S₁ j → R) ≃ₗ[R] (S₂ j → R) := LinearEquiv.ofBijective (T j).mulVecLin (hbij j)
  change M₁.reachSubmodule j = ⊤ ↔ Submodule.map e.toLinearMap (M₁.reachSubmodule j) = ⊤
  have htop : Submodule.map e.toLinearMap ⊤ = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  rw [← htop, (Submodule.map_injective_of_injective e.injective).eq_iff]

/-- Blockwise isomorphism preserves observability. -/
theorem DiscreteLFT.IsIso.isObservable_iff [CommSemiring R]
    {M₁ : DiscreteLFT ι S₁ U Y R} {M₂ : DiscreteLFT ι S₂ U Y R} (h : M₁.IsIso M₂) :
    M₁.IsObservable ↔ M₂.IsObservable := by
  rcases h with ⟨T, Tinv, hL, hR, hA, _, hC, _⟩
  simp only [DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero]
  refine ⟨fun h1 i y hy ↦ ?_, fun h2 i x hx ↦ ?_⟩
  · have hx0 := h1 i (Tinv i *ᵥ y) fun w ↦ by
      rw [← obsWord_mul_of_iso T hA hC i w, Matrix.mulVec_mulVec, Matrix.mul_assoc, hR i,
        Matrix.mul_one]
      exact hy w
    rw [← Matrix.one_mulVec y, ← hR i, ← Matrix.mulVec_mulVec, hx0, Matrix.mulVec_zero]
  · have hy0 := h2 i (T i *ᵥ x) fun w ↦ by
      rw [Matrix.mulVec_mulVec, obsWord_mul_of_iso T hA hC i w]; exact hx w
    rw [← Matrix.one_mulVec x, ← hL i, ← Matrix.mulVec_mulVec, hy0, Matrix.mulVec_zero]

theorem DiscreteLFT.isReachable_reindex_iff [Fintype U] [CommSemiring R]
    (M : DiscreteLFT ι S₁ U Y R) (e : ∀ i, S₁ i ≃ S₂ i) :
    (M.reindex e).IsReachable ↔ M.IsReachable := (M.isIso_reindex e).isReachable_iff.symm

theorem DiscreteLFT.isObservable_reindex_iff [CommSemiring R]
    (M : DiscreteLFT ι S₁ U Y R) (e : ∀ i, S₁ i ≃ S₂ i) :
    (M.reindex e).IsObservable ↔ M.IsObservable := (M.isIso_reindex e).isObservable_iff.symm

/-- Right Kronecker lifting preserves reachability. -/
theorem DiscreteLFT.IsReachable.kronRight [Fintype U] [CommSemiring R]
    {M : DiscreteLFT ι S₁ U Y R} (h : M.IsReachable) (W : Type*) [Fintype W] [DecidableEq W] :
    (M.kronRight W).IsReachable := by
  intro j
  rw [Submodule.eq_top_iff']
  intro z
  have hz : z = ∑ w : W, fun p : S₁ j × W ↦ if p.2 = w then z (p.1, w) else 0 := by
    ext ⟨a, w'⟩; simp [Finset.sum_apply]
  rw [hz]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  let lift : (S₁ j → R) →ₗ[R] (S₁ j × W → R) :=
    { toFun := fun x p ↦ if p.2 = w then x p.1 else 0
      map_add' := fun x y ↦ by ext ⟨a, w'⟩; by_cases hw : w' = w <;> simp [hw]
      map_smul' := fun c x ↦ by ext ⟨a, w'⟩; by_cases hw : w' = w <;> simp [hw] }
  have hmem : ∀ x ∈ M.reachSubmodule j, lift x ∈ (M.kronRight W).reachSubmodule j := fun x hx ↦
    reachSubmodule_induction M j (P := fun y ↦ lift y ∈ (M.kronRight W).reachSubmodule j)
      (by simp) (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c a ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
      (fun u v ↦ by
        have hmul :
            (M.kronRight W).reachWord u j *ᵥ (fun q : U × W ↦ if q.2 = w then v q.1 else 0) =
              lift (M.reachWord u j *ᵥ v) := by
          ext ⟨a, w'⟩
          rw [M.kronRight_reachWord W u j, Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type_right]
          simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul]
          rw [Finset.sum_eq_single w]
          · by_cases hw : w' = w <;> simp [lift, hw, Matrix.mulVec, dotProduct]
          · intro w'' _ hw''; simp [hw'']
          · intro hw0; exact False.elim (hw0 (Finset.mem_univ w))
        rw [← hmul]; exact reachWord_mulVec_mem_reachSubmodule (M.kronRight W) u j _) hx
  exact hmem (fun a ↦ z (a, w)) (by rw [h j]; trivial)

/-- Right Kronecker lifting preserves observability. -/
theorem DiscreteLFT.IsObservable.kronRight [CommSemiring R]
    {M : DiscreteLFT ι S₁ U Y R} (h : M.IsObservable) (W : Type*) [Fintype W] [DecidableEq W] :
    (M.kronRight W).IsObservable := by
  rw [DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero] at h ⊢
  intro i x hx
  ext ⟨a, w⟩
  refine congrFun (h i (fun b ↦ x (b, w)) fun u ↦ by
    ext y
    have hxy := congrFun (hx u) (y, w)
    rw [M.kronRight_obsWord W i u, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right] at hxy
    simp only [Pi.zero_apply] at hxy
    rw [Finset.sum_eq_single w] at hxy
    · simpa [Matrix.kronecker_apply, Matrix.one_apply, Matrix.mulVec, dotProduct] using hxy
    · intro w' _ hw'
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hw'.symm]
    · intro hw0; exact False.elim (hw0 (Finset.mem_univ w))) a

end IsoInvariance

end Isomorphism

section MinimalityAndKalman

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄} {R : Type u₅}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- `M` is *minimal* if no realization on `Fin (r i)` with equal `formalIO` has smaller `dim`. -/
def DiscreteLFT.IsMinimal [Semiring R] (M : DiscreteLFT ι S U Y R) : Prop :=
  ∀ (r : ι → ℕ) (M' : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y R),
    M'.formalIO = M.formalIO → M.dim ≤ M'.dim

theorem DiscreteLFT.isMinimal_def [Semiring R] (M : DiscreteLFT ι S U Y R) :
    M.IsMinimal =
      ∀ (r : ι → ℕ) (M' : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y R),
        M'.formalIO = M.formalIO → M.dim ≤ M'.dim := by rfl

@[simp] lemma DiscreteLFT.isMinimal_iff [Semiring R] (M : DiscreteLFT ι S U Y R) :
    M.IsMinimal ↔
      ∀ (r : ι → ℕ) (M' : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y R),
        M'.formalIO = M.formalIO → M.dim ≤ M'.dim := by rfl

/-- Minimality extends across arbitrary state index types `S' : ι → Type u₆` in any universe. -/
theorem DiscreteLFT.IsMinimal.dim_le [Semiring R] {M : DiscreteLFT ι S U Y R}
    (hmin : M.IsMinimal) {S' : ι → Type u₆} [∀ i, Fintype (S' i)] [∀ i, DecidableEq (S' i)]
    (M' : DiscreteLFT ι S' U Y R) (hIO : M'.formalIO = M.formalIO) : M.dim ≤ M'.dim := by
  have hred := hmin (fun i ↦ Fintype.card (S' i)) (M'.reindex (fun i ↦ Fintype.equivFin (S' i)))
    (by simpa using hIO)
  simpa using hred

/-- Blockwise isomorphism preserves minimality over any nontrivial commutative ring. -/
theorem DiscreteLFT.IsIso.isMinimal_iff [CommRing R] [Nontrivial R]
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y R} {M₂ : DiscreteLFT ι S₂ U Y R} (h : M₁.IsIso M₂) :
    M₁.IsMinimal ↔ M₂.IsMinimal := by
  have hIO := h.formalIO_eq; have hdim := h.dim_eq
  exact ⟨fun h1 r M' hM' ↦ hdim ▸ h1 r M' (hM'.trans hIO.symm),
    fun h2 r M' hM' ↦ hdim.symm ▸ h2 r M' (hM'.trans hIO)⟩

section KalmanOverField

variable {K : Type u₅} [Field K]

private noncomputable def kalmanWitness [Fintype U] (M : DiscreteLFT ι S U Y K) :
    Σ' (r : ι → ℕ) (M_red : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y K),
      M_red.IsReachable ∧ M_red.IsObservable ∧ M_red.formalIO = M.formalIO ∧
        (∀ i, r i ≤ Fintype.card (S i)) ∧
        ((¬ (M.IsReachable ∧ M.IsObservable)) → M_red.dim < M.dim) := by
  classical
  let Rsub : ∀ i, Submodule K (S i → K) := fun i ↦ M.reachSubmodule i
  let Ksub : ∀ i, Submodule K (Rsub i) := fun i ↦ (M.unobsSubmodule i).comap (Rsub i).subtype
  let q : ∀ i, Rsub i →ₗ[K] (Rsub i ⧸ Ksub i) := fun i ↦ (Ksub i).mkQ
  let r : ι → ℕ := fun i ↦ Module.finrank K (Rsub i ⧸ Ksub i)
  let e : ∀ i, (Rsub i ⧸ Ksub i) ≃ₗ[K] (Fin (r i) → K) := fun i ↦ (Module.finBasis K _).equivFun
  let α : ∀ j i, (Rsub i ⧸ Ksub i) →ₗ[K] (Rsub j ⧸ Ksub j) := fun j i ↦
    (Ksub i).liftQ ((q j).comp (((M.blockA j i).mulVecLin.comp (Rsub i).subtype).codRestrict
      (Rsub j) fun x ↦ map_blockA_reachSubmodule_le M j i ⟨x.val, x.property, rfl⟩))
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact map_blockA_unobsSubmodule_le M j i ⟨x.val, hx, rfl⟩)
  let β : ∀ j, (U → K) →ₗ[K] (Rsub j ⧸ Ksub j) := fun j ↦
    (q j).comp ((M.blockB j).mulVecLin.codRestrict (Rsub j)
      fun u ↦ M.reachWord_nil j ▸ reachWord_mulVec_mem_reachSubmodule M [] j u)
  let γ : ∀ i, (Rsub i ⧸ Ksub i) →ₗ[K] (Y → K) := fun i ↦
    (Ksub i).liftQ ((M.blockC i).mulVecLin.comp (Rsub i).subtype)
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        simpa [DiscreteLFT.obsWord_nil] using (M.mem_unobsSubmodule_iff i x.val).mp hx [])
  let M_red : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y K :=
    { A := Matrix.of fun ⟨j, a⟩ ⟨i, c⟩ ↦ (e j (α j i ((e i).symm (Pi.single c 1)))) a
      B := Matrix.of fun ⟨j, a⟩ u ↦ (e j (β j (Pi.single u 1))) a
      C := Matrix.of fun y ⟨i, c⟩ ↦ (γ i ((e i).symm (Pi.single c 1))) y
      D := M.D }
  have hA_mul : ∀ (j i : ι) (z : Fin (r i) → K),
      M_red.blockA j i *ᵥ z = e j (α j i ((e i).symm z)) :=
    fun j i z ↦ by
      ext a; conv_rhs => rw [pi_eq_sum_single z, map_sum, map_sum, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (z _),
        Matrix.mulVec, dotProduct, DiscreteLFT.blockA_apply, M_red, Matrix.of_apply]
  have hB_mul : ∀ (j : ι) (u : U → K), M_red.blockB j *ᵥ u = e j (β j u) := fun j u ↦ by
    ext a; conv_rhs => rw [pi_eq_sum_single u, map_sum, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (u _),
      Matrix.mulVec, dotProduct, DiscreteLFT.blockB_apply, M_red, Matrix.of_apply]
  have hC_mul : ∀ (i : ι) (z : Fin (r i) → K), M_red.blockC i *ᵥ z = γ i ((e i).symm z) :=
    fun i z ↦ by
      ext y; conv_rhs => rw [pi_eq_sum_single z, map_sum, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (z _),
        Matrix.mulVec, dotProduct, DiscreteLFT.blockC_apply, M_red, Matrix.of_apply]
  have hreach_word : ∀ (w : List ι) (j : ι) (u : U → K), M_red.reachWord w j *ᵥ u =
      e j (q j ⟨M.reachWord w j *ᵥ u, reachWord_mulVec_mem_reachSubmodule M w j u⟩) := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil =>
      intro j u; rw [M_red.reachWord_nil, hB_mul]
      refine congrArg (e j) (congrArg (q j) (Subtype.ext ?_))
      simp [M.reachWord_nil]
    | append_singleton w k ih =>
      intro j u
      rw [M_red.reachWord_append_singleton, ← Matrix.mulVec_mulVec, ih k u, hA_mul,
        LinearEquiv.symm_apply_apply]
      refine congrArg (e j) (congrArg (q j) (Subtype.ext ?_))
      change M.blockA j k *ᵥ (M.reachWord w k *ᵥ u) = M.reachWord (w ++ [k]) j *ᵥ u
      rw [Matrix.mulVec_mulVec, M.reachWord_append_singleton]
  have hobs_word : ∀ (w : List ι) (i : ι) (x : Rsub i),
      M_red.obsWord i w *ᵥ e i (q i x) = M.obsWord i w *ᵥ x.val := fun w ↦ by
    induction w with
    | nil => intro i x; rw [M_red.obsWord_nil, hC_mul, LinearEquiv.symm_apply_apply]; simp [γ, q]
    | cons k w ih =>
      intro i x
      rw [M_red.obsWord_cons, ← Matrix.mulVec_mulVec, hA_mul, LinearEquiv.symm_apply_apply]
      have hα : α k i (q i x) = q k ⟨M.blockA k i *ᵥ x.val,
          map_blockA_reachSubmodule_le M k i ⟨x.val, x.property, rfl⟩⟩ := rfl
      rw [hα, ih k, M.obsWord_cons, Matrix.mulVec_mulVec]
  have hred_reach : M_red.IsReachable := fun j ↦ by
    rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨x, hx⟩ := (Ksub j).mkQ_surjective ((e j).symm z)
    have hpush : ∀ y (hy : y ∈ M.reachSubmodule j), e j (q j ⟨y, hy⟩) ∈ M_red.reachSubmodule j :=
      fun y hy ↦ reachSubmodule_induction M j
        (P := fun y ↦ ∃ hy : y ∈ M.reachSubmodule j, e j (q j ⟨y, hy⟩) ∈ M_red.reachSubmodule j)
        ⟨Submodule.zero_mem _, by
          have hz : (⟨0, Submodule.zero_mem _⟩ : Rsub j) = 0 := rfl
          rw [hz, map_zero, map_zero]; exact Submodule.zero_mem _⟩
        (fun a b ⟨ha, hpa⟩ ⟨hb, hpb⟩ ↦ ⟨add_mem ha hb, by
          have hsum : (⟨a + b, add_mem ha hb⟩ : Rsub j) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hsum, map_add, map_add]; exact add_mem hpa hpb⟩)
        (fun c a ⟨ha, hpa⟩ ↦ ⟨Submodule.smul_mem _ c ha, by
          have hsmul : (⟨c • a, Submodule.smul_mem _ c ha⟩ : Rsub j) = c • ⟨a, ha⟩ := rfl
          rw [hsmul, map_smul, map_smul]; exact Submodule.smul_mem _ c hpa⟩)
        (fun w u ↦ ⟨reachWord_mulVec_mem_reachSubmodule M w j u, by
          rw [← hreach_word w j u]; exact reachWord_mulVec_mem_reachSubmodule M_red w j u⟩)
        hy |>.2
    rw [← (e j).apply_symm_apply z, ← hx]
    exact hpush x.val x.property
  have hred_obs : M_red.IsObservable :=
    (M_red.isObservable_iff_forall_mulVec_eq_zero).mpr fun i z hz ↦ by
      obtain ⟨x, hx⟩ := (Ksub i).mkQ_surjective ((e i).symm z)
      have hx_unobs : x.val ∈ M.unobsSubmodule i :=
        (M.mem_unobsSubmodule_iff i x.val).mpr fun w ↦ by
        rw [← hobs_word w i x, show q i x = (e i).symm z from hx, LinearEquiv.apply_symm_apply]
        exact hz w
      have hmk0 : (Ksub i).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (Ksub i)).mpr hx_unobs
      rw [← (e i).apply_symm_apply z, ← hx, hmk0, map_zero]
  have hred_IO : M_red.formalIO = M.formalIO := funext fun w ↦ match w with
    | [] => by simp [M_red]
    | i :: rest => by
      ext y u
      have hu := congrFun (hobs_word rest i ⟨M.blockB i *ᵥ Pi.single u 1,
        M.reachWord_nil i ▸ reachWord_mulVec_mem_reachSubmodule M [] i _⟩) y
      change (M_red.formalIO (i :: rest)).col u y = (M.formalIO (i :: rest)).col u y
      rw [← Matrix.mulVec_single_one (M_red.formalIO (i :: rest)) u,
        ← Matrix.mulVec_single_one (M.formalIO (i :: rest)) u,
        M.formalIO_cons_eq_obsWord_mul_blockB, ← Matrix.mulVec_mulVec, ← hu,
        M_red.formalIO_cons_eq_obsWord_mul_blockB, ← Matrix.mulVec_mulVec, hB_mul]
      rfl
  have hrk : ∀ i, r i + Module.finrank K (Ksub i) = Module.finrank K (Rsub i) :=
    fun i ↦ Submodule.finrank_quotient_add_finrank (Ksub i)
  have hsub : ∀ i, Module.finrank K (Rsub i) ≤ Fintype.card (S i) :=
    fun i ↦ (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)
  have hle : ∀ i, r i ≤ Fintype.card (S i) := fun i ↦ by have := hrk i; have := hsub i; omega
  have hstrict : (¬ (M.IsReachable ∧ M.IsObservable)) → M_red.dim < M.dim := fun hnot ↦ by
    have hex : ∃ i₀ : ι, r i₀ < Fintype.card (S i₀) := by
      by_cases hR : M.IsReachable
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hO ↦ hnot ⟨hR, hO⟩
        have hk_ne : Ksub i₀ ≠ ⊥ := fun hbot ↦ hi₀ <| eq_bot_iff.mpr fun x hx ↦ by
          have hxR : x ∈ Rsub i₀ := show x ∈ M.reachSubmodule i₀ from hR i₀ ▸ Submodule.mem_top
          have hmem : (⟨x, hxR⟩ : Rsub i₀) ∈ Ksub i₀ := hx
          rw [hbot, Submodule.mem_bot] at hmem
          rw [Submodule.mem_bot]
          exact congrArg Subtype.val hmem
        have hpos := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hk_ne)
        have := hrk i₀; have := hsub i₀; exact ⟨i₀, by omega⟩
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hR
        have hlt_rk : Module.finrank K (Rsub i₀) < Fintype.card (S i₀) :=
          (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hi₀)).trans_eq
            (by rw [finrank_top, Module.finrank_fintype_fun_eq_card])
        have := hrk i₀; exact ⟨i₀, by omega⟩
    obtain ⟨i₀, hi₀⟩ := hex
    rw [M_red.dim_eq_sum_card, M.dim_eq_sum_card]
    simp only [Fintype.card_fin]
    exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact ⟨r, M_red, hred_reach, hred_obs, hred_IO, hle, hstrict⟩

/-- **Kalman reduction**: over any field `K`, every `M` admits a reachable and observable
reduction `M_red` on `Fin (r i)` with `M_red.formalIO = M.formalIO` and
`r i ≤ Fintype.card (S i)`. -/
theorem DiscreteLFT.exists_kalman_reduction [Fintype U] (M : DiscreteLFT ι S U Y K) :
    ∃ (r : ι → ℕ) (M_red : DiscreteLFT ι (fun i ↦ Fin (r i)) U Y K),
      M_red.IsReachable ∧ M_red.IsObservable ∧ M_red.formalIO = M.formalIO ∧
        ∀ i, r i ≤ Fintype.card (S i) := by
  obtain ⟨r, M_red, h1, h2, h3, h4, _⟩ := kalmanWitness M
  exact ⟨r, M_red, h1, h2, h3, h4⟩

private noncomputable def reachFinsuppMap [Fintype U] (M : DiscreteLFT ι S U Y K) (i : ι) :
    (List ι →₀ (U → K)) →ₗ[K] (S i → K) :=
  Finsupp.lsum K fun w ↦ (M.reachWord w i).mulVecLin

private noncomputable def obsSeqMap (M : DiscreteLFT ι S U Y K) (i : ι) :
    (S i → K) →ₗ[K] (List ι → Y → K) where
  toFun x w := M.obsWord i w *ᵥ x
  map_add' x y := by ext w y'; simp [Matrix.mulVec_add]
  map_smul' c x := by ext w y'; simp [Matrix.mulVec_smul]

private lemma range_reachFinsuppMap [Fintype U] (M : DiscreteLFT ι S U Y K) (i : ι) :
    LinearMap.range (reachFinsuppMap M i) = M.reachSubmodule i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    refine f.induction (by simp) fun w u g _ _ hg ↦ ?_
    rw [map_add, reachFinsuppMap, Finsupp.lsum_single, Matrix.mulVecLin_apply]
    exact add_mem (reachWord_mulVec_mem_reachSubmodule M w i u) hg
  · rw [DiscreteLFT.reachSubmodule_def]
    exact iSup_le fun w _ ⟨u, hu⟩ ↦ ⟨Finsupp.single w u, by simp [← hu, reachFinsuppMap]⟩

private lemma ker_obsSeqMap (M : DiscreteLFT ι S U Y K) (i : ι) :
    LinearMap.ker (obsSeqMap M i) = M.unobsSubmodule i := by
  ext x; simp [obsSeqMap, funext_iff]

private lemma obsSeqMap_comp_reachFinsuppMap [Fintype U]
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y K} {M₂ : DiscreteLFT ι S₂ U Y K}
    (hIO : M₁.formalIO = M₂.formalIO) (i : ι) :
    (obsSeqMap M₁ i).comp (reachFinsuppMap M₁ i) =
      (obsSeqMap M₂ i).comp (reachFinsuppMap M₂ i) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun u ↦ ?_
  ext w₂ y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, reachFinsuppMap, reachFinsuppMap, Finsupp.lsum_single,
    Finsupp.lsum_single, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  change (M₁.obsWord i w₂ *ᵥ (M₁.reachWord w i *ᵥ u)) y =
    (M₂.obsWord i w₂ *ᵥ (M₂.reachWord w i *ᵥ u)) y
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← M₁.formalIO_append_cons w i w₂,
    ← M₂.formalIO_append_cons w i w₂, hIO]

/-- **Blockwise minimality bound**: if `M₁` is reachable and observable and `M₂` has equal
`formalIO`, then `Fintype.card (S₁ i) ≤ Fintype.card (S₂ i)` for every block `i`. -/
theorem DiscreteLFT.card_le_of_isReachable_of_isObservable_of_formalIO_eq [Fintype U]
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y K} {M₂ : DiscreteLFT ι S₂ U Y K}
    (hR₁ : M₁.IsReachable) (hO₁ : M₁.IsObservable) (hIO : M₂.formalIO = M₁.formalIO) (i : ι) :
    Fintype.card (S₁ i) ≤ Fintype.card (S₂ i) := by
  have hsurj₁ : LinearMap.range (reachFinsuppMap M₁ i) = ⊤ := by
    rw [range_reachFinsuppMap, hR₁ i]
  have hinj₁ : Function.Injective (obsSeqMap M₁ i) := by
    rw [← LinearMap.ker_eq_bot, ker_obsSeqMap, hO₁ i]
  have hle : LinearMap.range (obsSeqMap M₁ i) ≤ LinearMap.range (obsSeqMap M₂ i) := by
    rw [← LinearMap.range_comp_of_range_eq_top _ hsurj₁,
      obsSeqMap_comp_reachFinsuppMap hIO.symm i, LinearMap.range_comp]
    exact LinearMap.map_le_range
  have _ : Module.Finite K (LinearMap.range (obsSeqMap M₂ i)) := Module.Finite.range _
  calc Fintype.card (S₁ i) = Module.finrank K (S₁ i → K) :=
          (Module.finrank_fintype_fun_eq_card K).symm
    _ = Module.finrank K (LinearMap.range (obsSeqMap M₁ i)) :=
          (LinearMap.finrank_range_of_inj hinj₁).symm
    _ ≤ Module.finrank K (LinearMap.range (obsSeqMap M₂ i)) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (S₂ i → K) := (obsSeqMap M₂ i).finrank_range_le
    _ = Fintype.card (S₂ i) := Module.finrank_fintype_fun_eq_card K

/-- **Beck's minimality characterization**: over any field `K`, `M` is minimal if and only if
it is both reachable and observable. -/
theorem DiscreteLFT.isMinimal_iff_isReachable_and_isObservable [Fintype U]
    (M : DiscreteLFT ι S U Y K) : M.IsMinimal ↔ M.IsReachable ∧ M.IsObservable := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hR, hO⟩ r M' hIO ↦ ?_⟩
  · by_contra hnot
    obtain ⟨r, M_red, _, _, hIO, _, hlt⟩ := kalmanWitness M
    exact absurd (hlt hnot) (not_lt.mpr (hmin r M_red hIO))
  · rw [M.dim_eq_sum_card, M'.dim_eq_sum_card]
    exact Finset.sum_le_sum fun i _ ↦
      M.card_le_of_isReachable_of_isObservable_of_formalIO_eq hR hO hIO i

private noncomputable def isoLiftMap [Fintype U]
    {Sₐ : ι → Type*} {S_b : ι → Type*}
    [∀ i, Fintype (Sₐ i)] [∀ i, DecidableEq (Sₐ i)]
    [∀ i, Fintype (S_b i)] [∀ i, DecidableEq (S_b i)]
    (Mₐ : DiscreteLFT ι Sₐ U Y K) (M_b : DiscreteLFT ι S_b U Y K)
    (hIO : Mₐ.formalIO = M_b.formalIO)
    (hsₐ : ∀ i, Function.Surjective (reachFinsuppMap Mₐ i))
    (hi_b : ∀ i, Function.Injective (obsSeqMap M_b i)) (i : ι) :
    (Sₐ i → K) →ₗ[K] (S_b i → K) :=
  let f : (Sₐ i → K) → (S_b i → K) := fun x ↦ reachFinsuppMap M_b i (Classical.choose (hsₐ i x))
  have hf_obs : ∀ x, obsSeqMap M_b i (f x) = obsSeqMap Mₐ i x := fun x ↦ by
    change ((obsSeqMap M_b i).comp (reachFinsuppMap M_b i)) (Classical.choose (hsₐ i x)) = _
    rw [obsSeqMap_comp_reachFinsuppMap hIO.symm i]
    simp [Classical.choose_spec (hsₐ i x)]
  { toFun := f
    map_add' := fun x y ↦ hi_b i (by simp only [map_add, hf_obs])
    map_smul' := fun c x ↦ hi_b i (by simp only [map_smul, hf_obs, RingHom.id_apply]) }

private lemma isoLiftMap_obs [Fintype U]
    {Sₐ : ι → Type*} {S_b : ι → Type*}
    [∀ i, Fintype (Sₐ i)] [∀ i, DecidableEq (Sₐ i)]
    [∀ i, Fintype (S_b i)] [∀ i, DecidableEq (S_b i)]
    (Mₐ : DiscreteLFT ι Sₐ U Y K) (M_b : DiscreteLFT ι S_b U Y K)
    (hIO : Mₐ.formalIO = M_b.formalIO)
    (hsₐ : ∀ i, Function.Surjective (reachFinsuppMap Mₐ i))
    (hi_b : ∀ i, Function.Injective (obsSeqMap M_b i)) (i : ι) (x : Sₐ i → K) (w : List ι) :
    M_b.obsWord i w *ᵥ isoLiftMap Mₐ M_b hIO hsₐ hi_b i x = Mₐ.obsWord i w *ᵥ x := by
  have hcomp := congrFun (LinearMap.congr_fun (obsSeqMap_comp_reachFinsuppMap hIO i)
    (Classical.choose (hsₐ i x))) w
  simpa [isoLiftMap, obsSeqMap, Classical.choose_spec (hsₐ i x)] using hcomp.symm

/-- Reachable and observable discrete LFTs with identical `formalIO` are blockwise isomorphic. -/
theorem DiscreteLFT.isIso_of_isReachable_of_isObservable_of_formalIO_eq [Fintype U]
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y K} {M₂ : DiscreteLFT ι S₂ U Y K}
    (hR₁ : M₁.IsReachable) (hO₁ : M₁.IsObservable)
    (hR₂ : M₂.IsReachable) (hO₂ : M₂.IsObservable)
    (hIO : M₁.formalIO = M₂.formalIO) : M₁.IsIso M₂ := by
  classical
  have hsurj₁ : ∀ i, Function.Surjective (reachFinsuppMap M₁ i) :=
    fun i ↦ by rw [← LinearMap.range_eq_top, range_reachFinsuppMap, hR₁ i]
  have hsurj₂ : ∀ i, Function.Surjective (reachFinsuppMap M₂ i) :=
    fun i ↦ by rw [← LinearMap.range_eq_top, range_reachFinsuppMap, hR₂ i]
  have hinj₁ : ∀ i, Function.Injective (obsSeqMap M₁ i) :=
    fun i ↦ by rw [← LinearMap.ker_eq_bot, ker_obsSeqMap, hO₁ i]
  have hinj₂ : ∀ i, Function.Injective (obsSeqMap M₂ i) :=
    fun i ↦ by rw [← LinearMap.ker_eq_bot, ker_obsSeqMap, hO₂ i]
  let φ := isoLiftMap M₁ M₂ hIO hsurj₁ hinj₂
  let ψ := isoLiftMap M₂ M₁ hIO.symm hsurj₂ hinj₁
  have hφ_obs := isoLiftMap_obs M₁ M₂ hIO hsurj₁ hinj₂
  have hψ_obs := isoLiftMap_obs M₂ M₁ hIO.symm hsurj₂ hinj₁
  refine ⟨fun i ↦ LinearMap.toMatrix' (φ i), fun i ↦ LinearMap.toMatrix' (ψ i),
    fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · apply Matrix.mulVecLin_inj.mp
    refine LinearMap.ext fun x ↦ ?_
    have hinj := (M₁.isObservable_iff_forall_mulVec_eq_zero.mp hO₁) i (ψ i (φ i x) - x)
      fun w ↦ by rw [Matrix.mulVec_sub, hψ_obs, hφ_obs, sub_self]
    simpa [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_one] using
      sub_eq_zero.mp hinj
  · apply Matrix.mulVecLin_inj.mp
    refine LinearMap.ext fun y ↦ ?_
    have hinj := (M₂.isObservable_iff_forall_mulVec_eq_zero.mp hO₂) i (φ i (ψ i y) - y)
      fun w ↦ by rw [Matrix.mulVec_sub, hφ_obs, hψ_obs, sub_self]
    simpa [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_one] using
      sub_eq_zero.mp hinj
  · apply Matrix.mulVecLin_inj.mp
    refine LinearMap.ext fun x ↦ ?_
    have hinj := (M₂.isObservable_iff_forall_mulVec_eq_zero.mp hO₂) i
      (φ i (M₁.blockA i j *ᵥ x) - M₂.blockA i j *ᵥ φ j x) fun w ↦ by
        rw [Matrix.mulVec_sub, hφ_obs, Matrix.mulVec_mulVec, ← M₁.obsWord_cons j i w,
          Matrix.mulVec_mulVec, ← M₂.obsWord_cons j i w, hφ_obs, sub_self]
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, LinearMap.mulVecLin_toMatrix',
      Matrix.mulVecLin_apply, Matrix.mulVecLin_mul, LinearMap.comp_apply,
      LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_apply]
    exact sub_eq_zero.mp hinj
  · ext a u
    have hinj := (M₂.isObservable_iff_forall_mulVec_eq_zero.mp hO₂) j
      (φ j (M₁.blockB j *ᵥ Pi.single u 1) - M₂.blockB j *ᵥ Pi.single u 1) fun w ↦ by
        rw [Matrix.mulVec_sub, hφ_obs, Matrix.mulVec_mulVec,
          ← M₁.formalIO_cons_eq_obsWord_mul_blockB, hIO,
          M₂.formalIO_cons_eq_obsWord_mul_blockB, ← Matrix.mulVec_mulVec, sub_self]
    have hcol := congrFun (sub_eq_zero.mp hinj) a
    change (LinearMap.toMatrix' (φ j) * M₁.blockB j).col u a = (M₂.blockB j).col u a
    rw [← Matrix.mulVec_single_one (LinearMap.toMatrix' (φ j) * M₁.blockB j) u,
      ← Matrix.mulVec_single_one (M₂.blockB j) u, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVecLin_apply (LinearMap.toMatrix' (φ j)), LinearMap.mulVecLin_toMatrix']
    exact hcol
  · ext y a
    have h0 := congrFun (hφ_obs i (Pi.single a 1) []) y
    simp only [DiscreteLFT.obsWord_nil] at h0
    change (M₁.blockC i).col a y = (M₂.blockC i * LinearMap.toMatrix' (φ i)).col a y
    rw [← Matrix.mulVec_single_one (M₂.blockC i * LinearMap.toMatrix' (φ i)) a,
      ← Matrix.mulVec_single_one (M₁.blockC i) a, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVecLin_apply (LinearMap.toMatrix' (φ i)), LinearMap.mulVecLin_toMatrix']
    exact h0.symm
  · simpa using congrFun hIO []

/-- **Ball–Groenewald–Malakorn minimal realization isomorphism**: over any field `K`, any two
minimal discrete LFT realizations with the same `formalIO` are blockwise isomorphic. -/
theorem DiscreteLFT.isIso_of_isMinimal_of_formalIO_eq [Finite U]
    {S₁ : ι → Type u₂} {S₂ : ι → Type u₆}
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    {M₁ : DiscreteLFT ι S₁ U Y K} {M₂ : DiscreteLFT ι S₂ U Y K}
    (h1 : M₁.IsMinimal) (h2 : M₂.IsMinimal) (hIO : M₁.formalIO = M₂.formalIO) :
    M₁.IsIso M₂ := by
  have _ : Fintype U := Fintype.ofFinite U
  obtain ⟨hR₁, hO₁⟩ := (M₁.isMinimal_iff_isReachable_and_isObservable).mp h1
  obtain ⟨hR₂, hO₂⟩ := (M₂.isMinimal_iff_isReachable_and_isObservable).mp h2
  exact M₁.isIso_of_isReachable_of_isObservable_of_formalIO_eq hR₁ hO₁ hR₂ hO₂ hIO

end KalmanOverField

end MinimalityAndKalman

/-! ### 3. Concrete 2-block rational witnesses -/

section Witnesses

private def twoBlockMinLFT : DiscreteLFT (Fin 2) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℚ where
  A := Matrix.of fun p q ↦ if p.1 = 1 ∧ q.1 = 0 then 1 else 0
  B := Matrix.of fun p _ ↦ if p.1 = 0 then 1 else 0
  C := Matrix.of fun _ q ↦ if q.1 = 1 then 1 else 0
  D := 0

private lemma twoBlockMinLFT_isReachable : twoBlockMinLFT.IsReachable := by
  rw [twoBlockMinLFT.isReachable_iff_forall_vecMul_eq_zero]
  intro j v hv; ext a; fin_cases a; fin_cases j
  · simpa [twoBlockMinLFT, Matrix.vecMul, dotProduct] using congrFun (hv []) 0
  · have h1 := congrFun (hv [0]) 0
    rw [show ([0] : List (Fin 2)) = [] ++ [0] from rfl,
      twoBlockMinLFT.reachWord_append_singleton, twoBlockMinLFT.reachWord_nil] at h1
    simpa [twoBlockMinLFT, Matrix.vecMul, Matrix.mul_apply, dotProduct] using h1

private lemma twoBlockMinLFT_isObservable : twoBlockMinLFT.IsObservable := by
  rw [twoBlockMinLFT.isObservable_iff_forall_mulVec_eq_zero]
  intro i x hx; ext a; fin_cases a; fin_cases i
  · have h0 := congrFun (hx [1]) 0
    rw [twoBlockMinLFT.obsWord_cons, twoBlockMinLFT.obsWord_nil] at h0
    simpa [twoBlockMinLFT, Matrix.mulVec, Matrix.mul_apply, dotProduct] using h0
  · simpa [twoBlockMinLFT, Matrix.mulVec, dotProduct] using congrFun (hx []) 0

/-- Concrete minimal 2-block `ℚ` witness of dimension `2` with `formalIO [0, 1] ≠ 0`. -/
theorem exists_minimal_twoBlock_witness :
    ∃ M : DiscreteLFT (Fin 2) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℚ,
      M.dim = 2 ∧ M.IsReachable ∧ M.IsObservable ∧ M.IsMinimal ∧
        M.formalIO [] = 0 ∧ M.formalIO [0, 1] ≠ 0 := by
  refine ⟨twoBlockMinLFT, by simp [DiscreteLFT.dim_def], twoBlockMinLFT_isReachable,
    twoBlockMinLFT_isObservable,
    (twoBlockMinLFT.isMinimal_iff_isReachable_and_isObservable).mpr
      ⟨twoBlockMinLFT_isReachable, twoBlockMinLFT_isObservable⟩,
    by simp [twoBlockMinLFT], fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [twoBlockMinLFT.formalIO_cons_eq_obsWord_mul_blockB, twoBlockMinLFT.obsWord_cons,
    twoBlockMinLFT.obsWord_nil] at h00
  simp [twoBlockMinLFT, Matrix.mul_apply] at h00

private def twoBlockRedLFT :
    DiscreteLFT (Fin 2) (fun i ↦ Fin (if i = 0 then 2 else 1)) (Fin 1) (Fin 1) ℚ where
  A := Matrix.of fun p q ↦ if p.1 = 1 ∧ q.1 = 0 ∧ q.2.val = 0 then 1 else 0
  B := Matrix.of fun p _ ↦ if p.1 = 0 ∧ p.2.val = 0 then 1 else 0
  C := Matrix.of fun _ q ↦ if q.1 = 1 then 1 else 0
  D := 0

/-- Concrete reducible non-minimal 2-block `ℚ` witness of dimension `3` with a smaller
minimal realization of dimension `2` sharing the same `formalIO`. -/
theorem exists_reducible_twoBlock_witness :
    ∃ (M : DiscreteLFT (Fin 2) (fun i ↦ Fin (if i = 0 then 2 else 1)) (Fin 1) (Fin 1) ℚ)
      (M_red : DiscreteLFT (Fin 2) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℚ),
      M.dim = 3 ∧ ¬ M.IsReachable ∧ ¬ M.IsMinimal ∧
        M_red.IsMinimal ∧ M_red.formalIO = M.formalIO ∧ M_red.dim < M.dim := by
  have hdim : twoBlockRedLFT.dim = 3 := by
    simp [DiscreteLFT.dim_eq_sum_card, Fin.sum_univ_two]
  have hnot : ¬ twoBlockRedLFT.IsReachable := by
    intro hR
    rw [twoBlockRedLFT.isReachable_iff_forall_vecMul_eq_zero] at hR
    let v : Fin (if (0 : Fin 2) = 0 then 2 else 1) → ℚ := fun a ↦ if a.val = 1 then 1 else 0
    have hv0 := congrFun (hR 0 v fun w ↦ by
      cases w using List.reverseRecOn with
      | nil =>
        ext u
        simp [Matrix.vecMul, dotProduct, v, twoBlockRedLFT, Fin.sum_univ_two]
      | append_singleton w k =>
        ext u
        simp [DiscreteLFT.reachWord_append_singleton, Matrix.vecMul, dotProduct, v,
          twoBlockRedLFT, Matrix.mul_apply]) ⟨1, by decide⟩
    simp [v] at hv0
  have hobs : ∀ (w : List (Fin 2)) (i : Fin 2) (a : Fin (if i = 0 then 2 else 1)),
      twoBlockRedLFT.obsWord i w 0 a =
        if a.val = 0 then twoBlockMinLFT.obsWord i w 0 0 else 0 := by
    intro w
    induction w with
    | nil =>
      intro i a
      fin_cases i <;> fin_cases a <;> simp [twoBlockRedLFT, twoBlockMinLFT]
    | cons k w ih =>
      intro i a
      rw [twoBlockRedLFT.obsWord_cons, twoBlockMinLFT.obsWord_cons,
        Matrix.mul_apply, Matrix.mul_apply]
      have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases h2 i with rfl | rfl <;> rcases h2 k with rfl | rfl
      · simp [twoBlockRedLFT, twoBlockMinLFT]
      · rcases (by have := a.isLt; simp at this; omega : a.val = 0 ∨ a.val = 1) with ha | ha
        · have ha0 : a = 0 := Fin.ext ha
          have h1 : twoBlockRedLFT.obsWord 1 w 0 0 = twoBlockMinLFT.obsWord 1 w 0 0 := by
            simpa using ih 1 0
          rw [Fintype.sum_eq_single 0 fun j hj ↦ by
              exfalso; exact hj (Fin.ext (Nat.lt_one_iff.mp (by simp))),
            Fintype.sum_eq_single 0 fun j hj ↦ by exfalso; exact hj (Fin.eq_zero j), h1]
          simp [ha0, twoBlockRedLFT, twoBlockMinLFT]
        · have ha1 : a ≠ 0 := fun h ↦ by simp [h] at ha
          simp [ha1, twoBlockRedLFT]
      · simp [twoBlockRedLFT, twoBlockMinLFT]
      · simp [twoBlockRedLFT, twoBlockMinLFT]
  refine ⟨twoBlockRedLFT, twoBlockMinLFT, hdim, hnot,
    fun hm ↦ hnot ((twoBlockRedLFT.isMinimal_iff_isReachable_and_isObservable).mp hm).1,
    (twoBlockMinLFT.isMinimal_iff_isReachable_and_isObservable).mpr
      ⟨twoBlockMinLFT_isReachable, twoBlockMinLFT_isObservable⟩, ?_, ?_⟩
  · funext w
    cases w with
    | nil => simp [twoBlockMinLFT, twoBlockRedLFT]
    | cons i rest =>
      ext y u
      have hy0 : y = 0 := Fin.eq_zero y
      subst hy0
      rw [twoBlockMinLFT.formalIO_cons_eq_obsWord_mul_blockB,
        twoBlockRedLFT.formalIO_cons_eq_obsWord_mul_blockB,
        Matrix.mul_apply, Matrix.mul_apply]
      have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases h2 i with rfl | rfl
      · have h0 : twoBlockRedLFT.obsWord 0 rest 0 0 = twoBlockMinLFT.obsWord 0 rest 0 0 := by
          simpa using hobs rest 0 0
        rw [Fintype.sum_eq_single 0 fun j hj ↦ by exfalso; exact hj (Fin.eq_zero j),
          Fintype.sum_eq_single 0 fun j hj ↦ by simp [twoBlockRedLFT, hj], h0]
        simp [twoBlockRedLFT, twoBlockMinLFT]
      · simp [twoBlockRedLFT, twoBlockMinLFT]
  · simp [DiscreteLFT.dim_eq_sum_card]

end Witnesses

end RobustControl
