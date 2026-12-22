/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Perm.Tensor.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Group

/-!
# Stability Sequences and Rank of Tuple Permutations

This module formalizes the Brenti–Conti stability sequence $\Psi_k(u) \in \mathrm{Sym}(A^{t + k})$,
stability predicates (`IsStableAt`, `IsStable`, `IsStableOfRank`), the stability rank `permRank u`,
universal rank-$1$ stability on $1$-tuples (`t = 1`), and the Yang–Baxter / commutation criterion
characterizing rank-$1$ stability of $2$-tuple permutations (`t = 2`), proved unconditionally under
standard Lean axioms.

## Main definitions

* `Equiv.Perm.psiLeftFactor`, `Equiv.Perm.psiRightFactor`, `Equiv.Perm.psiSeq`: the ordered
  products $\prod_{i=0}^k (1^{\otimes (k - i)} \otimes u^{-1} \otimes 1^{\otimes i})$ and
  $\prod_{i=1}^k (1^{\otimes i} \otimes u \otimes 1^{\otimes (k - i)})$ and the Brenti–Conti
  sequence $\Psi_k(u) \in \mathrm{Sym}(A^{t + k})$.
* `Equiv.Perm.finStableCast`: canonical index equivalence identifying
  `(t + (k - 1)) + (l + 1)` with `t + (l + k)` for `1 ≤ k`.
* `Equiv.Perm.IsStableAt`, `Equiv.Perm.IsStable`, `Equiv.Perm.permRank`,
  `Equiv.Perm.IsStableOfRank`: stability at threshold $k \ge 1$, eventual stability, minimal
  stability rank `permRank u` (equal to `0` iff `u` is unstable), and exact rank-$k$ stability.
* `Equiv.Perm.fiberPerm`: fiberwise tuple permutation `(x₀, x₁) ↦ (x₀, f x₀ x₁)` on
  `Fin 2 → α`.

## Main results

* `Equiv.Perm.psiSeq_zero`, `Equiv.Perm.psiSeq_one`, `Equiv.Perm.psiSeq_succ`: initial values and
  inductive conjugation recurrence
  $\Psi_{k+1}(u) = (1^{\otimes (k+1)} \otimes u^{-1}) (\Psi_k(u) \otimes 1)
  (1^{\otimes (k+1)} \otimes u)$.
* `Equiv.Perm.IsStableAt.mono`, `Equiv.Perm.isStableOfRank_iff`,
  `Equiv.Perm.isStableOfRank_one_iff_isStableAt_one`: monotonicity of stability thresholds
  and equivalence between `IsStableOfRank u 1` and `IsStableAt u 1`.
* `Equiv.Perm.isStableOfRank_one_fin_one`: every permutation of `Fin 1 → α` (`t = 1`) is
  stable of rank $1$.
* `Equiv.Perm.isStableAt_one_iff_commute`, `Equiv.Perm.isStableOfRank_one_iff_commute`,
  `Equiv.Perm.isStableOfRank_one_fiberPerm_iff`: Brenti–Conti Proposition 4.5
  characterizing rank-$1$ stability of `v : Equiv.Perm (Fin 2 → α)` by
  `(v ⊗ 1) * (1 ⊗ v) = (1 ⊗ v) * (v ⊗ 1)` in `Equiv.Perm (Fin 3 → α)`, fiberwise stability
  criterion, and concrete positive/negative examples on `Fin 2 → Fin 2`.

## References

* F. Brenti and A. Conti, *Adv. Math.* 381 (2021), 107590, Definition 4.1 and Proposition 4.5.
* J. Pan, *Israel J. Math.* (2025), `doi:10.1007/s11856-025-2851-x`.
* Junyao Pan, *A note on the Cuntz algebra automorphisms*, arXiv:2412.20318 (2024) (source
  licensed under CC BY 4.0).

## Tags

permutation group, tensor product, stability rank, Yang-Baxter equation
-/

public section

namespace Equiv.Perm

section PsiSequence

variable {t : ℕ} {α : Type*}

/-- The left factor
$\prod_{i = 0}^{k} (1^{\otimes (k - i)} \otimes u^{-1} \otimes 1^{\otimes i})$
of the Brenti–Conti stability sequence $\Psi_k(u)$ in `Perm (Fin (t + k) → α)`. -/
def psiLeftFactor (u : Perm (Fin t → α)) (k : ℕ) : Perm (Fin (t + k) → α) :=
  ((List.finRange (k + 1)).map fun i : Fin (k + 1) ↦
    tensorAt k (k - i.val) (Nat.sub_le k i.val) u⁻¹).prod

/-- The right factor
$\prod_{i = 1}^{k} (1^{\otimes i} \otimes u \otimes 1^{\otimes (k - i)})$
of the Brenti–Conti stability sequence $\Psi_k(u)$ in `Perm (Fin (t + k) → α)`. -/
def psiRightFactor (u : Perm (Fin t → α)) (k : ℕ) : Perm (Fin (t + k) → α) :=
  ((List.finRange k).map fun j : Fin k ↦
    tensorAt k (j.val + 1) (by omega) u).prod

/-- The Brenti–Conti sequence $\Psi_k(u) \in \mathrm{Sym}(\mathrm{Fin}(t + k) \to \alpha)$:
$\Psi_0(u) = u^{-1}$ and, for $k \ge 1$,
$\Psi_k(u) = \bigl(\prod_{i=0}^k 1^{\otimes (k-i)} \otimes u^{-1} \otimes 1^{\otimes i}\bigr)
\bigl(\prod_{i=1}^k 1^{\otimes i} \otimes u \otimes 1^{\otimes (k-i)}\bigr)$. -/
def psiSeq (u : Perm (Fin t → α)) : ∀ k : ℕ, Perm (Fin (t + k) → α)
  | 0 => u⁻¹
  | k + 1 => psiLeftFactor u (k + 1) * psiRightFactor u (k + 1)

/-- Definitional unfolding of `Equiv.Perm.psiLeftFactor`. -/
theorem psiLeftFactor_def (u : Perm (Fin t → α)) (k : ℕ) :
    psiLeftFactor u k =
      ((List.finRange (k + 1)).map fun i : Fin (k + 1) ↦
        tensorAt k (k - i.val) (Nat.sub_le k i.val) u⁻¹).prod := by
  rfl

/-- Definitional unfolding of `Equiv.Perm.psiRightFactor`. -/
theorem psiRightFactor_def (u : Perm (Fin t → α)) (k : ℕ) :
    psiRightFactor u k =
      ((List.finRange k).map fun j : Fin k ↦
        tensorAt k (j.val + 1) (by omega) u).prod := by
  rfl

/-- Initial value $\Psi_0(u) = u^{-1}$ of the Brenti–Conti stability sequence. -/
@[simp, grind =]
theorem psiSeq_zero (u : Perm (Fin t → α)) :
    psiSeq u 0 = u⁻¹ := by
  rfl

/-- Unfolding of `psiSeq u (k + 1)` as `psiLeftFactor u (k + 1) * psiRightFactor u (k + 1)`. -/
theorem psiSeq_succ_def (u : Perm (Fin t → α)) (k : ℕ) :
    psiSeq u (k + 1) = psiLeftFactor u (k + 1) * psiRightFactor u (k + 1) := by
  rfl

/-- At `k = 0`, the left factor `psiLeftFactor u 0` reduces to `u⁻¹`. -/
@[simp]
theorem psiLeftFactor_zero (u : Perm (Fin t → α)) :
    psiLeftFactor u 0 = u⁻¹ := by
  simp [psiLeftFactor, List.finRange_succ]

/-- At `k = 0`, the right factor `psiRightFactor u 0` reduces to `1`. -/
@[simp]
theorem psiRightFactor_zero (u : Perm (Fin t → α)) :
    psiRightFactor u 0 = 1 := by
  simp [psiRightFactor]

/-- Both `k = 0` and `k + 1` agree with `psiLeftFactor u k * psiRightFactor u k`. -/
theorem psiLeftFactor_mul_psiRightFactor (u : Perm (Fin t → α)) (k : ℕ) :
    psiLeftFactor u k * psiRightFactor u k = psiSeq u k := by
  cases k with
  | zero => simp
  | succ k => rfl

private lemma list_prod_tensor_one {m : ℕ} (L : List (Perm (Fin m → α))) :
    (L.map fun σ ↦ σ.tensor (1 : Perm (Fin 1 → α))).prod =
      L.prod.tensor (1 : Perm (Fin 1 → α)) := by
  induction L with
  | nil => simp
  | cons σ L ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, ← tensor_mul, mul_one]

/-- Step recurrence for `psiLeftFactor`:
`psiLeftFactor u (k + 1) = tensorAt (k + 1) (k + 1) le_rfl u⁻¹ * (psiLeftFactor u k).tensor 1`. -/
theorem psiLeftFactor_succ (u : Perm (Fin t → α)) (k : ℕ) :
    psiLeftFactor u (k + 1) =
      tensorAt (k + 1) (k + 1) le_rfl u⁻¹ *
        (psiLeftFactor u k).tensor (1 : Perm (Fin 1 → α)) := by
  rw [psiLeftFactor, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  simp only [Fin.val_zero, Nat.sub_zero]
  congr 1
  have hmap :
      List.map
        ((fun i : Fin (k + 2) ↦ tensorAt (k + 1) (k + 1 - i.val) (Nat.sub_le (k + 1) i.val) u⁻¹) ∘
          Fin.succ)
        (List.finRange (k + 1)) =
      (List.map (fun j : Fin (k + 1) ↦ tensorAt k (k - j.val) (Nat.sub_le k j.val) u⁻¹)
        (List.finRange (k + 1))).map (fun σ ↦ σ.tensor (1 : Perm (Fin 1 → α))) := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, Fin.val_succ, Nat.succ_sub_succ_eq_sub, tensorAt_tensor_one]
  rw [hmap, list_prod_tensor_one, psiLeftFactor]

/-- Step recurrence for `psiRightFactor`:
`psiRightFactor u (k + 1) = (psiRightFactor u k).tensor 1 * tensorAt (k + 1) (k + 1) le_rfl u`. -/
theorem psiRightFactor_succ (u : Perm (Fin t → α)) (k : ℕ) :
    psiRightFactor u (k + 1) =
      (psiRightFactor u k).tensor (1 : Perm (Fin 1 → α)) *
        tensorAt (k + 1) (k + 1) le_rfl u := by
  rw [psiRightFactor, List.finRange_succ_last, List.map_append, List.prod_append, List.map_map]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.val_last]
  congr 1
  have hmap :
      List.map
        ((fun j : Fin (k + 1) ↦ tensorAt (k + 1) (j.val + 1) (by omega) u) ∘ Fin.castSucc)
        (List.finRange k) =
      (List.map (fun j : Fin k ↦ tensorAt k (j.val + 1) (by omega) u)
        (List.finRange k)).map (fun σ ↦ σ.tensor (1 : Perm (Fin 1 → α))) := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, Fin.val_castSucc, tensorAt_tensor_one]
  rw [hmap, list_prod_tensor_one, psiRightFactor]

/-- Fundamental conjugation recurrence for the Brenti–Conti sequence:
$\Psi_{k + 1}(u) = (1^{\otimes (k + 1)} \otimes u^{-1}) (\Psi_k(u) \otimes 1)
(1^{\otimes (k + 1)} \otimes u)$. -/
theorem psiSeq_succ (u : Perm (Fin t → α)) (k : ℕ) :
    psiSeq u (k + 1) =
      tensorAt (k + 1) (k + 1) le_rfl u⁻¹ *
        (psiSeq u k).tensor (1 : Perm (Fin 1 → α)) *
        tensorAt (k + 1) (k + 1) le_rfl u := by
  rw [psiSeq_succ_def, psiLeftFactor_succ, psiRightFactor_succ,
    ← psiLeftFactor_mul_psiRightFactor u k]
  have hmul :
      (psiLeftFactor u k * psiRightFactor u k).tensor (1 : Perm (Fin 1 → α)) =
        (psiLeftFactor u k).tensor 1 * (psiRightFactor u k).tensor 1 := by
    rw [← tensor_mul, mul_one]
  rw [hmul]
  group

/-- Explicit formula at $k = 1$:
$\Psi_1(u) = (1 \otimes u^{-1}) (u^{-1} \otimes 1) (1 \otimes u)$ inside
`Perm (Fin (t + 1) → α)`. -/
theorem psiSeq_one (u : Perm (Fin t → α)) :
    psiSeq u 1 =
      tensorAt 1 1 le_rfl u⁻¹ * u⁻¹.tensor (1 : Perm (Fin 1 → α)) *
        tensorAt 1 1 le_rfl u := by
  simpa using psiSeq_succ u 0

/-- The Brenti–Conti stability sequence of the identity permutation is identically `1`. -/
@[simp]
theorem psiSeq_one_perm (k : ℕ) :
    psiSeq (1 : Perm (Fin t → α)) k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [psiSeq_succ, ih]

end PsiSequence

/-! ### Stability predicates and rank -/

section StabilityAndRank

variable {t : ℕ} {α : Type*}

/-- Canonical index cast identifying `(t + (k - 1)) + (l + 1) = t + (l + k)` when `1 ≤ k`. -/
def finStableCast {t k l : ℕ} (hk : 1 ≤ k) :
    Fin ((t + (k - 1)) + (l + 1)) ≃ Fin (t + (l + k)) :=
  finCongr (by omega)

/-- Definitional unfolding of `Equiv.Perm.finStableCast`. -/
theorem finStableCast_def {t k l : ℕ} (hk : 1 ≤ k) :
    finStableCast (t := t) (l := l) hk = finCongr (by omega) := by
  rfl

/-- Coordinate value of `finStableCast`. -/
@[simp, grind =]
theorem finStableCast_apply {t k l : ℕ} (hk : 1 ≤ k) (i : Fin ((t + (k - 1)) + (l + 1))) :
    finStableCast hk i = ⟨i.val, by omega⟩ := by
  rfl

/-- Coordinate value of `(finStableCast hk).symm`. -/
@[simp, grind =]
theorem finStableCast_symm_apply {t k l : ℕ} (hk : 1 ≤ k) (i : Fin (t + (l + k))) :
    (finStableCast (t := t) (l := l) hk).symm i = ⟨i.val, by omega⟩ := by
  rfl

private lemma psiSeq_cast_eq {m n : ℕ} (u : Perm (Fin t → α)) (hmn : m = n)
    (w : Fin (t + n) → α) (i : Fin (t + n)) :
    psiSeq u n w i =
      psiSeq u m (fun a ↦ w (Fin.cast (congrArg (t + ·) hmn) a))
        (Fin.cast (congrArg (t + ·) hmn).symm i) := by
  subst hmn
  rfl

/-- A permutation `u : Perm (Fin t → α)` is *stable at threshold `k`* (`k ≥ 1`) if for all `l ≥ 0`,
$\Psi_{k + l}(u) = \Psi_{k - 1}(u) \otimes 1^{\otimes (l + 1)}$ along the canonical coordinate
identification `(t + (k - 1)) + (l + 1) = t + (k + l)`. -/
def IsStableAt (u : Perm (Fin t → α)) (k : ℕ) : Prop :=
  ∃ hk : 1 ≤ k, ∀ l : ℕ,
    psiSeq u (l + k) =
      (Equiv.piCongrLeft' (fun _ ↦ α) (finStableCast hk)).permCongr
        ((psiSeq u (k - 1)).tensor (1 : Perm (Fin (l + 1) → α)))

/-- Definitional unfolding of `Equiv.Perm.IsStableAt`. -/
theorem isStableAt_def (u : Perm (Fin t → α)) (k : ℕ) :
    IsStableAt u k ↔
      ∃ hk : 1 ≤ k, ∀ l : ℕ,
        psiSeq u (l + k) =
          (Equiv.piCongrLeft' (fun _ ↦ α) (finStableCast hk)).permCongr
            ((psiSeq u (k - 1)).tensor (1 : Perm (Fin (l + 1) → α))) := by
  exact Iff.rfl

/-- Equivalent `k + l`-indexed formulation of `IsStableAt u k`, matching the index order
$\Psi_{k + l}(u) = \Psi_{k - 1}(u) \otimes 1^{\otimes (l + 1)}$ (Brenti–Conti). -/
theorem isStableAt_iff_add_right (u : Perm (Fin t → α)) (k : ℕ) :
    IsStableAt u k ↔
      ∃ hk : 1 ≤ k, ∀ l : ℕ,
        psiSeq u (k + l) =
          (Equiv.piCongrLeft' (fun _ ↦ α)
            (finCongr (by omega : (t + (k - 1)) + (l + 1) = t + (k + l)))).permCongr
            ((psiSeq u (k - 1)).tensor (1 : Perm (Fin (l + 1) → α))) := by
  refine ⟨fun ⟨hk, h⟩ ↦ ⟨hk, fun l ↦ ?_⟩, fun ⟨hk, h⟩ ↦ ⟨hk, fun l ↦ ?_⟩⟩
  · ext w i
    rw [psiSeq_cast_eq u (Nat.add_comm l k) w i, h l,
      Equiv.permCongr_apply, Equiv.piCongrLeft'_apply,
      Equiv.permCongr_apply, Equiv.piCongrLeft'_apply]
    rfl
  · ext w i
    rw [psiSeq_cast_eq u (Nat.add_comm k l) w i, h l,
      Equiv.permCongr_apply, Equiv.piCongrLeft'_apply,
      Equiv.permCongr_apply, Equiv.piCongrLeft'_apply]
    rfl

/-- At `k = 1`, `(t + (1 - 1)) + (l + 1) = t + (l + 1)` holds definitionally, so `IsStableAt u 1`
reduces directly to `∀ l : ℕ, psiSeq u (l + 1) = u⁻¹.tensor (1 : Perm (Fin (l + 1) → α))`. -/
theorem isStableAt_one_iff (u : Perm (Fin t → α)) :
    IsStableAt u 1 ↔
      ∀ l : ℕ, psiSeq u (l + 1) = u⁻¹.tensor (1 : Perm (Fin (l + 1) → α)) := by
  have hcast : ∀ l : ℕ,
      (Equiv.piCongrLeft' (fun _ ↦ α) (finStableCast (t := t) (k := 1) (l := l) le_rfl)) =
        Equiv.refl (Fin (t + (l + 1)) → α) := by
    intro l
    ext w i
    rfl
  constructor
  · rintro ⟨_, h⟩ l
    have hl := h l
    simp only [hcast l] at hl
    exact hl
  · intro h
    refine ⟨le_rfl, fun l ↦ ?_⟩
    simp only [hcast l]
    exact h l

/-- Pointwise evaluation of `psiSeq u (l + k)` when `IsStableAt u k`. -/
theorem IsStableAt.psiSeq_apply {u : Perm (Fin t → α)} {k : ℕ}
    (h : IsStableAt u k) (l : ℕ) (w : Fin (t + (l + k)) → α) (i : Fin (t + (l + k))) :
    psiSeq u (l + k) w i =
      if hlt : i.val < t + (k - 1) then
        psiSeq u (k - 1) (fun a : Fin (t + (k - 1)) ↦ w ⟨a.val, by omega⟩) ⟨i.val, hlt⟩
      else w i := by
  rcases h with ⟨hk, hseq⟩
  rw [hseq l, Equiv.permCongr_apply, Equiv.piCongrLeft'_apply]
  change ((psiSeq u (k - 1)).tensor (1 : Perm (Fin (l + 1) → α)))
      (fun a ↦ w (finStableCast hk a)) ((finStableCast hk).symm i) = _
  by_cases hlt : i.val < t + (k - 1)
  · have hcast : (finStableCast (t := t) (l := l) hk).symm i =
        Fin.castAdd (l + 1) ⟨i.val, hlt⟩ := rfl
    simp only [hlt, ↓reduceDIte]
    rw [hcast, tensor_apply_castAdd]
    rfl
  · let j : Fin (l + 1) := ⟨i.val - (t + (k - 1)), by omega⟩
    have hcast : (finStableCast (t := t) (l := l) hk).symm i =
        Fin.natAdd (t + (k - 1)) j := by
      ext; dsimp [finStableCast, j]; omega
    simp only [hlt, ↓reduceDIte]
    rw [hcast, tensor_apply_natAdd]
    change w (finStableCast hk (Fin.natAdd (t + (k - 1)) j)) = w i
    congr 1; ext; dsimp [finStableCast, j]; omega

/-- Pointwise evaluation of `psiSeq u m` for any `m ≥ k` when `IsStableAt u k`. -/
theorem IsStableAt.psiSeq_apply_of_le {u : Perm (Fin t → α)} {k m : ℕ}
    (h : IsStableAt u k) (hkm : k ≤ m) (w : Fin (t + m) → α) (i : Fin (t + m)) :
    psiSeq u m w i =
      if hlt : i.val < t + (k - 1) then
        psiSeq u (k - 1) (fun a : Fin (t + (k - 1)) ↦ w ⟨a.val, by omega⟩) ⟨i.val, hlt⟩
      else w i := by
  have hm : (m - k) + k = m := Nat.sub_add_cancel hkm
  rw [psiSeq_cast_eq u hm w i, h.psiSeq_apply (m - k)]
  by_cases hlt : i.val < t + (k - 1)
  · have hlt' : (Fin.cast (congrArg (t + ·) hm).symm i).val < t + (k - 1) := hlt
    simp only [hlt, hlt', ↓reduceDIte]
    rfl
  · have hlt' : ¬ (Fin.cast (congrArg (t + ·) hm).symm i).val < t + (k - 1) := hlt
    simp only [hlt, hlt', ↓reduceDIte]
    rfl

/-- A permutation `u : Perm (Fin t → α)` is *stable* (Brenti–Conti) if there exists an integer
`k ≥ 1` such that `IsStableAt u k`. -/
@[expose] def IsStable (u : Perm (Fin t → α)) : Prop :=
  ∃ k : ℕ, IsStableAt u k

/-- Definitional unfolding of `Equiv.Perm.IsStable`. -/
theorem isStable_def (u : Perm (Fin t → α)) :
    IsStable u ↔ ∃ k : ℕ, IsStableAt u k := by
  exact Iff.rfl

/-- No permutation is stable at threshold `0`. -/
@[simp]
theorem not_isStableAt_zero (u : Perm (Fin t → α)) :
    ¬ IsStableAt u 0 := by
  rintro ⟨hk, _⟩
  omega

/-- Every stability threshold `k` satisfies `1 ≤ k`. -/
theorem IsStableAt.one_le {u : Perm (Fin t → α)} {k : ℕ} (h : IsStableAt u k) :
    1 ≤ k :=
  let ⟨hk, _⟩ := h
  hk

/-- Stability at a concrete threshold `k` implies `IsStable u`. -/
theorem IsStableAt.isStable {u : Perm (Fin t → α)} {k : ℕ} (h : IsStableAt u k) :
    IsStable u :=
  ⟨k, h⟩

/-- Stability thresholds are upward-closed: if `u` is stable at `k` and `k ≤ k'`, then `u` is
stable at `k'`. -/
theorem IsStableAt.mono {u : Perm (Fin t → α)} {k k' : ℕ}
    (h : IsStableAt u k) (hkk' : k ≤ k') :
    IsStableAt u k' := by
  have hk : 1 ≤ k := h.one_le
  have hk' : 1 ≤ k' := le_trans hk hkk'
  rcases eq_or_lt_of_le hkk' with rfl | hlt_kk'
  · exact h
  · refine ⟨hk', fun l ↦ ?_⟩
    ext w i
    rw [h.psiSeq_apply_of_le (by omega : k ≤ l + k') w i,
      Equiv.permCongr_apply, Equiv.piCongrLeft'_apply]
    change _ = ((psiSeq u (k' - 1)).tensor (1 : Perm (Fin (l + 1) → α)))
      (fun a ↦ w (finStableCast hk' a)) ((finStableCast hk').symm i)
    by_cases hmid : i.val < t + (k' - 1)
    · let i₀ : Fin (t + (k' - 1)) := ⟨i.val, hmid⟩
      have hcast : (finStableCast (t := t) (l := l) hk').symm i =
          Fin.castAdd (l + 1) i₀ := rfl
      rw [hcast, tensor_apply_castAdd,
        h.psiSeq_apply_of_le (by omega : k ≤ k' - 1) _ i₀]
      by_cases hlt : i.val < t + (k - 1)
      · have hlt0 : i₀.val < t + (k - 1) := hlt
        simp only [hlt, hlt0, ↓reduceDIte]
        rfl
      · have hlt0 : ¬ i₀.val < t + (k - 1) := hlt
        simp only [hlt, hlt0, ↓reduceDIte]
        rfl
    · let j : Fin (l + 1) := ⟨i.val - (t + (k' - 1)), by omega⟩
      have hcast : (finStableCast (t := t) (l := l) hk').symm i =
          Fin.natAdd (t + (k' - 1)) j := by
        ext; dsimp [finStableCast, j]; omega
      have hlt : ¬ i.val < t + (k - 1) := by omega
      simp only [hlt, ↓reduceDIte]
      rw [hcast, tensor_apply_natAdd]
      change w i = w (finStableCast hk' (Fin.natAdd (t + (k' - 1)) j))
      congr 1; ext; dsimp [finStableCast, j]; omega

/-- The *stability rank* $\mathrm{rank}(u) \in \mathbb{N}$ of `u : Perm (Fin t → α)`: the least
integer `k ≥ 1` such that `IsStableAt u k` if `u` is stable, and `0` if `u` is not stable. -/
noncomputable def permRank (u : Perm (Fin t → α)) : ℕ :=
  @dite _ (IsStable u) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (IsStableAt u) (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `Equiv.Perm.permRank`. -/
theorem permRank_def (u : Perm (Fin t → α)) :
    permRank u =
      @dite _ (IsStable u) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (IsStableAt u) (Classical.decPred _) h) (fun _ ↦ 0) := by
  rfl

private lemma permRank_eq_find_of_isStable {u : Perm (Fin t → α)} (h : IsStable u) :
    permRank u = @Nat.find (IsStableAt u) (Classical.decPred _) h := by
  dsimp [permRank]
  simp only [h, ↓reduceDIte]

/-- A permutation `u : Perm (Fin t → α)` is *stable of rank `k`* if `u` is stable and
`permRank u = k` (equivalently, `u` is stable at `k` and not stable at any `m < k`). -/
def IsStableOfRank (u : Perm (Fin t → α)) (k : ℕ) : Prop :=
  IsStable u ∧ permRank u = k

/-- Definitional unfolding of `Equiv.Perm.IsStableOfRank`. -/
theorem isStableOfRank_def (u : Perm (Fin t → α)) (k : ℕ) :
    IsStableOfRank u k ↔ IsStable u ∧ permRank u = k := by
  exact Iff.rfl

/-- `permRank u = 0` holds if and only if `u` is not stable. -/
theorem permRank_eq_zero_iff (u : Perm (Fin t → α)) :
    permRank u = 0 ↔ ¬ IsStable u := by
  by_cases h : IsStable u
  · rw [permRank_eq_find_of_isStable h]
    refine ⟨fun h0 ↦ ?_, fun hn ↦ False.elim (hn h)⟩
    have hspec : IsStableAt u (@Nat.find (IsStableAt u) (Classical.decPred _) h) :=
      @Nat.find_spec (IsStableAt u) (Classical.decPred _) h
    have h1 := hspec.one_le
    omega
  · have heq : permRank u = 0 := by
      dsimp [permRank]
      simp only [h, ↓reduceDIte]
    simp [heq, h]

/-- `0 < permRank u` holds if and only if `u` is stable. -/
theorem permRank_pos_iff (u : Perm (Fin t → α)) :
    0 < permRank u ↔ IsStable u := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, permRank_eq_zero_iff]

/-- Every stable permutation is stable at its minimal threshold `permRank u`. -/
theorem IsStable.isStableAt_permRank {u : Perm (Fin t → α)} (h : IsStable u) :
    IsStableAt u (permRank u) := by
  rw [permRank_eq_find_of_isStable h]
  exact @Nat.find_spec (IsStableAt u) (Classical.decPred _) h

/-- Any stability threshold `k` of `u` is bounded below by `permRank u`. -/
theorem IsStable.permRank_le {u : Perm (Fin t → α)} {k : ℕ} (hk : IsStableAt u k) :
    permRank u ≤ k := by
  rw [permRank_eq_find_of_isStable hk.isStable]
  exact @Nat.find_min' (IsStableAt u) (Classical.decPred _) hk.isStable k hk

/-- Exact characterization of `IsStableOfRank u k`: `u` is stable at `k` and at no smaller index. -/
theorem isStableOfRank_iff (u : Perm (Fin t → α)) (k : ℕ) :
    IsStableOfRank u k ↔ IsStableAt u k ∧ ∀ m < k, ¬ IsStableAt u m := by
  constructor
  · rintro ⟨hs, rfl⟩
    refine ⟨hs.isStableAt_permRank, fun m hm hm_st ↦ ?_⟩
    exact absurd (IsStable.permRank_le hm_st) (by omega)
  · rintro ⟨hk, hmin⟩
    refine ⟨hk.isStable, le_antisymm (IsStable.permRank_le hk) ?_⟩
    by_contra hlt
    exact hmin (permRank u) (by omega) hk.isStable.isStableAt_permRank

/-- Since no permutation can be stable at `0`, being *stable of rank `1`* is equivalent to
`IsStableAt u 1`. -/
@[simp, grind =]
theorem isStableOfRank_one_iff_isStableAt_one (u : Perm (Fin t → α)) :
    IsStableOfRank u 1 ↔ IsStableAt u 1 := by
  rw [isStableOfRank_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm ↦ ?_⟩⟩
  have hm0 : m = 0 := by omega
  subst hm0
  exact not_isStableAt_zero u

/-- The identity permutation on `Fin t → α` is stable at `1`. -/
theorem isStableAt_one_one :
    IsStableAt (1 : Perm (Fin t → α)) 1 := by
  rw [isStableAt_one_iff]
  intro l
  simp

/-- The identity permutation on `Fin t → α` is stable of rank `1`. -/
theorem isStableOfRank_one_one :
    IsStableOfRank (1 : Perm (Fin t → α)) 1 :=
  (isStableOfRank_one_iff_isStableAt_one _).mpr isStableAt_one_one

end StabilityAndRank

/-! ### Rank-1 stability of all permutations for `t = 1` -/

section DegreeOne

variable {α : Type*}

private lemma psiSeq_succ_eq_tensorAt_zero {t l : ℕ} (ht : t ≤ l + 2)
    (u : Perm (Fin t → α))
    (ih : psiSeq u (l + 1) = tensorAt (l + 1) 0 (Nat.zero_le (l + 1)) u⁻¹) :
    psiSeq u (l + 2) = tensorAt (l + 2) 0 (Nat.zero_le (l + 2)) u⁻¹ := by
  rw [psiSeq_succ, ih, tensorAt_tensor_one]
  have hcomm :
      Commute (tensorAt (l + 2) 0 (Nat.zero_le _) u⁻¹)
        (tensorAt (l + 2) (l + 2) le_rfl u⁻¹) :=
    commute_tensorAt_of_disjoint (Nat.zero_le _) le_rfl (by omega) u⁻¹ u⁻¹
  rw [hcomm.symm.eq, mul_assoc, ← tensorAt_mul, inv_mul_cancel, tensorAt_one, mul_one]

/-- Every permutation `u : Perm (Fin 1 → α)` (`t = 1`) is stable at threshold `1`. -/
theorem isStableAt_one_fin_one (u : Perm (Fin 1 → α)) :
    IsStableAt u 1 := by
  rw [isStableAt_one_iff]
  intro l
  rw [← tensorAt_zero_eq_tensor_one (l + 1) u⁻¹]
  induction l with
  | zero =>
    have hcomm : Commute (tensorAt 1 0 (Nat.zero_le 1) u⁻¹) (tensorAt 1 1 le_rfl u⁻¹) :=
      commute_tensorAt_of_disjoint (Nat.zero_le 1) le_rfl le_rfl u⁻¹ u⁻¹
    rw [Nat.zero_add, psiSeq_one, ← tensorAt_zero_eq_tensor_one 1 u⁻¹, hcomm.symm.eq,
      mul_assoc, ← tensorAt_mul, inv_mul_cancel, tensorAt_one, mul_one]
  | succ l ih =>
    exact psiSeq_succ_eq_tensorAt_zero (by omega) u ih

/-- Every permutation `u : Perm (Fin 1 → α)` (`t = 1`) is stable of rank `1`. -/
theorem isStableOfRank_one_fin_one (u : Perm (Fin 1 → α)) :
    IsStableOfRank u 1 :=
  (isStableOfRank_one_iff_isStableAt_one u).mpr (isStableAt_one_fin_one u)

end DegreeOne

/-! ### Commutation criterion for rank-1 stability at `t = 2` -/

section DegreeTwoRankOne

variable {α : Type*}

/-- Commutation criterion for threshold-`1` stability on pairs (Brenti–Conti): a permutation
`v : Perm (Fin 2 → α)` is stable at `1` if and only if `v ⊗ 1` and `1 ⊗ v` commute in
`Perm (Fin 3 → α)` (`2 + 1 = 1 + 2 = 3`). -/
theorem isStableAt_one_iff_commute (v : Perm (Fin 2 → α)) :
    IsStableAt v 1 ↔
      v.tensor (1 : Perm (Fin 1 → α)) * (1 : Perm (Fin 1 → α)).tensor v =
        (1 : Perm (Fin 1 → α)).tensor v * v.tensor (1 : Perm (Fin 1 → α)) := by
  rw [isStableAt_one_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [Nat.zero_add, psiSeq_one, tensorAt_one_one_eq_one_tensor v⁻¹,
      tensorAt_one_one_eq_one_tensor v] at h0
    have h1inv : ((1 : Perm (Fin 1 → α)).tensor v)⁻¹ = (1 : Perm (Fin 1 → α)).tensor v⁻¹ := by
      rw [tensor_inv, inv_one]
    have hv_inv : (v.tensor (1 : Perm (Fin 1 → α)))⁻¹ = v⁻¹.tensor (1 : Perm (Fin 1 → α)) := by
      rw [tensor_inv, inv_one]
    rw [← h1inv, ← hv_inv] at h0
    set a := v.tensor (1 : Perm (Fin 1 → α))
    set b := (1 : Perm (Fin 1 → α)).tensor v
    calc
      a * b = a * b * (a⁻¹ * a) := by group
      _ = a * b * ((b⁻¹ * a⁻¹ * b) * a) := by rw [h0]
      _ = b * a := by group
  · intro hcomm l
    rw [← tensorAt_zero_eq_tensor_one (l + 1) v⁻¹]
    induction l with
    | zero =>
      rw [Nat.zero_add, psiSeq_one, tensorAt_one_one_eq_one_tensor v⁻¹,
        tensorAt_one_one_eq_one_tensor v, tensorAt_zero_eq_tensor_one 1 v⁻¹]
      have h1inv : (1 : Perm (Fin 1 → α)).tensor v⁻¹ = ((1 : Perm (Fin 1 → α)).tensor v)⁻¹ := by
        rw [tensor_inv, inv_one]
      have hv_inv : v⁻¹.tensor (1 : Perm (Fin 1 → α)) = (v.tensor (1 : Perm (Fin 1 → α)))⁻¹ := by
        rw [tensor_inv, inv_one]
      rw [h1inv, hv_inv]
      set a := v.tensor (1 : Perm (Fin 1 → α))
      set b := (1 : Perm (Fin 1 → α)).tensor v
      have hcomm_inv : a⁻¹ * b = b * a⁻¹ := by
        calc
          a⁻¹ * b = a⁻¹ * (b * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * b) * a⁻¹ := by rw [← hcomm]
          _ = b * a⁻¹ := by group
      rw [mul_assoc, hcomm_inv]
      group
    | succ l ih =>
      exact psiSeq_succ_eq_tensorAt_zero (by omega) v ih

/-- Commutation criterion for rank-`1` stability on pairs (Brenti–Conti):
`v : Perm (Fin 2 → α)` is stable of rank `1` if and only if `(v ⊗ 1) * (1 ⊗ v) = (1 ⊗ v) * (v ⊗ 1)`
in `Perm (Fin 3 → α)`. -/
theorem isStableOfRank_one_iff_commute (v : Perm (Fin 2 → α)) :
    IsStableOfRank v 1 ↔
      v.tensor (1 : Perm (Fin 1 → α)) * (1 : Perm (Fin 1 → α)).tensor v =
        (1 : Perm (Fin 1 → α)).tensor v * v.tensor (1 : Perm (Fin 1 → α)) := by
  rw [isStableOfRank_one_iff_isStableAt_one, isStableAt_one_iff_commute]

/-- Useful evaluation helper for `(v ⊗ 1)` on an explicit triple `![x, y, z] : Fin 3 → α`. -/
theorem tensor_one_vecThree (v : Perm (Fin 2 → α)) (x y z : α) :
    v.tensor (1 : Perm (Fin 1 → α)) ![x, y, z] = ![v ![x, y] 0, v ![x, y] 1, z] := by
  funext ⟨i, hi⟩
  have harg : (fun a : Fin 2 ↦ (![x, y, z] : Fin 3 → α) (Fin.castAdd 1 a)) = ![x, y] := by
    funext ⟨a, ha⟩
    match a with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  match i with
  | 0 =>
    change v.tensor (1 : Perm (Fin 1 → α)) ![x, y, z] (Fin.castAdd 1 ⟨0, by decide⟩) = v ![x, y] 0
    rw [tensor_apply_castAdd, harg]; rfl
  | 1 =>
    change v.tensor (1 : Perm (Fin 1 → α)) ![x, y, z] (Fin.castAdd 1 ⟨1, by decide⟩) = v ![x, y] 1
    rw [tensor_apply_castAdd, harg]; rfl
  | 2 =>
    change v.tensor (1 : Perm (Fin 1 → α)) ![x, y, z] (Fin.natAdd 2 ⟨0, by decide⟩) = z
    rw [tensor_apply_natAdd]; rfl
  | n + 3 => omega

/-- Useful evaluation helper for `(1 ⊗ v)` on an explicit triple `![x, y, z] : Fin 3 → α`. -/
theorem one_tensor_vecThree (v : Perm (Fin 2 → α)) (x y z : α) :
    (1 : Perm (Fin 1 → α)).tensor v ![x, y, z] = ![x, v ![y, z] 0, v ![y, z] 1] := by
  funext ⟨i, hi⟩
  have harg : (fun b : Fin 2 ↦ (![x, y, z] : Fin 3 → α) (Fin.natAdd 1 b)) = ![y, z] := by
    funext ⟨b, hb⟩
    match b with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  match i with
  | 0 =>
    change (1 : Perm (Fin 1 → α)).tensor v ![x, y, z] (Fin.castAdd 2 ⟨0, by decide⟩) = x
    rw [tensor_apply_castAdd]; rfl
  | 1 =>
    change (1 : Perm (Fin 1 → α)).tensor v ![x, y, z] (Fin.natAdd 1 ⟨0, by decide⟩) = v ![y, z] 0
    rw [tensor_apply_natAdd, harg]; rfl
  | 2 =>
    change (1 : Perm (Fin 1 → α)).tensor v ![x, y, z] (Fin.natAdd 1 ⟨1, by decide⟩) = v ![y, z] 1
    rw [tensor_apply_natAdd, harg]; rfl
  | n + 3 => omega

/-- Concrete negative example on `Fin 2 → Fin 2`: the transposition swapping `![0, 1]` and
`![1, 0]` is *not* stable of rank `1`. -/
theorem not_isStableOfRank_one_coordSwap_fin_two :
    ¬ IsStableOfRank (Equiv.swap (![(0 : Fin 2), 1] : Fin 2 → Fin 2) ![1, 0]) 1 := by
  rw [isStableOfRank_one_iff_commute]
  intro hcomm
  set v : Perm (Fin 2 → Fin 2) := Equiv.swap ![(0 : Fin 2), 1] ![1, 0]
  have hval := congrArg (fun σ : Perm (Fin 3 → Fin 2) ↦ σ ![0, 0, 1] 0) hcomm
  have hv01 : v ![0, 1] = ![1, 0] := Equiv.swap_apply_left ![(0 : Fin 2), 1] ![1, 0]
  have hv00 : v ![0, 0] = ![0, 0] :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ absurd (congrFun h 1) (by decide))
      (fun h ↦ absurd (congrFun h 0) (by decide))
  have hlhs :
      (v.tensor (1 : Perm (Fin 1 → Fin 2)) * (1 : Perm (Fin 1 → Fin 2)).tensor v)
        ![0, 0, 1] 0 = 1 := by
    rw [Perm.mul_apply, one_tensor_vecThree, hv01]
    change v.tensor (1 : Perm (Fin 1 → Fin 2)) ![0, 1, 0] 0 = 1
    rw [tensor_one_vecThree, hv01]
    rfl
  have hrhs :
      ((1 : Perm (Fin 1 → Fin 2)).tensor v * v.tensor (1 : Perm (Fin 1 → Fin 2)))
        ![0, 0, 1] 0 = 0 := by
    rw [Perm.mul_apply, tensor_one_vecThree, hv00]
    change (1 : Perm (Fin 1 → Fin 2)).tensor v ![0, 0, 1] 0 = 0
    rw [one_tensor_vecThree]
    rfl
  rw [hlhs, hrhs] at hval
  exact absurd hval (by decide)

/-- Fiberwise tuple permutation `(x₀, x₁) ↦ (x₀, f x₀ x₁)` on `Fin 2 → α`, preserving the first
coordinate and applying `f x₀ : Perm α` to the second coordinate. -/
def fiberPerm (f : α → Perm α) : Perm (Fin 2 → α) where
  toFun p := ![p 0, f (p 0) (p 1)]
  invFun p := ![p 0, (f (p 0)).symm (p 1)]
  left_inv p := by
    ext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => exact (f (p 0)).symm_apply_apply (p 1)
    | n + 2 => omega
  right_inv p := by
    ext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => exact (f (p 0)).apply_symm_apply (p 1)
    | n + 2 => omega

/-- First coordinate evaluation of `fiberPerm f p`. -/
@[simp, grind =]
theorem fiberPerm_apply_zero (f : α → Perm α) (p : Fin 2 → α) :
    fiberPerm f p 0 = p 0 := by
  rfl

/-- Second coordinate evaluation of `fiberPerm f p`. -/
@[simp, grind =]
theorem fiberPerm_apply_one (f : α → Perm α) (p : Fin 2 → α) :
    fiberPerm f p 1 = f (p 0) (p 1) := by
  rfl

/-- Exact rank-1 stability criterion for fiberwise permutations on `Fin 2 → α`:
`fiberPerm f` is stable of rank `1` if and only if the family `f : α → Perm α` satisfies
`f (f x y) = f y` for all `x, y : α` (i.e., `f` is constant along the `f x`-orbits). -/
theorem isStableOfRank_one_fiberPerm_iff (f : α → Perm α) :
    IsStableOfRank (fiberPerm f) 1 ↔ ∀ x y : α, f (f x y) = f y := by
  rw [isStableOfRank_one_iff_commute]
  have eval_lhs : ∀ x y z : α,
      ((fiberPerm f).tensor (1 : Perm (Fin 1 → α)) *
        (1 : Perm (Fin 1 → α)).tensor (fiberPerm f)) ![x, y, z] =
      ![x, f x y, f y z] := by
    intro x y z
    rw [Perm.mul_apply, one_tensor_vecThree]
    simp only [fiberPerm_apply_zero, fiberPerm_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [tensor_one_vecThree]
    simp only [fiberPerm_apply_zero, fiberPerm_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have eval_rhs : ∀ x y z : α,
      ((1 : Perm (Fin 1 → α)).tensor (fiberPerm f) *
        (fiberPerm f).tensor (1 : Perm (Fin 1 → α))) ![x, y, z] =
      ![x, f x y, f (f x y) z] := by
    intro x y z
    rw [Perm.mul_apply, tensor_one_vecThree]
    simp only [fiberPerm_apply_zero, fiberPerm_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [one_tensor_vecThree]
    simp only [fiberPerm_apply_zero, fiberPerm_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  constructor
  · intro hcomm x y
    ext z
    have hval := congrArg (fun σ : Perm (Fin 3 → α) ↦ σ ![x, y, z] 2) hcomm
    rw [eval_lhs, eval_rhs] at hval
    exact hval.symm
  · intro hf
    ext w ⟨i, hi⟩
    have hw : w = ![w 0, w 1, w 2] := by
      funext ⟨j, hj⟩
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 => omega
    rw [hw, eval_lhs, eval_rhs]
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => change f (w 1) (w 2) = f (f (w 0) (w 1)) (w 2); rw [hf]
    | n + 3 => omega

/-- Non-trivial positive example on `Fin 2 → Fin 2`: the constant-fiber permutation
`fiberPerm (fun _ ↦ Equiv.swap 0 1)` (which equals
`Equiv.swap ![0, 0] ![0, 1] * Equiv.swap ![1, 0] ![1, 1]`) is non-trivial and stable of rank `1`. -/
theorem isStableOfRank_one_constFiberSwap_fin_two :
    IsStableOfRank (fiberPerm (fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1)) 1 ∧
      fiberPerm (fun _ : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
  refine ⟨(isStableOfRank_one_fiberPerm_iff _).mpr fun _ _ ↦ rfl, fun h ↦ ?_⟩
  have hval := congrArg (fun σ : Perm (Fin 2 → Fin 2) ↦ σ ![0, 0] 1) h
  change Equiv.swap (0 : Fin 2) 1 0 = 0 at hval
  exact absurd hval (by decide)

end DegreeTwoRankOne

end Equiv.Perm
