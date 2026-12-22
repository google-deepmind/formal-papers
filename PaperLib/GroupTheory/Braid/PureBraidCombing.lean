module

public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Group

/-!
# Markov–Artin Pure Braid Generators and Chow's Coset Combing

Building on Artin's free-group representation (`PaperLib.GroupTheory.Braid.ArtinRepresentation`),
this module constructs the Markov–Artin pure braid generators and establishes Chow's coset rewriting
and pure braid combing surjectivity:

1. **Markov–Artin pure braid generators and conjugation equivariance**: the pure braid generators
   `pureBraidGen` ($A_{i,j}$) with purity, Artin exponent sum `2`, and strand-inclusion
   compatibility; the last-strand combing generators `pureLastGen` ($u_k = A_{k,n}^{-1}$) and
   combing homomorphism `pureLastHom` ($\psi_n : F_n \to B_{n+1}$); conjugation factorization
   `exists_conj_pureLastGen_succ`; and Artin conjugation equivariance
   `castSuccHom_mul_pureLastHom_mul_inv`.
2. **Mixed semidirect homomorphism and Chow's coset combing**: the mixed semidirect homomorphism
   `mixedBraidHom` ($\Psi_n : F_n \rtimes_{\rho_A} B_n \to B_{n+1}$), the strand-forgetful
   homomorphism `killLastHom` ($q_n : F_{n+1} \to F_n$) and intertwining identity
   `killLastHom_artinRep_mixedBraidHom`, Chow's coset transversal `chowTransversal` ($c_k$),
   Chow's coset rewriting theorem `exists_mixedBraidHom_mul_chowTransversal`, the range
   characterization `mem_range_mixedBraidHom_iff`, and pure braid combing surjectivity
   `pureSubgroup_le_range_mixedBraidHom`.

## Main declarations

- `TauCeti.BraidGroup.pureBraidGen`, `TauCeti.BraidGroup.pureLastGen`,
  `TauCeti.BraidGroup.pureLastHom`, `TauCeti.BraidGroup.artinRep_ascSweep_of_last`,
  `TauCeti.BraidGroup.pureLastGen_eq_conj_ascSweep`,
  `TauCeti.BraidGroup.castSuccHom_mul_pureLastHom_mul_inv`: Markov–Artin pure braid generators,
  last-strand combing homomorphism, explicit `ascSweep` conjugation factorization, and Artin
  conjugation equivariance.
- `TauCeti.BraidGroup.mixedBraidHom`, `TauCeti.BraidGroup.killLastHom`,
  `TauCeti.BraidGroup.killLastHom_artinRep_mixedBraidHom`, `TauCeti.BraidGroup.chowTransversal`,
  `TauCeti.BraidGroup.exists_mixedBraidHom_mul_chowTransversal`,
  `TauCeti.BraidGroup.mem_range_mixedBraidHom_iff`,
  `TauCeti.BraidGroup.pureSubgroup_le_range_mixedBraidHom`,
  `TauCeti.BraidGroup.exists_pureLastHom_mul_castSuccHom_of_mem_pureSubgroup`: mixed semidirect
  homomorphism, last-generator forgetful intertwining, and Chow's coset rewriting and pure braid
  combing surjectivity.

## References

* Paolo Bellingeri, John Guaschi, Stavroula Makri, *Unrestricted virtual braids and
  crystallographic braid groups*, arXiv:2202.13792 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.BraidGroup

/-! ### 1. Markov–Artin Pure Braid Generators and Conjugation Equivariance -/

section PureBraidGenerators

private lemma ascSweep_succ_left {n : ℕ} (i l : ℕ) (h : i + l < n - 1) :
    ascSweep n i (l + 1) = sigma ⟨i, by omega⟩ * ascSweep n (i + 1) l := by
  simpa only [Nat.add_comm 1 l, ascSweep_one, sigmaNat_eq_sigma (by omega : i < n - 1)] using
    ascSweep_add n i 1 l

private lemma castSuccHom_ascSweep (n i l : ℕ) (h : i + l ≤ n - 1) :
    castSuccHom n (ascSweep n i l) = ascSweep (n + 1) i l := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := ⟨by omega, by omega⟩
    simp
  | succ m =>
    rw [castSuccHom_succ]
    exact strandIncl_ascSweep (by omega)

private lemma artinRep_ascSweep_of_add {m : ℕ} (i l : ℕ) (h : i + l < m + 1) :
    artinRep (m + 1) (ascSweep (m + 1) i l) (FreeGroup.of ⟨i + l, h⟩) =
      FreeGroup.of ⟨i, by omega⟩ := by
  induction l with
  | zero => simp
  | succ t ih =>
    have ht : i + t < (m + 1) - 1 := by omega
    rw [ascSweep_succ, sigmaNat_eq_sigma ht, map_mul, MulAut.mul_apply]
    have hR : (⟨i + (t + 1), h⟩ : Fin (m + 1)) = strandSucc ⟨i + t, ht⟩ :=
      Fin.ext (by simp; omega)
    have hL : strand (n := m + 1) ⟨i + t, ht⟩ = ⟨i + t, by omega⟩ := Fin.ext (by simp)
    rw [hR, artinRep_sigma_strandSucc, hL, ih (by omega)]

/-- The Markov–Artin pure braid generator `A_{i,j}` in `BraidGroup n` (`i < j`), linking strands
`i` and `j` behind intermediate strands via positive full twist conjugation by `ascSweep`. -/
def pureBraidGen {n : ℕ} (i j : Fin n) (hij : i < j) : BraidGroup n :=
  ascSweep n i.val (j.val - 1 - i.val) * sigma ⟨j.val - 1, by omega⟩ ^ 2 *
    (ascSweep n i.val (j.val - 1 - i.val))⁻¹

/-- Defining formula for `pureBraidGen i j hij` in terms of `ascSweep` and `sigma`. -/
theorem pureBraidGen_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    pureBraidGen i j hij =
      ascSweep n i.val (j.val - 1 - i.val) * sigma ⟨j.val - 1, by omega⟩ ^ 2 *
        (ascSweep n i.val (j.val - 1 - i.val))⁻¹ := (rfl)

/-- For adjacent strands `i + 1 = j`, `pureBraidGen i j hij` equals `sigma i ^ 2`. -/
theorem pureBraidGen_of_succ {n : ℕ} {i j : Fin n} (hij : i < j) (hadj : i.val + 1 = j.val) :
    pureBraidGen i j hij = sigma ⟨i.val, by omega⟩ ^ 2 := by
  have h0 : j.val - 1 - i.val = 0 := by omega
  have hj : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) = ⟨i.val, by omega⟩ := Fin.ext (by simp; omega)
  simp [pureBraidGen_def, h0, hj]

/-- Left-conjugation recurrence for non-adjacent Markov–Artin pure braid generators (`i + 1 < j`):
`A_{i,j} = σ_i * A_{i+1,j} * σ_i⁻¹`. -/
theorem pureBraidGen_step_left {n : ℕ} {i j : Fin n} (hij : i.val + 1 < j.val) :
    pureBraidGen i j (by omega) =
      sigma ⟨i.val, by have := j.isLt; omega⟩ *
        pureBraidGen ⟨i.val + 1, by have := j.isLt; omega⟩ j (Fin.mk_lt_mk.mpr hij) *
        (sigma ⟨i.val, by have := j.isLt; omega⟩)⁻¹ := by
  have hl : j.val - 1 - i.val = (j.val - 1 - (i.val + 1)) + 1 := by omega
  rw [pureBraidGen_def, hl,
    ascSweep_succ_left i.val (j.val - 1 - (i.val + 1)) (by have := j.isLt; omega),
    pureBraidGen_def]
  dsimp only
  group

/-- Every Markov–Artin generator `pureBraidGen i j hij` belongs to `pureSubgroup n`. -/
theorem pureBraidGen_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    pureBraidGen i j hij ∈ pureSubgroup n :=
  (inferInstance : (pureSubgroup n).Normal).conj_mem _ (sigma_sq_mem_pureSubgroup _) _

/-- Every Markov–Artin generator `pureBraidGen i j hij` has Artin exponent sum `2`. -/
theorem exponentSum_pureBraidGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    ArtinGroup.exponentSum _ (pureBraidGen i j hij) = Multiplicative.ofAdd 2 := by
  rw [pureBraidGen_def, map_mul, map_mul, map_inv, map_pow, exponentSum_sigma,
    mul_comm (ArtinGroup.exponentSum _ _) _, mul_inv_cancel_right, ← ofAdd_nsmul, nsmul_eq_mul]
  rfl

/-- Uniform strand inclusion maps `pureBraidGen i j hij` to `pureBraidGen i.castSucc j.castSucc`. -/
theorem castSuccHom_pureBraidGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    castSuccHom n (pureBraidGen i j hij) =
      pureBraidGen i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) := by
  have hle : i.val + (j.val - 1 - i.val) ≤ n - 1 := by have := j.isLt; omega
  simp only [pureBraidGen_def, Fin.val_castSucc, map_mul, map_inv, map_pow,
    castSuccHom_ascSweep n i.val _ hle, castSuccHom_sigma]

/-- `strandIncl` maps `pureBraidGen i j hij` to `pureBraidGen i.castSucc j.castSucc`. -/
theorem strandIncl_pureBraidGen {n : ℕ} (i j : Fin (n + 1)) (hij : i < j) :
    strandIncl (pureBraidGen i j hij) =
      pureBraidGen i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) := by
  rw [← castSuccHom_succ, castSuccHom_pureBraidGen]

/-- The `k`-th last-strand combing generator `u_k = A_{k,n}⁻¹` in `BraidGroup (n + 1)`. -/
def pureLastGen {n : ℕ} (k : Fin n) : BraidGroup (n + 1) :=
  (pureBraidGen k.castSucc (Fin.last n) k.isLt)⁻¹

/-- Defining formula `pureLastGen k = (pureBraidGen k.castSucc (Fin.last n) k.isLt)⁻¹`. -/
theorem pureLastGen_def {n : ℕ} (k : Fin n) :
    pureLastGen k = (pureBraidGen k.castSucc (Fin.last n) k.isLt)⁻¹ := (rfl)

/-- Every last-strand combing generator `pureLastGen k` belongs to `pureSubgroup (n + 1)`. -/
theorem pureLastGen_mem_pureSubgroup {n : ℕ} (k : Fin n) :
    pureLastGen k ∈ pureSubgroup (n + 1) := by
  rw [pureLastGen_def]; exact Subgroup.inv_mem _ (pureBraidGen_mem_pureSubgroup _ _ _)

/-- The last-strand pure braid combing homomorphism `FreeGroup (Fin n) →* BraidGroup (n + 1)`
sending each free generator `of k` to `pureLastGen k`. -/
def pureLastHom (n : ℕ) : FreeGroup (Fin n) →* BraidGroup (n + 1) :=
  FreeGroup.lift pureLastGen

/-- Defining formula `pureLastHom n = FreeGroup.lift pureLastGen`. -/
theorem pureLastHom_def (n : ℕ) : pureLastHom n = FreeGroup.lift pureLastGen := (rfl)

/-- `pureLastHom n` sends `of k` to `pureLastGen k`. -/
@[simp, grind =]
theorem pureLastHom_of {n : ℕ} (k : Fin n) :
    pureLastHom n (FreeGroup.of k) = pureLastGen k := by
  rw [pureLastHom_def, FreeGroup.lift_apply_of]

/-- Every element in the image of `pureLastHom n` is a pure braid in `BraidGroup (n + 1)`. -/
theorem pureLastHom_mem_pureSubgroup {n : ℕ} (u : FreeGroup (Fin n)) :
    pureLastHom n u ∈ pureSubgroup (n + 1) := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of k => rw [pureLastHom_of]; exact pureLastGen_mem_pureSubgroup k
  | inv_of _ hk => rw [map_inv]; exact Subgroup.inv_mem _ hk
  | mul x y ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy

/-- Under `artinRep (m + 1)`, the ascending sweep `ascSweep (m + 1) k.val (m - k.val)` sends the top
basis generator `FreeGroup.of (Fin.last m)` to `FreeGroup.of k`. -/
@[simp, grind =]
theorem artinRep_ascSweep_of_last {m : ℕ} (k : Fin (m + 1)) :
    artinRep (m + 1) (ascSweep (m + 1) k.val (m - k.val)) (FreeGroup.of (Fin.last m)) =
      FreeGroup.of k := by
  have hm : k.val + (m - k.val) = m := by have := k.isLt; omega
  have hlast : Fin.last m = ⟨k.val + (m - k.val), by omega⟩ := Fin.ext hm.symm
  rw [hlast, artinRep_ascSweep_of_add]

/-- Explicit conjugation factorization of `pureLastGen k` in `BraidGroup (m + 2)` via
`ascSweep (m + 1) k.val (m - k.val)`. -/
theorem pureLastGen_eq_conj_ascSweep {m : ℕ} (k : Fin (m + 1)) :
    pureLastGen k =
      castSuccHom (m + 1) (ascSweep (m + 1) k.val (m - k.val)) *
        ((sigma ⟨m, Nat.lt_succ_self m⟩)⁻¹ ^ 2) *
        (castSuccHom (m + 1) (ascSweep (m + 1) k.val (m - k.val)))⁻¹ := by
  have hle : k.val + (m - k.val) ≤ (m + 1) - 1 := by have := k.isLt; omega
  rw [castSuccHom_ascSweep (m + 1) k.val (m - k.val) hle, pureLastGen_def, pureBraidGen_def]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hsub : m + 1 - 1 - k.val = m - k.val := by omega
  have hidx : (⟨m + 1 - 1, by omega⟩ : Fin ((m + 2) - 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
    Fin.ext (by simp)
  rw [hsub, hidx]; group

/-- Conjugation factorization of `pureLastGen k` on `m + 2` strands: there exists `gk` in
`BraidGroup (m + 1)` mapping `of (Fin.last m)` to `of k` under `artinRep (m + 1)` and conjugating
`(sigma m)⁻¹ ^ 2` to `pureLastGen k`. -/
theorem exists_conj_pureLastGen_succ {m : ℕ} (k : Fin (m + 1)) :
    ∃ gk : BraidGroup (m + 1),
      artinRep (m + 1) gk (FreeGroup.of (Fin.last m)) = FreeGroup.of k ∧
        pureLastGen k =
          castSuccHom (m + 1) gk * ((sigma ⟨m, Nat.lt_succ_self m⟩)⁻¹ ^ 2) *
            (castSuccHom (m + 1) gk)⁻¹ :=
  ⟨ascSweep (m + 1) k.val (m - k.val), artinRep_ascSweep_of_last k, pureLastGen_eq_conj_ascSweep k⟩

private def halfTwistLast {n : ℕ} (k : Fin n) : BraidGroup (n + 1) :=
  ascSweep (n + 1) k.val (n - 1 - k.val) * sigma ⟨n - 1, by have := k.isLt; omega⟩ *
    (ascSweep (n + 1) k.val (n - 1 - k.val))⁻¹

private lemma halfTwistLast_inv_sq {n : ℕ} (k : Fin n) :
    (halfTwistLast k)⁻¹ ^ 2 = pureLastGen k := by
  rw [halfTwistLast, pureLastGen_def, pureBraidGen_def]
  simp only [Fin.val_castSucc, Fin.val_last, sq]; group

private lemma halfTwistLast_of_eq_pred {n : ℕ} {k : Fin n} (hk : k.val = n - 1) :
    halfTwistLast k = sigma ⟨n - 1, by have := k.isLt; omega⟩ := by
  have h0 : n - 1 - k.val = 0 := by omega
  simp [halfTwistLast, h0]

private lemma halfTwistLast_step {n : ℕ} {k : Fin n} (hk : k.val + 1 < n) :
    halfTwistLast k =
      sigma ⟨k.val, by omega⟩ * halfTwistLast ⟨k.val + 1, hk⟩ * (sigma ⟨k.val, by omega⟩)⁻¹ := by
  have hl : n - 1 - k.val = (n - 1 - (k.val + 1)) + 1 := by omega
  rw [halfTwistLast, hl, ascSweep_succ_left k.val (n - 1 - (k.val + 1)) (by omega), halfTwistLast]
  group

private lemma sigma_comm_ascSweep_of_add_two_le {n : ℕ} (r : Fin (n - 1)) (i l : ℕ)
    (hr : r.val + 2 ≤ i) :
    sigma r * ascSweep n i l = ascSweep n i l * sigma r := by
  induction l with
  | zero => simp
  | succ t ih =>
    rw [ascSweep_succ, ← sigmaNat_eq_sigma r.isLt, ← mul_assoc, sigmaNat_eq_sigma r.isLt, ih,
      mul_assoc, ← sigmaNat_eq_sigma r.isLt, sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)),
      mul_assoc]

private lemma sigma_comm_halfTwistLast_of_gt {n : ℕ} (r : Fin (n - 1)) (k : Fin n)
    (hkr : r.val + 2 ≤ k.val) :
    sigma ⟨r.val, by omega⟩ * halfTwistLast k = halfTwistLast k * sigma ⟨r.val, by omega⟩ := by
  set r' : Fin ((n + 1) - 1) := ⟨r.val, by omega⟩
  have h1 : Commute (sigma r') (ascSweep (n + 1) k.val (n - 1 - k.val)) :=
    sigma_comm_ascSweep_of_add_two_le r' k.val _ (by simp [r']; omega)
  have h2 : Commute (sigma r') (sigma ⟨n - 1, by have := k.isLt; omega⟩) :=
    sigma_mul_sigma_comm (Or.inl (by simp [r']; have := k.isLt; omega))
  exact (h1.mul_right h2).mul_right h1.inv_right

private lemma braid_conj_helper {G : Type*} [Group G] {a b c : G}
    (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c) (hac : a * c = c * a) :
    a * (b * c * b⁻¹) * a = (b * c * b⁻¹) * a * (b * c * b⁻¹) := by
  have hy : b * c * b⁻¹ = c⁻¹ * b * c := by
    apply mul_left_cancel (a := c)
    calc c * (b * c * b⁻¹) = (c * b * c) * b⁻¹ := by group
      _ = (b * c * b) * b⁻¹ := by rw [← hbc]
      _ = c * (c⁻¹ * b * c) := by group
  have hca : c * a * c⁻¹ = a := by
    calc c * a * c⁻¹ = (c * a) * c⁻¹ := by group
      _ = (a * c) * c⁻¹ := by rw [← hac]
      _ = a := by group
  have hca' : a * c⁻¹ = c⁻¹ * a := by
    apply mul_left_cancel (a := c)
    calc c * (a * c⁻¹) = (c * a) * c⁻¹ := by group
      _ = (a * c) * c⁻¹ := by rw [← hac]
      _ = c * (c⁻¹ * a) := by group
  rw [hy]
  calc a * (c⁻¹ * b * c) * a = (a * c⁻¹) * b * (c * a) := by group
    _ = (c⁻¹ * a) * b * (a * c) := by rw [hca', ← hac]
    _ = c⁻¹ * (a * b * a) * c := by group
    _ = c⁻¹ * (b * a * b) * c := by rw [hab]
    _ = c⁻¹ * b * a * b * c := by group
    _ = c⁻¹ * b * (c * a * c⁻¹) * b * c := by rw [hca]
    _ = (c⁻¹ * b * c) * a * (c⁻¹ * b * c) := by group

private lemma sigma_braid_halfTwistLast_succ {n : ℕ} :
    ∀ (d : ℕ) (r : Fin (n - 1)), n - 2 - r.val = d →
      sigma ⟨r.val, by omega⟩ * halfTwistLast (strandSucc r) * sigma ⟨r.val, by omega⟩ =
        halfTwistLast (strandSucc r) * sigma ⟨r.val, by omega⟩ * halfTwistLast (strandSucc r)
  | 0, r, hd => by
    have hr : (strandSucc r).val = n - 1 := by simp; have := r.isLt; omega
    rw [halfTwistLast_of_eq_pred hr]
    exact sigma_braid (Or.inl (by simp; have := r.isLt; omega))
  | d + 1, r, hd => by
    have hr2 : r.val + 2 < n := by have := r.isLt; omega
    have hstep : halfTwistLast (strandSucc r) =
        sigma ⟨r.val + 1, by omega⟩ * halfTwistLast ⟨r.val + 2, hr2⟩ *
          (sigma ⟨r.val + 1, by omega⟩)⁻¹ := by
      simpa using halfTwistLast_step (k := strandSucc r) (by simp; omega)
    set r1 : Fin (n - 1) := ⟨r.val + 1, by omega⟩
    have hy2 : (⟨r.val + 2, hr2⟩ : Fin n) = strandSucc r1 := Fin.ext (by simp [r1])
    rw [hstep, hy2]
    refine braid_conj_helper
      (sigma_braid (Or.inl (by simp)))
      (sigma_braid_halfTwistLast_succ d r1 (by simp [r1]; omega))
      (sigma_comm_halfTwistLast_of_gt r (strandSucc r1) (by simp [r1]))

private lemma sigma_comm_halfTwistLast_of_lt {n : ℕ} :
    ∀ (d : ℕ) (r : Fin (n - 1)) (k : Fin n), k.val < r.val → r.val - k.val = d →
      sigma ⟨r.val, by omega⟩ * halfTwistLast k = halfTwistLast k * sigma ⟨r.val, by omega⟩
  | 0, r, k, hkr, hd => absurd hd (by omega)
  | 1, r, k, hkr, hd => by
    have hrk : r.val = k.val + 1 := by omega
    have hk2 : k.val + 2 < n := by have := r.isLt; omega
    have h1 := halfTwistLast_step (k := k) (by omega)
    have h2 := halfTwistLast_step (k := ⟨k.val + 1, by omega⟩) hk2
    rw [h1, h2]
    set a : BraidGroup (n + 1) := sigma ⟨k.val, by omega⟩
    set b : BraidGroup (n + 1) := sigma ⟨k.val + 1, by omega⟩
    set c : BraidGroup (n + 1) := halfTwistLast ⟨k.val + 2, hk2⟩
    have hb : (sigma ⟨r.val, by omega⟩ : BraidGroup (n + 1)) = b :=
      congrArg sigma (Fin.ext (by simp; omega))
    have hab : a * b * a = b * a * b := sigma_braid (Or.inl (by simp))
    have hac : a * c = c * a :=
      sigma_comm_halfTwistLast_of_gt ⟨k.val, by omega⟩ ⟨k.val + 2, hk2⟩ (by simp)
    rw [hb]
    apply mul_right_cancel (b := b⁻¹)
    calc b * (a * (b * c * b⁻¹) * a⁻¹) * b⁻¹
        = (b * a * b) * c * (b * a * b)⁻¹ := by group
      _ = (a * b * a) * c * (a * b * a)⁻¹ := by rw [hab]
      _ = a * b * (a * c) * a⁻¹ * b⁻¹ * a⁻¹ := by group
      _ = a * b * (c * a) * a⁻¹ * b⁻¹ * a⁻¹ := by rw [hac]
      _ = a * (b * c * b⁻¹) * a⁻¹ * b * b⁻¹ := by group
  | d + 2, r, k, hkr, hd => by
    have hk1 : k.val + 1 < n := by have := r.isLt; omega
    rw [halfTwistLast_step hk1]
    set r' : Fin ((n + 1) - 1) := ⟨r.val, by omega⟩
    have hc1 : Commute (sigma r') (sigma ⟨k.val, by omega⟩) :=
      sigma_mul_sigma_comm (Or.inr (by simp [r']; omega))
    have hc2 : Commute (sigma r') (halfTwistLast ⟨k.val + 1, hk1⟩) :=
      sigma_comm_halfTwistLast_of_lt (d + 1) r ⟨k.val + 1, hk1⟩ (by simp; omega) (by simp; omega)
    exact (hc1.mul_right hc2).mul_right hc1.inv_right

private lemma conj_inv_sq_of_braid {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * ((a * b * a⁻¹)⁻¹ ^ 2) * a⁻¹ =
      ((a * b * a⁻¹)⁻¹ ^ 2) * (b⁻¹ ^ 2) * ((a * b * a⁻¹)⁻¹ ^ 2)⁻¹ := by
  have h1 : a * (b * b) * a * (b * b) = (a * b) * (b * a * b) * b := by simp only [mul_assoc]
  have h2 : (a * b) * (a * b * a) * b = (a * b * a) * (b * a * b) := by simp only [mul_assoc]
  have h3 : (b * a * b) * (a * b * a) = b * (a * b * a) * b * a := by simp only [mul_assoc]
  have h4 : b * (b * a * b) * b * a = (b * b) * (a * (b * b) * a) := by simp only [mul_assoc]
  have hcomm : Commute (a * (b * b) * a) (b * b) := by
    rw [commute_iff_eq]
    calc a * (b * b) * a * (b * b) = (a * b) * (b * a * b) * b := h1
      _ = (a * b) * (a * b * a) * b := by rw [← h]
      _ = (a * b * a) * (b * a * b) := h2
      _ = (b * a * b) * (a * b * a) := by rw [h]
      _ = b * (a * b * a) * b * a := h3
      _ = b * (b * a * b) * b * a := by rw [h]
      _ = (b * b) * (a * (b * b) * a) := h4
  have hc : (b⁻¹ * b⁻¹) * (a⁻¹ * b⁻¹ * b⁻¹ * a⁻¹) = (a⁻¹ * b⁻¹ * b⁻¹ * a⁻¹) * (b⁻¹ * b⁻¹) := by
    have hc0 := hcomm.symm.inv_left.inv_right.eq
    simpa only [mul_inv_rev, mul_assoc] using hc0
  simp only [sq]
  calc a * ((a * b * a⁻¹)⁻¹ * (a * b * a⁻¹)⁻¹) * a⁻¹
      = (a * a) * ((b⁻¹ * b⁻¹) * (a⁻¹ * b⁻¹ * b⁻¹ * a⁻¹)) * (a * (b * b) * a⁻¹) := by group
    _ = (a * a) * ((a⁻¹ * b⁻¹ * b⁻¹ * a⁻¹) * (b⁻¹ * b⁻¹)) * (a * (b * b) * a⁻¹) := by rw [hc]
    _ = ((a * b * a⁻¹)⁻¹ * (a * b * a⁻¹)⁻¹) * (b⁻¹ * b⁻¹) *
          ((a * b * a⁻¹)⁻¹ * (a * b * a⁻¹)⁻¹)⁻¹ := by simp only [mul_inv_rev, inv_inv]; group

private lemma castSuccHom_sigma_conj_pureLastGen {n : ℕ} (r : Fin (n - 1)) (k : Fin n) :
    castSuccHom n (sigma r) * pureLastGen k * (castSuccHom n (sigma r))⁻¹ =
      pureLastHom n (artinRep n (sigma r) (FreeGroup.of k)) := by
  rw [castSuccHom_sigma, ← halfTwistLast_inv_sq k]
  set s : BraidGroup (n + 1) := sigma ⟨r.val, by omega⟩
  have hstep : halfTwistLast (strand r) = s * halfTwistLast (strandSucc r) * s⁻¹ := by
    have h1 := halfTwistLast_step (k := strand r) (by simp; have := r.isLt; omega)
    have hidx1 : (⟨(strand r).val, by omega⟩ : Fin ((n + 1) - 1)) = ⟨r.val, by omega⟩ :=
      Fin.ext (val_strand r)
    have hidx2 : (⟨(strand r).val + 1, by simp; have := r.isLt; omega⟩ : Fin n) = strandSucc r :=
      Fin.ext (by simp)
    rw [hidx1, hidx2] at h1
    exact h1
  by_cases hk1 : k = strand r
  · subst hk1
    rw [artinRep_sigma_strand, map_mul, map_mul, map_inv, pureLastHom_of, pureLastHom_of,
      ← halfTwistLast_inv_sq (strand r), ← halfTwistLast_inv_sq (strandSucc r), hstep]
    exact conj_inv_sq_of_braid (sigma_braid_halfTwistLast_succ (n - 2 - r.val) r rfl)
  · by_cases hk2 : k = strandSucc r
    · subst hk2
      rw [artinRep_sigma_strandSucc, pureLastHom_of, ← halfTwistLast_inv_sq (strand r), hstep]
      simp only [sq]
      group
    · rw [artinRep_sigma_of_ne r hk1 hk2, pureLastHom_of, ← halfTwistLast_inv_sq k]
      have hne1 : k.val ≠ r.val := fun h ↦ hk1 (Fin.ext (h.trans (val_strand r).symm))
      have hne2 : k.val ≠ r.val + 1 := fun h ↦ hk2 (Fin.ext (h.trans (val_strandSucc r).symm))
      have hcomm : Commute s (halfTwistLast k) := by
        by_cases hlt : k.val < r.val
        · exact sigma_comm_halfTwistLast_of_lt (r.val - k.val) r k hlt rfl
        · exact sigma_comm_halfTwistLast_of_gt r k (by omega)
      have hcomm2 : s * (halfTwistLast k)⁻¹ ^ 2 = (halfTwistLast k)⁻¹ ^ 2 * s :=
        (hcomm.inv_right.pow_right 2).eq
      rw [hcomm2, mul_inv_cancel_right]

/-- Conjugation equivariance of `pureLastHom`: conjugating `pureLastHom n u` by `castSuccHom n b`
in `BraidGroup (n + 1)` applies `artinRep n b` to `u`. -/
theorem castSuccHom_mul_pureLastHom_mul_inv (n : ℕ) (b : BraidGroup n) (u : FreeGroup (Fin n)) :
    castSuccHom n b * pureLastHom n u * (castSuccHom n b)⁻¹ = pureLastHom n (artinRep n b u) := by
  induction b using sigma_induction_on generalizing u with
  | sigma r =>
    let lhsHom : FreeGroup (Fin n) →* BraidGroup (n + 1) :=
      (MulAut.conj (castSuccHom n (sigma r))).toMonoidHom.comp (pureLastHom n)
    let rhsHom : FreeGroup (Fin n) →* BraidGroup (n + 1) :=
      (pureLastHom n).comp (artinRep n (sigma r)).toMonoidHom
    suffices lhsHom = rhsHom from DFunLike.congr_fun this u
    ext k
    simpa [lhsHom, rhsHom, MulAut.conj_apply] using castSuccHom_sigma_conj_pureLastGen r k
  | one => simp
  | mul x y ihx ihy =>
    calc castSuccHom n (x * y) * pureLastHom n u * (castSuccHom n (x * y))⁻¹
        = castSuccHom n x * (castSuccHom n y * pureLastHom n u * (castSuccHom n y)⁻¹) *
            (castSuccHom n x)⁻¹ := by simp only [map_mul]; group
      _ = pureLastHom n (artinRep n (x * y) u) := by
          rw [ihy, ihx, map_mul, MulAut.mul_apply]
  | inv x ihx =>
    have h := ihx ((artinRep n x)⁻¹ u)
    have h' : pureLastHom n u =
        castSuccHom n x * pureLastHom n ((artinRep n x)⁻¹ u) * (castSuccHom n x)⁻¹ := by
      rw [h, ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
    calc castSuccHom n x⁻¹ * pureLastHom n u * (castSuccHom n x⁻¹)⁻¹
        = (castSuccHom n x)⁻¹ *
            (castSuccHom n x * pureLastHom n ((artinRep n x)⁻¹ u) * (castSuccHom n x)⁻¹) *
            castSuccHom n x := by nth_rw 1 [h']; simp only [map_inv]; group
      _ = pureLastHom n (artinRep n x⁻¹ u) := by rw [map_inv]; group

/-- Conjugation equivariance of `pureLastHom` along `strandIncl`. -/
theorem strandIncl_mul_pureLastHom_mul_inv {n : ℕ} (b : BraidGroup (n + 1))
    (u : FreeGroup (Fin (n + 1))) :
    strandIncl b * pureLastHom (n + 1) u * (strandIncl b)⁻¹ =
      pureLastHom (n + 1) (artinRep (n + 1) b u) := by
  rw [← castSuccHom_succ, castSuccHom_mul_pureLastHom_mul_inv]

end PureBraidGenerators


/-! ### 2. Mixed Semidirect Homomorphism and Chow's Coset Combing -/

section ChowCombing

/-- The mixed semidirect homomorphism
`FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n →* BraidGroup (n + 1)` gluing the last-strand pure
braid homomorphism `pureLastHom n` and the uniform strand inclusion `castSuccHom n` via conjugation
equivariance `castSuccHom_mul_pureLastHom_mul_inv`. -/
def mixedBraidHom (n : ℕ) :
    FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n →* BraidGroup (n + 1) :=
  SemidirectProduct.lift (pureLastHom n) (castSuccHom n) fun b ↦ by
    ext k
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact (castSuccHom_mul_pureLastHom_mul_inv n b (FreeGroup.of k)).symm

/-- Defining formula for `mixedBraidHom` via `SemidirectProduct.lift`. -/
theorem mixedBraidHom_def (n : ℕ) :
    mixedBraidHom n =
      SemidirectProduct.lift (pureLastHom n) (castSuccHom n) fun b ↦ by
        ext k
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact (castSuccHom_mul_pureLastHom_mul_inv n b (FreeGroup.of k)).symm :=
  (rfl)

/-- Evaluating `mixedBraidHom n` on a semidirect pair `⟨u, b⟩` multiplies `pureLastHom n u` and
`castSuccHom n b`. -/
@[grind =]
theorem mixedBraidHom_mk {n : ℕ} (u : FreeGroup (Fin n)) (b : BraidGroup n) :
    mixedBraidHom n ⟨u, b⟩ = pureLastHom n u * castSuccHom n b :=
  (rfl)

/-- Evaluating `mixedBraidHom n` on the left factor `SemidirectProduct.inl u` recovers
`pureLastHom n u`. -/
@[simp, grind =]
lemma mixedBraidHom_inl {n : ℕ} (u : FreeGroup (Fin n)) :
    mixedBraidHom n (SemidirectProduct.inl u) = pureLastHom n u :=
  SemidirectProduct.lift_inl _ _ _ u

/-- Evaluating `mixedBraidHom n` on the right factor `SemidirectProduct.inr b` recovers
`castSuccHom n b`. -/
@[simp, grind =]
lemma mixedBraidHom_inr {n : ℕ} (b : BraidGroup n) :
    mixedBraidHom n (SemidirectProduct.inr b) = castSuccHom n b :=
  SemidirectProduct.lift_inr _ _ _ b

/-- Under `mixedBraidHom n`, the underlying permutation acts on old strands via the right factor
`x.right`. -/
@[simp, grind =]
theorem permHom_mixedBraidHom_castSucc {n : ℕ}
    (x : FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n) (i : Fin n) :
    permHom (n + 1) (mixedBraidHom n x) i.castSucc = (permHom n x.right i).castSucc := by
  have hx : x = ⟨x.left, x.right⟩ := rfl
  rw [hx, mixedBraidHom_mk, map_mul, Equiv.Perm.mul_apply, permHom_castSuccHom_castSucc,
    mem_pureSubgroup.mp (pureLastHom_mem_pureSubgroup x.left), Equiv.Perm.one_apply]

/-- Every element in the image of `mixedBraidHom n` fixes the top strand `Fin.last n` under
`permHom (n + 1)`. -/
@[simp, grind =]
theorem permHom_mixedBraidHom_last (n : ℕ)
    (x : FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n) :
    permHom (n + 1) (mixedBraidHom n x) (Fin.last n) = Fin.last n := by
  have hx : x = ⟨x.left, x.right⟩ := rfl
  rw [hx, mixedBraidHom_mk, map_mul, Equiv.Perm.mul_apply, permHom_castSuccHom_last,
    mem_pureSubgroup.mp (pureLastHom_mem_pureSubgroup x.left), Equiv.Perm.one_apply]

/-- An element `mixedBraidHom n x` is a pure braid in `BraidGroup (n + 1)` if and only if its right
factor `x.right` is a pure braid in `BraidGroup n`. -/
@[grind =]
theorem mixedBraidHom_mem_pureSubgroup_iff {n : ℕ}
    (x : FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n) :
    mixedBraidHom n x ∈ pureSubgroup (n + 1) ↔ x.right ∈ pureSubgroup n := by
  have hx : x = ⟨x.left, x.right⟩ := rfl
  rw [hx, mixedBraidHom_mk,
    Subgroup.mul_mem_cancel_left (pureSubgroup (n + 1)) (pureLastHom_mem_pureSubgroup x.left),
    mem_pureSubgroup_castSuccHom_iff]

/-- The strand-forgetful homomorphism `FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n)` sending each
generator `of k.castSucc` to `of k` and killing the last generator `of (Fin.last n)`. -/
def killLastHom (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

/-- Defining formula for `killLastHom` via `FreeGroup.lift`. -/
theorem killLastHom_def (n : ℕ) :
    killLastHom n = FreeGroup.lift (Fin.lastCases 1 FreeGroup.of) :=
  (rfl)

/-- `killLastHom n` sends each preserved free generator `FreeGroup.of k.castSucc` to
`FreeGroup.of k`. -/
@[simp, grind =]
lemma killLastHom_of_castSucc {n : ℕ} (k : Fin n) :
    killLastHom n (FreeGroup.of k.castSucc) = FreeGroup.of k := by
  rw [killLastHom_def, FreeGroup.lift_apply_of, Fin.lastCases_castSucc]

/-- `killLastHom n` sends the last free generator `FreeGroup.of (Fin.last n)` to `1`. -/
@[simp, grind =]
lemma killLastHom_of_last (n : ℕ) :
    killLastHom n (FreeGroup.of (Fin.last n)) = 1 := by
  rw [killLastHom_def, FreeGroup.lift_apply_of, Fin.lastCases_last]

/-- `killLastHom n` is a left inverse to `FreeGroup.map Fin.castSucc`. -/
@[simp, grind =]
theorem killLastHom_map_castSucc (n : ℕ) (w : FreeGroup (Fin n)) :
    killLastHom n (FreeGroup.map Fin.castSucc w) = w := by
  suffices (killLastHom n).comp (FreeGroup.map Fin.castSucc) = MonoidHom.id _ from
    DFunLike.congr_fun this w
  ext k
  simp

private lemma killLastHom_artinRep_castSuccHom (n : ℕ) (b : BraidGroup n)
    (z : FreeGroup (Fin (n + 1))) :
    killLastHom n (artinRep (n + 1) (castSuccHom n b) z) =
      artinRep n b (killLastHom n z) := by
  suffices (killLastHom n).comp (artinRep (n + 1) (castSuccHom n b)).toMonoidHom =
      (artinRep n b).toMonoidHom.comp (killLastHom n) from
    DFunLike.congr_fun this z
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, killLastHom_of_castSucc]
    rw [← FreeGroup.map.of, artinRep_castSuccHom_map_castSucc, killLastHom_map_castSucc]

/-- The last-strand combing braids `pureLastHom n u` act trivially after projecting by
`killLastHom n`. -/
@[simp, grind =]
theorem killLastHom_artinRep_pureLastHom (n : ℕ) (u : FreeGroup (Fin n))
    (z : FreeGroup (Fin (n + 1))) :
    killLastHom n (artinRep (n + 1) (pureLastHom n u) z) = killLastHom n z := by
  cases n with
  | zero =>
    exact Subsingleton.elim _ _
  | succ m =>
    have htop_sq : ∀ w : FreeGroup (Fin (m + 2)),
        killLastHom (m + 1) (artinRep (m + 2) ((sigma ⟨m, Nat.lt_succ_self m⟩)⁻¹ ^ 2) w) =
          killLastHom (m + 1) w := by
      intro w
      suffices (killLastHom (m + 1)).comp
          (artinRep (m + 2) ((sigma ⟨m, Nat.lt_succ_self m⟩)⁻¹ ^ 2)).toMonoidHom =
          killLastHom (m + 1) from
        DFunLike.congr_fun this w
      ext j
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, sq, map_mul, MulAut.mul_apply]
      set s_top : Fin ((m + 2) - 1) := ⟨m, Nat.lt_succ_self m⟩
      have hL : (Fin.last m).castSucc = strand s_top := Fin.ext (by simp [s_top])
      have hR : Fin.last (m + 1) = strandSucc s_top := Fin.ext (by simp [s_top])
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [hR, artinRep_inv_sigma_strandSucc]
        simp only [MulEquiv.map_mul, MulEquiv.map_inv]
        rw [artinRep_inv_sigma_strandSucc, artinRep_inv_sigma_strand, ← hL, ← hR]
        simp
      · by_cases hi : i = Fin.last m
        · subst hi
          rw [hL, artinRep_inv_sigma_strand, artinRep_inv_sigma_strandSucc, ← hL, ← hR]
          simp
        · have h1 : i.castSucc ≠ strand s_top := by
            intro h
            exact hi (Fin.ext (by have hv := congrArg Fin.val h; simpa [s_top] using hv))
          have h2 : i.castSucc ≠ strandSucc s_top := by
            intro h
            have hv := congrArg Fin.val h
            simp [s_top] at hv
            have := i.isLt
            omega
          rw [artinRep_inv_sigma_of_ne s_top h1 h2, artinRep_inv_sigma_of_ne s_top h1 h2]
    induction u using FreeGroup.induction_on generalizing z with
    | one => simp
    | of k =>
      obtain ⟨gk, _, hck⟩ := exists_conj_pureLastGen_succ k
      rw [pureLastHom_of, hck, ← map_inv (castSuccHom (m + 1)), map_mul, map_mul,
        MulAut.mul_apply, MulAut.mul_apply, killLastHom_artinRep_castSuccHom, htop_sq,
        killLastHom_artinRep_castSuccHom, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, MulAut.one_apply]
    | inv_of k hk =>
      rw [map_inv, map_inv, MulAut.inv_def]
      simpa using (hk ((artinRep (m + 2) (pureLastHom (m + 1) (FreeGroup.of k))).symm z)).symm
    | mul u₁ u₂ ih₁ ih₂ =>
      rw [map_mul, map_mul, MulAut.mul_apply, ih₁, ih₂]

/-- The strand-forgetful homomorphism `killLastHom n` intertwines the Artin action of
`mixedBraidHom n x` on `FreeGroup (Fin (n + 1))` with the Artin action of `x.right` on
`FreeGroup (Fin n)`. -/
theorem killLastHom_artinRep_mixedBraidHom (n : ℕ)
    (x : FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n) (z : FreeGroup (Fin (n + 1))) :
    killLastHom n (artinRep (n + 1) (mixedBraidHom n x) z) =
      artinRep n x.right (killLastHom n z) := by
  have hx : x = ⟨x.left, x.right⟩ := rfl
  rw [hx, mixedBraidHom_mk, map_mul, MulAut.mul_apply, killLastHom_artinRep_pureLastHom,
    killLastHom_artinRep_castSuccHom]

private lemma descSweep_succ_left {n : ℕ} (i l : ℕ) (h : i + l < n - 1) :
    descSweep n i (l + 1) = descSweep n (i + 1) l * sigma ⟨i, by omega⟩ := by
  simpa only [Nat.add_comm 1 l, descSweep_one, sigmaNat_eq_sigma (by omega : i < n - 1)] using
    descSweep_add n i 1 l

/-- Chow's coset transversal `c_k = sigma (n - 1) * sigma (n - 2) * ⋯ * sigma k` in
`BraidGroup (n + 1)` (`k : Fin (n + 1)`), defined as `descSweep (n + 1) k.val (n - k.val)`. -/
def chowTransversal (n : ℕ) (k : Fin (n + 1)) : BraidGroup (n + 1) :=
  descSweep (n + 1) k.val (n - k.val)

/-- Defining formula `chowTransversal n k = descSweep (n + 1) k.val (n - k.val)`. -/
theorem chowTransversal_def (n : ℕ) (k : Fin (n + 1)) :
    chowTransversal n k = descSweep (n + 1) k.val (n - k.val) := (rfl)

/-- The top Chow transversal element `chowTransversal n (Fin.last n)` is `1`. -/
@[simp, grind =]
theorem chowTransversal_last (n : ℕ) : chowTransversal n (Fin.last n) = 1 := by
  simp [chowTransversal_def]

/-- Step recurrence for `chowTransversal`: for `k : Fin n`, `c_k = c_{k+1} * sigma k`. -/
theorem chowTransversal_castSucc_eq_mul_sigma {n : ℕ} (k : Fin n) :
    chowTransversal n k.castSucc =
      chowTransversal n k.succ * sigma ⟨k.val, by have := k.isLt; omega⟩ := by
  have hsub : n - k.val = (n - (k.val + 1)) + 1 := by have := k.isLt; omega
  rw [chowTransversal_def, chowTransversal_def, Fin.val_castSucc, hsub,
    descSweep_succ_left k.val (n - (k.val + 1)) (by have := k.isLt; omega)]
  rfl

/-- Under `permHom (n + 1)`, the `k`-th Chow transversal `chowTransversal n k` maps `k` to
`Fin.last n`. -/
@[simp, grind =]
theorem permHom_chowTransversal_self (n : ℕ) (k : Fin (n + 1)) :
    permHom (n + 1) (chowTransversal n k) k = Fin.last n := by
  induction hd : n - k.val generalizing k with
  | zero =>
    have hk : k = Fin.last n := Fin.ext (by have := k.isLt; simp; omega)
    subst hk
    simp
  | succ d ih =>
    have hk_lt : k.val < n := by omega
    set k0 : Fin n := ⟨k.val, hk_lt⟩
    have hk_eq : k = k0.castSucc := Fin.ext rfl
    rw [hk_eq, chowTransversal_castSucc_eq_mul_sigma, map_mul, Equiv.Perm.mul_apply,
      permHom_sigma, transposition_eq_swap]
    have h1 : k0.castSucc = strand (n := n + 1) ⟨k0.val, by omega⟩ := Fin.ext (by simp [k0])
    have h2 : strandSucc (n := n + 1) ⟨k0.val, by omega⟩ = k0.succ := Fin.ext (by simp [k0])
    rw [h1, Equiv.swap_apply_left, h2]
    exact ih k0.succ (by simp [k0]; omega)

private lemma chowTransversal_comm_sigma_of_lt {n : ℕ} (k : Fin (n + 1)) (t : Fin n)
    (ht : t.val + 1 < k.val) :
    chowTransversal n k * sigma ⟨t.val, by omega⟩ =
      sigma ⟨t.val, by omega⟩ * chowTransversal n k := by
  rw [chowTransversal_def]
  have ht_lt : t.val < (n + 1) - 1 := by have := t.isLt; omega
  induction n - k.val with
  | zero => simp
  | succ l ih =>
    rw [descSweep_succ, mul_assoc, ih, ← mul_assoc, ← sigmaNat_eq_sigma ht_lt,
      sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)), mul_assoc]

private lemma chowTransversal_slide_sigma {n : ℕ} :
    ∀ (d : ℕ) (k : Fin (n + 1)) (t : Fin n),
      k.val < t.val → n - k.val = d →
      chowTransversal n k * sigma ⟨t.val, by omega⟩ =
        sigma ⟨t.val - 1, by omega⟩ * chowTransversal n k
  | 0, k, t, hkt, hd => absurd hkt (by have := t.isLt; omega)
  | d + 1, k, t, hkt, hd => by
    have hk_lt : k.val < n := by omega
    set k0 : Fin n := ⟨k.val, hk_lt⟩
    have hk_eq : k = k0.castSucc := Fin.ext rfl
    rw [hk_eq, chowTransversal_castSucc_eq_mul_sigma]
    by_cases htk : t.val = k.val + 1
    · have hk1_lt : k.val + 1 < n := by have := t.isLt; omega
      set k1 : Fin n := ⟨k.val + 1, hk1_lt⟩
      have hk0_succ : k0.succ = k1.castSucc := Fin.ext rfl
      rw [hk0_succ, chowTransversal_castSucc_eq_mul_sigma]
      have ht_eq : (sigma ⟨t.val, by omega⟩ : BraidGroup (n + 1)) = sigma ⟨k1.val, by omega⟩ :=
        congrArg sigma (Fin.ext (by simp [k1]; omega))
      have ht1_eq : (sigma ⟨t.val - 1, by omega⟩ : BraidGroup (n + 1)) = sigma ⟨k0.val, by omega⟩ :=
        congrArg sigma (Fin.ext (by simp [k0]; omega))
      have hbraid :
          sigma (n := n + 1) ⟨k1.val, by omega⟩ * sigma ⟨k0.val, by omega⟩ *
              sigma ⟨k1.val, by omega⟩ =
            sigma ⟨k0.val, by omega⟩ * sigma ⟨k1.val, by omega⟩ * sigma ⟨k0.val, by omega⟩ :=
        sigma_braid (Or.inr (by simp [k0, k1]))
      have hcomm :
          chowTransversal n k1.succ * sigma ⟨k0.val, by omega⟩ =
            sigma ⟨k0.val, by omega⟩ * chowTransversal n k1.succ :=
        chowTransversal_comm_sigma_of_lt k1.succ k0 (by simp [k0, k1])
      rw [ht_eq, ht1_eq]
      calc chowTransversal n k1.succ * sigma ⟨k1.val, by omega⟩ * sigma ⟨k0.val, by omega⟩ *
              sigma ⟨k1.val, by omega⟩
          = chowTransversal n k1.succ *
              (sigma ⟨k1.val, by omega⟩ * sigma ⟨k0.val, by omega⟩ *
                sigma ⟨k1.val, by omega⟩) := by group
        _ = chowTransversal n k1.succ *
              (sigma ⟨k0.val, by omega⟩ * sigma ⟨k1.val, by omega⟩ * sigma ⟨k0.val, by omega⟩) := by
              rw [hbraid]
        _ = (chowTransversal n k1.succ * sigma ⟨k0.val, by omega⟩) *
              sigma ⟨k1.val, by omega⟩ * sigma ⟨k0.val, by omega⟩ := by group
        _ = sigma ⟨k0.val, by omega⟩ *
              (chowTransversal n k1.succ * sigma ⟨k1.val, by omega⟩ *
                sigma ⟨k0.val, by omega⟩) := by
              rw [hcomm]; group
    · have hkt' : k0.succ.val < t.val := by simp [k0]; omega
      have hcomm :
          sigma (n := n + 1) ⟨k0.val, by omega⟩ * sigma ⟨t.val, by omega⟩ =
            sigma ⟨t.val, by omega⟩ * sigma ⟨k0.val, by omega⟩ :=
        sigma_mul_sigma_comm (Or.inl (by simp [k0]; omega))
      rw [mul_assoc, hcomm, ← mul_assoc,
        chowTransversal_slide_sigma d k0.succ t hkt' (by simp [k0]; omega), mul_assoc]

private lemma chowTransversal_succ_conj_sigma_sq_mem_range {n : ℕ} :
    ∀ (d : ℕ) (k : Fin n), n - 1 - k.val = d →
      chowTransversal n k.succ * sigma ⟨k.val, by have := k.isLt; omega⟩ ^ 2 *
        (chowTransversal n k.succ)⁻¹ ∈ (mixedBraidHom n).range
  | 0, k, hd => by
    have hlast : k.succ = Fin.last n := Fin.ext (by simp; have := k.isLt; omega)
    rw [hlast, chowTransversal_last, one_mul, inv_one, mul_one]
    have hpure : sigma ⟨k.val, by have := k.isLt; omega⟩ ^ 2 = (pureLastGen k)⁻¹ := by
      have h0 : n - 1 - k.val = 0 := hd
      have hidx : (⟨n - 1, by have := k.isLt; omega⟩ : Fin ((n + 1) - 1)) =
          ⟨k.val, by have := k.isLt; omega⟩ := Fin.ext (by simp; omega)
      simp [pureLastGen_def, pureBraidGen_def, Fin.val_castSucc, Fin.val_last, h0, hidx]
    rw [hpure, ← pureLastHom_of, ← map_inv, ← mixedBraidHom_inl]
    exact ⟨SemidirectProduct.inl (FreeGroup.of k)⁻¹, rfl⟩
  | d + 1, k, hd => by
    have hk1_lt : k.val + 1 < n := by omega
    set k1 : Fin n := ⟨k.val + 1, hk1_lt⟩
    have hk_succ : k.succ = k1.castSucc := Fin.ext rfl
    rw [hk_succ, chowTransversal_castSucc_eq_mul_sigma]
    set a : BraidGroup (n + 1) := sigma ⟨k.val, by omega⟩
    set b : BraidGroup (n + 1) := sigma ⟨k1.val, by omega⟩
    have hab : a * b * a = b * a * b := sigma_braid (Or.inl (by simp [k1]))
    have hconj_ab : b * a ^ 2 * b⁻¹ = a⁻¹ * b ^ 2 * a := by
      have h1 : a * (b * (a * a)) = (a * b * a) * a := by simp only [mul_assoc]
      have h2 : (b * a * b) * a = b * (a * b * a) := by simp only [mul_assoc]
      have h3 : b * (b * a * b) = (b * b) * a * b := by simp only [mul_assoc]
      have hcore : a * (b * (a * a)) = (b * b) * a * b := by
        rw [h1, hab, h2, hab, h3]
      simp only [sq]
      calc b * (a * a) * b⁻¹ = a⁻¹ * (a * (b * (a * a))) * b⁻¹ := by group
        _ = a⁻¹ * ((b * b) * a * b) * b⁻¹ := by rw [hcore]
        _ = a⁻¹ * (b * b) * a := by group
    have hcomm_c : Commute (chowTransversal n k1.succ) a :=
      chowTransversal_comm_sigma_of_lt k1.succ k (by simp [k1])
    have hcomm_cinv : chowTransversal n k1.succ * a⁻¹ = a⁻¹ * chowTransversal n k1.succ :=
      hcomm_c.inv_right.eq
    have hcomm_inv_c : a * (chowTransversal n k1.succ)⁻¹ = (chowTransversal n k1.succ)⁻¹ * a :=
      hcomm_c.symm.inv_right.eq
    have hstep_eq : (chowTransversal n k1.succ * b) * a ^ 2 * (chowTransversal n k1.succ * b)⁻¹ =
        a⁻¹ * (chowTransversal n k1.succ * b ^ 2 * (chowTransversal n k1.succ)⁻¹) * a := by
      calc (chowTransversal n k1.succ * b) * a ^ 2 * (chowTransversal n k1.succ * b)⁻¹
          = chowTransversal n k1.succ * (b * a ^ 2 * b⁻¹) * (chowTransversal n k1.succ)⁻¹ := by
              group
        _ = (chowTransversal n k1.succ * a⁻¹) * b ^ 2 *
              (a * (chowTransversal n k1.succ)⁻¹) := by rw [hconj_ab]; group
        _ = (a⁻¹ * chowTransversal n k1.succ) * b ^ 2 *
              ((chowTransversal n k1.succ)⁻¹ * a) := by rw [hcomm_cinv, hcomm_inv_c]
        _ = a⁻¹ * (chowTransversal n k1.succ * b ^ 2 * (chowTransversal n k1.succ)⁻¹) * a := by
              group
    rw [hstep_eq]
    have ha_mem : a ∈ (mixedBraidHom n).range := by
      refine ⟨SemidirectProduct.inr (sigma ⟨k.val, by omega⟩), ?_⟩
      rw [mixedBraidHom_inr, castSuccHom_sigma]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha_mem)
        (chowTransversal_succ_conj_sigma_sq_mem_range d k1 (by simp [k1]; omega)))
      ha_mem

private lemma exists_range_mul_chowTransversal_mul_sigma {n : ℕ} (k : Fin (n + 1)) (t : Fin n) :
    (∃ u ∈ (mixedBraidHom n).range, ∃ j : Fin (n + 1),
      chowTransversal n k * sigma ⟨t.val, by omega⟩ = u * chowTransversal n j) ∧
    (∃ u ∈ (mixedBraidHom n).range, ∃ j : Fin (n + 1),
      chowTransversal n k * (sigma ⟨t.val, by omega⟩)⁻¹ = u * chowTransversal n j) := by
  have ht_lt : t.val < (n + 1) - 1 := by have := t.isLt; omega
  have hsigma_mem : ∀ r : Fin (n - 1),
      (sigma ⟨r.val, by omega⟩ : BraidGroup (n + 1)) ∈ (mixedBraidHom n).range := fun r ↦
    ⟨SemidirectProduct.inr (sigma r), by rw [mixedBraidHom_inr, castSuccHom_sigma]⟩
  by_cases hlt : t.val + 1 < k.val
  · have hcomm : Commute (chowTransversal n k) (sigma ⟨t.val, ht_lt⟩) :=
      chowTransversal_comm_sigma_of_lt k t hlt
    have hmem : (sigma ⟨t.val, ht_lt⟩ : BraidGroup (n + 1)) ∈ (mixedBraidHom n).range :=
      hsigma_mem ⟨t.val, by have := k.isLt; omega⟩
    exact ⟨⟨_, hmem, k, hcomm.eq⟩, ⟨_, Subgroup.inv_mem _ hmem, k, hcomm.inv_right.eq⟩⟩
  · by_cases heq1 : t.val + 1 = k.val
    · have hk_eq : k = t.succ := Fin.ext (by simp; omega)
      subst hk_eq
      have hc : chowTransversal n t.castSucc =
          chowTransversal n t.succ * sigma ⟨t.val, ht_lt⟩ :=
        chowTransversal_castSucc_eq_mul_sigma t
      refine ⟨⟨1, Subgroup.one_mem _, t.castSucc, by rw [one_mul, hc]⟩, ?_⟩
      have hsq_mem := chowTransversal_succ_conj_sigma_sq_mem_range (n - 1 - t.val) t rfl
      refine ⟨(chowTransversal n t.succ * sigma ⟨t.val, ht_lt⟩ ^ 2 *
          (chowTransversal n t.succ)⁻¹)⁻¹,
        Subgroup.inv_mem _ hsq_mem, t.castSucc, ?_⟩
      rw [hc]
      simp only [sq]
      group
    · by_cases heq0 : t.val = k.val
      · have hk_eq : k = t.castSucc := Fin.ext (by simp; omega)
        subst hk_eq
        have hc : chowTransversal n t.castSucc =
            chowTransversal n t.succ * sigma ⟨t.val, ht_lt⟩ :=
          chowTransversal_castSucc_eq_mul_sigma t
        have hsq_mem := chowTransversal_succ_conj_sigma_sq_mem_range (n - 1 - t.val) t rfl
        refine ⟨⟨_, hsq_mem, t.succ, ?_⟩,
          ⟨1, Subgroup.one_mem _, t.succ, by rw [hc, one_mul]; group⟩⟩
        rw [hc]
        simp only [sq]
        group
      · have hgt : k.val < t.val := by omega
        have hslide := chowTransversal_slide_sigma (n - k.val) k t hgt rfl
        have hmem : (sigma ⟨t.val - 1, by omega⟩ : BraidGroup (n + 1)) ∈ (mixedBraidHom n).range :=
          hsigma_mem ⟨t.val - 1, by have := t.isLt; omega⟩
        refine ⟨⟨_, hmem, k, hslide⟩, ⟨_, Subgroup.inv_mem _ hmem, k, ?_⟩⟩
        calc chowTransversal n k * (sigma ⟨t.val, by omega⟩)⁻¹
            = (sigma ⟨t.val - 1, by omega⟩)⁻¹ *
                (sigma ⟨t.val - 1, by omega⟩ * chowTransversal n k) *
                (sigma ⟨t.val, by omega⟩)⁻¹ := by group
          _ = (sigma ⟨t.val - 1, by omega⟩)⁻¹ *
                (chowTransversal n k * sigma ⟨t.val, by omega⟩) *
                (sigma ⟨t.val, by omega⟩)⁻¹ := by rw [← hslide]
          _ = (sigma ⟨t.val - 1, by omega⟩)⁻¹ * chowTransversal n k := by group

/-- **Chow's Coset Rewriting Theorem**: every braid `g : BraidGroup (n + 1)` factors as
`mixedBraidHom n x * chowTransversal n k` for some `x` in the semidirect product
`FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n` and `k : Fin (n + 1)`. -/
theorem exists_mixedBraidHom_mul_chowTransversal (n : ℕ) (g : BraidGroup (n + 1)) :
    ∃ (x : FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n) (k : Fin (n + 1)),
      g = mixedBraidHom n x * chowTransversal n k := by
  suffices ∀ g : BraidGroup (n + 1),
      (∃ u ∈ (mixedBraidHom n).range, ∃ k : Fin (n + 1), g = u * chowTransversal n k) ∧
      (∃ u ∈ (mixedBraidHom n).range, ∃ k : Fin (n + 1), g⁻¹ = u * chowTransversal n k) by
    obtain ⟨u, ⟨x, rfl⟩, k, hg⟩ := (this g).1
    exact ⟨x, k, hg⟩
  intro b
  induction b using sigma_induction_on with
  | one =>
    refine ⟨⟨1, Subgroup.one_mem _, Fin.last n, by simp⟩,
      ⟨1, Subgroup.one_mem _, Fin.last n, by simp⟩⟩
  | sigma i =>
    set t : Fin n := ⟨i.val, by have := i.isLt; omega⟩
    have hi : sigma i = sigma ⟨t.val, by omega⟩ := rfl
    have hstep := exists_range_mul_chowTransversal_mul_sigma (Fin.last n) t
    simp only [chowTransversal_last, one_mul, ← hi] at hstep
    exact hstep
  | inv x ihx =>
    exact ⟨ihx.2, by simpa only [inv_inv] using ihx.1⟩
  | mul x y ihx ihy =>
    have hmul : ∀ a b : BraidGroup (n + 1),
        (∃ u ∈ (mixedBraidHom n).range, ∃ k : Fin (n + 1), a = u * chowTransversal n k) →
        (∀ k : Fin (n + 1), ∃ v ∈ (mixedBraidHom n).range, ∃ j : Fin (n + 1),
          chowTransversal n k * b = v * chowTransversal n j) →
        ∃ w ∈ (mixedBraidHom n).range, ∃ j : Fin (n + 1), a * b = w * chowTransversal n j := by
      rintro a b ⟨u, hu, k, rfl⟩ hb
      obtain ⟨v, hv, j, hcb⟩ := hb k
      exact ⟨u * v, Subgroup.mul_mem _ hu hv, j, by rw [mul_assoc, hcb, ← mul_assoc]⟩
    have hright : ∀ b : BraidGroup (n + 1),
        (∀ k : Fin (n + 1), ∃ v ∈ (mixedBraidHom n).range, ∃ j : Fin (n + 1),
          chowTransversal n k * b = v * chowTransversal n j) ∧
        (∀ k : Fin (n + 1), ∃ v ∈ (mixedBraidHom n).range, ∃ j : Fin (n + 1),
          chowTransversal n k * b⁻¹ = v * chowTransversal n j) := by
      intro b
      induction b using sigma_induction_on with
      | one =>
        exact ⟨fun k ↦ ⟨1, Subgroup.one_mem _, k, by simp⟩,
          fun k ↦ ⟨1, Subgroup.one_mem _, k, by simp⟩⟩
      | sigma i =>
        set t : Fin n := ⟨i.val, by have := i.isLt; omega⟩
        exact ⟨fun k ↦ (exists_range_mul_chowTransversal_mul_sigma k t).1,
          fun k ↦ (exists_range_mul_chowTransversal_mul_sigma k t).2⟩
      | inv z ihz =>
        exact ⟨ihz.2, by simpa only [inv_inv] using ihz.1⟩
      | mul z₁ z₂ ih₁ ih₂ =>
        refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
        · obtain ⟨v₁, hv₁, j₁, h₁⟩ := ih₁.1 k
          obtain ⟨v₂, hv₂, j₂, h₂⟩ := ih₂.1 j₁
          exact ⟨v₁ * v₂, Subgroup.mul_mem _ hv₁ hv₂, j₂,
            by rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]⟩
        · rw [mul_inv_rev]
          obtain ⟨v₁, hv₁, j₁, h₁⟩ := ih₂.2 k
          obtain ⟨v₂, hv₂, j₂, h₂⟩ := ih₁.2 j₁
          exact ⟨v₁ * v₂, Subgroup.mul_mem _ hv₁ hv₂, j₂,
            by rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]⟩
    refine ⟨hmul x y ihx.1 (hright y).1, ?_⟩
    rw [mul_inv_rev]
    exact hmul y⁻¹ x⁻¹ ihy.2 (hright x).2

/-- A braid `g : BraidGroup (n + 1)` belongs to the range of `mixedBraidHom n` if and only if its
underlying permutation fixes `Fin.last n`. -/
theorem mem_range_mixedBraidHom_iff (n : ℕ) (g : BraidGroup (n + 1)) :
    g ∈ (mixedBraidHom n).range ↔ permHom (n + 1) g (Fin.last n) = Fin.last n := by
  refine ⟨?_, fun hfix ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact permHom_mixedBraidHom_last n x
  · obtain ⟨x, k, hg⟩ := exists_mixedBraidHom_mul_chowTransversal n g
    have hk : k = Fin.last n := by
      apply (permHom (n + 1) g).injective
      rw [hfix, hg, map_mul, Equiv.Perm.mul_apply, permHom_chowTransversal_self,
        permHom_mixedBraidHom_last]
    subst hk
    rw [hg, chowTransversal_last, mul_one]
    exact ⟨x, rfl⟩

/-- **Chow's Pure Braid Combing Surjectivity**: every pure braid on `n + 1` strands lies in the
image of `mixedBraidHom n`. -/
theorem pureSubgroup_le_range_mixedBraidHom (n : ℕ) :
    pureSubgroup (n + 1) ≤ (mixedBraidHom n).range := by
  intro g hg
  rw [mem_range_mixedBraidHom_iff, mem_pureSubgroup.mp hg, Equiv.Perm.one_apply]

/-- Every pure braid `g ∈ pureSubgroup (n + 1)` decomposes as `pureLastHom n u * castSuccHom n b`
for some `u : FreeGroup (Fin n)` and some pure braid `b ∈ pureSubgroup n`. -/
theorem exists_pureLastHom_mul_castSuccHom_of_mem_pureSubgroup {n : ℕ}
    {g : BraidGroup (n + 1)} (hg : g ∈ pureSubgroup (n + 1)) :
    ∃ (u : FreeGroup (Fin n)) (b : BraidGroup n),
      b ∈ pureSubgroup n ∧ g = pureLastHom n u * castSuccHom n b := by
  obtain ⟨x, rfl⟩ := pureSubgroup_le_range_mixedBraidHom n hg
  exact ⟨x.left, x.right, (mixedBraidHom_mem_pureSubgroup_iff x).mp hg, rfl⟩


/-- Non-vacuity witness on three strands: `pureBraidGen 0 2` in `BraidGroup 3` is a nontrivial
pure braid (with Artin exponent sum `2 ≠ 0`). -/
theorem pureBraidGen_three_ne_one :
    pureBraidGen (n := 3) 0 2 (by decide) ≠ 1 := by
  intro h
  have hexp := exponentSum_pureBraidGen (n := 3) 0 2 (by decide)
  rw [h, map_one] at hexp
  have h0 := congrArg Multiplicative.toAdd hexp
  simp at h0

/-- Non-vacuity witness on two strands: the Chow transversal `chowTransversal 1 0` in
`BraidGroup 2` is not pure, hence does not lie in `(mixedBraidHom 1).range`. -/
theorem chowTransversal_one_zero_not_mem_range_mixedBraidHom :
    chowTransversal 1 0 ∉ (mixedBraidHom 1).range := by
  rw [mem_range_mixedBraidHom_iff]
  have h := permHom_chowTransversal_self 1 0
  intro hlast
  have heq : (0 : Fin 2) = Fin.last 1 :=
    (permHom 2 (chowTransversal 1 0)).injective (h.trans hlast.symm)
  exact absurd (congrArg Fin.val heq) (by decide)

end ChowCombing

end TauCeti.BraidGroup
