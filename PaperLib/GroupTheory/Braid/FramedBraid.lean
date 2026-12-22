module

public import PaperLib.GroupTheory.Braid.PureBraidCombing
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Group

/-!
# Framed Braid Groups, Lantern and Daisy Relations, and Framing-Sum Obstructions

Framed braid groups on $n$ strands, prefix and shift strand inclusions, positive Dehn twists and
positive Dehn-twist factorizations, the braid and framed block lantern and $r$-petal daisy
relations, and the total framing-sum homomorphism with negative non-tautology witnesses.

## Main declarations

- `prefixIncl`, `shiftIncl`, `prefixFullTwist`, `fullTwist_succ_eq_fullTwist_mul_loop`,
  `braid_blockLantern`, `braid_daisy`
- `permAction`, `FramedBraid`, `framedBraidOfBraid`, `framedBraidOfFraming`, `framedBraidToBraid`,
  `FramedPureBraid`, `bdyTwist`, `stdTwist`, `pairTwist`, `IsPositiveDehnTwist`,
  `HasPositiveFactorization`, `commute_framedBraidOfBraid_sigma_stdTwist`
- `framingSum`, `framingSum_bdyTwist`, `framingSum_stdTwist`, `framingSum_conj`,
  `one_le_toAdd_framingSum_of_isPositiveDehnTwist`,
  `le_toAdd_framingSum_of_hasPositiveFactorization`, `nontrivial_framedBraid`,
  `not_isPositiveDehnTwist_one`, `not_isPositiveDehnTwist_inv_bdyTwist`,
  `not_hasPositiveFactorization_inv_bdyTwist`, `not_hasPositiveFactorization_one_succ`
- `framed_blockLantern`, `framed_blockLantern_solve`, `framedPurePairGen`, `shiftStdTwist`,
  `framed_daisy`
-/

public section

namespace TauCeti.BraidGroup

open Multiplicative (ofAdd toAdd)

private lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma perm_inv_apply {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- Right-inverse coordinate permutation action of `Equiv.Perm (Fin n)` on `Fin n → G`. -/
def permActionOn (G : Type*) [Group G] (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (Fin n → G) where
  toFun π :=
    { toFun := fun f i ↦ f (π⁻¹ i), invFun := fun f i ↦ f (π i)
      left_inv := fun _ ↦ funext fun i ↦ by dsimp only; rw [perm_inv_apply]
      right_inv := fun _ ↦ funext fun i ↦ by dsimp only; rw [perm_apply_inv]
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext f i; simp
  map_mul' _ _ := by ext f i; simp [MulAut.mul_apply, Equiv.Perm.mul_apply]

/-- Evaluation of `permActionOn G n π` on a tuple `f` at coordinate `i`. -/
@[simp, grind =] theorem permActionOn_apply (G : Type*) [Group G] (n : ℕ) (π : Equiv.Perm (Fin n))
    (f : Fin n → G) (i : Fin n) : permActionOn G n π f i = f (π⁻¹ i) := (rfl)

/-! ### 1. Prefix and Shift Strand Inclusions, Block Lantern, and Daisy Relations -/

section PrefixAndShiftInclusions

/-- Shifted strand inclusion `BraidGroup m →* BraidGroup n` (`d + m ≤ n`). -/
def shiftIncl (d m n : ℕ) (h : d + m ≤ n) : BraidGroup m →* BraidGroup n :=
  lift (fun i : Fin (m - 1) ↦ sigma ⟨d + i.val, by omega⟩)
    (fun _ ↦ sigma_mul_sigma_comm (by simp; omega)) (fun _ ↦ sigma_braid (by simp; omega))

/-- `shiftIncl d m n h` maps each elementary generator `sigma i` to `sigma ⟨d + i.1, _⟩`. -/
@[simp, grind =] theorem shiftIncl_sigma {d m n : ℕ} (h : d + m ≤ n) (i : Fin (m - 1)) :
    shiftIncl d m n h (sigma i) = sigma ⟨d + i.val, by omega⟩ := by rw [shiftIncl, lift_sigma]

/-- `permHom n (shiftIncl d m n h b)` acts by `permHom m b` shifted by `d` and fixes outside. -/
theorem permHom_shiftIncl {d m n : ℕ} (h : d + m ≤ n) (b : BraidGroup m) (x : Fin n) :
    permHom n (shiftIncl d m n h b) x =
      if hx : d ≤ x.val ∧ x.val < d + m then ⟨d + (permHom m b ⟨x.val - d, by omega⟩).val, by omega⟩
      else x := by
  induction b using sigma_induction_on generalizing x with
  | sigma i =>
    have hi := i.isLt; apply Fin.ext; rw [shiftIncl_sigma, permHom_sigma, val_transposition_apply]
    by_cases hx : d ≤ x.val ∧ x.val < d + m
    · simp only [dite_eq_left_of_eq_true (eq_true hx), permHom_sigma]
      rw [val_transposition_apply]; dsimp only; split_ifs <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hx)]; dsimp only; split_ifs <;> omega
  | one =>
    apply Fin.ext; simp only [map_one, Equiv.Perm.one_apply]
    split_ifs <;> [dsimp only; rfl]; omega
  | mul b₁ b₂ ih₁ ih₂ =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih₂]
    by_cases hx : d ≤ x.val ∧ x.val < d + m
    · simp only [dite_eq_left_of_eq_true (eq_true hx)]; rw [ih₁]
      have hlt := (permHom m b₂ ⟨x.val - d, by omega⟩).isLt
      have h1 : d ≤ d + (permHom m b₂ ⟨x.val - d, by omega⟩).val ∧
          d + (permHom m b₂ ⟨x.val - d, by omega⟩).val < d + m := by omega
      simp only [dite_eq_left_of_eq_true (eq_true h1), Nat.add_sub_cancel_left, map_mul,
        Equiv.Perm.mul_apply]
    · simp only [dite_eq_right_of_eq_false (eq_false hx)]
      rw [ih₁, dite_eq_right_of_eq_false (eq_false hx)]
  | inv b ih =>
    rw [map_inv, map_inv]; refine (permHom n (shiftIncl d m n h b)).injective ?_
    rw [perm_apply_inv, ih]; by_cases hx : d ≤ x.val ∧ x.val < d + m
    · simp only [dite_eq_left_of_eq_true (eq_true hx)]
      have hlt := (permHom m b⁻¹ ⟨x.val - d, by omega⟩).isLt
      have h1 : d ≤ d + (permHom m b⁻¹ ⟨x.val - d, by omega⟩).val ∧
          d + (permHom m b⁻¹ ⟨x.val - d, by omega⟩).val < d + m := by omega
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      exact Fin.ext (by
        have hpa := congrArg Fin.val (perm_apply_inv (permHom m b) ⟨x.val - d, by omega⟩)
        simp only [Nat.add_sub_cancel_left, map_inv, Fin.eta] at hpa ⊢; omega)
    · simp only [dite_eq_right_of_eq_false (eq_false hx)]

/-- `shiftIncl d m n h` preserves membership in the pure braid subgroup. -/
theorem shiftIncl_mem_pureSubgroup {d m n : ℕ} (h : d + m ≤ n) {b : BraidGroup m}
    (hb : b ∈ pureSubgroup m) : shiftIncl d m n h b ∈ pureSubgroup n := by
  rw [mem_pureSubgroup] at hb ⊢; ext x; rw [permHom_shiftIncl, Equiv.Perm.one_apply]
  split_ifs with hx
  · simp only [hb, Equiv.Perm.one_apply]; omega
  · rfl

/-- Prefix strand inclusion `BraidGroup m →* BraidGroup n` (`m ≤ n`). -/
def prefixIncl (m n : ℕ) (h : m ≤ n) : BraidGroup m →* BraidGroup n := shiftIncl 0 m n (by omega)

/-- `prefixIncl m n h` maps each elementary generator `sigma i` to `sigma ⟨i.1, _⟩`. -/
@[simp, grind =] theorem prefixIncl_sigma {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    prefixIncl m n h (sigma i) = sigma ⟨i.val, by omega⟩ := by
  rw [prefixIncl, shiftIncl_sigma]; exact congrArg sigma (Fin.ext (Nat.zero_add _))

/-- Prefix inclusion at equal strand counts is the identity homomorphism. -/
@[simp, grind =] theorem prefixIncl_refl (n : ℕ) (b : BraidGroup n) : prefixIncl n n le_rfl b = b :=
  DFunLike.congr_fun (show prefixIncl n n le_rfl = MonoidHom.id _ from
    hom_ext fun i ↦ by rw [prefixIncl_sigma, MonoidHom.id_apply]) b

/-- Prefix strand inclusions compose transitively. -/
theorem prefixIncl_trans {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) (b : BraidGroup l) :
    prefixIncl m n hmn (prefixIncl l m hlm b) = prefixIncl l n (hlm.trans hmn) b :=
  DFunLike.congr_fun (show (prefixIncl m n hmn).comp (prefixIncl l m hlm) =
    prefixIncl l n (hlm.trans hmn) from
    hom_ext fun i ↦ by simp only [MonoidHom.comp_apply, prefixIncl_sigma]) b

private lemma prefixIncl_succ_eq_castSuccHom (m : ℕ) :
    prefixIncl m (m + 1) (Nat.le_succ m) = castSuccHom m :=
  hom_ext fun i ↦ by rw [prefixIncl_sigma, castSuccHom_sigma]

private lemma prefixIncl_ascSweep {m n i len : ℕ} (h : m ≤ n) (hl : i + len ≤ m - 1) :
    prefixIncl m n h (ascSweep m i len) = ascSweep n i len := by
  induction len with
  | zero => simp
  | succ l ih => rw [ascSweep_succ, ascSweep_succ, map_mul, ih (by omega),
      sigmaNat_eq_sigma (by omega), sigmaNat_eq_sigma (by omega), prefixIncl_sigma]

private lemma prefixIncl_descSweep {m n i len : ℕ} (h : m ≤ n) (hl : i + len ≤ m - 1) :
    prefixIncl m n h (descSweep m i len) = descSweep n i len := by
  induction len with
  | zero => simp
  | succ l ih => rw [descSweep_succ, descSweep_succ, map_mul, sigmaNat_eq_sigma (by omega),
      sigmaNat_eq_sigma (by omega), prefixIncl_sigma, ih (by omega)]

/-- `prefixIncl m n h` preserves partial half-twists on at most `m` strands. -/
theorem prefixIncl_partialHalfTwist {m n k : ℕ} (h : m ≤ n) (hk : k ≤ m) :
    prefixIncl m n h (partialHalfTwist m k) = partialHalfTwist n k := by
  induction k with
  | zero => simp
  | succ k ih => rw [partialHalfTwist_succ, partialHalfTwist_succ, map_mul, ih (by omega),
      prefixIncl_descSweep h (by omega)]

/-- `prefixIncl m n h` maps `halfTwist m` to `partialHalfTwist n m`. -/
theorem prefixIncl_halfTwist {m n : ℕ} (h : m ≤ n) :
    prefixIncl m n h (halfTwist m) = partialHalfTwist n m := by
  rw [halfTwist_def, prefixIncl_partialHalfTwist h le_rfl]

/-- `prefixIncl m n h` maps `fullTwist m` to `partialHalfTwist n m ^ 2`. -/
theorem prefixIncl_fullTwist {m n : ℕ} (h : m ≤ n) :
    prefixIncl m n h (fullTwist m) = partialHalfTwist n m ^ 2 := by
  rw [fullTwist_def, map_pow, prefixIncl_halfTwist]

/-- `permHom n (prefixIncl m n h b)` acts as `permHom m b` on `< m` and fixes `≥ m`. -/
theorem permHom_prefixIncl {m n : ℕ} (h : m ≤ n) (b : BraidGroup m) (x : Fin n) :
    permHom n (prefixIncl m n h b) x =
      if hx : x.val < m then ⟨(permHom m b ⟨x.val, hx⟩).val, by omega⟩ else x := by
  rw [prefixIncl, permHom_shiftIncl]; simp only [Nat.zero_le, true_and, zero_add, Nat.sub_zero]

/-- `prefixIncl m n h` preserves membership in the pure braid subgroup. -/
theorem prefixIncl_mem_pureSubgroup {m n : ℕ} (h : m ≤ n) {b : BraidGroup m}
    (hb : b ∈ pureSubgroup m) : prefixIncl m n h b ∈ pureSubgroup n :=
  shiftIncl_mem_pureSubgroup _ hb

/-- The full twist on the first `m` strands embedded in `BraidGroup n` (`m ≤ n`). -/
def prefixFullTwist (n m : ℕ) (h : m ≤ n) : BraidGroup n := prefixIncl m n h (fullTwist m)

/-- Defining formula `prefixFullTwist n m h = prefixIncl m n h (fullTwist m)`. -/
theorem prefixFullTwist_def (n m : ℕ) (h : m ≤ n) :
    prefixFullTwist n m h = prefixIncl m n h (fullTwist m) := (rfl)

/-- Every `prefixFullTwist n m h` is a pure braid. -/
theorem prefixFullTwist_mem_pureSubgroup {n m : ℕ} (h : m ≤ n) :
    prefixFullTwist n m h ∈ pureSubgroup n :=
  prefixIncl_mem_pureSubgroup h (fullTwist_mem_pureSubgroup m)

/-- A crossing strictly to the right of a descending sweep commutes with it. -/
theorem sigmaNat_comm_descSweep_of_gt {n i j len : ℕ} (h : i + len < j) :
    sigmaNat n j * descSweep n i len = descSweep n i len * sigmaNat n j := by
  induction len with
  | zero => simp
  | succ l ih => rw [descSweep_succ, ← mul_assoc, sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)),
      mul_assoc, ih (by omega), ← mul_assoc]

private lemma sigmaNat_comm_ascSweep_of_gt {n i j len : ℕ} (h : i + len < j) :
    sigmaNat n j * ascSweep n i len = ascSweep n i len * sigmaNat n j := by
  induction len with
  | zero => simp
  | succ l ih => rw [ascSweep_succ, ← mul_assoc, ih (by omega), mul_assoc,
      sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)), ← mul_assoc]

/-- A crossing at index `j ≥ k` commutes with `partialHalfTwist n k`. -/
theorem sigmaNat_comm_partialHalfTwist_of_le {n j k : ℕ} (h : k ≤ j) :
    sigmaNat n j * partialHalfTwist n k = partialHalfTwist n k * sigmaNat n j := by
  induction k with
  | zero => simp
  | succ k ih => rw [partialHalfTwist_succ, ← mul_assoc, ih (by omega), mul_assoc,
      sigmaNat_comm_descSweep_of_gt (by omega), ← mul_assoc]

private lemma partialHalfTwist_succ_eq_ascSweep_mul (n k : ℕ) :
    partialHalfTwist n (k + 1) = ascSweep n 0 k * partialHalfTwist n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc partialHalfTwist n (k + 2)
        = (ascSweep n 0 k * partialHalfTwist n k) * (sigmaNat n k * descSweep n 0 k) := by
          rw [partialHalfTwist_succ, ih, descSweep_succ, zero_add]
      _ = ascSweep n 0 (k + 1) * partialHalfTwist n (k + 1) := by
          rw [mul_assoc, ← mul_assoc (partialHalfTwist n k),
            ← sigmaNat_comm_partialHalfTwist_of_le le_rfl, ascSweep_succ, zero_add,
            partialHalfTwist_succ]; group

private lemma sigmaNat_mul_descSweep_slide {n i k len : ℕ} (hk : k + 1 < len) (hlen : i + len < n) :
    sigmaNat n (i + k) * descSweep n i len = descSweep n i len * sigmaNat n (i + k + 1) := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
    · rw [descSweep_succ, ← mul_assoc, sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)), mul_assoc,
        ih hlt (by omega), ← mul_assoc]
    · have hc := sigmaNat_comm_descSweep_of_gt (n := n) (i := i) (j := i + k + 1) (len := k)
        (by omega)
      rw [descSweep_succ, descSweep_succ, ← mul_assoc, ← mul_assoc, ← Nat.add_assoc,
        sigmaNat_braid (by omega)]; simp only [mul_assoc, hc]

private lemma sigmaNat_mul_ascSweep_slide {n i k len : ℕ} (hk : k + 1 < len) (hlen : i + len < n) :
    sigmaNat n (i + k + 1) * ascSweep n i len = ascSweep n i len * sigmaNat n (i + k) := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
    · rw [ascSweep_succ, ← mul_assoc, ih hlt (by omega), mul_assoc,
        sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)), ← mul_assoc]
    · have hc := sigmaNat_comm_ascSweep_of_gt (n := n) (i := i) (j := i + k + 1) (len := k)
        (by omega)
      rw [ascSweep_succ, ascSweep_succ, ← mul_assoc, ← mul_assoc, hc, mul_assoc, mul_assoc,
        ← mul_assoc (sigmaNat n (i + k + 1)), ← Nat.add_assoc, ← sigmaNat_braid (by omega)]
      simp only [mul_assoc]

/-- Full-twist loop decomposition in `BraidGroup (k + 1)`. -/
theorem fullTwist_succ_eq_fullTwist_mul_loop (k : ℕ) :
    fullTwist (k + 1) =
      castSuccHom k (fullTwist k) * (descSweep (k + 1) 0 k * ascSweep (k + 1) 0 k) := by
  set L := descSweep (k + 1) 0 k * ascSweep (k + 1) 0 k
  have hsig : ∀ j, j + 1 < k → Commute (sigmaNat (k + 1) j) L := fun j hj ↦ by
    have h1 := sigmaNat_mul_descSweep_slide (n := k + 1) (i := 0) (k := j) (len := k) hj (by omega)
    have h2 := sigmaNat_mul_ascSweep_slide (n := k + 1) (i := 0) (k := j) (len := k) hj (by omega)
    simp only [zero_add] at h1 h2; rw [commute_iff_eq, ← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
  have hdesc : ∀ l, l < k → Commute (descSweep (k + 1) 0 l) L := fun l ↦ by
    induction l with
    | zero => intro _; simp
    | succ l ih => intro hl; rw [descSweep_succ, zero_add]
                   exact (hsig l (by omega)).mul_left (ih (by omega))
  have hpart : ∀ m, m ≤ k → Commute (partialHalfTwist (k + 1) m) L := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih => intro hm; rw [partialHalfTwist_succ]
                   exact (ih (by omega)).mul_left (hdesc m (by omega))
  rw [← prefixIncl_succ_eq_castSuccHom, prefixIncl_fullTwist, fullTwist_def, sq, sq, halfTwist_def]
  nth_rw 1 [partialHalfTwist_succ]
  rw [partialHalfTwist_succ_eq_ascSweep_mul, mul_assoc, ← mul_assoc (descSweep _ _ _),
    ← (hpart k le_rfl).eq, ← mul_assoc]

/-- **Braid Block Lantern Relation** in `BraidGroup n` (`m + 2 ≤ n`). -/
theorem braid_blockLantern {m n : ℕ} (h : m + 2 ≤ n) :
    prefixFullTwist n (m + 1) (by omega) *
        (sigma ⟨m, by omega⟩ * prefixFullTwist n (m + 1) (by omega) * (sigma ⟨m, by omega⟩)⁻¹) *
        sigma ⟨m, by omega⟩ ^ 2 =
      prefixFullTwist n (m + 2) h * prefixFullTwist n m (by omega) := by
  suffices hself : prefixFullTwist (m + 2) (m + 1) (by omega) * (sigma ⟨m, by omega⟩ *
      prefixFullTwist (m + 2) (m + 1) (by omega) * (sigma ⟨m, by omega⟩)⁻¹) *
      sigma ⟨m, by omega⟩ ^ 2 = fullTwist (m + 2) * prefixFullTwist (m + 2) m (by omega) by
    simpa only [map_mul, map_inv, map_pow, prefixIncl_sigma, prefixFullTwist_def,
      prefixIncl_trans] using congrArg (prefixIncl (m + 2) n h) hself
  set s : BraidGroup (m + 2) := sigma ⟨m, by omega⟩
  set D0 := prefixFullTwist (m + 2) m (by omega)
  set D1 := prefixFullTwist (m + 2) (m + 1) (by omega)
  set L := descSweep (m + 2) 0 m * ascSweep (m + 2) 0 m
  have hDm_s : Commute D0 s := by
    rw [show D0 = partialHalfTwist (m + 2) m ^ 2 from prefixIncl_fullTwist _, sq]
    have h1 : Commute (partialHalfTwist (m + 2) m) s := by
      rw [commute_iff_eq, show s = sigmaNat (m + 2) m from (sigmaNat_eq_sigma (by omega)).symm]
      exact (sigmaNat_comm_partialHalfTwist_of_le le_rfl).symm
    exact h1.mul_left h1
  have hDm_Dm1 : Commute D1 D0 := by
    rw [show D0 = prefixIncl (m + 1) (m + 2) (by omega) (prefixIncl m (m + 1) (by omega)
      (fullTwist m)) from (prefixIncl_trans _ _ _).symm]
    exact (commute_fullTwist (m + 1) _).map (prefixIncl (m + 1) (m + 2) (by omega))
  have hloop_m : D1 = D0 * L := by
    have h1 := congrArg (prefixIncl (m + 1) (m + 2) (by omega))
      (fullTwist_succ_eq_fullTwist_mul_loop m)
    rwa [map_mul, map_mul, ← prefixIncl_succ_eq_castSuccHom, prefixIncl_trans,
      prefixIncl_descSweep (by omega) (by omega), prefixIncl_ascSweep (by omega) (by omega)] at h1
  have hloop_m1 : fullTwist (m + 2) = D1 * (s * L * s) := by
    have h1 := fullTwist_succ_eq_fullTwist_mul_loop (m + 1)
    rw [← prefixIncl_succ_eq_castSuccHom, descSweep_succ, ascSweep_succ, zero_add,
      sigmaNat_eq_sigma (by omega : m < m + 2 - 1)] at h1
    simpa only [D1, prefixFullTwist_def, s, L, mul_assoc] using h1
  calc D1 * (s * D1 * s⁻¹) * s ^ 2 = D1 * (s * D0 * L * s) := by rw [sq, hloop_m]; group
    _ = (D1 * D0) * (s * L * s) := by rw [← hDm_s.eq]; group
    _ = D0 * fullTwist (m + 2) := by rw [hDm_Dm1.eq, mul_assoc, ← hloop_m1]
    _ = fullTwist (m + 2) * D0 := (commute_fullTwist (m + 2) _).symm.eq

/-- **Braid `r`-Petal Daisy Relation** in `BraidGroup (r + 1)`. -/
theorem braid_daisy (r : ℕ) :
    (List.ofFn (fun k : Fin r ↦ pureBraidGen (0 : Fin (r + 1)) ⟨r - k.val, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)))).prod *
      shiftIncl 1 r (r + 1) (by omega) (fullTwist r) = fullTwist (r + 1) := by
  have hprod : ∀ (m : ℕ) (hm : m < r + 1),
      (List.ofFn (fun k : Fin m ↦ pureBraidGen (0 : Fin (r + 1)) ⟨m - k.val, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)))).prod =
        ascSweep (r + 1) 0 m * descSweep (r + 1) 0 m := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [List.ofFn_succ, List.prod_cons,
        show List.ofFn (fun k : Fin m ↦ pureBraidGen (0 : Fin (r + 1)) ⟨m +
            1 - k.succ.val, by omega⟩
          (Fin.lt_def.mpr (by dsimp; omega))) = List.ofFn (fun k : Fin m ↦
          pureBraidGen (0 : Fin (r + 1)) ⟨m - k.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
          from congrArg List.ofFn <| funext fun k ↦ by simp only [Fin.val_succ,
            Nat.succ_sub_succ_eq_sub],
        ih (by omega), pureBraidGen_def, ascSweep_succ, descSweep_succ, zero_add,
        sigmaNat_eq_sigma (by omega : m < r + 1 - 1)]
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, sq]; group
  have hsr : strandRev (r + 1) (castSuccHom r (fullTwist r)) =
      shiftIncl 1 r (r + 1) (by omega) (fullTwist r) := by
    have hhom : (strandRev (r + 1)).toMonoidHom.comp (castSuccHom r) =
        (shiftIncl 1 r (r + 1) (by omega)).comp (strandRev r).toMonoidHom := hom_ext fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, castSuccHom_sigma,
        strandRev_sigma, shiftIncl_sigma]
      exact congrArg sigma (Fin.ext (by simp only [Fin.val_rev]; have := i.isLt; omega))
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, strandRev_fullTwist] using
      DFunLike.congr_fun hhom (fullTwist r)
  have ha : strandRev (r + 1) (ascSweep (r + 1) 0 r) = descSweep (r + 1) 0 r := by
    simpa only [torusBraid_def, Nat.add_sub_cancel] using strandRev_torusBraid (r + 1)
  have hd : strandRev (r + 1) (descSweep (r + 1) 0 r) = ascSweep (r + 1) 0 r := by
    simpa only [strandRev_strandRev] using congrArg (strandRev (r + 1)) ha.symm
  have hrev := congrArg (strandRev (r + 1)) (fullTwist_succ_eq_fullTwist_mul_loop r)
  rw [strandRev_fullTwist, map_mul, map_mul, hsr, hd, ha] at hrev
  rw [hprod r (Nat.lt_succ_self r)]
  apply mul_left_cancel (a := shiftIncl 1 r (r + 1) (by omega) (fullTwist r))
  rw [← mul_assoc, ← hrev, (commute_fullTwist (r + 1) _).eq]

end PrefixAndShiftInclusions

/-! ### 2. Framed Braid Groups, Positive Dehn Twists, and Framing-Sum Obstructions -/

section FramedBraidGroup

/-- Right-acting permutation action of `BraidGroup n` on `Fin n → Multiplicative ℤ`. -/
def permAction (n : ℕ) : BraidGroup n →* MulAut (Fin n → Multiplicative ℤ) :=
  (permActionOn (Multiplicative ℤ) n).comp (permHom n)

/-- Evaluation of `permAction n b` on a framing function `f` at strand `i`. -/
@[simp, grind =] theorem permAction_apply (n : ℕ) (b : BraidGroup n)
    (f : Fin n → Multiplicative ℤ) (i : Fin n) : permAction n b f i = f ((permHom n b)⁻¹ i) := (rfl)

/-- A pure braid acts trivially on strand framings. -/
theorem permAction_of_mem_pureSubgroup {n : ℕ} {b : BraidGroup n} (hb : b ∈ pureSubgroup n) :
    permAction n b = 1 := by
  ext f i
  rw [permAction_apply, mem_pureSubgroup.mp hb, inv_one, Equiv.Perm.one_apply, MulAut.one_apply]

/-- Framed braid group on `n` strands, `(Fin n → Multiplicative ℤ) ⋊[permAction n] BraidGroup n`. -/
abbrev FramedBraid (n : ℕ) : Type := (Fin n → Multiplicative ℤ) ⋊[permAction n] BraidGroup n

/-- Canonical embedding of `BraidGroup n` into `FramedBraid n` with trivial framing. -/
def framedBraidOfBraid (n : ℕ) : BraidGroup n →* FramedBraid n := SemidirectProduct.inr

/-- Canonical embedding of strand framings `Fin n → Multiplicative ℤ` into `FramedBraid n`. -/
def framedBraidOfFraming (n : ℕ) : (Fin n → Multiplicative ℤ) →* FramedBraid n :=
  SemidirectProduct.inl

/-- Canonical projection `FramedBraid n →* BraidGroup n` forgetting strand framings. -/
def framedBraidToBraid (n : ℕ) : FramedBraid n →* BraidGroup n := SemidirectProduct.rightHom

/-- Framing coordinate of `framedBraidOfBraid n b` is trivial. -/
@[simp, grind =] theorem framedBraidOfBraid_left (n : ℕ) (b : BraidGroup n) :
    (framedBraidOfBraid n b).left = 1 := (rfl)

/-- Braid coordinate of `framedBraidOfBraid n b` is `b`. -/
@[simp, grind =] theorem framedBraidOfBraid_right (n : ℕ) (b : BraidGroup n) :
    (framedBraidOfBraid n b).right = b := (rfl)

/-- Framing coordinate of `framedBraidOfFraming n f` is `f`. -/
@[simp, grind =] theorem framedBraidOfFraming_left (n : ℕ) (f : Fin n → Multiplicative ℤ) :
    (framedBraidOfFraming n f).left = f := (rfl)

/-- Braid coordinate of `framedBraidOfFraming n f` is trivial. -/
@[simp, grind =] theorem framedBraidOfFraming_right (n : ℕ) (f : Fin n → Multiplicative ℤ) :
    (framedBraidOfFraming n f).right = 1 := (rfl)

/-- Every framed braid factors as its framing part times its braid part. -/
theorem framedBraid_eq_ofFraming_mul_ofBraid {n : ℕ} (g : FramedBraid n) :
    g = framedBraidOfFraming n g.left * framedBraidOfBraid n g.right :=
  (SemidirectProduct.inl_left_mul_inr_right g).symm

/-- Framing-only boundary twist on strand `j` in `FramedBraid n`. -/
def bdyTwist (n : ℕ) (j : Fin n) : FramedBraid n :=
  framedBraidOfFraming n (fun i ↦ if i = j then ofAdd 1 else 1)

/-- Standard positive Dehn twist on the first `m` strands in `FramedBraid n` (`m ≤ n`). -/
def stdTwist (n m : ℕ) (h : m ≤ n) : FramedBraid n :=
  ⟨fun i ↦ if i.val < m then ofAdd 1 else 1, prefixFullTwist n m h⟩

/-- Adjacent pair twist on strands `j` and `j + 1` in `FramedBraid n` (`j + 1 < n`). -/
def pairTwist (n j : ℕ) (hj : j + 1 < n) : FramedBraid n :=
  bdyTwist n ⟨j, by omega⟩ * bdyTwist n ⟨j + 1, hj⟩ *
    framedBraidOfBraid n (sigma ⟨j, by omega⟩ ^ 2)

/-- Framed pure braid subgroup of `FramedBraid n`. -/
def FramedPureBraid (n : ℕ) : Subgroup (FramedBraid n) :=
  (pureSubgroup n).comap (framedBraidToBraid n)

/-- Membership criterion for `FramedPureBraid n`. -/
@[simp, grind =] theorem mem_framedPureBraid {n : ℕ} {x : FramedBraid n} :
    x ∈ FramedPureBraid n ↔ x.right ∈ pureSubgroup n := Iff.rfl

/-- `FramedPureBraid n` is a normal subgroup of `FramedBraid n`. -/
instance instNormalFramedPureBraid (n : ℕ) : (FramedPureBraid n).Normal :=
  Subgroup.Normal.comap (inferInstance : (pureSubgroup n).Normal) (framedBraidToBraid n)

/-- Framing coordinate of `bdyTwist n j` at strand `i`. -/
@[simp, grind =] theorem bdyTwist_left (n : ℕ) (j i : Fin n) :
    (bdyTwist n j).left i = if i = j then ofAdd 1 else 1 := (rfl)

/-- Braid coordinate of `bdyTwist n j` is trivial. -/
@[simp, grind =] theorem bdyTwist_right (n : ℕ) (j : Fin n) : (bdyTwist n j).right = 1 := (rfl)

/-- Framing coordinate of `stdTwist n m h` at strand `i`. -/
@[simp, grind =] theorem stdTwist_left (n m : ℕ) (h : m ≤ n) (i : Fin n) :
    (stdTwist n m h).left i = if i.val < m then ofAdd 1 else 1 := (rfl)

/-- Braid coordinate of `stdTwist n m h` is `prefixFullTwist n m h`. -/
@[simp, grind =] theorem stdTwist_right (n m : ℕ) (h : m ≤ n) :
    (stdTwist n m h).right = prefixFullTwist n m h := (rfl)

/-- Every boundary twist `bdyTwist n j` lies in `FramedPureBraid n`. -/
theorem bdyTwist_mem_pure (n : ℕ) (j : Fin n) : bdyTwist n j ∈ FramedPureBraid n := one_mem _

/-- Every standard twist `stdTwist n m h` lies in `FramedPureBraid n`. -/
theorem stdTwist_mem_pure {n m : ℕ} (h : m ≤ n) : stdTwist n m h ∈ FramedPureBraid n :=
  prefixFullTwist_mem_pureSubgroup h

/-- Every adjacent pair twist `pairTwist n j hj` lies in `FramedPureBraid n`. -/
theorem pairTwist_mem_pure {n j : ℕ} (hj : j + 1 < n) : pairTwist n j hj ∈ FramedPureBraid n :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (bdyTwist_mem_pure n _) (bdyTwist_mem_pure n _))
    (sigma_sq_mem_pureSubgroup _)

/-- Left-multiplying by a pure framed braid multiplies framing coordinates pointwise. -/
theorem framedPure_mul_left {n : ℕ} {x y : FramedBraid n} (hx : x ∈ FramedPureBraid n) :
    (x * y).left = x.left * y.left := by
  rw [SemidirectProduct.mul_left, permAction_of_mem_pureSubgroup (mem_framedPureBraid.mp hx),
    MulAut.one_apply]

/-- Framing coordinate of `pairTwist n j hj` at strand `i`. -/
@[simp, grind =] theorem pairTwist_left (n j : ℕ) (hj : j + 1 < n) (i : Fin n) :
    (pairTwist n j hj).left i = if i.val = j ∨ i.val = j + 1 then ofAdd 1 else 1 := by
  apply Multiplicative.toAdd.injective
  rw [pairTwist, framedPure_mul_left (Subgroup.mul_mem _ (bdyTwist_mem_pure _ _)
    (bdyTwist_mem_pure _ _)), framedPure_mul_left (bdyTwist_mem_pure _ _)]
  simp only [Pi.mul_apply, bdyTwist_left, framedBraidOfBraid_left, Pi.one_apply, mul_one,
    Fin.ext_iff, toAdd_mul]
  split_ifs <;> simp <;> omega

/-- Braid coordinate of `pairTwist n j hj` is `sigma ⟨j, _⟩ ^ 2`. -/
@[simp, grind =] theorem pairTwist_right (n j : ℕ) (hj : j + 1 < n) :
    (pairTwist n j hj).right = sigma ⟨j, by omega⟩ ^ 2 := by
  rw [pairTwist]
  simp only [SemidirectProduct.mul_right, bdyTwist_right, framedBraidOfBraid_right, one_mul]

/-- Conjugation of `x : FramedBraid n` by an unframed braid `framedBraidOfBraid n b`. -/
theorem framedBraid_conj_of_braid {n : ℕ} (b : BraidGroup n) (x : FramedBraid n) :
    framedBraidOfBraid n b * x * (framedBraidOfBraid n b)⁻¹ =
      ⟨permAction n b x.left, b * x.right * b⁻¹⟩ := by ext i <;> simp [framedBraidOfBraid]

/-- The `1`-strand standard twist equals the boundary twist on strand `0`. -/
theorem stdTwist_one_eq_bdyTwist_zero {n : ℕ} (h : 1 ≤ n) :
    stdTwist n 1 h = bdyTwist n ⟨0, h⟩ := by
  ext i
  · simp only [stdTwist_left, bdyTwist_left, Fin.ext_iff]; split_ifs <;> first | rfl | omega
  · simp [prefixFullTwist_def]

/-- The `2`-strand standard twist equals the adjacent pair twist at index `0`. -/
theorem stdTwist_two_eq_pairTwist_zero {n : ℕ} (h : 2 ≤ n) :
    stdTwist n 2 h = pairTwist n 0 h := by
  ext i
  · simp only [stdTwist_left, pairTwist_left]; split_ifs <;> first | rfl | omega
  · simp [prefixFullTwist_def]

/-- Conjugating `bdyTwist n j` by `framedBraidOfBraid n b` gives `bdyTwist n (permHom n b j)`. -/
theorem framedBraidOfBraid_conj_bdyTwist {n : ℕ} (b : BraidGroup n) (j : Fin n) :
    framedBraidOfBraid n b * bdyTwist n j * (framedBraidOfBraid n b)⁻¹ =
      bdyTwist n (permHom n b j) := by
  rw [framedBraid_conj_of_braid]; ext i
  · simp only [permAction_apply, bdyTwist_left]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (by rw [← h1, perm_apply_inv]) h2 |
      exact absurd (by rw [h2, perm_inv_apply]) h1
  · simp

private lemma conj_pair {n : ℕ} (g c : BraidGroup n) (a b : Fin n) :
    framedBraidOfBraid n g * (bdyTwist n a * bdyTwist n b * framedBraidOfBraid n c) *
      (framedBraidOfBraid n g)⁻¹ = bdyTwist n (permHom n g a) * bdyTwist n (permHom n g b) *
      framedBraidOfBraid n (g * c * g⁻¹) := by
  have hsp : ∀ x y z : FramedBraid n, framedBraidOfBraid n g * (x * y * z) *
      (framedBraidOfBraid n g)⁻¹ = (framedBraidOfBraid n g * x * (framedBraidOfBraid n g)⁻¹) *
      (framedBraidOfBraid n g * y * (framedBraidOfBraid n g)⁻¹) *
      (framedBraidOfBraid n g * z * (framedBraidOfBraid n g)⁻¹) := fun _ _ _ ↦ by group
  rw [hsp, framedBraidOfBraid_conj_bdyTwist, framedBraidOfBraid_conj_bdyTwist, ← map_inv,
    ← map_mul, ← map_mul]

/-- Every framing element commutes with every pure framed braid. -/
theorem commute_framedPure_of_framing {n : ℕ} {x : FramedBraid n} (hx : x ∈ FramedPureBraid n)
    (f : Fin n → Multiplicative ℤ) : Commute x (framedBraidOfFraming n f) := by
  rw [commute_iff_eq]; ext i
  · rw [framedPure_mul_left hx, SemidirectProduct.mul_left]; simp [add_comm]
  · simp

/-- Every standard twist commutes with every boundary twist. -/
theorem commute_stdTwist_bdyTwist {n m : ℕ} (h : m ≤ n) (j : Fin n) :
    Commute (stdTwist n m h) (bdyTwist n j) :=
  commute_framedPure_of_framing (stdTwist_mem_pure h) _

/-- Any two boundary twists commute. -/
theorem commute_bdyTwist {n : ℕ} (i j : Fin n) : Commute (bdyTwist n i) (bdyTwist n j) :=
  commute_framedPure_of_framing (bdyTwist_mem_pure n i) _

/-- Any two standard prefix twists commute. -/
theorem commute_stdTwist_stdTwist {n m₁ m₂ : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) :
    Commute (stdTwist n m₁ h₁) (stdTwist n m₂ h₂) := by
  rw [commute_iff_eq]
  have hcomm_b : Commute (prefixFullTwist n m₁ h₁) (prefixFullTwist n m₂ h₂) := by
    wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
    · exact (this h₂ h₁ (Nat.le_of_not_ge hle)).symm
    rw [prefixFullTwist_def, prefixFullTwist_def, ← prefixIncl_trans hle h₂]
    exact (commute_fullTwist m₂ _).symm.map (prefixIncl m₂ n h₂)
  ext i
  · rw [framedPure_mul_left (stdTwist_mem_pure h₁), framedPure_mul_left (stdTwist_mem_pure h₂),
      mul_comm]
  · exact hcomm_b.eq

/-- Elementary crossings wholly inside `{0, …, m - 1}` or wholly outside `{0, …, m - 1}` commute
with `stdTwist n m hm`. -/
theorem commute_framedBraidOfBraid_sigma_stdTwist {n m : ℕ} (hm : m ≤ n) (i : Fin (n - 1))
    (hi : i.val + 1 < m ∨ m ≤ i.val) :
    Commute (framedBraidOfBraid n (sigma i)) (stdTwist n m hm) := by
  have hcomm_b : Commute (sigma i) (prefixFullTwist n m hm) := by
    rcases hi with hlt | hge
    · have hs : sigma i = prefixIncl m n hm (sigma ⟨i.val, by omega⟩) := by
        rw [prefixIncl_sigma]
      rw [hs, prefixFullTwist_def]
      exact (commute_fullTwist m _).symm.map (prefixIncl m n hm)
    · rw [commute_iff_eq, prefixFullTwist_def, prefixIncl_fullTwist, sq]
      have hcomm_p : sigma i * partialHalfTwist n m = partialHalfTwist n m * sigma i := by
        rw [← sigmaNat_eq_sigma i.isLt]
        exact sigmaNat_comm_partialHalfTwist_of_le hge
      rw [← mul_assoc, hcomm_p, mul_assoc, hcomm_p, mul_assoc]
  rw [commute_iff_eq]; ext x
  · rw [framedPure_mul_left (stdTwist_mem_pure hm)]
    simp only [SemidirectProduct.mul_left, framedBraidOfBraid_left, framedBraidOfBraid_right,
      one_mul, permAction_apply, stdTwist_left, permHom_sigma, mul_one]
    rw [inv_eq_of_mul_eq_one_right (transposition_mul_self _), val_transposition_apply]
    split_ifs <;> first | rfl | omega
  · exact hcomm_b.eq

/-- A framed braid is a positive Dehn twist if it is conjugate to `stdTwist n m hmn` (`1 ≤ m`). -/
def IsPositiveDehnTwist {n : ℕ} (x : FramedBraid n) : Prop :=
  ∃ (g : FramedBraid n) (m : ℕ), 1 ≤ m ∧ ∃ (hmn : m ≤ n), x = g * stdTwist n m hmn * g⁻¹

/-- Characterization of `IsPositiveDehnTwist`. -/
theorem isPositiveDehnTwist_iff {n : ℕ} {x : FramedBraid n} :
    IsPositiveDehnTwist x ↔
      ∃ (g : FramedBraid n) (m : ℕ), 1 ≤ m ∧ ∃ (hmn : m ≤ n), x = g * stdTwist n m hmn * g⁻¹ :=
  Iff.rfl

/-- Every positive Dehn twist belongs to `FramedPureBraid n`. -/
theorem IsPositiveDehnTwist.mem_pure {n : ℕ} {x : FramedBraid n} (hx : IsPositiveDehnTwist x) :
    x ∈ FramedPureBraid n := by
  rcases hx with ⟨g, m, _, hmn, rfl⟩
  exact (instNormalFramedPureBraid n).conj_mem _ (stdTwist_mem_pure hmn) g

/-- Every standard prefix twist `stdTwist n m hmn` (`1 ≤ m`) is a positive Dehn twist. -/
theorem isPositiveDehnTwist_stdTwist {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    IsPositiveDehnTwist (stdTwist n m hmn) := ⟨1, m, hm1, hmn, by simp⟩

/-- Positive Dehn twists are closed under conjugation in `FramedBraid n`. -/
theorem isPositiveDehnTwist_conj {n : ℕ} {x : FramedBraid n} (hx : IsPositiveDehnTwist x)
    (g : FramedBraid n) : IsPositiveDehnTwist (g * x * g⁻¹) := by
  rcases hx with ⟨h, m, hm1, hmn, rfl⟩; exact ⟨g * h, m, hm1, hmn, by group⟩

/-- Every boundary twist `bdyTwist n j` is a positive Dehn twist. -/
theorem isPositiveDehnTwist_bdyTwist {n : ℕ} (j : Fin n) : IsPositiveDehnTwist (bdyTwist n j) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos j)
  obtain ⟨b, hb⟩ := permHom_surjective n (Equiv.swap ⟨0, hn⟩ j)
  refine ⟨framedBraidOfBraid n b, 1, le_rfl, hn, ?_⟩
  rw [stdTwist_one_eq_bdyTwist_zero hn, framedBraidOfBraid_conj_bdyTwist, hb, Equiv.swap_apply_left]

/-- Every adjacent pair twist `pairTwist n j hj` is a positive Dehn twist. -/
theorem isPositiveDehnTwist_pairTwist {n j : ℕ} (hj : j + 1 < n) :
    IsPositiveDehnTwist (pairTwist n j hj) := by
  induction j with
  | zero =>
    rw [← stdTwist_two_eq_pairTwist_zero hj]; exact isPositiveDehnTwist_stdTwist (by omega) hj
  | succ k ih =>
    set c : BraidGroup n := sigma ⟨k, by omega⟩ * sigma ⟨k + 1, by omega⟩
    have h1 : permHom n c ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := Fin.ext (by
      simp only [c, map_mul, Equiv.Perm.mul_apply, permHom_sigma, val_transposition_apply]
      split_ifs <;> omega)
    have h2 : permHom n c ⟨k + 1, by omega⟩ = ⟨k + 2, hj⟩ := Fin.ext (by
      simp only [c, map_mul, Equiv.Perm.mul_apply, permHom_sigma, val_transposition_apply]
      split_ifs <;> omega)
    have hsq : c * sigma ⟨k, by omega⟩ ^ 2 * c⁻¹ = sigma ⟨k + 1, by omega⟩ ^ 2 := by
      have hs : c * sigma ⟨k, by omega⟩ * c⁻¹ = sigma ⟨k + 1, by omega⟩ :=
        (sigma_eq_conj_of_succ (i := ⟨k, by omega⟩) (j := ⟨k + 1, by omega⟩) rfl).symm
      simp only [sq]; rw [← hs]; group
    have hconj : framedBraidOfBraid n c * pairTwist n k (by omega) * (framedBraidOfBraid n c)⁻¹ =
        pairTwist n (k + 1) hj := by
      rw [pairTwist, pairTwist, conj_pair, h1, h2, hsq]
    rw [← hconj]; exact isPositiveDehnTwist_conj (ih (by omega)) _

/-- A framed braid `x` admits a positive Dehn-twist factorization of length `len`. -/
def HasPositiveFactorization {n : ℕ} (x : FramedBraid n) (len : ℕ) : Prop :=
  ∃ factors : List (FramedBraid n),
    factors.length = len ∧ (∀ t ∈ factors, IsPositiveDehnTwist t) ∧ factors.prod = x

/-- Characterization of `HasPositiveFactorization`. -/
theorem hasPositiveFactorization_iff {n : ℕ} {x : FramedBraid n} {len : ℕ} :
    HasPositiveFactorization x len ↔
      ∃ factors : List (FramedBraid n),
        factors.length = len ∧ (∀ t ∈ factors, IsPositiveDehnTwist t) ∧ factors.prod = x :=
  Iff.rfl

/-- The trivial framed braid has a positive factorization of length `0`. -/
theorem HasPositiveFactorization.one (n : ℕ) : HasPositiveFactorization (1 : FramedBraid n) 0 :=
  ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil, rfl⟩

/-- Any positive Dehn twist has a positive factorization of length `1`. -/
theorem HasPositiveFactorization.of_isPositiveDehnTwist {n : ℕ} {x : FramedBraid n}
    (hx : IsPositiveDehnTwist x) : HasPositiveFactorization x 1 :=
  ⟨[x], rfl, fun _ h ↦ by rwa [List.mem_singleton.mp h], by simp⟩

/-- Products of positively factorized framed braids add factorization lengths. -/
theorem HasPositiveFactorization.mul {n : ℕ} {x y : FramedBraid n} {l₁ l₂ : ℕ}
    (hx : HasPositiveFactorization x l₁) (hy : HasPositiveFactorization y l₂) :
    HasPositiveFactorization (x * y) (l₁ + l₂) := by
  rcases hx with ⟨f₁, hl₁, hp₁, hprod₁⟩; rcases hy with ⟨f₂, hl₂, hp₂, hprod₂⟩
  exact ⟨f₁ ++ f₂, by rw [List.length_append, hl₁, hl₂],
    fun t ht ↦ (List.mem_append.mp ht).elim (hp₁ t) (hp₂ t),
    by rw [List.prod_append, hprod₁, hprod₂]⟩

/-- Positive factorizations are invariant under conjugation in `FramedBraid n`. -/
theorem HasPositiveFactorization.conj {n : ℕ} {x : FramedBraid n} {len : ℕ}
    (hx : HasPositiveFactorization x len) (g : FramedBraid n) :
    HasPositiveFactorization (g * x * g⁻¹) len := by
  rcases hx with ⟨factors, hlen, hpos, hprod⟩
  refine ⟨factors.map (fun t ↦ g * t * g⁻¹), by rw [List.length_map, hlen], ?_, ?_⟩
  · intro t ht; rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    exact isPositiveDehnTwist_conj (hpos s hs) g
  · rw [← hprod]; clear hlen hpos hprod
    induction factors with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih]; group

/-- Total framing-sum homomorphism `FramedBraid n →* Multiplicative ℤ` summing strand framings. -/
def framingSum (n : ℕ) : FramedBraid n →* Multiplicative ℤ where
  toFun x := ∏ i : Fin n, x.left i
  map_one' := by simp
  map_mul' x y := by
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, permAction_apply, Finset.prod_mul_distrib]
    exact congrArg _ (Equiv.prod_comp (permHom n x.right)⁻¹ y.left)

/-- Defining formula `framingSum n x = ∏ i : Fin n, x.left i`. -/
theorem framingSum_def (n : ℕ) (x : FramedBraid n) :
    framingSum n x = ∏ i : Fin n, x.left i := (rfl)

/-- Every boundary twist `bdyTwist n j` has total framing sum `ofAdd 1`. -/
@[simp, grind =] theorem framingSum_bdyTwist (n : ℕ) (j : Fin n) :
    framingSum n (bdyTwist n j) = ofAdd 1 := by simp [framingSum_def]

/-- Every standard prefix twist `stdTwist n m h` has total framing sum `ofAdd (m : ℤ)`. -/
@[simp, grind =] theorem framingSum_stdTwist {n m : ℕ} (h : m ≤ n) :
    framingSum n (stdTwist n m h) = ofAdd (m : ℤ) := by
  apply Multiplicative.toAdd.injective
  rw [framingSum_def, toAdd_prod, toAdd_ofAdd]
  have hsum : ∀ i : Fin n, toAdd ((stdTwist n m h).left i) = if i.val < m then (1 : ℤ) else 0 :=
    fun i ↦ by simp only [stdTwist_left]; split_ifs <;> simp
  simp_rw [hsum, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
    simpa using Finset.card_bij
      (s := Finset.univ.filter (fun i : Fin n ↦ i.val < m)) (t := (Finset.univ : Finset (Fin m)))
      (fun (i : Fin n) hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h12 ↦ Fin.ext (by simpa [Fin.ext_iff] using h12))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
  simp [hcard]

/-- Total framing sum is invariant under conjugation in `FramedBraid n`. -/
theorem framingSum_conj {n : ℕ} (g x : FramedBraid n) :
    framingSum n (g * x * g⁻¹) = framingSum n x := by
  rw [map_mul, map_mul, map_inv, mul_comm (framingSum n g), mul_assoc, mul_inv_cancel, mul_one]

/-- Every positive Dehn twist has total framing sum at least `1`. -/
theorem one_le_toAdd_framingSum_of_isPositiveDehnTwist {n : ℕ} {x : FramedBraid n}
    (hx : IsPositiveDehnTwist x) : 1 ≤ toAdd (framingSum n x) := by
  rcases hx with ⟨g, m, hm1, hmn, rfl⟩
  rw [framingSum_conj, framingSum_stdTwist hmn, toAdd_ofAdd]; omega

/-- Any positive Dehn-twist factorization of length `len` has total framing sum at least `len`. -/
theorem le_toAdd_framingSum_of_hasPositiveFactorization {n : ℕ} {x : FramedBraid n} {len : ℕ}
    (hx : HasPositiveFactorization x len) : (len : ℤ) ≤ toAdd (framingSum n x) := by
  rcases hx with ⟨factors, rfl, hpos, rfl⟩
  induction factors with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.prod_cons, map_mul, toAdd_mul, Nat.cast_add, Nat.cast_one]
    have ha := one_le_toAdd_framingSum_of_isPositiveDehnTwist (hpos a List.mem_cons_self)
    have hl := ih fun t ht ↦ hpos t (List.mem_cons_of_mem a ht); omega

/-- `FramedBraid n` is nontrivial for every `1 ≤ n`. -/
theorem nontrivial_framedBraid {n : ℕ} (hn : 1 ≤ n) : Nontrivial (FramedBraid n) := by
  refine ⟨⟨1, bdyTwist n ⟨0, hn⟩, fun h ↦ ?_⟩⟩
  have hsum := congrArg (fun x ↦ toAdd (framingSum n x)) h; simp at hsum

/-- The identity framed braid is not a positive Dehn twist. -/
theorem not_isPositiveDehnTwist_one (n : ℕ) : ¬ IsPositiveDehnTwist (1 : FramedBraid n) :=
  fun h ↦ by have h1 := one_le_toAdd_framingSum_of_isPositiveDehnTwist h; simp at h1

/-- The inverse of a boundary twist is not a positive Dehn twist. -/
theorem not_isPositiveDehnTwist_inv_bdyTwist {n : ℕ} (j : Fin n) :
    ¬ IsPositiveDehnTwist (bdyTwist n j)⁻¹ :=
  fun h ↦ by have h1 := one_le_toAdd_framingSum_of_isPositiveDehnTwist h; simp at h1

/-- The inverse of a boundary twist admits no positive Dehn-twist factorization of any length. -/
theorem not_hasPositiveFactorization_inv_bdyTwist {n : ℕ} (j : Fin n) (len : ℕ) :
    ¬ HasPositiveFactorization (bdyTwist n j)⁻¹ len := fun h ↦ by
  have h1 := le_toAdd_framingSum_of_hasPositiveFactorization h; simp at h1; omega

/-- The identity framed braid admits no positive Dehn-twist factorization of positive length. -/
theorem not_hasPositiveFactorization_one_succ (n len : ℕ) :
    ¬ HasPositiveFactorization (1 : FramedBraid n) (len + 1) := fun h ↦ by
  have h1 := le_toAdd_framingSum_of_hasPositiveFactorization h; simp at h1; omega

end FramedBraidGroup

/-! ### 3. Framed Block Lantern, Framed Daisy, and Framed Prefix Inclusion -/

section FramedLanternAndDaisy

/-- **Framed Block Lantern Relation** in `FramedBraid n` (`m + 2 ≤ n`). -/
theorem framed_blockLantern {m n : ℕ} (h : m + 2 ≤ n) :
    stdTwist n (m + 1) (by omega) *
        (framedBraidOfBraid n (sigma ⟨m, by omega⟩) * stdTwist n (m + 1) (by omega) *
          (framedBraidOfBraid n (sigma ⟨m, by omega⟩))⁻¹) * pairTwist n m (by omega) =
      stdTwist n (m + 2) h * stdTwist n m (by omega) *
        bdyTwist n ⟨m, by omega⟩ * bdyTwist n ⟨m + 1, by omega⟩ := by
  have hpC : framedBraidOfBraid n (sigma ⟨m, by omega⟩) * stdTwist n (m + 1) (by omega) *
      (framedBraidOfBraid n (sigma ⟨m, by omega⟩))⁻¹ ∈ FramedPureBraid n :=
    (instNormalFramedPureBraid n).conj_mem _ (stdTwist_mem_pure _) _
  ext i
  · rw [framedPure_mul_left (Subgroup.mul_mem _ (stdTwist_mem_pure _) hpC),
      framedPure_mul_left (stdTwist_mem_pure _),
      framedPure_mul_left (Subgroup.mul_mem _ (Subgroup.mul_mem _ (stdTwist_mem_pure _)
        (stdTwist_mem_pure _)) (bdyTwist_mem_pure _ _)),
      framedPure_mul_left (Subgroup.mul_mem _ (stdTwist_mem_pure _) (stdTwist_mem_pure _)),
      framedPure_mul_left (stdTwist_mem_pure _), framedBraid_conj_of_braid]
    simp only [Pi.mul_apply, stdTwist_left, pairTwist_left, bdyTwist_left, permAction_apply,
      permHom_sigma, toAdd_mul, Fin.ext_iff]
    rw [inv_eq_of_mul_eq_one_right (transposition_mul_self _), val_transposition_apply]
    dsimp only; split_ifs <;> simp <;> omega
  · rw [framedBraid_conj_of_braid]
    simp only [SemidirectProduct.mul_right, stdTwist_right, pairTwist_right, bdyTwist_right,
      mul_one]; exact braid_blockLantern h

/-- Solved form of the framed block lantern relation. -/
theorem framed_blockLantern_solve {m n : ℕ} (h : m + 2 ≤ n) :
    (stdTwist n (m + 1) (by omega))⁻¹ * stdTwist n (m + 2) h * stdTwist n m (by omega) *
        bdyTwist n ⟨m, by omega⟩ * bdyTwist n ⟨m + 1, by omega⟩ =
      (framedBraidOfBraid n (sigma ⟨m, by omega⟩) * stdTwist n (m + 1) (by omega) *
        (framedBraidOfBraid n (sigma ⟨m, by omega⟩))⁻¹) * pairTwist n m (by omega) := by
  simpa only [mul_assoc, inv_mul_cancel_left] using
    (congrArg ((stdTwist n (m + 1) (by omega))⁻¹ * ·) (framed_blockLantern h)).symm

/-- Framed Markov–Artin pair twist linking strands `i < j` in `FramedBraid n`. -/
def framedPurePairGen (n : ℕ) (i j : Fin n) (hij : i < j) : FramedBraid n :=
  bdyTwist n i * bdyTwist n j * framedBraidOfBraid n (pureBraidGen i j hij)

/-- Every `framedPurePairGen n i j hij` lies in `FramedPureBraid n`. -/
theorem framedPurePairGen_mem_pure {n : ℕ} (i j : Fin n) (hij : i < j) :
    framedPurePairGen n i j hij ∈ FramedPureBraid n :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (bdyTwist_mem_pure n i) (bdyTwist_mem_pure n j))
    (pureBraidGen_mem_pureSubgroup i j hij)

@[simp] private lemma framedPurePairGen_left (n : ℕ) (i j : Fin n) (hij : i < j) (x : Fin n) :
    (framedPurePairGen n i j hij).left x =
      (if x = i then ofAdd 1 else 1) * (if x = j then ofAdd 1 else 1) := by
  rw [framedPurePairGen, framedPure_mul_left (Subgroup.mul_mem _ (bdyTwist_mem_pure _ _)
    (bdyTwist_mem_pure _ _)), framedPure_mul_left (bdyTwist_mem_pure _ _)]; simp

@[simp] private lemma framedPurePairGen_right (n : ℕ) (i j : Fin n) (hij : i < j) :
    (framedPurePairGen n i j hij).right = pureBraidGen i j hij := by simp [framedPurePairGen]

/-- Every framed Markov–Artin pair twist `framedPurePairGen n i j hij` is a positive Dehn twist. -/
theorem isPositiveDehnTwist_framedPurePairGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    IsPositiveDehnTwist (framedPurePairGen n i j hij) := by
  have hasc_end : ∀ (a l : ℕ) (h : a + l < n),
      permHom n (ascSweep n a l) ⟨a + l, h⟩ = ⟨a, by omega⟩ := fun a l ↦ by
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro h; rw [ascSweep_succ, sigmaNat_eq_sigma (by omega : a + l < n - 1), map_mul,
        Equiv.Perm.mul_apply, permHom_sigma,
        show transposition (n := n) ⟨a + l, by omega⟩ ⟨a + (l + 1), h⟩ = ⟨a + l, by omega⟩ from
          Fin.ext (by rw [val_transposition_apply]; dsimp; split_ifs <;> omega), ih (by omega)]
  have hasc_gt : ∀ (a l : ℕ) (x : Fin n), a + l < x.val → permHom n (ascSweep n a l) x = x :=
    fun a l ↦ by
    induction l with
    | zero => intros; simp
    | succ l ih =>
      intro x hx; rw [ascSweep_succ, map_mul, Equiv.Perm.mul_apply]
      have hfix : permHom n (sigmaNat n (a + l)) x = x := by
        by_cases hlt : a + l < n - 1
        · rw [sigmaNat_eq_sigma hlt, permHom_sigma]
          exact Fin.ext (by rw [val_transposition_apply]; dsimp; split_ifs <;> omega)
        · rw [sigmaNat_of_le (Nat.le_of_not_lt hlt), map_one, Equiv.Perm.one_apply]
      rw [hfix, ih x (by omega)]
  set a : BraidGroup n := ascSweep n i.val (j.val - 1 - i.val)
  have hj1 : j.val - 1 + 1 < n := by have := j.isLt; omega
  have h1 : permHom n a ⟨j.val - 1, by omega⟩ = i := by
    rw [show (⟨j.val - 1, by omega⟩ : Fin n) = ⟨i.val + (j.val - 1 - i.val), by omega⟩ from
      Fin.ext (by simp; omega), hasc_end]
  have h2 : permHom n a j = j := hasc_gt i.val (j.val - 1 - i.val) j (by omega)
  have heq : framedBraidOfBraid n a * pairTwist n (j.val - 1) hj1 * (framedBraidOfBraid n a)⁻¹ =
      framedPurePairGen n i j hij := by
    rw [pairTwist, framedPurePairGen,
      show (⟨j.val - 1 + 1, hj1⟩ : Fin n) = j from Fin.ext (by simp; omega),
      conj_pair, h1, h2, ← pureBraidGen_def]
  rw [← heq]; exact isPositiveDehnTwist_conj (isPositiveDehnTwist_pairTwist hj1) _

/-- Shifted standard positive Dehn twist on strands `d, …, d + m - 1` (`d + m ≤ n`). -/
def shiftStdTwist (n d m : ℕ) (h : d + m ≤ n) : FramedBraid n :=
  ⟨fun i ↦ if d ≤ i.val ∧ i.val < d + m then ofAdd 1 else 1, shiftIncl d m n h (fullTwist m)⟩

@[simp] private lemma shiftStdTwist_left (n d m : ℕ) (h : d + m ≤ n) (i : Fin n) :
    (shiftStdTwist n d m h).left i = if d ≤ i.val ∧ i.val < d + m then ofAdd 1 else 1 := rfl

@[simp] private lemma shiftStdTwist_right (n d m : ℕ) (h : d + m ≤ n) :
    (shiftStdTwist n d m h).right = shiftIncl d m n h (fullTwist m) := rfl

/-- Every `shiftStdTwist n d m h` lies in `FramedPureBraid n`. -/
theorem shiftStdTwist_mem_pure {n d m : ℕ} (h : d + m ≤ n) :
    shiftStdTwist n d m h ∈ FramedPureBraid n :=
  shiftIncl_mem_pureSubgroup h (fullTwist_mem_pureSubgroup m)

/-- Every shifted standard twist `shiftStdTwist n d m h` (`1 ≤ m`) is a positive Dehn twist. -/
theorem isPositiveDehnTwist_shiftStdTwist {n d m : ℕ} (hm1 : 1 ≤ m) (h : d + m ≤ n) :
    IsPositiveDehnTwist (shiftStdTwist n d m h) := by
  have hdesc_perm : ∀ (d' k : ℕ), d' + k < n → ∀ (x : Fin n),
      (permHom n (descSweep n d' k) x : ℕ) =
        if x.val = d' then d' + k else if d' < x.val ∧ x.val ≤ d' + k then x.val - 1 else x.val :=
    fun d' k ↦ by
    induction k with
    | zero => intro _ x; simp only [descSweep_zero, map_one, Equiv.Perm.one_apply, add_zero]
              split_ifs <;> omega
    | succ k ih =>
      intro hk x; rw [descSweep_succ, sigmaNat_eq_sigma (by omega : d' + k < n - 1), map_mul,
        Equiv.Perm.mul_apply, permHom_sigma, val_transposition_apply, ih (by omega)]
      dsimp only; split_ifs <;> omega
  induction d with
  | zero =>
    rw [show shiftStdTwist n 0 m h = stdTwist n m (by omega) from by
      ext i <;> simp [prefixFullTwist_def, prefixIncl]]
    exact isPositiveDehnTwist_stdTwist hm1 (by omega)
  | succ d ih =>
    have hconj_b : (descSweep n d m)⁻¹ * shiftIncl d m n (by omega) (fullTwist m) *
        descSweep n d m = shiftIncl (d + 1) m n h (fullTwist m) := by
      have hhom : (MulAut.conj (descSweep n d m)⁻¹).toMonoidHom.comp (shiftIncl d m n (by omega)) =
          shiftIncl (d + 1) m n h := hom_ext fun i ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
          shiftIncl_sigma]
        have hs := sigmaNat_mul_descSweep_slide (n := n) (i := d) (k := i.val) (len := m)
          (by have := i.isLt; omega) (by omega)
        rw [sigmaNat_eq_sigma (by have := i.isLt; omega),
          sigmaNat_eq_sigma (by have := i.isLt; omega),
          show (⟨d + i.val + 1, by have := i.isLt; omega⟩ : Fin (n - 1)) =
            ⟨d + 1 + i.val, by have := i.isLt; omega⟩ from Fin.ext (by simp; omega)] at hs
        rw [mul_assoc, hs, inv_mul_cancel_left]
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
        DFunLike.congr_fun hhom (fullTwist m)
    have hconj : framedBraidOfBraid n (descSweep n d m)⁻¹ * shiftStdTwist n d m (by omega) *
        (framedBraidOfBraid n (descSweep n d m)⁻¹)⁻¹ = shiftStdTwist n (d + 1) m h := by
      rw [framedBraid_conj_of_braid]; ext i
      · dsimp only
        rw [permAction_apply, map_inv, inv_inv, shiftStdTwist_left, shiftStdTwist_left,
          hdesc_perm d m (by omega) i]; split_ifs <;> first | rfl | omega
      · simp only [shiftStdTwist_right, inv_inv]; exact hconj_b
    rw [← hconj]; exact isPositiveDehnTwist_conj (ih (by omega)) _

private lemma list_prod_framedPure {n : ℕ} (L : List (FramedBraid n))
    (hL : ∀ x ∈ L, x ∈ FramedPureBraid n) :
    L.prod ∈ FramedPureBraid n ∧
      (∀ i, toAdd (L.prod.left i) = (L.map (fun x ↦ toAdd (x.left i))).sum) ∧
      L.prod.right = (L.map (fun x ↦ x.right)).prod := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := hL a List.mem_cons_self
    obtain ⟨hl_p, hl_l, hl_r⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    refine ⟨Subgroup.mul_mem _ ha hl_p, fun i ↦ ?_, by simp [hl_r]⟩
    rw [List.prod_cons, framedPure_mul_left ha, Pi.mul_apply, toAdd_mul, hl_l i,
      List.map_cons, List.sum_cons]

/-- **Framed `r`-Petal Daisy Relation** in `FramedBraid (r + 1)` (`1 ≤ r`). -/
theorem framed_daisy {r : ℕ} (hr : 1 ≤ r) :
    (List.ofFn (fun k : Fin r ↦ framedPurePairGen (r + 1) 0 ⟨r - k.val, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)))).prod * shiftStdTwist (r + 1) 1 r (by omega) =
    stdTwist (r + 1) (r + 1) le_rfl * bdyTwist (r + 1) 0 ^ (r - 1) *
      (List.ofFn (fun k : Fin r ↦ bdyTwist (r + 1) k.succ)).prod := by
  set L₁ := List.ofFn (fun k : Fin r ↦
    framedPurePairGen (r + 1) 0 ⟨r - k.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
  set L₂ := List.ofFn (fun k : Fin r ↦ bdyTwist (r + 1) k.succ)
  obtain ⟨hL₁_p, hL₁_l, hL₁_r⟩ := list_prod_framedPure L₁ fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩; exact framedPurePairGen_mem_pure _ _ _
  obtain ⟨_, hL₂_l, hL₂_r⟩ := list_prod_framedPure L₂ fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩; exact bdyTwist_mem_pure _ _
  have hpow : bdyTwist (r + 1) 0 ^ (r - 1) = framedBraidOfFraming (r + 1)
      (fun i ↦ if i = 0 then ofAdd ((r - 1 : ℕ) : ℤ) else 1) := by
    rw [bdyTwist, ← map_pow]; congr 1; funext i; simp only [Pi.pow_apply]
    split_ifs <;> [rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]; exact one_pow _]
  have hsum_ind : ∀ (m a : ℕ), (List.ofFn (fun k : Fin m ↦ if a =
      k.val + 1 then (1 : ℤ) else 0)).sum
      = if 1 ≤ a ∧ a ≤ m then 1 else 0 := fun m a ↦ by
    induction m with
    | zero => simp; omega
    | succ m ih => rw [List.ofFn_succ', List.sum_concat]; simp only [Fin.val_castSucc, Fin.val_last]
                   rw [ih]; split_ifs <;> omega
  have hsum_rev : ∀ (m a : ℕ), (List.ofFn (fun k : Fin m ↦ (if a = 0 then (1 : ℤ) else 0) +
      (if a = m - k.val then 1 else 0))).sum =
      (if a = 0 then (m : ℤ) else 0) + (if 1 ≤ a ∧ a ≤ m then 1 else 0) := fun m a ↦ by
    induction m with
    | zero => simp; omega
    | succ m ih =>
      rw [List.ofFn_succ, List.sum_cons,
        show List.ofFn (fun k : Fin m ↦ (if a = 0 then (1 : ℤ) else 0) +
          (if a = m + 1 - k.succ.val then 1 else 0)) = List.ofFn (fun k : Fin m ↦
          (if a = 0 then (1 : ℤ) else 0) + (if a = m - k.val then 1 else 0)) from
          congrArg List.ofFn <| funext fun k ↦ by
            simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub],
        ih]; dsimp; split_ifs <;> omega
  ext i
  · rw [framedPure_mul_left hL₁_p,
      framedPure_mul_left (Subgroup.mul_mem _ (stdTwist_mem_pure _)
        (Subgroup.pow_mem _ (bdyTwist_mem_pure _ _) _)),
      framedPure_mul_left (stdTwist_mem_pure _), Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      toAdd_mul, toAdd_mul, toAdd_mul, hL₁_l i, hL₂_l i, hpow]
    have h1 : (L₁.map (fun x ↦ toAdd (x.left i))).sum =
        (if i.val = 0 then (r : ℤ) else 0) + (if 1 ≤ i.val ∧ i.val ≤ r then 1 else 0) := by
      rw [← hsum_rev r i.val]
      simp only [L₁, List.map_ofFn, Function.comp_def, framedPurePairGen_left, toAdd_mul,
        Fin.ext_iff, Fin.val_zero]; rfl
    have h2 : (L₂.map (fun x ↦ toAdd (x.left i))).sum = if 1 ≤ i.val ∧ i.val ≤ r then 1 else 0 := by
      rw [← hsum_ind r i.val]
      simp only [L₂, List.map_ofFn, Function.comp_def, bdyTwist_left, Fin.ext_iff, Fin.val_succ]
      rfl
    rw [h1, h2]; have hi := i.isLt
    simp only [shiftStdTwist_left, stdTwist_left, framedBraidOfFraming_left, Fin.ext_iff,
      Fin.val_zero]
    split_ifs <;> simp only [toAdd_ofAdd, toAdd_one] <;> omega
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
      hL₁_r, hL₂_r, hpow,
      show (L₁.map fun x ↦ x.right) = List.ofFn (fun k : Fin r ↦
        pureBraidGen (0 : Fin (r + 1)) ⟨r - k.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))) by
        simp [L₁, List.map_ofFn, Function.comp_def],
      show (L₂.map fun x ↦ x.right).prod = 1 by simp [L₂, List.map_ofFn, Function.comp_def]]
    simp only [shiftStdTwist_right, stdTwist_right, framedBraidOfFraming_right, prefixFullTwist_def,
      prefixIncl_refl, mul_one]; exact braid_daisy r

end FramedLanternAndDaisy

end TauCeti.BraidGroup
