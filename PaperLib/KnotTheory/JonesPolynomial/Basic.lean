module

public import TauCeti.KnotTheory.Homfly.Jones

import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.BraidWord.Stabilization
import TauCeti.KnotTheory.Markov.Skein
import TauCeti.KnotTheory.Markov.TristramLevine

import TauCeti.KnotTheory.Jimbo.ReducedTrace
import TauCeti.KnotTheory.Markov.Basic

/-!
# Closed Braids, Mirroring, Reversal, and the Jones Polynomial

This module develops mirror reflection and orientation reversal on Artin braid groups, braid words,
Markov braids, and Markov equivalence classes, together with the closed-braid Jones polynomial and
its skein characterization, Temperley–Lieb Markov trace and reduced HOMFLY comparisons, and mirror
and reversal symmetries.

## Main declarations

- `TauCeti.BraidGroup.mirror`, `TauCeti.BraidGroup.mirrorEquiv`: mirror automorphism of
  `BraidGroup n` sending `sigma i ↦ (sigma i)⁻¹`, with `BraidGroup.mirror_def`,
  `BraidGroup.mirror_sigma`, `BraidGroup.mirror_mirror`, `BraidGroup.mirror_involutive`,
  `BraidGroup.mirrorEquiv_apply`, `BraidGroup.mirrorEquiv_symm`,
  `BraidGroup.exponentSum_mirror`, `BraidGroup.permHom_mirror`, `BraidGroup.mirror_strandIncl`,
  `BraidGroup.mirror_castAdd`, and `BraidGroup.mirror_natAdd`.
- `TauCeti.BraidGroup.reverseOp`, `TauCeti.BraidGroup.reverse`: reversal anti-automorphism of
  `BraidGroup n` fixing each `sigma i` and reversing products, with `BraidGroup.reverseOp_def`,
  `BraidGroup.reverse_def`, `BraidGroup.reverse_one`, `BraidGroup.reverse_sigma`,
  `BraidGroup.reverse_mul`, `BraidGroup.reverse_inv`, `BraidGroup.reverse_pow`,
  `BraidGroup.reverse_zpow`, `BraidGroup.reverse_reverse`, `BraidGroup.reverse_involutive`,
  `BraidGroup.reverse_mirror`, `BraidGroup.exponentSum_reverse`, `BraidGroup.permHom_reverse`, and
  `BraidGroup.reverse_strandIncl`.
- `TauCeti.BraidWord.mirror`, `TauCeti.BraidWord.closure_mirror`,
  `TauCeti.BraidWord.toBraid_mirror`, `TauCeti.BraidWord.toBraid_reverse`: word-level crossing-sign
  negation and letter-order reversal and their compatibility with `BraidWord.toBraid` and
  `BraidWord.closure`.
- `TauCeti.MarkovBraid.mirror`, `TauCeti.MarkovBraid.reverse`, `TauCeti.MarkovBraid.IsKnot`,
  `TauCeti.MarkovBraid.IsAmphicheiral`: mirror reflection, reversal, knot predicate, and
  amphicheirality on `MarkovBraid`, with component-count identities
  (`MarkovBraid.componentCount_eq_orbitCount`, `MarkovBraid.componentCount_eq_card_components`,
  `MarkovBraid.componentCount_mirror`,
  `MarkovBraid.componentCount_reverse`, `MarkovBraid.componentCount_strandIncl`,
  `MarkovBraid.componentCount_pos`), Markov invariance (`IsMarkovMove.mirror`,
  `MarkovEquiv.mirror`, `markovEquiv_mirror_iff`, `MarkovEquiv.reverse`,
  `markovEquiv_reverse_iff`), nontriviality (`MarkovBraid.instNontrivial`), and non-vacuity
  witnesses (`MarkovBraid.isKnot_unknot`, `MarkovBraid.not_isKnot_two_unlink`,
  `MarkovBraid.isAmphicheiral_unknot`, `MarkovBraid.not_isAmphicheiral_trefoil`).
- `TauCeti.MarkovBraid.jonesPolynomial`, `TauCeti.jonesBraidInvariant`: closed-braid Jones
  polynomial in `ℤ[T;T⁻¹]` and its quotient invariant on `Quot MarkovEquiv`, with
  `IsMarkovMove.jonesPolynomial_eq`, `MarkovEquiv.jonesPolynomial_eq`,
  `MarkovBraid.jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial`,
  `MarkovBraid.eval₂_reducedHomfly_eq_eval₂_jonesPolynomial`,
  `MarkovBraid.jonesPolynomial_one_strand`, `MarkovBraid.jonesPolynomial_one`,
  `MarkovBraid.jonesPolynomial_sigma`, `MarkovBraid.jonesPolynomial_strandIncl`,
  `MarkovBraid.jonesPolynomial_skein`, `MarkovBraid.eq_jonesPolynomial_of_skein`,
  `MarkovBraid.jonesPolynomial_mirror`, `MarkovBraid.IsAmphicheiral.invert_jonesPolynomial`,
  `MarkovBraid.jonesPolynomial_reverse`, `MarkovBraid.jonesPolynomial_sigma_pow_three`, and
  `MarkovBraid.jonesPolynomial_sigma_inv_pow_three`.

## Source correspondence

-
  `TauCeti.BraidGroup.mirror`, `TauCeti.BraidGroup.reverse`, `TauCeti.MarkovBraid.jonesPolynomial`,
  `TauCeti.jonesBraidInvariant`.
-
  `TauCeti.BraidGroup.mirror`, `TauCeti.BraidGroup.mirror_def`, `TauCeti.BraidGroup.mirrorEquiv`,
  `TauCeti.BraidGroup.reverseOp`, `TauCeti.BraidGroup.reverseOp_def`,
  `TauCeti.BraidGroup.reverse`, `TauCeti.BraidGroup.reverse_def`,
  `TauCeti.BraidWord.mirror`, `TauCeti.BraidWord.mirror_def`,
  `TauCeti.MarkovBraid.mirror`, `TauCeti.MarkovBraid.mirror_def`,
  `TauCeti.MarkovBraid.reverse`, `TauCeti.MarkovBraid.reverse_def`,
  `TauCeti.MarkovBraid.IsKnot`, `TauCeti.MarkovBraid.isKnot_iff`,
  `TauCeti.MarkovBraid.IsAmphicheiral`, `TauCeti.MarkovBraid.isAmphicheiral_iff`,
  `TauCeti.MarkovBraid.isAmphicheiral_mirror_iff`,
  `TauCeti.MarkovBraid.jonesPolynomial`, `TauCeti.MarkovBraid.jonesPolynomial_def`,
  `TauCeti.jonesBraidInvariant`, `TauCeti.jonesBraidInvariant_def`.
-
  `TauCeti.BraidGroup.mirror_sigma`, `TauCeti.BraidGroup.mirror_mirror`,
  `TauCeti.BraidGroup.mirror_involutive`, `TauCeti.BraidGroup.exponentSum_mirror`,
  `TauCeti.BraidGroup.permHom_mirror`, `TauCeti.BraidGroup.mirror_strandIncl`,
  `TauCeti.BraidGroup.mirror_castAdd`, `TauCeti.BraidGroup.mirror_natAdd`,
  `TauCeti.BraidGroup.reverse_one`, `TauCeti.BraidGroup.reverse_sigma`,
  `TauCeti.BraidGroup.reverse_mul`, `TauCeti.BraidGroup.reverse_inv`,
  `TauCeti.BraidGroup.reverse_pow`, `TauCeti.BraidGroup.reverse_zpow`,
  `TauCeti.BraidGroup.reverse_reverse`, `TauCeti.BraidGroup.reverse_involutive`,
  `TauCeti.BraidGroup.reverse_mirror`, `TauCeti.BraidGroup.exponentSum_reverse`,
  `TauCeti.BraidGroup.permHom_reverse`, `TauCeti.BraidGroup.reverse_strandIncl`,
  `TauCeti.BraidWord.toBraid_mirror`, `TauCeti.BraidWord.closure_mirror`,
  `TauCeti.BraidWord.toBraid_reverse`, `TauCeti.MarkovBraid.componentCount_eq_orbitCount`,
  `TauCeti.MarkovBraid.componentCount_mirror`, `TauCeti.MarkovBraid.componentCount_reverse`,
  `TauCeti.MarkovBraid.componentCount_strandIncl`, `TauCeti.MarkovBraid.componentCount_pos`,
  `TauCeti.IsMarkovMove.mirror`, `TauCeti.MarkovEquiv.mirror`, `TauCeti.markovEquiv_mirror_iff`,
  `TauCeti.MarkovEquiv.reverse`, `TauCeti.markovEquiv_reverse_iff`.
-
  `TauCeti.MarkovBraid.jonesPolynomial_eq_of_toBraid_eq`,
  `TauCeti.MarkovBraid.jonesPolynomial_mk`, `TauCeti.IsMarkovMove.jonesPolynomial_eq`,
  `TauCeti.MarkovEquiv.jonesPolynomial_eq`, `TauCeti.jonesBraidInvariant_mk`,
  `TauCeti.MarkovBraid.jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial`,
  `TauCeti.MarkovBraid.eval₂_reducedHomfly_eq_eval₂_jonesPolynomial`,
  `TauCeti.MarkovBraid.jonesPolynomial_one_strand`, `TauCeti.MarkovBraid.jonesPolynomial_one`,
  `TauCeti.MarkovBraid.jonesPolynomial_sigma`, `TauCeti.MarkovBraid.jonesPolynomial_strandIncl`,
  `TauCeti.MarkovBraid.jonesPolynomial_skein`, `TauCeti.MarkovBraid.eq_jonesPolynomial_of_skein`,
  `TauCeti.MarkovBraid.jonesPolynomial_mirror`,
  `TauCeti.MarkovBraid.IsAmphicheiral.invert_jonesPolynomial`,
  `TauCeti.MarkovBraid.jonesPolynomial_reverse`,
  `TauCeti.MarkovBraid.jonesPolynomial_sigma_pow_three`,
  `TauCeti.MarkovBraid.jonesPolynomial_sigma_pow_three_inv`,
  `TauCeti.MarkovBraid.jonesPolynomial_sigma_inv_pow_three`.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti

namespace BraidGroup

section MirrorReverse

variable {n : ℕ}

/-- The mirror automorphism of the Artin braid group `BraidGroup n`, sending each standard
generator `sigma i` to its inverse `(sigma i)⁻¹`. -/
def mirror : BraidGroup n →* BraidGroup n :=
  lift (fun i ↦ (sigma i)⁻¹)
    (fun h ↦ by simpa only [mul_inv_rev] using congrArg Inv.inv (sigma_mul_sigma_comm h.symm))
    (fun h ↦ by simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv (sigma_braid h))

/-- Defining equation for `BraidGroup.mirror` via the universal property `BraidGroup.lift`. -/
theorem mirror_def :
    (mirror : BraidGroup n →* BraidGroup n) =
      lift (fun i ↦ (sigma i)⁻¹)
        (fun h ↦ by simpa only [mul_inv_rev] using congrArg Inv.inv (sigma_mul_sigma_comm h.symm))
        (fun h ↦ by simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv (sigma_braid h)) :=
  (rfl)

/-- Mirror reflection sends each Artin generator `sigma i` to its inverse `(sigma i)⁻¹`. -/
@[simp, grind =]
theorem mirror_sigma (i : Fin (n - 1)) : mirror (sigma i) = (sigma i)⁻¹ := by
  rw [mirror_def, lift_sigma]

/-- Applying mirror reflection twice on `BraidGroup n` returns the original braid. -/
@[simp, grind =]
theorem mirror_mirror (b : BraidGroup n) : mirror (mirror b) = b := by
  have h : (mirror (n := n)).comp mirror = MonoidHom.id (BraidGroup n) :=
    hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Mirror reflection on `BraidGroup n` is an involution. -/
theorem mirror_involutive : Function.Involutive (mirror (n := n)) :=
  mirror_mirror

variable (n) in
/-- Mirror reflection of `BraidGroup n` bundled as a multiplicative automorphism. -/
def mirrorEquiv : BraidGroup n ≃* BraidGroup n where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  map_mul' := map_mul mirror

/-- Evaluating `mirrorEquiv n` on a braid agrees with `BraidGroup.mirror`. -/
@[simp, grind =]
theorem mirrorEquiv_apply (b : BraidGroup n) : mirrorEquiv n b = mirror b :=
  (rfl)

/-- The mirror automorphism `mirrorEquiv n` is its own inverse. -/
@[simp, grind =]
theorem mirrorEquiv_symm : (mirrorEquiv n).symm = mirrorEquiv n :=
  MulEquiv.ext fun _ ↦ rfl

/-- Mirror reflection inverts the multiplicative exponent sum of an Artin braid. -/
@[simp]
theorem exponentSum_mirror (b : BraidGroup n) :
    ArtinGroup.exponentSum _ (mirror b) = (ArtinGroup.exponentSum _ b)⁻¹ := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul b b' hb hb' =>
    rw [map_mul, map_mul, hb, hb', map_mul, mul_inv_rev, mul_comm]
  | inv b hb => simp [hb]

/-- Mirror reflection preserves the underlying strand permutation of a braid. -/
@[simp]
theorem permHom_mirror (b : BraidGroup n) : permHom n (mirror b) = permHom n b := by
  have h : (permHom n).comp mirror = permHom n :=
    hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, mirror_sigma, map_inv, permHom_sigma,
        inv_eq_of_mul_eq_one_right (transposition_mul_self i)]
  exact DFunLike.congr_fun h b

/-- Mirror reflection commutes with adjoining an uncrossed top strand via `strandIncl`. -/
@[simp]
theorem mirror_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    mirror (strandIncl b) = strandIncl (mirror b) := by
  have h : (mirror (n := n + 2)).comp strandIncl = strandIncl.comp mirror :=
    hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Mirror reflection commutes with the bottom-strand inclusion `BraidGroup.castAdd`. -/
@[simp]
theorem mirror_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    mirror (castAdd m b) = castAdd m (mirror b) := by
  have h : (mirror (n := n + m + 1)).comp (castAdd m) = (castAdd m).comp mirror :=
    hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Mirror reflection commutes with the top-strand shift `BraidGroup.natAdd`. -/
@[simp]
theorem mirror_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    mirror (natAdd n b) = natAdd n (mirror b) := by
  have h : (mirror (n := n + m + 1)).comp (natAdd n) = (natAdd n).comp mirror :=
    hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- The reversal homomorphism from `BraidGroup n` to its multiplicative opposite group, sending
each standard generator `sigma i` to `MulOpposite.op (sigma i)`. -/
def reverseOp : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  lift (fun i ↦ MulOpposite.op (sigma i))
    (fun h ↦ MulOpposite.unop_injective (sigma_mul_sigma_comm h.symm))
    (fun h ↦ MulOpposite.unop_injective <| by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using sigma_braid h)

/-- Defining equation for `BraidGroup.reverseOp` via `BraidGroup.lift`. -/
theorem reverseOp_def :
    (reverseOp : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ) =
      lift (fun i ↦ MulOpposite.op (sigma i))
        (fun h ↦ MulOpposite.unop_injective (sigma_mul_sigma_comm h.symm))
        (fun h ↦ MulOpposite.unop_injective <| by
          simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using sigma_braid h) :=
  (rfl)

@[simp, grind =]
theorem reverseOp_sigma (i : Fin (n - 1)) :
    reverseOp (sigma i) = MulOpposite.op (sigma i) := by
  rw [reverseOp_def, lift_sigma]

/-- Reversal of an Artin braid, sending a product of generators to the product in the opposite
order without changing crossing signs. -/
def reverse (b : BraidGroup n) : BraidGroup n :=
  (reverseOp b).unop

/-- Defining equation for `BraidGroup.reverse` as `MulOpposite.unop` of `BraidGroup.reverseOp`. -/
theorem reverse_def (b : BraidGroup n) : reverse b = (reverseOp b).unop :=
  (rfl)

/-- Reversal fixes the trivial braid in `BraidGroup n`. -/
@[simp, grind =]
theorem reverse_one : reverse (1 : BraidGroup n) = 1 := by
  rw [reverse_def, map_one, MulOpposite.unop_one]

/-- Reversal fixes every standard Artin generator `sigma i`. -/
@[simp, grind =]
theorem reverse_sigma (i : Fin (n - 1)) : reverse (sigma i) = sigma i := by
  rw [reverse_def, reverseOp_sigma, MulOpposite.unop_op]

/-- Reversal reverses the order of multiplication in `BraidGroup n`. -/
@[simp]
theorem reverse_mul (a b : BraidGroup n) : reverse (a * b) = reverse b * reverse a := by
  rw [reverse_def, reverse_def, reverse_def, map_mul, MulOpposite.unop_mul]

/-- Reversal commutes with inversion in `BraidGroup n`. -/
@[simp]
theorem reverse_inv (b : BraidGroup n) : reverse b⁻¹ = (reverse b)⁻¹ := by
  rw [reverse_def, reverse_def, map_inv, MulOpposite.unop_inv]

/-- Reversal commutes with natural-number powers in `BraidGroup n`. -/
@[simp]
theorem reverse_pow (b : BraidGroup n) (k : ℕ) : reverse (b ^ k) = reverse b ^ k := by
  rw [reverse_def, reverse_def, map_pow, MulOpposite.unop_pow]

/-- Reversal commutes with integer powers in `BraidGroup n`. -/
@[simp]
theorem reverse_zpow (b : BraidGroup n) (k : ℤ) : reverse (b ^ k) = reverse b ^ k := by
  rw [reverse_def, reverse_def, map_zpow, MulOpposite.unop_zpow]

/-- Applying reversal twice on `BraidGroup n` returns the original braid. -/
@[simp, grind =]
theorem reverse_reverse (b : BraidGroup n) : reverse (reverse b) = b := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [reverse_mul, reverse_mul, ha, hb]
  | inv b hb => rw [reverse_inv, reverse_inv, hb]

/-- Reversal on `BraidGroup n` is an involution. -/
theorem reverse_involutive : Function.Involutive (reverse (n := n)) :=
  reverse_reverse

/-- Reversal and mirror reflection commute on `BraidGroup n`. -/
theorem reverse_mirror (b : BraidGroup n) : reverse (mirror b) = mirror (reverse b) := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [map_mul, reverse_mul, reverse_mul, map_mul, ha, hb]
  | inv b hb => rw [map_inv, reverse_inv, reverse_inv, map_inv, hb]

/-- Reversal preserves the exponent sum of an Artin braid. -/
@[simp]
theorem exponentSum_reverse (b : BraidGroup n) :
    ArtinGroup.exponentSum _ (reverse b) = ArtinGroup.exponentSum _ b := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [reverse_mul, map_mul, map_mul, ha, hb, mul_comm]
  | inv b hb => rw [reverse_inv, map_inv, map_inv, hb]

/-- Reversal inverts the underlying strand permutation of a braid. -/
@[simp]
theorem permHom_reverse (b : BraidGroup n) : permHom n (reverse b) = (permHom n b)⁻¹ := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [reverse_sigma, permHom_sigma,
      inv_eq_of_mul_eq_one_right (transposition_mul_self i)]
  | one => simp
  | mul a b ha hb => rw [reverse_mul, map_mul, map_mul, ha, hb, mul_inv_rev]
  | inv b hb => rw [reverse_inv, map_inv, hb, map_inv]

/-- Reversal commutes with adjoining an uncrossed top strand via `strandIncl`. -/
@[simp]
theorem reverse_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    reverse (strandIncl b) = strandIncl (reverse b) := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [map_mul, reverse_mul, reverse_mul, map_mul, ha, hb]
  | inv b hb => rw [map_inv, reverse_inv, reverse_inv, map_inv, hb]

end MirrorReverse

end BraidGroup

namespace BraidWord

open BraidGroup PDCode

variable {n : ℕ}

/-- Mirror reflection of a braid word, negating the crossing sign of every letter while preserving
letter order and strand indices. -/
def mirror (w : BraidWord n) : BraidWord n :=
  w.map fun x ↦ (x.1, -x.2)

/-- Defining equation for `BraidWord.mirror`. -/
theorem mirror_def (w : BraidWord n) : w.mirror = w.map fun x ↦ (x.1, -x.2) :=
  (rfl)

@[simp]
theorem mirror_nil : mirror ([] : BraidWord n) = [] :=
  (rfl)

@[simp]
theorem mirror_cons (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    mirror (x :: w) = (x.1, -x.2) :: w.mirror :=
  (rfl)

@[simp]
theorem mirror_append (u v : BraidWord n) : (u ++ v).mirror = u.mirror ++ v.mirror := by
  rw [mirror_def, mirror_def, mirror_def, List.map_append]

@[simp]
theorem mirror_mirror (w : BraidWord n) : w.mirror.mirror = w := by
  simp [mirror_def, Function.comp_def]

@[simp]
theorem length_mirror (w : BraidWord n) :
    List.length (α := Fin (n - 1) × ℤˣ) w.mirror = w.length :=
  List.length_map _

/-- Mirroring a braid word represents the mirror reflection of its Artin braid. -/
@[simp]
theorem toBraid_mirror (w : BraidWord n) : w.mirror.toBraid = BraidGroup.mirror w.toBraid := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [mirror_cons, toBraid_cons, toBraid_cons, ih, map_mul, map_zpow,
      BraidGroup.mirror_sigma, Units.val_neg, zpow_neg, inv_zpow]

private abbrev mirrorCross (w : BraidWord n) : Fin w.length ≃ Fin w.mirror.length :=
  finCongr (length_mirror w).symm

private theorem getElem_mirror (w : BraidWord n) (j : Fin w.length) :
    w.mirror[(mirrorCross w j).val] = (w[j.val].1, -w[j.val].2) := by
  have hval : (mirrorCross w j).val = j.val := rfl
  simp only [hval, mirror_def, List.getElem_map]

private theorem crossingsAt_mirror (w : BraidWord n) (p : Fin n) :
    w.mirror.crossingsAt p = (w.crossingsAt p).map (mirrorCross w) := by
  have hmono : StrictMono (mirrorCross w) := fun a b h ↦
    Fin.lt_def.mpr (by simp only [mirrorCross, finCongr_apply, Fin.val_cast]; exact Fin.lt_def.mp h)
  refine List.SortedLT.eq_of_mem_iff (sortedLT_crossingsAt w.mirror p)
    (hmono.sortedLT_listMap.mpr (sortedLT_crossingsAt w p)) fun j ↦ ?_
  obtain ⟨j, rfl⟩ := (mirrorCross w).surjective j
  simp only [mem_crossingsAt, getElem_mirror, List.mem_map, (mirrorCross w).injective.eq_iff,
    exists_eq_right]

private theorem nextCrossing_mirror (w : BraidWord n) (p : Fin n) (j : Fin w.length) :
    w.mirror.nextCrossing p (mirrorCross w j) = mirrorCross w (w.nextCrossing p j) := by
  rw [nextCrossing_def, crossingsAt_mirror, List.formPerm_map_apply (mirrorCross w).injective,
    nextCrossing_def]

private theorem incomingSlot_mirror (w : BraidWord n) {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) :
    w.mirror.incomingSlot (mirrorCross w j) p = w.incomingSlot j p := by
  have hs := w.mirror.incomingSlot_strand (mirrorCross w j)
  have hs' := w.mirror.incomingSlot_strandSucc (mirrorCross w j)
  rw [getElem_mirror] at hs hs'
  rcases w.mem_crossingsAt.1 hj with rfl | rfl
  · rw [hs, incomingSlot_strand]
  · rw [hs', incomingSlot_strandSucc]

private theorem outgoingSlot_mirror (w : BraidWord n) {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) :
    w.mirror.outgoingSlot (mirrorCross w j) p = w.outgoingSlot j p := by
  have hs := w.mirror.outgoingSlot_strand (mirrorCross w j)
  have hs' := w.mirror.outgoingSlot_strandSucc (mirrorCross w j)
  rw [getElem_mirror] at hs hs'
  rcases w.mem_crossingsAt.1 hj with rfl | rfl
  · rw [hs, outgoingSlot_strand]
  · rw [hs', outgoingSlot_strandSucc]

/-- The oriented closure diagram of a mirrored braid word is the mirror of the oriented closure
diagram of the original word, relabelled along the equality of word lengths. -/
@[simp]
theorem closure_mirror (w : BraidWord n) :
    w.mirror.closure = w.closure.mirror.relabel
      (crossingBlockEquiv (finCongr (length_mirror w).symm))
      (finCongr (length_mirror w).symm) := by
  apply OrientedPDCode.ext
  · apply PDCode.ext
    · rw [halfEdge_closure]
      refine Equiv.ext fun h ↦ ?_
      obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
      simp
    · refine edgePair_closure_eq_of_outgoingSlot _ fun j p hj ↦ ?_
      obtain ⟨j, rfl⟩ := (mirrorCross w).surjective j
      have hj' : j ∈ w.crossingsAt p := by
        simpa [crossingsAt_mirror, (mirrorCross w).injective.eq_iff] using hj
      have hnext := w.nextCrossing_mem_crossingsAt_iff.mpr hj'
      have hlhs := edgePair_closure_outgoingSlot w.mirror hj
      rw [outgoingSlot_mirror w hj', nextCrossing_mirror, incomingSlot_mirror w hnext] at hlhs
      have hrhs := edgePair_closure_outgoingSlot w hj'
      simp only [crossing_closure] at hlhs hrhs
      rw [outgoingSlot_mirror w hj', hlhs,
        ← crossingBlockEquiv_apply_crossingSlotEquiv (finCongr (length_mirror w).symm) j,
        ← crossingBlockEquiv_apply_crossingSlotEquiv (finCongr (length_mirror w).symm)
          (w.nextCrossing p j),
        OrientedPDCode.relabel_toPDCode, PDCode.relabel_edgePair,
        PerfectMatching.congr_val_apply_apply, OrientedPDCode.mirror_toPDCode,
        PDCode.mirror_edgePair, hrhs]
    · simp only [crossinglessComponentCount_closure, crossingsAt_mirror, List.map_eq_nil_iff,
        OrientedPDCode.relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
        OrientedPDCode.mirror_toPDCode, PDCode.mirror_crossinglessComponentCount]
    · funext j
      obtain ⟨j, rfl⟩ := (mirrorCross w).surjective j
      simp only [overPair_closure, getElem_mirror, OrientedPDCode.relabel_toPDCode,
        PDCode.relabel_overPair, Equiv.symm_apply_apply, OrientedPDCode.mirror_toPDCode,
        PDCode.mirror_overPair]
      rcases Int.units_eq_one_or w[j.val].2 with h | h <;> simp [h]
  · funext h
    obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
    rw [orientation_closure, OrientedPDCode.relabel_orientation, crossingBlockEquiv_symm,
      crossingBlockEquiv_apply_crossingSlotEquiv, OrientedPDCode.mirror_orientation,
      orientation_closure]
  · simp only [crossinglessComponents_closure, crossingsAt_mirror, List.map_eq_nil_iff,
      OrientedPDCode.relabel_crossinglessComponents, OrientedPDCode.mirror_crossinglessComponents]

/-- Reversing the order of letters in a braid word represents the reversed braid. -/
@[simp]
theorem toBraid_reverse (w : BraidWord n) :
    toBraid w.reverse = BraidGroup.reverse w.toBraid := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.reverse_cons, toBraid_append, ih, toBraid_cons, toBraid_nil, mul_one,
      toBraid_cons, BraidGroup.reverse_mul, BraidGroup.reverse_zpow, BraidGroup.reverse_sigma]

end BraidWord

namespace MarkovBraid

open BraidGroup

/-- `MarkovBraid` is nontrivial, witnessed by the one-strand and two-strand trivial braids. -/
instance instNontrivial : Nontrivial MarkovBraid :=
  ⟨⟨0, 1⟩, ⟨1, 1⟩, fun h ↦ by cases h⟩

/-- Mirror reflection of a Markov braid, preserving the strand count and applying
`BraidGroup.mirror` to the underlying braid. -/
@[expose] def mirror (β : MarkovBraid) : MarkovBraid :=
  ⟨β.predStrands, BraidGroup.mirror β.braid⟩

/-- Defining equation for `MarkovBraid.mirror`. -/
theorem mirror_def (β : MarkovBraid) :
    β.mirror = ⟨β.predStrands, BraidGroup.mirror β.braid⟩ :=
  (rfl)

@[simp, grind =]
theorem predStrands_mirror (β : MarkovBraid) : β.mirror.predStrands = β.predStrands :=
  (rfl)

@[simp, grind =]
theorem braid_mirror (β : MarkovBraid) : β.mirror.braid = BraidGroup.mirror β.braid :=
  (rfl)

@[simp, grind =]
theorem mirror_mk (n : ℕ) (b : BraidGroup (n + 1)) :
    mirror ⟨n, b⟩ = ⟨n, BraidGroup.mirror b⟩ :=
  (rfl)

@[simp, grind =]
theorem mirror_mirror (β : MarkovBraid) : β.mirror.mirror = β := by
  cases β
  simp

/-- Reversal of a Markov braid, preserving the strand count and applying `BraidGroup.reverse` to
the underlying braid. -/
@[expose] def reverse (β : MarkovBraid) : MarkovBraid :=
  ⟨β.predStrands, BraidGroup.reverse β.braid⟩

/-- Defining equation for `MarkovBraid.reverse`. -/
theorem reverse_def (β : MarkovBraid) :
    β.reverse = ⟨β.predStrands, BraidGroup.reverse β.braid⟩ :=
  (rfl)

@[simp, grind =]
theorem predStrands_reverse (β : MarkovBraid) : β.reverse.predStrands = β.predStrands :=
  (rfl)

@[simp, grind =]
theorem braid_reverse (β : MarkovBraid) : β.reverse.braid = BraidGroup.reverse β.braid :=
  (rfl)

@[simp, grind =]
theorem reverse_mk (n : ℕ) (b : BraidGroup (n + 1)) :
    reverse ⟨n, b⟩ = ⟨n, BraidGroup.reverse b⟩ :=
  (rfl)

@[simp, grind =]
theorem reverse_reverse (β : MarkovBraid) : β.reverse.reverse = β := by
  cases β
  simp

/-- Reversal and mirror reflection commute on Markov braids. -/
theorem reverse_mirror (β : MarkovBraid) : β.mirror.reverse = β.reverse.mirror := by
  cases β
  simp [BraidGroup.reverse_mirror]

/-- The closure component count of a Markov braid equals the orbit count of its underlying strand
permutation. -/
theorem componentCount_eq_orbitCount (β : MarkovBraid) :
    β.componentCount = orbitCount (permHom (β.predStrands + 1) β.braid) := by
  classical
  let π := permHom (β.predStrands + 1) β.braid
  have heval := β.eval₂_jimboReducedLaurent_mul_sum (R := ℤ) 2 (1 : ℤˣ)
  rw [β.eval₂_jimboReducedLaurent_one (R := ℤ) 2] at heval
  have hsum_w : (∑ a : Fin 2, TauCeti.KnotTheory.jimboWeight (1 : ℤˣ) a : ℤ) = 2 := by
    simp [TauCeti.KnotTheory.jimboWeight_one]
  have hpos : 0 < β.componentCount := componentCount_pos β
  have hlhs : ((2 : ℕ) : ℤ) ^ (β.componentCount - 1) * 2 = (2 : ℤ) ^ β.componentCount := by
    rw [Nat.cast_ofNat, ← pow_succ, Nat.sub_add_cancel hpos]
  rw [hsum_w, hlhs, jimboTrace_def, one_pow, one_zpow, Units.val_one, one_mul,
    TauCeti.KnotTheory.jimboWeightedTrace_eq_sum] at heval
  have hrhs :
      (∑ w : Fin (β.predStrands + 1) → Fin 2,
          (TauCeti.KnotTheory.jimbo (Fin 2) (1 : ℤˣ) β.braid :
            Module.End ℤ ((Fin (β.predStrands + 1) → Fin 2) →₀ ℤ))
              (Finsupp.single w 1) w *
            ∏ i, TauCeti.KnotTheory.jimboWeight (1 : ℤˣ) (w i)) =
        ((Finset.univ.filter fun w : Fin (β.predStrands + 1) → Fin 2 ↦
          w ∘ ⇑π⁻¹ = w).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [TauCeti.KnotTheory.jimbo_one_apply_single]
    simp only [TauCeti.KnotTheory.jimboWeight_one, Finset.prod_const_one, mul_one,
      Finsupp.single_apply, eq_comm (a := w)]
    dsimp only [π]
    split_ifs <;> simp
  let e : (Quotient (Equiv.Perm.SameCycle.setoid π) → Fin 2) ≃
      {w : Fin (β.predStrands + 1) → Fin 2 // w ∘ ⇑π⁻¹ = w} :=
    { toFun := fun f ↦ ⟨f ∘ Quotient.mk _, by
        funext x
        exact congrArg f (Quotient.sound ⟨1, by simp⟩)⟩
      invFun := fun w ↦ Quotient.lift w.val fun x y hxy ↦ by
        have hstep (z : Fin (β.predStrands + 1)) : w.val (π z) = w.val z := by
          simpa using (congrFun w.property (π z)).symm
        have hzpow (k : ℤ) : ∀ z, w.val ((π ^ k) z) = w.val z := by
          induction k using Int.induction_on with
          | zero => intro z; simp
          | succ k ih => intro z; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih (π z), hstep]
          | pred k ih =>
            intro z
            have hinv : w.val (π⁻¹ z) = w.val z := congrFun w.property z
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih (π⁻¹ z), hinv]
        obtain ⟨k, rfl⟩ := hxy
        exact (hzpow k x).symm
      left_inv := fun f ↦ by funext q; induction q using Quotient.ind; rfl
      right_inv := fun w ↦ by ext x; rfl }
  have hcard :
      (Finset.univ.filter fun w : Fin (β.predStrands + 1) → Fin 2 ↦ w ∘ ⇑π⁻¹ = w).card =
        2 ^ orbitCount π := by
    rw [Finset.card_filter, Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
      Fintype.card_congr e.symm, Fintype.card_fun, Fintype.card_fin, orbitCount_def,
      Nat.card_eq_fintype_card]
  rw [hrhs, hcard] at heval
  have heq : ((2 ^ β.componentCount : ℕ) : ℤ) = ((2 ^ orbitCount π : ℕ) : ℤ) := by
    simpa using heval
  exact Nat.pow_right_injective (by decide : 1 < 2) (Int.ofNat.inj heq)

/-- The closure component count of a Markov braid equals the cardinality of `β.Components`. -/
theorem componentCount_eq_card_components (β : MarkovBraid) :
    β.componentCount = Nat.card β.Components := by
  rw [componentCount_eq_orbitCount, orbitCount_def]

/-- Mirror reflection preserves the closure component count of a Markov braid. -/
@[simp]
theorem componentCount_mirror (β : MarkovBraid) :
    β.mirror.componentCount = β.componentCount := by
  rcases β with ⟨n, b⟩
  rw [mirror_mk, componentCount_eq_orbitCount, componentCount_eq_orbitCount]
  simp

/-- Reversal preserves the closure component count of a Markov braid. -/
@[simp]
theorem componentCount_reverse (β : MarkovBraid) :
    β.reverse.componentCount = β.componentCount := by
  rcases β with ⟨n, b⟩
  rw [reverse_mk, componentCount_eq_orbitCount, componentCount_eq_orbitCount]
  simp

end MarkovBraid

/-- Mirror reflection preserves single Markov moves, exchanging positive and negative
stabilizations. -/
theorem IsMarkovMove.mirror {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    IsMarkovMove β.mirror γ.mirror := by
  cases h with
  | conj b c =>
    simpa only [MarkovBraid.mirror_mk, map_mul, map_inv] using
      IsMarkovMove.conj (BraidGroup.mirror b) (BraidGroup.mirror c)
  | stabilize b =>
    simpa only [MarkovBraid.mirror_mk, map_mul, BraidGroup.mirror_strandIncl,
      BraidGroup.mirror_sigma] using IsMarkovMove.stabilizeInv (BraidGroup.mirror b)
  | stabilizeInv b =>
    simpa only [MarkovBraid.mirror_mk, map_mul, map_inv, BraidGroup.mirror_strandIncl,
      BraidGroup.mirror_sigma, inv_inv] using IsMarkovMove.stabilize (BraidGroup.mirror b)

/-- Mirror reflection preserves Markov equivalence. -/
theorem MarkovEquiv.mirror {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovEquiv β.mirror γ.mirror :=
  h.induction (fun hm ↦ hm.mirror.markovEquiv) (fun _ ↦ MarkovEquiv.refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Two Markov braids are Markov equivalent if and only if their mirror images are. -/
@[simp]
theorem markovEquiv_mirror_iff {β γ : MarkovBraid} :
    MarkovEquiv β.mirror γ.mirror ↔ MarkovEquiv β γ :=
  ⟨fun h ↦ by simpa using h.mirror, MarkovEquiv.mirror⟩

private theorem IsMarkovMove.markovEquiv_reverse {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    MarkovEquiv β.reverse γ.reverse := by
  open BraidGroup in
  cases h with
  | conj b c =>
    have hc := (IsMarkovMove.conj (reverse b) (reverse c)⁻¹).markovEquiv
    have heq : (reverse c)⁻¹ * reverse b * ((reverse c)⁻¹)⁻¹ =
        reverse (c * b * c⁻¹) := by simp [mul_assoc]
    simpa only [MarkovBraid.reverse_mk, ← heq] using hc
  | stabilize b =>
    have hc := (IsMarkovMove.conj (strandIncl (reverse b) * sigma (Fin.last _))
      (sigma (Fin.last _))).markovEquiv
    have heq : sigma (Fin.last _) * (strandIncl (reverse b) * sigma (Fin.last _)) *
        (sigma (Fin.last _))⁻¹ = sigma (Fin.last _) * strandIncl (reverse b) := by
      group
    rw [heq] at hc
    simpa only [MarkovBraid.reverse_mk, reverse_mul, reverse_sigma, reverse_strandIncl] using
      hc.trans (IsMarkovMove.stabilize (reverse b)).markovEquiv
  | stabilizeInv b =>
    have hc := (IsMarkovMove.conj (strandIncl (reverse b) * (sigma (Fin.last _))⁻¹)
      (sigma (Fin.last _))⁻¹).markovEquiv
    have heq : (sigma (Fin.last _))⁻¹ * (strandIncl (reverse b) * (sigma (Fin.last _))⁻¹) *
        ((sigma (Fin.last _))⁻¹)⁻¹ = (sigma (Fin.last _))⁻¹ * strandIncl (reverse b) := by
      group
    rw [heq] at hc
    simpa only [MarkovBraid.reverse_mk, reverse_mul, reverse_inv, reverse_sigma,
      reverse_strandIncl] using hc.trans (IsMarkovMove.stabilizeInv (reverse b)).markovEquiv

/-- Reversal preserves Markov equivalence. -/
theorem MarkovEquiv.reverse {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovEquiv β.reverse γ.reverse :=
  h.induction (fun hm ↦ hm.markovEquiv_reverse) (fun _ ↦ MarkovEquiv.refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Two Markov braids are Markov equivalent if and only if their reversals are. -/
@[simp]
theorem markovEquiv_reverse_iff {β γ : MarkovBraid} :
    MarkovEquiv β.reverse γ.reverse ↔ MarkovEquiv β γ :=
  ⟨fun h ↦ by simpa using h.reverse, MarkovEquiv.reverse⟩

namespace MarkovBraid

open BraidGroup

/-- A Markov braid presents a knot when its closure has exactly one component. -/
def IsKnot (β : MarkovBraid) : Prop :=
  β.componentCount = 1

/-- A Markov braid presents a knot if and only if its closure has one component. -/
@[simp, grind =]
theorem isKnot_iff (β : MarkovBraid) : β.IsKnot ↔ β.componentCount = 1 :=
  Iff.rfl

/-- Presenting a knot is invariant under Markov equivalence. -/
theorem _root_.TauCeti.MarkovEquiv.isKnot_iff {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    β.IsKnot ↔ γ.IsKnot := by
  simp [h.componentCount_eq]

/-- Mirror reflection preserves the knot predicate on Markov braids. -/
theorem isKnot_mirror_iff (β : MarkovBraid) : β.mirror.IsKnot ↔ β.IsKnot := by
  simp

/-- Reversal preserves the knot predicate on Markov braids. -/
theorem isKnot_reverse_iff (β : MarkovBraid) : β.reverse.IsKnot ↔ β.IsKnot := by
  simp

/-- The one-strand trivial braid presents a knot (the unknot). -/
theorem isKnot_unknot : (⟨0, 1⟩ : MarkovBraid).IsKnot := by
  simp

/-- The two-strand trivial braid has two components and therefore does not present a knot. -/
theorem not_isKnot_two_unlink : ¬ (⟨1, 1⟩ : MarkovBraid).IsKnot := by
  simp

/-- A Markov braid is amphicheiral when it is Markov equivalent to its mirror image. -/
def IsAmphicheiral (β : MarkovBraid) : Prop :=
  MarkovEquiv β β.mirror

/-- A Markov braid is amphicheiral if and only if it is Markov equivalent to its mirror image. -/
@[simp, grind =]
theorem isAmphicheiral_iff (β : MarkovBraid) : β.IsAmphicheiral ↔ MarkovEquiv β β.mirror :=
  Iff.rfl

/-- Amphicheirality is invariant under Markov equivalence. -/
theorem _root_.TauCeti.MarkovEquiv.isAmphicheiral_iff {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) :
    β.IsAmphicheiral ↔ γ.IsAmphicheiral :=
  ⟨fun hβ ↦ h.symm.trans (hβ.trans h.mirror), fun hγ ↦ h.trans (hγ.trans h.symm.mirror)⟩

/-- Mirror reflection preserves amphicheirality on Markov braids. -/
theorem isAmphicheiral_mirror_iff (β : MarkovBraid) :
    β.mirror.IsAmphicheiral ↔ β.IsAmphicheiral := by
  simp only [isAmphicheiral_iff, mirror_mirror]
  exact ⟨MarkovEquiv.symm, MarkovEquiv.symm⟩

/-- The one-strand unknot braid is amphicheiral. -/
theorem isAmphicheiral_unknot : (⟨0, 1⟩ : MarkovBraid).IsAmphicheiral := by
  simpa using MarkovEquiv.refl ⟨0, 1⟩

/-- The right-handed trefoil braid `(1, σ₀³)` is chiral (not amphicheiral). -/
theorem not_isAmphicheiral_trefoil : ¬ (⟨1, sigma 0 ^ 3⟩ : MarkovBraid).IsAmphicheiral := by
  simpa using not_markovEquiv_sigma_pow_three_sigma_inv_pow_three

end MarkovBraid

namespace MarkovBraid

open BraidGroup BraidWord LaurentPolynomial TemperleyLieb

/-- The Jones polynomial `V(β) ∈ ℤ[T;T⁻¹]` of a Markov braid `β`, defined via the oriented
closure diagram of any braid word representing `β`. -/
noncomputable def jonesPolynomial (β : MarkovBraid) : ℤ[T;T⁻¹] :=
  liftWord (fun w ↦ w.closure.jonesPolynomial) β

/-- Defining equation for `MarkovBraid.jonesPolynomial`. -/
theorem jonesPolynomial_def (β : MarkovBraid) :
    β.jonesPolynomial = liftWord (fun w ↦ w.closure.jonesPolynomial) β :=
  (rfl)

private theorem jonesPolynomial_closure_eq_of_toBraid_eq {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : w.toBraid = w'.toBraid) : w.closure.jonesPolynomial = w'.closure.jonesPolynomial :=
  (reidemeisterEquiv_closure_of_toBraid_eq h).jonesPolynomial_eq

/-- The Jones polynomial of a Markov braid is computed by the closure of any representing braid
word. -/
theorem jonesPolynomial_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    β.jonesPolynomial = w.closure.jonesPolynomial := by
  rw [jonesPolynomial_def]
  exact liftWord_eq_of_toBraid_eq _ jonesPolynomial_closure_eq_of_toBraid_eq hw

/-- The closed-braid Jones polynomial of `⟨n, w.toBraid⟩` equals that of `w.closure`. -/
@[simp, grind =]
theorem jonesPolynomial_mk {n : ℕ} (w : BraidWord (n + 1)) :
    jonesPolynomial ⟨n, w.toBraid⟩ = w.closure.jonesPolynomial :=
  jonesPolynomial_eq_of_toBraid_eq (β := ⟨n, w.toBraid⟩) rfl

end MarkovBraid

/-- A single Markov move preserves the closed-braid Jones polynomial. -/
theorem IsMarkovMove.jonesPolynomial_eq {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    β.jonesPolynomial = γ.jonesPolynomial := by
  rw [MarkovBraid.jonesPolynomial_def, MarkovBraid.jonesPolynomial_def]
  exact h.liftWord_eq _
    (fun hw ↦ (BraidWord.reidemeisterEquiv_closure_of_toBraid_eq hw).jonesPolynomial_eq)
    (fun w k ↦ (BraidWord.reidemeisterEquiv_closure_rotate w k).jonesPolynomial_eq.symm)
    (fun w ε ↦ (BraidWord.reidemeisterEquiv_closure_stabilize w ε).jonesPolynomial_eq)

/-- Markov-equivalent braids have equal Jones polynomials. -/
theorem MarkovEquiv.jonesPolynomial_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    β.jonesPolynomial = γ.jonesPolynomial :=
  h.induction IsMarkovMove.jonesPolynomial_eq (fun _ ↦ rfl) (fun _ ih ↦ ih.symm)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- The closed-braid Jones polynomial descended to the quotient `Quot MarkovEquiv` of Markov
equivalence classes. -/
noncomputable def jonesBraidInvariant : Quot MarkovEquiv → ℤ[T;T⁻¹] :=
  Quot.lift MarkovBraid.jonesPolynomial fun _ _ h ↦ h.jonesPolynomial_eq

/-- Defining equation for `jonesBraidInvariant`. -/
theorem jonesBraidInvariant_def :
    jonesBraidInvariant =
      Quot.lift MarkovBraid.jonesPolynomial fun _ _ h ↦ h.jonesPolynomial_eq :=
  (rfl)

/-- Evaluating `jonesBraidInvariant` on the Markov class of `β` returns `β.jonesPolynomial`. -/
@[simp, grind =]
theorem jonesBraidInvariant_mk (β : MarkovBraid) :
    jonesBraidInvariant (Quot.mk MarkovEquiv β) = β.jonesPolynomial :=
  (rfl)

namespace MarkovBraid

open BraidGroup BraidWord LaurentPolynomial TemperleyLieb

/-- Over any commutative ring `R` and unit `a : Rˣ`, the writhe-normalized Temperley–Lieb Markov
trace equals `δ(a) = -(a² + a⁻²)` times `V(β)` evaluated at `T ↦ a⁻²`. -/
theorem jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial {R : Type*} [CommRing R]
    (β : MarkovBraid) (a : Rˣ) :
    β.jonesTrace a =
      jonesDelta a * eval₂ (Int.castRingHom R) (a⁻¹ ^ 2) β.jonesPolynomial := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [jonesPolynomial_mk, jonesTrace_toBraid_eq_eval₂_jonesPolynomial]

/-- Over any field `K`, commutative ring `R`, ring homomorphism `φ : K →+* R`, and units
`A, u : Rˣ` satisfying `u = A⁻² - A²`, the reduced HOMFLY polynomial specializes at
`z ↦ u, a ↦ A⁴` to the Jones polynomial evaluated at `T ↦ A⁻²`. -/
theorem eval₂_reducedHomfly_eq_eval₂_jonesPolynomial {K : Type*} [Field K] {R : Type*}
    [CommRing R] (β : MarkovBraid) (φ : K →+* R) (A u : Rˣ)
    (hu : (u : R) = ((A⁻¹ : Rˣ) : R) ^ 2 - (A : R) ^ 2) :
    eval₂ (eval₂ φ u) (A ^ 4) (β.reducedHomfly K) =
      eval₂ (Int.castRingHom R) (A⁻¹ ^ 2) β.jonesPolynomial := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [jonesPolynomial_mk, eval₂_reducedHomfly_toBraid φ A u hu w]

private theorem jonesDelta_genericUnit_ne_zero :
    jonesDelta (genericUnit ℤ) ≠ 0 := by
  intro h
  rw [jonesDelta_def, genericUnit_val, genericUnit_inv, T_pow, T_pow] at h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 2) h
  norm_num [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add] at hc

private theorem eval₂_genericUnit_inv_sq_T (k : ℤ) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) (T k) = T (-2 * k) := by
  have hk : ((genericUnit ℤ)⁻¹ ^ 2) ^ k = (genericUnit ℤ) ^ (-2 * k) := by
    rw [← zpow_natCast, ← zpow_mul, inv_zpow, ← zpow_neg]
    congr 1
    omega
  rw [eval₂_T, hk, genericUnit_zpow_val]

private theorem eq_of_jonesDelta_genericUnit_mul_eval₂_eq {p q : ℤ[T;T⁻¹]}
    (h :
      jonesDelta (genericUnit ℤ) *
          eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) p =
        jonesDelta (genericUnit ℤ) *
          eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) q) :
    p = q := by
  have heval := mul_left_cancel₀ jonesDelta_genericUnit_ne_zero h
  have hu : (genericUnit ℤ)⁻¹ ^ 2 = (isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2 := by
    apply Units.ext
    rw [val_isUnit_T_unit_inv_pow, Units.val_pow_eq_pow_val, genericUnit_inv, T_pow]
    norm_num
  have hcast : Int.castRingHom ℤ[T;T⁻¹] = C := Subsingleton.elim _ _
  rw [hu, hcast] at heval
  exact eval₂_C_inv_pow_injective two_ne_zero heval

/-- Every one-strand Markov braid has Jones polynomial `1`. -/
@[simp]
theorem jonesPolynomial_one_strand (b : BraidGroup 1) : jonesPolynomial ⟨0, b⟩ = 1 := by
  apply eq_of_jonesDelta_genericUnit_mul_eval₂_eq
  rw [← jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial, jonesTrace_one_strand, map_one,
    mul_one]

/-- Adjoining an uncrossed top strand multiplies the Jones polynomial by `-(T + T⁻¹)`. -/
@[simp]
theorem jonesPolynomial_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    jonesPolynomial ⟨n + 1, BraidGroup.strandIncl b⟩ =
      -(T 1 + T (-1)) * jonesPolynomial ⟨n, b⟩ := by
  apply eq_of_jonesDelta_genericUnit_mul_eval₂_eq
  have hloop :
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((genericUnit ℤ)⁻¹ ^ 2) (-(T 1 + T (-1))) =
        jonesDelta (genericUnit ℤ) := by
    rw [map_neg, map_add, eval₂_genericUnit_inv_sq_T, eval₂_genericUnit_inv_sq_T,
      jonesDelta_def, genericUnit_val, genericUnit_inv, T_pow, T_pow]
    norm_num
    exact add_comm _ _
  rw [← jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial, jonesTrace_strandIncl,
    jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial, map_mul, hloop, mul_left_comm]

/-- The `(n + 1)`-component unlink `(n, 1)` has Jones polynomial `(-(T + T⁻¹)) ^ n`. -/
@[simp]
theorem jonesPolynomial_one (n : ℕ) :
    jonesPolynomial ⟨n, 1⟩ = (-(T 1 + T (-1))) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : BraidGroup (n + 2)) = BraidGroup.strandIncl (1 : BraidGroup (n + 1)) :=
      (map_one BraidGroup.strandIncl).symm
    rw [h1, jonesPolynomial_strandIncl, ih, pow_succ']

/-- The single positive crossing `(1, σ₀)` on two strands has Jones polynomial `1`. -/
@[simp]
theorem jonesPolynomial_sigma : jonesPolynomial ⟨1, sigma 0⟩ = 1 := by
  have h : MarkovEquiv ⟨1, sigma 0⟩ ⟨0, 1⟩ := markovEquiv_sigma_last_one_one
  rw [h.jonesPolynomial_eq, jonesPolynomial_one_strand]

/-- Two-sided Jones skein relation on closed braids:
`T⁻² V(n, b σᵢ c) - T² V(n, b σᵢ⁻¹ c) = (T - T⁻¹) V(n, b c)`. -/
theorem jonesPolynomial_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    T (-2) * jonesPolynomial ⟨n, b * sigma (n := n + 1) i * c⟩ -
        T 2 * jonesPolynomial ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ =
      (T 1 - T (-1)) * jonesPolynomial ⟨n, b * c⟩ := by
  apply eq_of_jonesDelta_genericUnit_mul_eval₂_eq
  have htr := jonesTrace_skein (genericUnit ℤ) b c i
  rw [jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial,
    jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial,
    jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial] at htr
  simp only [genericUnit_val, genericUnit_inv, T_pow,
    show ((4 : ℕ) : ℤ) * 1 = 4 by norm_num, show ((4 : ℕ) : ℤ) * -1 = -4 by norm_num,
    show ((2 : ℕ) : ℤ) * -1 = -2 by norm_num, show ((2 : ℕ) : ℤ) * 1 = 2 by norm_num] at htr
  simp only [map_sub, map_mul, eval₂_genericUnit_inv_sq_T,
    show (-2 * -2 : ℤ) = 4 by norm_num, show (-2 * 2 : ℤ) = -4 by norm_num,
    show (-2 * 1 : ℤ) = -2 by norm_num, show (-2 * -1 : ℤ) = 2 by norm_num]
  linear_combination htr

/-- Skein uniqueness characterization of `MarkovBraid.jonesPolynomial`: any Markov-invariant
function `F : MarkovBraid → ℤ[T;T⁻¹]` satisfying `F ⟨0, 1⟩ = 1`, the strand-inclusion rule with
factor `-(T 1 + T (-1))`, and the left-context Jones skein relation equals `jonesPolynomial`. -/
theorem eq_jonesPolynomial_of_skein {F : MarkovBraid → ℤ[T;T⁻¹]}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T (-2) * F ⟨n, sigma (n := n + 1) i * c⟩ -
          T 2 * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        (T 1 - T (-1)) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)),
      F ⟨n + 1, BraidGroup.strandIncl b⟩ = -(T 1 + T (-1)) * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = 1) :
    F = jonesPolynomial := by
  let x : ℤ[T;T⁻¹]ˣ := (isUnit_T (-2)).unit
  have hx : (x : ℤ[T;T⁻¹]) = T (-2) := IsUnit.unit_spec _
  have hxinv : ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hx, ← T_add]; simp)
  refine eq_of_skein x (T 1 - T (-1)) (-(T 1 + T (-1))) hF
    (fun _ _ h ↦ h.jonesPolynomial_eq)
    (fun n c i ↦ by simpa only [smul_eq_mul, hx, hxinv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, hx, hxinv, one_mul] using jonesPolynomial_skein 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using jonesPolynomial_strandIncl b)
    (h₁.trans (jonesPolynomial_one_strand 1).symm)

/-- Mirroring a Markov braid substitutes `T ↦ T⁻¹` in its Jones polynomial. -/
@[simp]
theorem jonesPolynomial_mirror (β : MarkovBraid) :
    β.mirror.jonesPolynomial = LaurentPolynomial.invert β.jonesPolynomial := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [mirror_mk, ← toBraid_mirror, jonesPolynomial_mk, jonesPolynomial_mk, closure_mirror,
    OrientedPDCode.jonesPolynomial_relabel, OrientedPDCode.jonesPolynomial_mirror]

/-- The Jones polynomial of an amphicheiral Markov braid is invariant under `T ↦ T⁻¹`. -/
theorem IsAmphicheiral.invert_jonesPolynomial {β : MarkovBraid} (h : β.IsAmphicheiral) :
    LaurentPolynomial.invert β.jonesPolynomial = β.jonesPolynomial := by
  rw [← jonesPolynomial_mirror, h.symm.jonesPolynomial_eq]

/-- Reversing a Markov braid leaves its Jones polynomial unchanged. -/
@[simp]
theorem jonesPolynomial_reverse (β : MarkovBraid) :
    β.reverse.jonesPolynomial = β.jonesPolynomial := by
  have h := eq_jonesPolynomial_of_skein (F := fun γ ↦ γ.reverse.jonesPolynomial)
    (fun _ _ h ↦ h.reverse.jonesPolynomial_eq)
    (fun n c i ↦ by
      have hpos : MarkovEquiv ⟨n, BraidGroup.reverse c * sigma (n := n + 1) i⟩
          ⟨n, sigma (n := n + 1) i * BraidGroup.reverse c⟩ := by
        simpa [mul_assoc] using
          (IsMarkovMove.conj (sigma (n := n + 1) i * BraidGroup.reverse c)
            (sigma (n := n + 1) i)⁻¹).markovEquiv
      have hneg : MarkovEquiv ⟨n, BraidGroup.reverse c * (sigma (n := n + 1) i)⁻¹⟩
          ⟨n, (sigma (n := n + 1) i)⁻¹ * BraidGroup.reverse c⟩ := by
        simpa [mul_assoc] using
          (IsMarkovMove.conj ((sigma (n := n + 1) i)⁻¹ * BraidGroup.reverse c)
            (sigma (n := n + 1) i)).markovEquiv
      simp only [reverse_mk, BraidGroup.reverse_mul, BraidGroup.reverse_inv,
        BraidGroup.reverse_sigma, hpos.jonesPolynomial_eq, hneg.jonesPolynomial_eq]
      simpa only [one_mul] using jonesPolynomial_skein 1 (BraidGroup.reverse c) i)
    (fun n b ↦ by simp)
    (by simp)
  exact congrFun h β

/-- The right-handed trefoil braid `(1, σ₀³)` has Jones polynomial `T² + T⁶ - T⁸`. -/
@[simp]
theorem jonesPolynomial_sigma_pow_three :
    jonesPolynomial ⟨1, sigma 0 ^ 3⟩ = T 2 + T 6 - T 8 := by
  apply eq_of_jonesDelta_genericUnit_mul_eval₂_eq
  rw [← jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial, jonesTrace_sigma_pow_three]
  simp only [map_sub, map_add, eval₂_genericUnit_inv_sq_T, genericUnit_inv, T_pow]
  norm_num

/-- The left-handed trefoil braid `(1, (σ₀³)⁻¹)` has Jones polynomial `T⁻² + T⁻⁶ - T⁻⁸`. -/
@[simp]
theorem jonesPolynomial_sigma_pow_three_inv :
    jonesPolynomial ⟨1, (sigma 0 ^ 3)⁻¹⟩ = T (-2) + T (-6) - T (-8) := by
  have h : (⟨1, (sigma 0 ^ 3)⁻¹⟩ : MarkovBraid) =
      (⟨1, sigma 0 ^ 3⟩ : MarkovBraid).mirror := by
    simp
  rw [h, jonesPolynomial_mirror, jonesPolynomial_sigma_pow_three]
  simp

/-- The left-handed trefoil braid `(1, (σ₀⁻¹)³)` has Jones polynomial `T⁻² + T⁻⁶ - T⁻⁸`. -/
theorem jonesPolynomial_sigma_inv_pow_three :
    jonesPolynomial ⟨1, (sigma 0)⁻¹ ^ 3⟩ = T (-2) + T (-6) - T (-8) := by
  rw [inv_pow, jonesPolynomial_sigma_pow_three_inv]

end MarkovBraid

end TauCeti
