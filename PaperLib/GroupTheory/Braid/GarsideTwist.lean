module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Tactic.Group

/-!
# Abelianization, Strand Reversal, and the Garside Twist in Artin Braid Groups

This module develops the abelianization and Garside twist structure of the Artin braid group
`TauCeti.BraidGroup n` on `n` strands. From the braid relation on consecutive elementary braids,
all standard generators `sigma i` are conjugate, giving canonical group isomorphisms
`BraidGroup 2 ≃* Multiplicative ℤ` and `Abelianization (BraidGroup n) ≃* Multiplicative ℤ` (`n ≥ 2`)
mediated by `ArtinGroup.exponentSum`, together with
`commutator (BraidGroup n) = (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))).ker` for every `n`.

We then construct the involutive strand-reversal automorphisms `strandRev` (`sigma i ↦ sigma i.rev`)
and `strandRevInv` (`sigma i ↦ (sigma i.rev)⁻¹`), ascending and descending sweeps `ascSweep` and
`descSweep`, partial positive half-twists `partialHalfTwist`, the Garside positive half-twist
`halfTwist` (`Δₙ`), the Garside full twist `fullTwist` (`Δₙ²`), and the ascending torus braid
`torusBraid` (`Tₙ = σ₀ ⋯ σₙ₋₂`). Finally, we prove Garside conjugation
`sigma i * halfTwist n = halfTwist n * sigma i.rev`, realize `strandRev n` as inner conjugation by
`halfTwist n`, compute the strand permutations and exponent sums of `Δₙ`, `Δₙ²`, and `Tₙ`, prove
centrality and infinite order (`n ≥ 2`) of `Δₙ²`, and establish the torus-braid power factorizations
`torusBraid n ^ n = fullTwist n` and `descSweep n 0 (n - 1) ^ n = fullTwist n`.

## Main declarations

- `TauCeti.BraidGroup.sigma_eq_conj_of_succ`, `TauCeti.BraidGroup.isConj_sigma`,
  `TauCeti.BraidGroup.abelianization_of_sigma_eq`: conjugacy of Artin generators and equality of
  their classes in `Abelianization (BraidGroup n)`.
- `TauCeti.BraidGroup.subsingleton_of_le_one`, `TauCeti.BraidGroup.twoMulEquiv`,
  `TauCeti.BraidGroup.abelianizationMulEquiv`, `TauCeti.BraidGroup.commutator_eq_ker_exponentSum`:
  triviality for `n ≤ 1`, abelianization isomorphisms, and commutator subgroup characterization.
- `TauCeti.BraidGroup.strandRev`, `TauCeti.BraidGroup.strandRevInv`: involutive strand-reversal
  automorphisms, writhe/permutation/pure-subgroup compatibility, and non-triviality witnesses.
- `TauCeti.BraidGroup.sigmaNat`, `TauCeti.BraidGroup.ascSweep`, `TauCeti.BraidGroup.descSweep`,
  `TauCeti.BraidGroup.partialHalfTwist`, `TauCeti.BraidGroup.halfTwist`,
  `TauCeti.BraidGroup.fullTwist`, `TauCeti.BraidGroup.torusBraid`: sweeps, partial and full Garside
  twists, and the ascending torus braid.
- `TauCeti.BraidGroup.sigma_mul_halfTwist`, `TauCeti.BraidGroup.strandRev_apply_eq_conj_halfTwist`,
  `TauCeti.BraidGroup.permHom_halfTwist`, `TauCeti.BraidGroup.fullTwist_mem_pureSubgroup`,
  `TauCeti.BraidGroup.exponentSum_halfTwist`, `TauCeti.BraidGroup.fullTwist_mem_center`,
  `TauCeti.BraidGroup.orderOf_fullTwist`, `TauCeti.BraidGroup.torusBraid_pow_eq_fullTwist`,
  `TauCeti.BraidGroup.descSweep_pow_eq_fullTwist`: Garside conjugation, permutation, writhe,
  centrality, infinite order, and torus-braid power factorizations.

## References

* Mohamed Elhamdadi, Brooke Jones, Minghui Liu, *Quandle Coloring Quivers of general Torus links
  by dihedral quandles*, arXiv:2403.04534 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

namespace BraidGroup

section ConjugacyAndAbelianization

variable {n : ℕ}

/-- Consecutive Artin generators `sigma i` and `sigma j` (`j = i + 1`) satisfy
`σⱼ = (σᵢ σⱼ) σᵢ (σᵢ σⱼ)⁻¹`. -/
theorem sigma_eq_conj_of_succ {i j : Fin (n - 1)} (hij : (j : ℕ) = (i : ℕ) + 1) :
    sigma j = (sigma i * sigma j) * sigma i * (sigma i * sigma j)⁻¹ := by
  have hrel := sigma_braid (n := n) (i := i) (j := j) (Or.inl hij.symm)
  calc
    sigma j = (sigma j * sigma i * sigma j) * (sigma i * sigma j)⁻¹ := by group
    _ = (sigma i * sigma j * sigma i) * (sigma i * sigma j)⁻¹ := by rw [← hrel]
    _ = (sigma i * sigma j) * sigma i * (sigma i * sigma j)⁻¹ := by group

private theorem isConj_sigma_zero (hn : 2 ≤ n) (i : Fin (n - 1)) :
    IsConj (sigma (n := n) ⟨0, by omega⟩) (sigma i) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact IsConj.refl _
  | succ k ih =>
    exact (ih (by omega)).trans (isConj_iff.mpr ⟨_, (sigma_eq_conj_of_succ rfl).symm⟩)

/-- Any two elementary Artin braids `sigma i` and `sigma j` are conjugate in `BraidGroup n`. -/
theorem isConj_sigma (i j : Fin (n - 1)) : IsConj (sigma i) (sigma j) := by
  have hn : 2 ≤ n := by have := i.isLt; omega
  exact (isConj_sigma_zero hn i).symm.trans (isConj_sigma_zero hn j)

/-- In `Abelianization (BraidGroup n)`, all elementary Artin braids `sigma i` represent the same
coset. -/
theorem abelianization_of_sigma_eq (i j : Fin (n - 1)) :
    Group.Abelianization.of (sigma i) = Group.Abelianization.of (sigma j) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_sigma j i)
  rw [← hc, map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of c), mul_inv_cancel_right]

/-- On at most one strand (`n ≤ 1`), `BraidGroup n` has no generators and is a `Subsingleton`. -/
theorem subsingleton_of_le_one (hn : n ≤ 1) : Subsingleton (BraidGroup n) :=
  ⟨fun a b ↦ (eq_one_of_le_one hn a).trans (eq_one_of_le_one hn b).symm⟩

/-- The `0`-strand Artin braid group `BraidGroup 0` is trivial. -/
instance instSubsingletonZero : Subsingleton (BraidGroup 0) :=
  subsingleton_of_le_one (Nat.zero_le 1)

/-- The `1`-strand Artin braid group `BraidGroup 1` is trivial. -/
instance instSubsingletonOne : Subsingleton (BraidGroup 1) :=
  subsingleton_of_le_one le_rfl

/-- On at most one strand (`n ≤ 1`), `Abelianization (BraidGroup n)` is a `Subsingleton`. -/
theorem subsingleton_abelianization_of_le_one (hn : n ≤ 1) :
    Subsingleton (Group.Abelianization (BraidGroup n)) := by
  have : Subsingleton (BraidGroup n) := subsingleton_of_le_one hn
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on with
  | H x =>
    induction b using QuotientGroup.induction_on with
    | H y => rw [Subsingleton.elim x y]

private def zpowSigmaZeroTwoHom : Multiplicative ℤ →* BraidGroup 2 where
  toFun k := sigma 0 ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]

/-- The canonical group isomorphism `BraidGroup 2 ≃* Multiplicative ℤ`, sending `sigma 0` to
`Multiplicative.ofAdd 1` via `ArtinGroup.exponentSum` and `k` to `sigma 0 ^ toAdd k`. -/
def twoMulEquiv : BraidGroup 2 ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (ArtinGroup.exponentSum (CoxeterMatrix.A (2 - 1))) zpowSigmaZeroTwoHom
    (hom_ext fun i ↦ by
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, zpowSigmaZeroTwoHom,
        MonoidHom.coe_mk, OneHom.coe_mk]
      rw [exponentSum_sigma (n := 2) 0, toAdd_ofAdd, zpow_one])
    (MonoidHom.ext fun k ↦ Multiplicative.toAdd.injective <| by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, zpowSigmaZeroTwoHom,
        MonoidHom.coe_mk, OneHom.coe_mk, map_zpow]
      rw [exponentSum_sigma (n := 2) 0, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one])

/-- Defining equation identifying `twoMulEquiv.toMonoidHom` with `ArtinGroup.exponentSum`. -/
theorem twoMulEquiv_def :
    twoMulEquiv.toMonoidHom = ArtinGroup.exponentSum (CoxeterMatrix.A (2 - 1)) := (rfl)

/-- Forward evaluation of `twoMulEquiv` as the Artin exponent sum on `BraidGroup 2`. -/
theorem twoMulEquiv_apply (b : BraidGroup 2) :
    twoMulEquiv b = ArtinGroup.exponentSum (CoxeterMatrix.A (2 - 1)) b := (rfl)

/-- Inverse evaluation of `twoMulEquiv` as an integer power of `sigma 0`. -/
theorem twoMulEquiv_symm_apply (k : Multiplicative ℤ) :
    twoMulEquiv.symm k = sigma 0 ^ Multiplicative.toAdd k := (rfl)

/-- `twoMulEquiv` sends the elementary crossing `sigma i` on `2` strands to
`Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem twoMulEquiv_sigma (i : Fin (2 - 1)) : twoMulEquiv (sigma i) = Multiplicative.ofAdd 1 := by
  rw [twoMulEquiv_apply, exponentSum_sigma]

/-- `twoMulEquiv.symm` sends `Multiplicative.ofAdd k` to `sigma 0 ^ k`. -/
@[simp, grind =]
theorem twoMulEquiv_symm_ofAdd (k : ℤ) : twoMulEquiv.symm (Multiplicative.ofAdd k) = sigma 0 ^ k :=
  by rw [twoMulEquiv_symm_apply, toAdd_ofAdd]

private def zpowAbelianizationSigmaZeroHom (hn : 2 ≤ n) :
    Multiplicative ℤ →* Group.Abelianization (BraidGroup n) where
  toFun k := Group.Abelianization.of (sigma (n := n) ⟨0, by omega⟩) ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]

/-- For `n ≥ 2`, the abelianization of `BraidGroup n` is canonically isomorphic to
`Multiplicative ℤ` via `Abelianization.lift (ArtinGroup.exponentSum _)`. -/
def abelianizationMulEquiv (hn : 2 ≤ n) :
    Group.Abelianization (BraidGroup n) ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))))
    (zpowAbelianizationSigmaZeroHom hn)
    (Group.Abelianization.hom_ext _ _ <| hom_ext fun i ↦ by
      simpa [zpowAbelianizationSigmaZeroHom] using abelianization_of_sigma_eq ⟨0, by omega⟩ i)
    (MonoidHom.ext fun k ↦ Multiplicative.toAdd.injective <| by
      simp [zpowAbelianizationSigmaZeroHom])

/-- Defining equation for `(abelianizationMulEquiv hn).toMonoidHom`. -/
theorem abelianizationMulEquiv_def (hn : 2 ≤ n) :
    (abelianizationMulEquiv hn).toMonoidHom =
      Group.Abelianization.lift (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))) := (rfl)

/-- Forward evaluation of `abelianizationMulEquiv` via `Abelianization.lift`. -/
theorem abelianizationMulEquiv_apply (hn : 2 ≤ n) (x : Group.Abelianization (BraidGroup n)) :
    abelianizationMulEquiv hn x =
      Group.Abelianization.lift (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))) x := (rfl)

/-- Evaluating `abelianizationMulEquiv hn` on `Abelianization.of b` computes the Artin exponent sum
of `b`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of (hn : 2 ≤ n) (b : BraidGroup n) :
    abelianizationMulEquiv hn (Group.Abelianization.of b) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b := by
  rw [abelianizationMulEquiv_apply, Group.Abelianization.lift_apply_of]

/-- Inverse evaluation of `abelianizationMulEquiv` as an integer power of `[sigma 0]`. -/
theorem abelianizationMulEquiv_symm_apply (hn : 2 ≤ n) (k : Multiplicative ℤ) :
    (abelianizationMulEquiv hn).symm k =
      Group.Abelianization.of (sigma (n := n) ⟨0, by omega⟩) ^ Multiplicative.toAdd k := (rfl)

/-- `(abelianizationMulEquiv hn).symm` maps `Multiplicative.ofAdd k` to
`Abelianization.of (sigma ⟨0, _⟩) ^ k`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_symm_ofAdd (hn : 2 ≤ n) (k : ℤ) :
    (abelianizationMulEquiv hn).symm (Multiplicative.ofAdd k) =
      Group.Abelianization.of (sigma (n := n) ⟨0, by omega⟩) ^ k := by
  rw [abelianizationMulEquiv_symm_apply, toAdd_ofAdd]

variable (n) in
/-- For every `n : ℕ`, the commutator subgroup of `BraidGroup n` equals the kernel of the Artin
exponent-sum homomorphism. -/
theorem commutator_eq_ker_exponentSum :
    commutator (BraidGroup n) = (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))).ker := by
  ext b
  by_cases hn : 2 ≤ n
  · rw [← Group.Abelianization.ker_of (BraidGroup n), MonoidHom.mem_ker, MonoidHom.mem_ker,
      ← (abelianizationMulEquiv hn).map_eq_one_iff, abelianizationMulEquiv_of]
  · rw [eq_one_of_le_one (by omega) b]
    simp only [one_mem]

end ConjugacyAndAbelianization

section StrandReversalRelations

variable {n : ℕ}

/-- Reflected distant elementary braids `sigma i.rev` and `sigma j.rev` commute. -/
theorem sigma_rev_mul_sigma_rev_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigma i.rev * sigma j.rev = sigma j.rev * sigma i.rev := by
  refine sigma_mul_sigma_comm ?_
  have hi := i.isLt; have hj := j.isLt
  simp only [Fin.val_rev]; omega

/-- Reflected adjacent elementary braids `sigma i.rev` and `sigma j.rev` satisfy the braid
relation. -/
theorem sigma_rev_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i.rev * sigma j.rev * sigma i.rev = sigma j.rev * sigma i.rev * sigma j.rev := by
  refine sigma_braid ?_
  have hi := i.isLt; have hj := j.isLt
  simp only [Fin.val_rev]; omega

/-- Reflected inverse distant elementary braids `(sigma i.rev)⁻¹` and `(sigma j.rev)⁻¹` commute. -/
theorem sigma_rev_inv_mul_sigma_rev_inv_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (sigma i.rev)⁻¹ * (sigma j.rev)⁻¹ = (sigma j.rev)⁻¹ * (sigma i.rev)⁻¹ := by
  simpa only [mul_inv_rev] using congrArg Inv.inv (sigma_rev_mul_sigma_rev_comm h.symm)

/-- Reflected inverse adjacent elementary braids `(sigma i.rev)⁻¹` and `(sigma j.rev)⁻¹` satisfy
the braid relation. -/
theorem sigma_rev_inv_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (sigma i.rev)⁻¹ * (sigma j.rev)⁻¹ * (sigma i.rev)⁻¹ =
      (sigma j.rev)⁻¹ * (sigma i.rev)⁻¹ * (sigma j.rev)⁻¹ := by
  simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv (sigma_rev_braid h)

end StrandReversalRelations

section StrandReversal

variable (n : ℕ)

private def strandRevHom : BraidGroup n →* BraidGroup n :=
  lift (fun i ↦ sigma i.rev) (fun h ↦ sigma_rev_mul_sigma_rev_comm h) (fun h ↦ sigma_rev_braid h)

private theorem strandRevHom_apply_apply (b : BraidGroup n) :
    strandRevHom n (strandRevHom n b) = b := by
  have h : (strandRevHom n).comp (strandRevHom n) = MonoidHom.id (BraidGroup n) :=
    hom_ext fun i ↦ by simp [strandRevHom]
  exact DFunLike.congr_fun h b

/-- The strand-reversal automorphism of `BraidGroup n`, sending `sigma i ↦ sigma i.rev`. -/
def strandRev : BraidGroup n ≃* BraidGroup n where
  toFun := strandRevHom n
  invFun := strandRevHom n
  left_inv := strandRevHom_apply_apply n
  right_inv := strandRevHom_apply_apply n
  map_mul' := map_mul (strandRevHom n)

/-- Defining equation for `strandRev` via `BraidGroup.lift`. -/
theorem strandRev_def (b : BraidGroup n) :
    strandRev n b =
      lift (fun i ↦ sigma i.rev) (fun h ↦ sigma_rev_mul_sigma_rev_comm h)
        (fun h ↦ sigma_rev_braid h) b := (rfl)

/-- `strandRev n` sends each elementary crossing `sigma i` to `sigma i.rev`. -/
@[simp, grind =]
theorem strandRev_sigma (i : Fin (n - 1)) : strandRev n (sigma i) = sigma i.rev := by
  rw [strandRev_def, lift_sigma]

/-- Applying `strandRev n` twice returns the original braid. -/
@[simp, grind =]
theorem strandRev_strandRev (b : BraidGroup n) : strandRev n (strandRev n b) = b :=
  strandRevHom_apply_apply n b

/-- Strand reversal on `BraidGroup n` is an involution. -/
theorem strandRev_involutive : Function.Involutive (strandRev n) := strandRev_strandRev n

/-- The inverse equivalence `(strandRev n).symm` equals `strandRev n`. -/
@[simp, grind =]
theorem strandRev_symm : (strandRev n).symm = strandRev n := MulEquiv.ext fun _ ↦ (rfl)

private def strandRevInvHom : BraidGroup n →* BraidGroup n :=
  lift (fun i ↦ (sigma i.rev)⁻¹) (fun h ↦ sigma_rev_inv_mul_sigma_rev_inv_comm h)
    (fun h ↦ sigma_rev_inv_braid h)

private theorem strandRevInvHom_apply_apply (b : BraidGroup n) :
    strandRevInvHom n (strandRevInvHom n b) = b := by
  have h : (strandRevInvHom n).comp (strandRevInvHom n) = MonoidHom.id (BraidGroup n) :=
    hom_ext fun i ↦ by simp [strandRevInvHom]
  exact DFunLike.congr_fun h b

/-- The inverted strand-reversal automorphism of `BraidGroup n`, sending
`sigma i ↦ (sigma i.rev)⁻¹`. -/
def strandRevInv : BraidGroup n ≃* BraidGroup n where
  toFun := strandRevInvHom n
  invFun := strandRevInvHom n
  left_inv := strandRevInvHom_apply_apply n
  right_inv := strandRevInvHom_apply_apply n
  map_mul' := map_mul (strandRevInvHom n)

/-- Defining equation for `strandRevInv` via `BraidGroup.lift`. -/
theorem strandRevInv_def (b : BraidGroup n) :
    strandRevInv n b =
      lift (fun i ↦ (sigma i.rev)⁻¹) (fun h ↦ sigma_rev_inv_mul_sigma_rev_inv_comm h)
        (fun h ↦ sigma_rev_inv_braid h) b := (rfl)

/-- `strandRevInv n` sends each elementary crossing `sigma i` to `(sigma i.rev)⁻¹`. -/
@[simp, grind =]
theorem strandRevInv_sigma (i : Fin (n - 1)) : strandRevInv n (sigma i) = (sigma i.rev)⁻¹ := by
  rw [strandRevInv_def, lift_sigma]

/-- Applying `strandRevInv n` twice returns the original braid. -/
@[simp, grind =]
theorem strandRevInv_strandRevInv (b : BraidGroup n) : strandRevInv n (strandRevInv n b) = b :=
  strandRevInvHom_apply_apply n b

/-- Inverted strand reversal on `BraidGroup n` is an involution. -/
theorem strandRevInv_involutive : Function.Involutive (strandRevInv n) :=
  strandRevInv_strandRevInv n

/-- The inverse equivalence `(strandRevInv n).symm` equals `strandRevInv n`. -/
@[simp, grind =]
theorem strandRevInv_symm : (strandRevInv n).symm = strandRevInv n := MulEquiv.ext fun _ ↦ (rfl)

/-- Strand reversal preserves the Artin exponent sum. -/
@[simp]
theorem exponentSum_strandRev (b : BraidGroup n) :
    ArtinGroup.exponentSum _ (strandRev n b) = ArtinGroup.exponentSum _ b := by
  have h : (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))).comp (strandRev n).toMonoidHom =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) := hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Inverted strand reversal inverts (negates additively) the Artin exponent sum. -/
@[simp]
theorem exponentSum_strandRevInv (b : BraidGroup n) :
    ArtinGroup.exponentSum _ (strandRevInv n b) = (ArtinGroup.exponentSum _ b)⁻¹ := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, mul_inv_rev, mul_comm]
  | inv b hb => simp [hb]

private theorem revPerm_inv_eq_revPerm : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
  Equiv.ext fun k ↦ by simp [Equiv.Perm.inv_def]

/-- Strand reversal conjugates the underlying strand permutation by `Fin.revPerm`. -/
theorem permHom_strandRev (b : BraidGroup n) :
    permHom n (strandRev n b) = Fin.revPerm * permHom n b * (Fin.revPerm)⁻¹ := by
  have h : (permHom n).comp (strandRev n).toMonoidHom =
      (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n))).toMonoidHom.comp (permHom n) :=
    hom_ext fun i ↦ by simp [MulAut.conj_apply, revPerm_inv_eq_revPerm,
      revPerm_mul_transposition_mul_revPerm]
  exact DFunLike.congr_fun h b

/-- Pointwise evaluation of `permHom n (strandRev n b)` at strand `i`. -/
@[simp]
theorem permHom_strandRev_apply (b : BraidGroup n) (i : Fin n) :
    permHom n (strandRev n b) i = (permHom n b i.rev).rev := by
  rw [permHom_strandRev, revPerm_inv_eq_revPerm]; rfl

/-- Inverted strand reversal conjugates the underlying strand permutation by `Fin.revPerm`. -/
theorem permHom_strandRevInv (b : BraidGroup n) :
    permHom n (strandRevInv n b) = Fin.revPerm * permHom n b * (Fin.revPerm)⁻¹ := by
  have h : (permHom n).comp (strandRevInv n).toMonoidHom =
      (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n))).toMonoidHom.comp (permHom n) :=
    hom_ext fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, strandRevInv_sigma, map_inv,
        permHom_sigma, inv_eq_of_mul_eq_one_right (transposition_mul_self i.rev),
        MulAut.conj_apply, revPerm_inv_eq_revPerm, revPerm_mul_transposition_mul_revPerm]
  exact DFunLike.congr_fun h b

/-- Pointwise evaluation of `permHom n (strandRevInv n b)` at strand `i`. -/
@[simp]
theorem permHom_strandRevInv_apply (b : BraidGroup n) (i : Fin n) :
    permHom n (strandRevInv n b) i = (permHom n b i.rev).rev := by
  rw [permHom_strandRevInv, revPerm_inv_eq_revPerm]; rfl

/-- Strand reversal preserves membership in `pureSubgroup n`. -/
theorem strandRev_mem_pureSubgroup_iff (b : BraidGroup n) :
    strandRev n b ∈ pureSubgroup n ↔ b ∈ pureSubgroup n := by
  rw [mem_pureSubgroup, mem_pureSubgroup, permHom_strandRev, ← MulAut.conj_apply]
  exact (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n))).map_eq_one_iff

/-- Inverted strand reversal preserves membership in `pureSubgroup n`. -/
theorem strandRevInv_mem_pureSubgroup_iff (b : BraidGroup n) :
    strandRevInv n b ∈ pureSubgroup n ↔ b ∈ pureSubgroup n := by
  rw [mem_pureSubgroup, mem_pureSubgroup, permHom_strandRevInv, ← MulAut.conj_apply]
  exact (MulAut.conj (Fin.revPerm : Equiv.Perm (Fin n))).map_eq_one_iff

end StrandReversal

section StrandReversalNontrivial

/-- For `n ≥ 3`, `strandRev n` is a non-trivial automorphism of `BraidGroup n`
(`σ₀ ↦ σₙ₋₂ ≠ σ₀`). -/
theorem strandRev_ne_refl_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    strandRev n ≠ MulEquiv.refl (BraidGroup n) := by
  intro h
  have h0 := congrArg (fun e : BraidGroup n ≃* BraidGroup n ↦ e (sigma ⟨0, by omega⟩)) h
  simp only [strandRev_sigma, MulEquiv.refl_apply] at h0
  have hp := congrArg (fun b ↦ (permHom n b ⟨0, by omega⟩ : ℕ)) h0
  simp only [permHom_sigma, val_transposition_apply, Fin.val_rev] at hp
  split_ifs at hp <;> omega

/-- Non-triviality witness: on `3` strands, `strandRev 3` is distinct from `MulEquiv.refl`. -/
theorem strandRev_three_ne_refl : strandRev 3 ≠ MulEquiv.refl (BraidGroup 3) :=
  strandRev_ne_refl_of_three_le le_rfl

/-- For `n ≥ 2`, `strandRevInv n` is distinct from `MulEquiv.refl` because it negates writhe. -/
theorem strandRevInv_ne_refl_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    strandRevInv n ≠ MulEquiv.refl (BraidGroup n) := by
  intro h
  have h0 := congrArg (fun e : BraidGroup n ≃* BraidGroup n ↦
    Multiplicative.toAdd (ArtinGroup.exponentSum _ (e (sigma ⟨0, by omega⟩)))) h
  simp only [strandRevInv_sigma, map_inv, exponentSum_sigma, MulEquiv.refl_apply, toAdd_inv,
    toAdd_ofAdd] at h0
  omega

end StrandReversalNontrivial

section SweepsAndTwists

/-- Totalized elementary braid lookup on `BraidGroup n`: returns `sigma ⟨k, hk⟩` when `k < n - 1`
and `1` when `n - 1 ≤ k`. Adjacent braid relations require `k + 1 < n - 1` (`sigmaNat_braid`). -/
def sigmaNat (n k : ℕ) : BraidGroup n :=
  if hk : k < n - 1 then sigma ⟨k, hk⟩ else 1

/-- Defining equation for `sigmaNat`. -/
theorem sigmaNat_def (n k : ℕ) : sigmaNat n k = if hk : k < n - 1 then sigma ⟨k, hk⟩ else 1 :=
  (rfl)

/-- Within range `k < n - 1`, `sigmaNat n k` equals `sigma ⟨k, hk⟩`. -/
@[simp, grind =]
theorem sigmaNat_eq_sigma {n k : ℕ} (hk : k < n - 1) : sigmaNat n k = sigma ⟨k, hk⟩ := by
  rw [sigmaNat_def]; split_ifs; rfl

/-- Outside range `n - 1 ≤ k`, `sigmaNat n k` returns the totalized default `1`. -/
@[simp, grind =]
theorem sigmaNat_of_le {n k : ℕ} (hk : n - 1 ≤ k) : sigmaNat n k = 1 := by
  rw [sigmaNat_def]; split_ifs with hlt
  · omega
  · rfl

/-- Distant totalized generators `sigmaNat n i` and `sigmaNat n j` (`|i - j| ≥ 2`) commute. -/
theorem sigmaNat_mul_sigmaNat_comm {n i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    sigmaNat n i * sigmaNat n j = sigmaNat n j * sigmaNat n i := by
  by_cases hi : i < n - 1
  · by_cases hj : j < n - 1
    · rw [sigmaNat_eq_sigma hi, sigmaNat_eq_sigma hj]; exact sigma_mul_sigma_comm h
    · rw [sigmaNat_of_le (Nat.le_of_not_lt hj), mul_one, one_mul]
  · rw [sigmaNat_of_le (Nat.le_of_not_lt hi), one_mul, mul_one]

/-- Adjacent totalized generators `sigmaNat n k` and `sigmaNat n (k + 1)` satisfy the Artin braid
relation when `k + 1 < n - 1`. -/
theorem sigmaNat_braid {n k : ℕ} (hk : k + 1 < n - 1) :
    sigmaNat n k * sigmaNat n (k + 1) * sigmaNat n k =
      sigmaNat n (k + 1) * sigmaNat n k * sigmaNat n (k + 1) := by
  have hk0 : k < n - 1 := by omega
  rw [sigmaNat_eq_sigma hk0, sigmaNat_eq_sigma hk]
  exact sigma_braid (Or.inl rfl)

private theorem strandIncl_sigmaNat {n k : ℕ} (hk : k < n) :
    strandIncl (sigmaNat (n + 1) k) = sigmaNat (n + 2) k := by
  have hk1 : k < n + 1 - 1 := by omega
  have hk2 : k < n + 2 - 1 := by omega
  rw [sigmaNat_eq_sigma hk1, sigmaNat_eq_sigma hk2, strandIncl_sigma]; rfl

/-- Ascending elementary sweep `σᵢ σᵢ₊₁ ⋯ σᵢ₊ₗₑₙ₋₁` in `BraidGroup n` starting at `i` of length
`len`. -/
def ascSweep (n i : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | len + 1 => ascSweep n i len * sigmaNat n (i + len)

/-- An ascending sweep of length `0` is `1`. -/
@[simp, grind =] theorem ascSweep_zero (n i : ℕ) : ascSweep n i 0 = 1 := (rfl)

/-- Right-step recurrence for `ascSweep`. -/
theorem ascSweep_succ (n i len : ℕ) :
    ascSweep n i (len + 1) = ascSweep n i len * sigmaNat n (i + len) := (rfl)

/-- An ascending sweep of length `1` starting at `i` is `sigmaNat n i`. -/
@[simp, grind =]
theorem ascSweep_one (n i : ℕ) : ascSweep n i 1 = sigmaNat n i := by
  rw [ascSweep_succ, ascSweep_zero, one_mul, add_zero]

/-- Concatenation formula for ascending sweeps. -/
theorem ascSweep_add (n i l₁ l₂ : ℕ) :
    ascSweep n i (l₁ + l₂) = ascSweep n i l₁ * ascSweep n (i + l₁) l₂ := by
  induction l₂ with
  | zero => simp
  | succ l₂ ih => rw [← add_assoc, ascSweep_succ, ih, ascSweep_succ, add_assoc, mul_assoc]

/-- `strandIncl` preserves ascending sweeps supported on the first `n + 1` strands (`i + len ≤ n`).
-/
theorem strandIncl_ascSweep {n i len : ℕ} (h : i + len ≤ n) :
    strandIncl (ascSweep (n + 1) i len) = ascSweep (n + 2) i len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ, ascSweep_succ, map_mul, ih (by omega), strandIncl_sigmaNat (by omega)]

/-- Descending elementary sweep `σᵢ₊ₗₑₙ₋₁ ⋯ σᵢ₊₁ σᵢ` in `BraidGroup n` starting at `i` of length
`len`. -/
def descSweep (n i : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | len + 1 => sigmaNat n (i + len) * descSweep n i len

/-- A descending sweep of length `0` is `1`. -/
@[simp, grind =] theorem descSweep_zero (n i : ℕ) : descSweep n i 0 = 1 := (rfl)

/-- Left-step recurrence for `descSweep`. -/
theorem descSweep_succ (n i len : ℕ) :
    descSweep n i (len + 1) = sigmaNat n (i + len) * descSweep n i len := (rfl)

/-- A descending sweep of length `1` starting at `i` is `sigmaNat n i`. -/
@[simp, grind =]
theorem descSweep_one (n i : ℕ) : descSweep n i 1 = sigmaNat n i := by
  rw [descSweep_succ, descSweep_zero, mul_one, add_zero]

/-- Concatenation formula for descending sweeps (`descSweep n (i + l₁) l₂ * descSweep n i l₁`). -/
theorem descSweep_add (n i l₁ l₂ : ℕ) :
    descSweep n i (l₁ + l₂) = descSweep n (i + l₁) l₂ * descSweep n i l₁ := by
  induction l₂ with
  | zero => simp
  | succ l₂ ih => rw [← add_assoc, descSweep_succ, ih, descSweep_succ, add_assoc, mul_assoc]

/-- `strandIncl` preserves descending sweeps supported on the first `n + 1` strands (`i + len ≤ n`).
-/
theorem strandIncl_descSweep {n i len : ℕ} (h : i + len ≤ n) :
    strandIncl (descSweep (n + 1) i len) = descSweep (n + 2) i len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [descSweep_succ, descSweep_succ, map_mul, strandIncl_sigmaNat (by omega), ih (by omega)]

/-- Partial positive Garside half-twist on the first `k` strands of `BraidGroup n`, multiplying on
the right by `descSweep n 0 k` at each step. -/
def partialHalfTwist (n : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | k + 1 => partialHalfTwist n k * descSweep n 0 k

/-- The partial half-twist on `0` strands is `1`. -/
@[simp, grind =] theorem partialHalfTwist_zero (n : ℕ) : partialHalfTwist n 0 = 1 := (rfl)

/-- Right-sweep recurrence for `partialHalfTwist`. -/
theorem partialHalfTwist_succ (n k : ℕ) :
    partialHalfTwist n (k + 1) = partialHalfTwist n k * descSweep n 0 k := (rfl)

/-- The partial half-twist on `1` strand is `1`. -/
@[simp, grind =]
theorem partialHalfTwist_one (n : ℕ) : partialHalfTwist n 1 = 1 := by
  rw [partialHalfTwist_succ, partialHalfTwist_zero, descSweep_zero, mul_one]

/-- The partial half-twist on the first `2` strands is `sigmaNat n 0`. -/
@[simp, grind =]
theorem partialHalfTwist_two (n : ℕ) : partialHalfTwist n 2 = sigmaNat n 0 := by
  rw [partialHalfTwist_succ, partialHalfTwist_one, descSweep_one, one_mul]

/-- The Garside positive half-twist (fundamental braid) `Δₙ ∈ BraidGroup n`. -/
def halfTwist (n : ℕ) : BraidGroup n := partialHalfTwist n n

/-- Defining equation for `halfTwist` via `partialHalfTwist`. -/
theorem halfTwist_def (n : ℕ) : halfTwist n = partialHalfTwist n n := (rfl)

/-- On `0` strands, `halfTwist 0` is `1`. -/
@[simp, grind =] theorem halfTwist_zero : halfTwist 0 = 1 := (rfl)

/-- On `1` strand, `halfTwist 1` is `1`. -/
@[simp, grind =]
theorem halfTwist_one : halfTwist 1 = 1 := by rw [halfTwist_def, partialHalfTwist_one]

/-- On `2` strands, `halfTwist 2` is `sigma 0`. -/
@[simp, grind =]
theorem halfTwist_two : halfTwist 2 = sigma 0 := by
  rw [halfTwist_def, partialHalfTwist_two, sigmaNat_eq_sigma (by decide)]; rfl

/-- The Garside full twist `Δₙ² ∈ BraidGroup n`, the square of `halfTwist n`. -/
def fullTwist (n : ℕ) : BraidGroup n := halfTwist n ^ 2

/-- Defining equation for `fullTwist` as the square of `halfTwist`. -/
theorem fullTwist_def (n : ℕ) : fullTwist n = halfTwist n ^ 2 := (rfl)

/-- On `0` strands, `fullTwist 0` is `1`. -/
@[simp, grind =]
theorem fullTwist_zero : fullTwist 0 = 1 := by rw [fullTwist_def, halfTwist_zero, one_pow]

/-- On `1` strand, `fullTwist 1` is `1`. -/
@[simp, grind =]
theorem fullTwist_one : fullTwist 1 = 1 := by rw [fullTwist_def, halfTwist_one, one_pow]

/-- On `2` strands, `fullTwist 2` is `sigma 0 ^ 2`. -/
@[simp, grind =]
theorem fullTwist_two : fullTwist 2 = sigma 0 ^ 2 := by rw [fullTwist_def, halfTwist_two]

/-- The ascending torus-link braid `Tₙ = σ₀ σ₁ ⋯ σₙ₋₂ ∈ BraidGroup n`. -/
def torusBraid (n : ℕ) : BraidGroup n := ascSweep n 0 (n - 1)

/-- Defining equation for `torusBraid` via `ascSweep`. -/
theorem torusBraid_def (n : ℕ) : torusBraid n = ascSweep n 0 (n - 1) := (rfl)

/-- On `0` strands, `torusBraid 0` is `1`. -/
@[simp, grind =] theorem torusBraid_zero : torusBraid 0 = 1 := (rfl)

/-- On `1` strand, `torusBraid 1` is `1`. -/
@[simp, grind =] theorem torusBraid_one : torusBraid 1 = 1 := (rfl)

/-- On `2` strands, `torusBraid 2` is `sigma 0`. -/
@[simp, grind =]
theorem torusBraid_two : torusBraid 2 = sigma 0 := by
  rw [torusBraid_def, ascSweep_one, sigmaNat_eq_sigma (by decide)]; rfl

/-- `strandIncl` preserves partial half-twists on at most `n + 1` strands. -/
theorem strandIncl_partialHalfTwist {n k : ℕ} (hk : k ≤ n + 1) :
    strandIncl (partialHalfTwist (n + 1) k) = partialHalfTwist (n + 2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialHalfTwist_succ, partialHalfTwist_succ, map_mul, ih (by omega),
      strandIncl_descSweep (by omega)]

/-- `strandIncl` maps `halfTwist (n + 1)` to `partialHalfTwist (n + 2) (n + 1)`. -/
theorem strandIncl_halfTwist (n : ℕ) :
    strandIncl (halfTwist (n + 1)) = partialHalfTwist (n + 2) (n + 1) := by
  rw [halfTwist_def, strandIncl_partialHalfTwist le_rfl]

end SweepsAndTwists

section GarsideConjugationAndCenter

private theorem sigmaNat_comm_descSweep_of_gt {n i j len : ℕ} (h : i + len < j) :
    sigmaNat n j * descSweep n i len = descSweep n i len * sigmaNat n j := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [descSweep_succ, ← mul_assoc, sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)), mul_assoc,
      ih (by omega), ← mul_assoc]

private theorem sigmaNat_comm_partialHalfTwist {n j k : ℕ} (h : k ≤ j) :
    sigmaNat n j * partialHalfTwist n k = partialHalfTwist n k * sigmaNat n j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialHalfTwist_succ, ← mul_assoc, ih (by omega), mul_assoc,
      sigmaNat_comm_descSweep_of_gt (by omega), ← mul_assoc]

private theorem sigmaNat_mul_descSweep {n i k len : ℕ} (hk : k + 1 < len) (hlen : i + len < n) :
    sigmaNat n (i + k) * descSweep n i len = descSweep n i len * sigmaNat n (i + k + 1) := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain hlt | rfl : k + 1 < len ∨ k + 1 = len := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
    · rw [descSweep_succ, ← mul_assoc, sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)), mul_assoc,
        ih hlt (by omega), ← mul_assoc]
    · have hrel : (i + k) + 1 < n - 1 := by omega
      have hcomm := sigmaNat_comm_descSweep_of_gt (n := n) (i := i) (j := i + k + 1) (len := k)
        (by omega)
      rw [descSweep_succ, descSweep_succ]
      calc
        sigmaNat n (i + k) * (sigmaNat n (i + (k + 1)) * (sigmaNat n (i + k) * descSweep n i k)) =
            (sigmaNat n (i + k) * sigmaNat n (i + k + 1) * sigmaNat n (i + k)) *
              descSweep n i k := by simp only [mul_assoc, Nat.add_assoc]
        _ = sigmaNat n (i + (k + 1)) * (sigmaNat n (i + k) * descSweep n i k) *
              sigmaNat n (i + k + 1) := by
          rw [sigmaNat_braid hrel]
          simp only [mul_assoc, ← Nat.add_assoc, hcomm]

private theorem descSweep_mul_descSweep_of_lt {n r m : ℕ} (hr : r < m) (hm : m < n) :
    descSweep n 0 r * descSweep n 0 m = descSweep n 0 m * descSweep n 1 r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsig : sigmaNat n r * descSweep n 0 m = descSweep n 0 m * sigmaNat n (1 + r) := by
      simpa only [zero_add, Nat.add_comm 1 r] using
        sigmaNat_mul_descSweep (i := 0) (k := r) (by omega) (by omega)
    rw [descSweep_succ, zero_add, mul_assoc, ih (by omega), ← mul_assoc, hsig, mul_assoc,
      ← descSweep_succ]

private theorem sigmaNat_mul_partialHalfTwist {n j k : ℕ} (hj : j + 1 < k) (hk : k ≤ n) :
    sigmaNat n j * partialHalfTwist n k = partialHalfTwist n k * sigmaNat n (k - 2 - j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain hlt | rfl : j + 1 < k ∨ j + 1 = k := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · have hsig : sigmaNat n (k - 2 - j) * descSweep n 0 k =
          descSweep n 0 k * sigmaNat n (k + 1 - 2 - j) := by
        have hstep := sigmaNat_mul_descSweep (n := n) (i := 0) (k := k - 2 - j) (len := k)
          (by omega) (by omega)
        have h1 : 0 + (k - 2 - j) = k - 2 - j := zero_add _
        have h2 : k - 2 - j + 1 = k + 1 - 2 - j := by omega
        rw [h1, h2] at hstep; exact hstep
      rw [partialHalfTwist_succ, ← mul_assoc, ih hlt (by omega), mul_assoc, hsig, ← mul_assoc]
    · have hsplit : descSweep n 0 (j + 1) = descSweep n 1 j * sigmaNat n 0 := by
        simpa only [Nat.add_comm 1 j, zero_add, descSweep_one] using descSweep_add n 0 1 j
      have hd : sigmaNat n j * descSweep n 0 j = descSweep n 0 (j + 1) := by
        rw [descSweep_succ, zero_add]
      have hsq : descSweep n 0 (j + 1) * descSweep n 0 (j + 1) =
          descSweep n 0 (j + 1) * descSweep n 1 j * sigmaNat n 0 := by
        rw [mul_assoc]; exact congrArg (descSweep n 0 (j + 1) * ·) hsplit
      have hsub : j + 2 - 2 - j = 0 := by omega
      calc
        sigmaNat n j * partialHalfTwist n (j + 2) =
            partialHalfTwist n j * (descSweep n 0 (j + 1) * descSweep n 0 (j + 1)) := by
          rw [partialHalfTwist_succ, partialHalfTwist_succ, ← mul_assoc, ← mul_assoc,
            sigmaNat_comm_partialHalfTwist le_rfl, mul_assoc (partialHalfTwist n j), hd,
            mul_assoc]
        _ = partialHalfTwist n (j + 2) * sigmaNat n (j + 2 - 2 - j) := by
          rw [hsq, ← descSweep_mul_descSweep_of_lt (Nat.lt_succ_self j) (by omega), hsub]
          simp only [partialHalfTwist_succ, mul_assoc]

/-- Right Garside conjugation: `sigma i * halfTwist n = halfTwist n * sigma i.rev`. -/
theorem sigma_mul_halfTwist (n : ℕ) (i : Fin (n - 1)) :
    sigma i * halfTwist n = halfTwist n * sigma i.rev := by
  have hi := i.isLt
  have hrel := sigmaNat_mul_partialHalfTwist (n := n) (j := i) (k := n) (by omega) le_rfl
  have hrev : (⟨n - 2 - (i : ℕ), by omega⟩ : Fin (n - 1)) = i.rev :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [sigmaNat_eq_sigma hi, sigmaNat_eq_sigma (by omega), hrev, ← halfTwist_def] at hrel
  exact hrel

/-- Left Garside conjugation: `halfTwist n * sigma i = sigma i.rev * halfTwist n`. -/
theorem halfTwist_mul_sigma (n : ℕ) (i : Fin (n - 1)) :
    halfTwist n * sigma i = sigma i.rev * halfTwist n := by
  simpa only [Fin.rev_rev] using (sigma_mul_halfTwist n i.rev).symm

/-- `strandRev n` coincides with inner conjugation by `halfTwist n`:
`strandRev n b = (halfTwist n)⁻¹ * b * halfTwist n`. -/
theorem strandRev_apply_eq_conj_halfTwist (n : ℕ) (b : BraidGroup n) :
    strandRev n b = (halfTwist n)⁻¹ * b * halfTwist n := by
  have hhom : (strandRev n).toMonoidHom = (MulAut.conj (halfTwist n)⁻¹).toMonoidHom :=
    hom_ext fun i ↦ by
      simp only [MulEquiv.coe_toMonoidHom, strandRev_sigma, MulAut.conj_apply, inv_inv]
      rw [mul_assoc, sigma_mul_halfTwist, inv_mul_cancel_left]
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
    DFunLike.congr_fun hhom b

/-- Intertwining identity `halfTwist n * strandRev n b = b * halfTwist n`. -/
theorem halfTwist_mul_strandRev (n : ℕ) (b : BraidGroup n) :
    halfTwist n * strandRev n b = b * halfTwist n := by
  rw [strandRev_apply_eq_conj_halfTwist, ← mul_assoc, mul_inv_cancel_left]

/-- Strand reversal fixes the Garside half-twist `halfTwist n`. -/
@[simp, grind =]
theorem strandRev_halfTwist (n : ℕ) : strandRev n (halfTwist n) = halfTwist n := by
  rw [strandRev_apply_eq_conj_halfTwist, inv_mul_cancel, one_mul]

/-- Strand reversal fixes the Garside full twist `fullTwist n`. -/
@[simp, grind =]
theorem strandRev_fullTwist (n : ℕ) : strandRev n (fullTwist n) = fullTwist n := by
  rw [fullTwist_def, map_pow, strandRev_halfTwist]

private theorem val_permHom_descSweep_zero {n k : ℕ} (hk : k < n) (x : Fin n) :
    (permHom n (descSweep n 0 k) x : ℕ) =
      if (x : ℕ) = 0 then k else if (x : ℕ) ≤ k then (x : ℕ) - 1 else (x : ℕ) := by
  induction k generalizing x with
  | zero =>
    simp only [descSweep_zero, map_one, Equiv.Perm.one_apply]; split_ifs <;> omega
  | succ k ih =>
    have hk' : k < n - 1 := by omega
    have hx := x.isLt
    rw [descSweep_succ, zero_add, sigmaNat_eq_sigma hk', map_mul, Equiv.Perm.mul_apply,
      permHom_sigma, val_transposition_apply, ih (by omega)]
    dsimp only; split_ifs <;> omega

private theorem val_permHom_partialHalfTwist {n k : ℕ} (hk : k ≤ n) (x : Fin n) :
    (permHom n (partialHalfTwist n k) x : ℕ) =
      if (x : ℕ) < k then k - 1 - (x : ℕ) else (x : ℕ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [partialHalfTwist_succ, map_mul, Equiv.Perm.mul_apply, ih (by omega),
      val_permHom_descSweep_zero (by omega)]
    split_ifs <;> omega

/-- `halfTwist n` reverses all strand indices: `permHom n (halfTwist n) i = i.rev`. -/
@[simp, grind =]
theorem permHom_halfTwist (n : ℕ) (i : Fin n) : permHom n (halfTwist n) i = i.rev := by
  apply Fin.ext
  have hi := i.isLt
  rw [halfTwist_def, val_permHom_partialHalfTwist le_rfl, Fin.val_rev]
  simp only [hi, ↓reduceIte]; omega

/-- The Garside full twist `fullTwist n` induces the identity strand permutation. -/
@[simp, grind =]
theorem permHom_fullTwist (n : ℕ) : permHom n (fullTwist n) = 1 := by
  ext i
  rw [fullTwist_def, sq, map_mul, Equiv.Perm.mul_apply, permHom_halfTwist, permHom_halfTwist,
    Fin.rev_rev, Equiv.Perm.one_apply]

/-- For every `n : ℕ`, `fullTwist n` belongs to `pureSubgroup n`. -/
theorem fullTwist_mem_pureSubgroup (n : ℕ) : fullTwist n ∈ pureSubgroup n := by
  rw [mem_pureSubgroup, permHom_fullTwist]

/-- For `n ≥ 2`, `halfTwist n` does not belong to `pureSubgroup n`. -/
theorem halfTwist_not_mem_pureSubgroup_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    halfTwist n ∉ pureSubgroup n := by
  intro h
  rw [mem_pureSubgroup] at h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩ : ℕ)) h
  simp only [permHom_halfTwist, Fin.val_rev, Equiv.Perm.one_apply] at h0
  omega

/-- `halfTwist n` lies in `pureSubgroup n` if and only if `n ≤ 1`. -/
theorem halfTwist_mem_pureSubgroup_iff {n : ℕ} : halfTwist n ∈ pureSubgroup n ↔ n ≤ 1 :=
  ⟨fun h ↦ by by_contra hlt; exact halfTwist_not_mem_pureSubgroup_of_two_le (by omega) h,
    fun hn ↦ by rw [eq_one_of_le_one hn (halfTwist n)]; exact one_mem _⟩

/-- The Garside full twist `fullTwist n` commutes with every braid in `BraidGroup n`. -/
theorem commute_fullTwist (n : ℕ) (b : BraidGroup n) : Commute (fullTwist n) b := by
  rw [commute_iff_eq, fullTwist_def, sq]
  calc
    halfTwist n * halfTwist n * b =
        halfTwist n * (halfTwist n * strandRev n (strandRev n b)) := by
      rw [strandRev_strandRev, mul_assoc]
    _ = halfTwist n * strandRev n b * halfTwist n := by rw [halfTwist_mul_strandRev, mul_assoc]
    _ = b * (halfTwist n * halfTwist n) := by rw [halfTwist_mul_strandRev, mul_assoc]

/-- For every `n : ℕ`, `fullTwist n` lies in `Subgroup.center (BraidGroup n)`. -/
theorem fullTwist_mem_center (n : ℕ) : fullTwist n ∈ Subgroup.center (BraidGroup n) :=
  Subgroup.mem_center_iff.mpr fun b ↦ (commute_fullTwist n b).symm.eq

/-- On three strands, Garside's half-twist `halfTwist 3` is not central in `BraidGroup 3`. -/
theorem halfTwist_three_not_mem_center : halfTwist 3 ∉ Subgroup.center (BraidGroup 3) := fun h ↦ by
  have hc := Subgroup.mem_center_iff.mp h (sigma (0 : Fin 2))
  rw [halfTwist_mul_sigma, show (0 : Fin 2).rev = 1 from rfl] at hc
  have hp := congrArg (fun b ↦ (permHom 3 b 0 : ℕ)) (mul_right_cancel hc)
  simp [val_transposition_apply] at hp

end GarsideConjugationAndCenter

section WritheOrderAndTorusFactorization

private theorem exponentSum_sigmaNat_of_lt {n k : ℕ} (hk : k < n - 1) :
    ArtinGroup.exponentSum _ (sigmaNat n k) = Multiplicative.ofAdd 1 := by
  rw [sigmaNat_eq_sigma hk, exponentSum_sigma]

/-- An ascending sweep `ascSweep n i len` (`i + len ≤ n - 1`) has exponent sum `ofAdd len`. -/
theorem exponentSum_ascSweep {n i len : ℕ} (h : i + len ≤ n - 1) :
    ArtinGroup.exponentSum _ (ascSweep n i len) = Multiplicative.ofAdd (len : ℤ) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ, map_mul, ih (by omega), exponentSum_sigmaNat_of_lt (by omega), ← ofAdd_add]
    push_cast; rfl

/-- A descending sweep `descSweep n i len` (`i + len ≤ n - 1`) has exponent sum `ofAdd len`. -/
theorem exponentSum_descSweep {n i len : ℕ} (h : i + len ≤ n - 1) :
    ArtinGroup.exponentSum _ (descSweep n i len) = Multiplicative.ofAdd (len : ℤ) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [descSweep_succ, map_mul, exponentSum_sigmaNat_of_lt (by omega), ih (by omega), ← ofAdd_add]
    congr 1; omega

/-- `partialHalfTwist n k` (`k ≤ n`) has Artin exponent sum `ofAdd (Nat.choose k 2)`. -/
theorem exponentSum_partialHalfTwist {n k : ℕ} (hk : k ≤ n) :
    ArtinGroup.exponentSum _ (partialHalfTwist n k) =
      Multiplicative.ofAdd (Nat.choose k 2 : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.add_comm]
    rw [partialHalfTwist_succ, map_mul, ih (by omega), exponentSum_descSweep (by omega),
      ← ofAdd_add, hch, Nat.cast_add]

/-- The Garside half-twist `halfTwist n` has Artin exponent sum `binom(n, 2)`. -/
@[simp, grind =]
theorem exponentSum_halfTwist (n : ℕ) :
    ArtinGroup.exponentSum _ (halfTwist n) = Multiplicative.ofAdd (Nat.choose n 2 : ℤ) :=
  exponentSum_partialHalfTwist le_rfl

/-- The Garside full twist `fullTwist n` has Artin exponent sum `2 * binom(n, 2)`. -/
@[simp, grind =]
theorem exponentSum_fullTwist (n : ℕ) :
    ArtinGroup.exponentSum _ (fullTwist n) =
      Multiplicative.ofAdd (2 * (Nat.choose n 2 : ℤ)) := by
  rw [fullTwist_def, sq, map_mul, exponentSum_halfTwist, ← ofAdd_add, two_mul]

/-- The ascending torus braid `torusBraid n` has Artin exponent sum `(n - 1 : ℕ)`. -/
@[simp, grind =]
theorem exponentSum_torusBraid (n : ℕ) :
    ArtinGroup.exponentSum _ (torusBraid n) = Multiplicative.ofAdd ((n - 1 : ℕ) : ℤ) := by
  rw [torusBraid_def, exponentSum_ascSweep (by omega)]

/-- For `n ≥ 2` and any nonzero integer `k`, `halfTwist n ^ k ≠ 1`. -/
theorem halfTwist_zpow_ne_one {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0) :
    halfTwist n ^ k ≠ 1 := by
  intro h
  have hch : 1 ≤ Nat.choose n 2 := by simpa using Nat.choose_le_choose 2 hn
  have hw := congrArg (fun b ↦ Multiplicative.toAdd (ArtinGroup.exponentSum _ b)) h
  rw [map_zpow, exponentSum_halfTwist, ← ofAdd_zsmul, smul_eq_mul, toAdd_ofAdd, map_one,
    toAdd_one] at hw
  exact mul_ne_zero hk (by omega) hw

/-- For `n ≥ 2`, `halfTwist n` is nontrivial. -/
theorem halfTwist_ne_one {n : ℕ} (hn : 2 ≤ n) : halfTwist n ≠ 1 := by
  simpa using halfTwist_zpow_ne_one hn (one_ne_zero : (1 : ℤ) ≠ 0)

/-- For `n ≥ 2`, `halfTwist n` has infinite order. -/
theorem orderOf_halfTwist {n : ℕ} (hn : 2 ≤ n) : orderOf (halfTwist n) = 0 :=
  orderOf_eq_zero_iff'.mpr fun k hk h ↦
    halfTwist_zpow_ne_one hn (Int.natCast_ne_zero.mpr hk.ne') (by simpa using h)

/-- For `n ≥ 2` and any nonzero integer `k`, `fullTwist n ^ k ≠ 1`. -/
theorem fullTwist_zpow_ne_one {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0) :
    fullTwist n ^ k ≠ 1 := by
  rw [fullTwist_def, ← zpow_natCast, ← zpow_mul]
  exact halfTwist_zpow_ne_one hn (by omega)

/-- For `n ≥ 2`, `fullTwist n` is nontrivial. -/
theorem fullTwist_ne_one {n : ℕ} (hn : 2 ≤ n) : fullTwist n ≠ 1 := by
  simpa using fullTwist_zpow_ne_one hn (one_ne_zero : (1 : ℤ) ≠ 0)

/-- For `n ≥ 2`, `fullTwist n` has infinite order. -/
theorem orderOf_fullTwist {n : ℕ} (hn : 2 ≤ n) : orderOf (fullTwist n) = 0 :=
  orderOf_eq_zero_iff'.mpr fun k hk h ↦
    fullTwist_zpow_ne_one hn (Int.natCast_ne_zero.mpr hk.ne') (by simpa using h)

private theorem partialHalfTwist_succ_eq_ascSweep_mul (n k : ℕ) :
    partialHalfTwist n (k + 1) = ascSweep n 0 k * partialHalfTwist n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      partialHalfTwist n (k + 2) =
          (ascSweep n 0 k * partialHalfTwist n k) * (sigmaNat n k * descSweep n 0 k) := by
        rw [partialHalfTwist_succ, ih, descSweep_succ, zero_add]
      _ = (ascSweep n 0 k * sigmaNat n k) * (partialHalfTwist n k * descSweep n 0 k) := by
        rw [mul_assoc, ← mul_assoc (partialHalfTwist n k), ← sigmaNat_comm_partialHalfTwist le_rfl]
        simp only [mul_assoc]
      _ = ascSweep n 0 (k + 1) * partialHalfTwist n (k + 1) := by
        rw [ascSweep_succ, zero_add, partialHalfTwist_succ]

private theorem partialHalfTwist_comm_ascSweep_of_le {n d i len : ℕ} (h : d ≤ i) :
    partialHalfTwist n d * ascSweep n i len = ascSweep n i len * partialHalfTwist n d := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ, ← mul_assoc, ih, mul_assoc,
      ← sigmaNat_comm_partialHalfTwist (by omega : d ≤ i + len), ← mul_assoc]

private theorem strandRev_descSweep_zero {m k : ℕ} (hk : k ≤ m) :
    strandRev (m + 1) (descSweep (m + 1) 0 k) = ascSweep (m + 1) (m - k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hklt : k < m + 1 - 1 := by omega
    have hrev_lt : m - (k + 1) < m + 1 - 1 := by omega
    have hrev : (⟨k, hklt⟩ : Fin (m + 1 - 1)).rev = ⟨m - (k + 1), hrev_lt⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hidx : m - k = m - (k + 1) + 1 := by omega
    have hadd := ascSweep_add (m + 1) (m - (k + 1)) 1 k
    rw [Nat.add_comm 1 k, ascSweep_one, ← hidx] at hadd
    rw [descSweep_succ, zero_add, sigmaNat_eq_sigma hklt, map_mul, strandRev_sigma, hrev,
      ← sigmaNat_eq_sigma hrev_lt, ih (by omega), ← hadd]

/-- Strand reversal maps `torusBraid n` to the full descending sweep `descSweep n 0 (n - 1)`. -/
theorem strandRev_torusBraid (n : ℕ) :
    strandRev n (torusBraid n) = descSweep n 0 (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    apply (strandRev (m + 1)).injective
    rw [strandRev_strandRev]
    change torusBraid (m + 1) = strandRev (m + 1) (descSweep (m + 1) 0 m)
    rw [strandRev_descSweep_zero le_rfl, Nat.sub_self]
    rfl

private theorem halfTwist_mul_strandRev_partialHalfTwist {m k : ℕ} (hk : k ≤ m + 1) :
    halfTwist (m + 1) * strandRev (m + 1) (partialHalfTwist (m + 1) k) =
      torusBraid (m + 1) ^ k * partialHalfTwist (m + 1) (m + 1 - k) := by
  induction k with
  | zero => simp [halfTwist_def]
  | succ k ih =>
    have hsub1 : m + 1 - k = (m - k) + 1 := by omega
    have hsub2 : m + 1 - (k + 1) = m - k := by omega
    have htorus : ascSweep (m + 1) 0 (m - k) * ascSweep (m + 1) (m - k) k = torusBraid (m + 1) := by
      simpa only [zero_add, Nat.sub_add_cancel (by omega : k ≤ m), torusBraid_def,
        Nat.add_sub_cancel] using (ascSweep_add (m + 1) 0 (m - k) k).symm
    calc
      halfTwist (m + 1) * strandRev (m + 1) (partialHalfTwist (m + 1) (k + 1)) =
          (halfTwist (m + 1) * strandRev (m + 1) (partialHalfTwist (m + 1) k)) *
            ascSweep (m + 1) (m - k) k := by
        rw [partialHalfTwist_succ, map_mul, strandRev_descSweep_zero (by omega), mul_assoc]
      _ = torusBraid (m + 1) ^ k * ascSweep (m + 1) 0 (m - k) *
            (partialHalfTwist (m + 1) (m - k) * ascSweep (m + 1) (m - k) k) := by
        rw [ih (by omega), hsub1, partialHalfTwist_succ_eq_ascSweep_mul]
        simp only [mul_assoc]
      _ = torusBraid (m + 1) ^ (k + 1) * partialHalfTwist (m + 1) (m + 1 - (k + 1)) := by
        rw [partialHalfTwist_comm_ascSweep_of_le le_rfl, ← mul_assoc,
          mul_assoc (torusBraid (m + 1) ^ k), htorus, ← pow_succ, hsub2]

/-- Torus-braid power factorization: `torusBraid n ^ n = fullTwist n`. -/
theorem torusBraid_pow_eq_fullTwist (n : ℕ) : torusBraid n ^ n = fullTwist n := by
  cases n with
  | zero => simp
  | succ m =>
    have h := halfTwist_mul_strandRev_partialHalfTwist (m := m) (k := m + 1) le_rfl
    rw [← halfTwist_def, strandRev_halfTwist, Nat.sub_self, partialHalfTwist_zero, mul_one, ← sq,
      ← fullTwist_def] at h
    exact h.symm

/-- Descending-sweep power factorization: `descSweep n 0 (n - 1) ^ n = fullTwist n`. -/
theorem descSweep_pow_eq_fullTwist (n : ℕ) : descSweep n 0 (n - 1) ^ n = fullTwist n := by
  rw [← strandRev_torusBraid, ← map_pow, torusBraid_pow_eq_fullTwist, strandRev_fullTwist]

end WritheOrderAndTorusFactorization

end BraidGroup

end TauCeti
