module

public import PaperLib.KnotTheory.JonesPolynomial.Basic
public import TauCeti.KnotTheory.BraidWord.Equivalence
public import TauCeti.KnotTheory.PDCode.Oriented.Component

/-!
# Strand Permutations, Closure Components, Pure Braid Words, and Flip Symmetry

This module develops the upward and downward strand permutations of a braid word, the strand-order
flip involution on Artin braid groups, braid words, and Markov braids, the canonical bijection
between cycle orbits of the strand permutation and diagram components of the oriented closure
PD-code, pure braid words, and the sign–parity congruences linking word length, closure writhe,
strand count, and component count.

## Main declarations

- `TauCeti.BraidWord.upwardPerm`: upward strand permutation of `w : BraidWord n`, satisfying
  `(u ++ v).upwardPerm = v.upwardPerm * u.upwardPerm` and
  `w.upwardPerm = (BraidGroup.permHom n w.toBraid)⁻¹`.
- `TauCeti.BraidWord.IsPure`: purity predicate `w.toBraid ∈ BraidGroup.pureSubgroup n`, with
  closure laws, `BraidWord.isPure_iff_componentCount_closure_eq`, and nontrivial witnesses.
- `TauCeti.BraidGroup.flip`, `TauCeti.BraidGroup.flipEquiv`, `TauCeti.BraidWord.flip`,
  `TauCeti.MarkovBraid.flip`: strand-order flip involution via `Fin.rev`, commuting with `mirror`
  and `reverse`, preserving `exponentSum` and `writhe`, intertwining `permHom` via `Fin.revPerm`,
  and preserving Artin, free-cancellation, and word equivalences.
- `TauCeti.BraidWord.strandComponent`, `TauCeti.BraidWord.closureComponentEquiv`: canonical
  surjection from `Fin n` to `w.closure.Component` and induced equivalence from cycle orbits of
  `BraidGroup.permHom n w.toBraid` to `w.closure.Component`, giving `componentCount_closure`,
  `componentCount_closure_eq_markov`, and `componentCount_closure_eq_one_iff`.
- `TauCeti.BraidWord.sign_permHom_toBraid`,
  `TauCeti.BraidWord.length_add_modEq_componentCount_closure`,
  `TauCeti.BraidWord.writhe_closure_add_modEq_componentCount_closure`: strand-permutation sign and
  mod-`2` congruences and parity corollaries for pure and single-component words.
-/


public section

namespace TauCeti

namespace BraidGroup

section Flip

variable {n : ℕ}

/-- The strand-order flip homomorphism on `BraidGroup n`, sending `sigma i` to `sigma i.rev`. -/
def flip : BraidGroup n →* BraidGroup n :=
  lift (fun i ↦ sigma i.rev)
    (fun {i j} h ↦ sigma_mul_sigma_comm (by
      simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega))
    (fun {i j} h ↦ sigma_braid (by
      simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega))

/-- Defining equation for `BraidGroup.flip` via `BraidGroup.lift`. -/
theorem flip_def :
    (flip : BraidGroup n →* BraidGroup n) =
      lift (fun i ↦ sigma i.rev)
        (fun {i j} h ↦ sigma_mul_sigma_comm (by
          simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega))
        (fun {i j} h ↦ sigma_braid (by
          simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega)) := (rfl)

/-- `BraidGroup.flip` maps each Artin generator `sigma i` to `sigma i.rev`. -/
@[simp, grind =]
theorem flip_sigma (i : Fin (n - 1)) : flip (sigma i) = sigma i.rev := by rw [flip_def, lift_sigma]

/-- Applying `BraidGroup.flip` twice returns the original braid. -/
@[simp, grind =] theorem flip_flip (b : BraidGroup n) : flip (flip b) = b := by
  have h : (flip (n := n)).comp flip = MonoidHom.id (BraidGroup n) := hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Strand-order flip on `BraidGroup n` is an involution. -/
theorem flip_involutive : Function.Involutive (BraidGroup.flip (n := n)) := flip_flip

variable (n) in
/-- Strand-order flip on `BraidGroup n` bundled as a multiplicative automorphism. -/
def flipEquiv : BraidGroup n ≃* BraidGroup n where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  map_mul' := map_mul flip

/-- Evaluating `flipEquiv n` on a braid applies `BraidGroup.flip`. -/
@[simp, grind =] theorem flipEquiv_apply (b : BraidGroup n) : flipEquiv n b = flip b := (rfl)

/-- The inverse of `flipEquiv n` is itself. -/
@[simp, grind =]
theorem flipEquiv_symm : (flipEquiv n).symm = flipEquiv n := MulEquiv.ext fun _ ↦ rfl

/-- Strand-order flip commutes with mirror reflection on `BraidGroup n`. -/
theorem flip_mirror (b : BraidGroup n) : flip (mirror b) = mirror (flip b) := by
  have h : (flip (n := n)).comp mirror = mirror.comp flip := hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Strand-order flip commutes with braid reversal on `BraidGroup n`. -/
theorem flip_reverse (b : BraidGroup n) : flip (reverse b) = reverse (flip b) := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [reverse_mul, map_mul, map_mul, reverse_mul, ha, hb]
  | inv b hb => rw [reverse_inv, map_inv, map_inv, reverse_inv, hb]

/-- Strand-order flip preserves the Artin exponent sum. -/
@[simp] theorem exponentSum_flip (b : BraidGroup n) :
    ArtinGroup.exponentSum _ (flip b) = ArtinGroup.exponentSum _ b := by
  have h : (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))).comp flip =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) := hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- Strand-order flip intertwines `BraidGroup.permHom` via conjugation by `Fin.revPerm`. -/
theorem permHom_flip (b : BraidGroup n) :
    permHom n (flip b) = Fin.revPerm * permHom n b * Fin.revPerm := by
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
    ext x
    simp
  have h : (permHom n).comp flip = (MulAut.conj Fin.revPerm).toMonoidHom.comp (permHom n) :=
    hom_ext fun i ↦ by
      simp only [MonoidHom.comp_apply, flip_sigma, permHom_sigma, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, MulAut.conj_apply, hinv]
      exact (revPerm_mul_transposition_mul_revPerm i).symm
  simpa only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulAut.conj_apply, hinv] using DFunLike.congr_fun h b

/-- Strand-order flip transports the underlying strand permutation along `Fin.revPerm`. -/
@[simp] theorem permHom_flip_eq_permCongr (b : BraidGroup n) :
    permHom n (flip b) = Fin.revPerm.permCongr (permHom n b) := by
  ext x
  rw [permHom_flip]
  simp

/-- Strand-order flip preserves membership in `BraidGroup.pureSubgroup n`. -/
theorem mem_pureSubgroup_flip_iff {b : BraidGroup n} :
    flip b ∈ pureSubgroup n ↔ b ∈ pureSubgroup n := by
  simp only [mem_pureSubgroup, permHom_flip_eq_permCongr]
  exact ⟨fun h ↦ Fin.revPerm.permCongr.injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Strand-order flip preserves the cycle orbit count of the underlying strand permutation. -/
theorem orbitCount_permHom_flip (b : BraidGroup n) :
    orbitCount (permHom n (flip b)) = orbitCount (permHom n b) := by
  rw [permHom_flip_eq_permCongr, Equiv.orbitCount_permCongr]

end Flip

end BraidGroup

namespace BraidWord

open BraidGroup PDCode OrientedPDCode Equiv Equiv.Perm

section UpwardAndFlip

variable {n : ℕ}

/-- The upward strand permutation of `w : BraidWord n`, tracking strand positions from bottom to
top: `upwardPerm [] = 1` and `upwardPerm (x :: v) = upwardPerm v * transposition x.1`. -/
def upwardPerm : BraidWord n → Equiv.Perm (Fin n)
  | [] => 1
  | x :: v => upwardPerm v * transposition x.1

/-- Defining equation for `BraidWord.upwardPerm` by structural recursion. -/
theorem upwardPerm_def (w : BraidWord n) :
    w.upwardPerm = match w with | [] => 1 | x :: v => upwardPerm v * transposition x.1 := by
  cases w <;> rfl

/-- The empty braid word has trivial upward strand permutation. -/
@[simp, grind =] theorem upwardPerm_nil : upwardPerm ([] : BraidWord n) = 1 := (rfl)

/-- Prepending a crossing `(i, ε)` multiplies `upwardPerm v` on the right by `transposition x.1`. -/
@[simp, grind =] theorem upwardPerm_cons (x : Fin (n - 1) × ℤˣ) (v : BraidWord n) :
    upwardPerm (x :: v) = v.upwardPerm * transposition x.1 := (rfl)

/-- Concatenation reverses multiplication of upward strand permutations:
`(u ++ v).upwardPerm = v.upwardPerm * u.upwardPerm`. -/
@[simp] theorem upwardPerm_append (u v : BraidWord n) :
    (u ++ v).upwardPerm = v.upwardPerm * u.upwardPerm := by
  induction u with
  | nil => simp
  | cons x u ih => rw [List.cons_append, upwardPerm_cons, ih, upwardPerm_cons, mul_assoc]

/-- The upward strand permutation of `w` is the inverse of `BraidGroup.permHom n w.toBraid`. -/
theorem upwardPerm_eq_inv_permHom_toBraid (w : BraidWord n) :
    w.upwardPerm = (permHom n w.toBraid)⁻¹ := by
  induction w with
  | nil => simp
  | cons x v ih =>
    have hinv : (transposition x.1)⁻¹ = transposition x.1 :=
      inv_eq_of_mul_eq_one_right (transposition_mul_self x.1)
    have hpow : transposition x.1 ^ (x.2 : ℤ) = transposition x.1 := by
      rcases Int.units_eq_one_or x.2 with h | h <;> simp [h, hinv]
    rw [upwardPerm_cons, ih, toBraid_cons, map_mul, map_zpow, permHom_sigma, hpow,
      mul_inv_rev, hinv]

/-- Two strand positions lie in the same cycle of `w.upwardPerm` if and only if they lie in the
same cycle of `BraidGroup.permHom n w.toBraid`. -/
theorem sameCycle_upwardPerm_iff (w : BraidWord n) (p q : Fin n) :
    w.upwardPerm.SameCycle p q ↔ (permHom n w.toBraid).SameCycle p q := by
  rw [upwardPerm_eq_inv_permHom_toBraid, sameCycle_inv]

/-- The cycle orbit count of `w.upwardPerm` equals that of `BraidGroup.permHom n w.toBraid`. -/
@[simp] theorem orbitCount_upwardPerm (w : BraidWord n) :
    orbitCount w.upwardPerm = orbitCount (permHom n w.toBraid) := by
  rw [upwardPerm_eq_inv_permHom_toBraid, Perm.orbitCount_inv]

/-- Any strand position involved in no crossing of `w` is fixed by `w.upwardPerm`. -/
theorem upwardPerm_apply_of_crossingsAt_eq_nil {w : BraidWord n} {p : Fin n}
    (hp : w.crossingsAt p = []) : w.upwardPerm p = p := by
  induction w with
  | nil => simp
  | cons x v ih =>
    obtain ⟨hv, h1, h2⟩ := (crossingsAt_cons_eq_nil_iff x v p).mp hp
    rw [upwardPerm_cons, Perm.mul_apply, transposition_eq_swap,
      Equiv.swap_apply_of_ne_of_ne h1 h2, ih hv]

/-- Any strand position involved in no crossing of `w` is fixed by
`BraidGroup.permHom n w.toBraid`. -/
theorem permHom_toBraid_apply_of_crossingsAt_eq_nil {w : BraidWord n} {p : Fin n}
    (hp : w.crossingsAt p = []) : permHom n w.toBraid p = p := by
  have hup := upwardPerm_apply_of_crossingsAt_eq_nil hp
  rw [upwardPerm_eq_inv_permHom_toBraid] at hup
  exact (Perm.inv_eq_iff_eq.mp hup).symm

/-- A braid word `w : BraidWord n` is pure if `w.toBraid ∈ BraidGroup.pureSubgroup n`. -/
def IsPure (w : BraidWord n) : Prop := w.toBraid ∈ pureSubgroup n

/-- Defining equation for `BraidWord.IsPure`. -/
theorem isPure_def (w : BraidWord n) : w.IsPure ↔ w.toBraid ∈ pureSubgroup n := Iff.rfl

/-- A braid word is pure if and only if its represented strand permutation is `1`. -/
@[simp, grind =] theorem isPure_iff (w : BraidWord n) : w.IsPure ↔ permHom n w.toBraid = 1 := by
  rw [isPure_def, mem_pureSubgroup]

/-- Positive witness on `BraidWord 2`: `[(0, 1), (0, 1)]` is pure. -/
theorem isPure_double_sigma_zero : IsPure ([(0, 1), (0, 1)] : BraidWord 2) := by
  rw [isPure_def, toBraid_cons, toBraid_cons, toBraid_nil, mul_one, Units.val_one, zpow_one, ← sq]
  exact sigma_sq_mem_pureSubgroup (n := 2) 0

/-- Negative witness on `BraidWord 2`: `[(0, 1)]` is not pure. -/
theorem not_isPure_single_sigma_zero : ¬ IsPure ([(0, 1)] : BraidWord 2) := by
  rw [isPure_def, toBraid_cons, toBraid_nil, mul_one, Units.val_one, zpow_one]
  exact sigma_not_mem_pureSubgroup (n := 2) 0

/-- Strand-order flip of `w : BraidWord n`, reversing every generator index via `Fin.rev`. -/
def flip (w : BraidWord n) : BraidWord n := w.map fun x ↦ (x.1.rev, x.2)

/-- Defining equation for `BraidWord.flip`. -/
theorem flip_def (w : BraidWord n) : w.flip = w.map fun x ↦ (x.1.rev, x.2) := (rfl)

/-- Flipping the empty braid word returns `[]`. -/
@[simp, grind =] theorem flip_nil : flip ([] : BraidWord n) = [] := (rfl)

/-- Flipping `x :: w` flips the level of `x` via `Fin.rev` and recurses on `w`. -/
@[simp, grind =] theorem flip_cons (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    flip (x :: w) = (x.1.rev, x.2) :: w.flip := (rfl)

/-- Strand-order flip distributes over braid-word concatenation. -/
@[simp, grind =] theorem flip_append (u v : BraidWord n) : (u ++ v).flip = u.flip ++ v.flip := by
  rw [flip_def, flip_def, flip_def, List.map_append]

/-- Applying `BraidWord.flip` twice returns the original braid word. -/
@[simp, grind =]
theorem flip_flip (w : BraidWord n) : w.flip.flip = w := by simp [flip_def, Function.comp_def]

/-- Strand-order flip on `BraidWord n` is an involution. -/
theorem flip_involutive : Function.Involutive (BraidWord.flip (n := n)) := flip_flip

/-- Strand-order flip preserves the length of a braid word. -/
@[simp, grind =] theorem length_flip (w : BraidWord n) :
    List.length (α := Fin (n - 1) × ℤˣ) w.flip = w.length := List.length_map _

/-- Flipping a braid word applies `BraidGroup.flip` to the represented braid. -/
@[simp] theorem toBraid_flip (w : BraidWord n) : w.flip.toBraid = BraidGroup.flip w.toBraid := by
  induction w with
  | nil => simp
  | cons x v ih =>
    rw [flip_cons, toBraid_cons, toBraid_cons, ih, map_mul, map_zpow, BraidGroup.flip_sigma]

/-- Word-level strand-order flip commutes with mirror reflection. -/
theorem flip_mirror (w : BraidWord n) : w.mirror.flip = w.flip.mirror := by
  simp [flip_def, mirror_def, Function.comp_def]

/-- Word-level strand-order flip commutes with letter-order reversal. -/
theorem reverse_flip (w : BraidWord n) : flip w.reverse = w.flip.reverse := by
  rw [flip_def, flip_def, List.map_reverse]

/-- Flipping a braid word preserves the writhe of its oriented closure diagram. -/
theorem writhe_closure_flip (w : BraidWord n) : w.flip.closure.writhe = w.closure.writhe := by
  rw [writhe_closure, writhe_closure, toBraid_flip, BraidGroup.exponentSum_flip]

/-- Flipping an elementary `ArtinStep` produces an `ArtinStep` in the forward or reverse
direction. -/
theorem ArtinStep.flip_or_symm {u v : BraidWord n} (h : ArtinStep u v) :
    ArtinStep u.flip v.flip ∨ ArtinStep v.flip u.flip := by
  cases h with
  | @commute pre suf a b hab =>
    refine Or.inl ?_
    have hab' : (a.1.rev : ℕ) + 2 ≤ b.1.rev ∨ (b.1.rev : ℕ) + 2 ≤ a.1.rev := by
      simp only [Fin.val_rev]; have := a.1.isLt; have := b.1.isLt; omega
    simpa only [flip_append, flip_cons] using
      ArtinStep.commute pre.flip suf.flip (a := (a.1.rev, a.2)) (b := (b.1.rev, b.2)) hab'
  | @braid pre suf i j ε hij =>
    refine Or.inr ?_
    have hij' : (i.rev : ℕ) = (j.rev : ℕ) + 1 := by
      simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega
    simpa only [flip_append, flip_cons] using ArtinStep.braid pre.flip suf.flip ε hij'

/-- Flipping an elementary `ArtinStep` yields Artin-equivalent flipped words. -/
theorem ArtinStep.artinEquiv_flip {u v : BraidWord n} (h : ArtinStep u v) :
    ArtinEquiv u.flip v.flip :=
  h.flip_or_symm.elim ArtinEquiv.of_step fun hb ↦ (ArtinEquiv.of_step hb).symm

/-- Strand-order flip preserves Artin equivalence of braid words. -/
theorem ArtinEquiv.flip {u v : BraidWord n} (h : ArtinEquiv u v) : ArtinEquiv u.flip v.flip :=
  h.induction (fun hs ↦ hs.artinEquiv_flip) (fun _ ↦ ArtinEquiv.refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Strand-order flip preserves and reflects Artin equivalence of braid words. -/
@[simp]
theorem artinEquiv_flip_iff {u v : BraidWord n} : ArtinEquiv u.flip v.flip ↔ ArtinEquiv u v :=
  ⟨fun h ↦ by simpa using h.flip, ArtinEquiv.flip⟩

/-- Strand-order flip preserves single free-cancellation steps. -/
theorem FreeCancelStep.flip {u v : BraidWord n} (h : FreeCancelStep u v) :
    FreeCancelStep u.flip v.flip := by
  cases h with
  | insert pre suf i ε =>
    simpa only [flip_append, flip_cons, flip_nil] using
      FreeCancelStep.insert pre.flip suf.flip i.rev ε
  | delete pre suf i ε =>
    simpa only [flip_append, flip_cons, flip_nil] using
      FreeCancelStep.delete pre.flip suf.flip i.rev ε

/-- Strand-order flip preserves and reflects single free-cancellation steps. -/
@[simp] theorem freeCancelStep_flip_iff {u v : BraidWord n} :
    FreeCancelStep u.flip v.flip ↔ FreeCancelStep u v :=
  ⟨fun h ↦ by simpa using h.flip, FreeCancelStep.flip⟩

/-- Strand-order flip preserves free-cancellation equivalence of braid words. -/
theorem FreeCancelEquiv.flip {u v : BraidWord n} (h : FreeCancelEquiv u v) :
    FreeCancelEquiv u.flip v.flip :=
  h.induction (fun hs ↦ FreeCancelEquiv.of_step hs.flip) (fun _ ↦ FreeCancelEquiv.refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Strand-order flip preserves and reflects free-cancellation equivalence. -/
@[simp] theorem freeCancelEquiv_flip_iff {u v : BraidWord n} :
    FreeCancelEquiv u.flip v.flip ↔ FreeCancelEquiv u v :=
  ⟨fun h ↦ by simpa using h.flip, FreeCancelEquiv.flip⟩

/-- Strand-order flip preserves braid-word equivalence. -/
theorem WordEquiv.flip {u v : BraidWord n} (h : WordEquiv u v) : WordEquiv u.flip v.flip :=
  h.induction (motive := fun a b ↦ WordEquiv a.flip b.flip)
    (fun hs ↦ WordEquiv.of_artinEquiv hs.artinEquiv_flip)
    (fun hs ↦ WordEquiv.of_freeCancelStep hs.flip)
    (fun _ ↦ WordEquiv.refl _) (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- Strand-order flip preserves and reflects braid-word equivalence. -/
@[simp] theorem wordEquiv_flip_iff {u v : BraidWord n} : WordEquiv u.flip v.flip ↔ WordEquiv u v :=
  ⟨fun h ↦ by simpa using h.flip, WordEquiv.flip⟩

end UpwardAndFlip

end BraidWord

namespace MarkovBraid

open BraidGroup

/-- Strand-order flip of a Markov braid, applying `BraidGroup.flip` to `β.braid`. -/
@[expose] def flip (β : MarkovBraid) : MarkovBraid := ⟨β.predStrands, BraidGroup.flip β.braid⟩

/-- Defining equation for `MarkovBraid.flip`. -/
theorem flip_def (β : MarkovBraid) : β.flip = ⟨β.predStrands, BraidGroup.flip β.braid⟩ := (rfl)

/-- Strand-order flip preserves the strand-count parameter `predStrands` of a Markov braid. -/
@[simp, grind =]
theorem predStrands_flip (β : MarkovBraid) : β.flip.predStrands = β.predStrands := (rfl)

/-- Strand-order flip applies `BraidGroup.flip` to the underlying braid of a Markov braid. -/
@[simp, grind =]
theorem braid_flip (β : MarkovBraid) : β.flip.braid = BraidGroup.flip β.braid := (rfl)

/-- Evaluating `MarkovBraid.flip` on `⟨n, b⟩` yields `⟨n, BraidGroup.flip b⟩`. -/
@[simp, grind =]
theorem flip_mk (n : ℕ) (b : BraidGroup (n + 1)) : flip ⟨n, b⟩ = ⟨n, BraidGroup.flip b⟩ := (rfl)

/-- Applying `MarkovBraid.flip` twice returns the original Markov braid. -/
@[simp, grind =] theorem flip_flip (β : MarkovBraid) : β.flip.flip = β := by
  rcases β with ⟨n, b⟩
  simp only [flip_mk, BraidGroup.flip_flip]

/-- Strand-order flip on `MarkovBraid` is an involution. -/
theorem flip_involutive : Function.Involutive MarkovBraid.flip := flip_flip

/-- Strand-order flip commutes with mirror reflection on Markov braids. -/
theorem flip_mirror (β : MarkovBraid) : β.mirror.flip = β.flip.mirror := by
  rcases β with ⟨n, b⟩
  simp only [mirror_mk, flip_mk, BraidGroup.flip_mirror]

/-- Strand-order flip commutes with reversal on Markov braids. -/
theorem flip_reverse (β : MarkovBraid) : β.reverse.flip = β.flip.reverse := by
  rcases β with ⟨n, b⟩
  simp only [reverse_mk, flip_mk, BraidGroup.flip_reverse]

/-- Strand-order flip preserves the closure component count of a Markov braid. -/
@[simp]
theorem componentCount_flip (β : MarkovBraid) : β.flip.componentCount = β.componentCount := by
  rcases β with ⟨n, b⟩
  rw [flip_mk, componentCount_eq_orbitCount, componentCount_eq_orbitCount]
  simp

/-- Strand-order flip preserves the knot predicate on Markov braids. -/
theorem isKnot_flip_iff (β : MarkovBraid) : β.flip.IsKnot ↔ β.IsKnot := by simp

end MarkovBraid

namespace BraidWord

open BraidGroup PDCode OrientedPDCode Equiv Equiv.Perm

section ClosureComponents

variable {n : ℕ} (w : BraidWord n)

/-- The diagram component of `w.closure` visited at strand position `p`: the corresponding
crossing-free circle when `w.crossingsAt p = []`, and the outgoing traversal component of the
closing half-edge on position `p` when `w.crossingsAt p ≠ []`. -/
noncomputable def strandComponent (p : Fin n) : w.closure.Component :=
  if hp : w.crossingsAt p = [] then Sum.inr (w.crossinglessIndex hp)
  else w.closure.componentOfOutgoing ⟨w.closingHalfEdge p hp, w.orientation_closingHalfEdge p hp⟩

/-- Defining equation for `BraidWord.strandComponent`. -/
theorem strandComponent_def (p : Fin n) :
    w.strandComponent p =
      if hp : w.crossingsAt p = [] then Sum.inr (w.crossinglessIndex hp)
      else w.closure.componentOfOutgoing
        ⟨w.closingHalfEdge p hp, w.orientation_closingHalfEdge p hp⟩ := (rfl)

/-- On an inactive strand position `p`, `w.strandComponent p` is the crossingless circle indexed
by `w.crossinglessIndex hp`. -/
@[simp] theorem strandComponent_of_crossingsAt_eq_nil {p : Fin n} (hp : w.crossingsAt p = []) :
    w.strandComponent p = Sum.inr (w.crossinglessIndex hp) := by simp [strandComponent_def, hp]

/-- On an active strand position `p`, `w.strandComponent p` is the outgoing traversal component
of the closing half-edge `w.closingHalfEdge p hp`. -/
theorem strandComponent_of_crossingsAt_ne_nil {p : Fin n} (hp : w.crossingsAt p ≠ []) :
    w.strandComponent p = w.closure.componentOfOutgoing
      ⟨w.closingHalfEdge p hp, w.orientation_closingHalfEdge p hp⟩ := by
  simp [strandComponent_def, hp]

private theorem sorted_head_le_of_mem {α : Type*} [LinearOrder α] {l : List α}
    (hs : l.SortedLT) (hl : l ≠ []) {x : α} (hx : x ∈ l) : l.head hl ≤ x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.head_eq_getElem]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hs) 0 i
      (by omega) hi hpos).le

private theorem le_sorted_getLast_of_mem {α : Type*} [LinearOrder α] {l : List α}
    (hs : l.SortedLT) (hl : l ≠ []) {x : α} (hx : x ∈ l) : x ≤ l.getLast hl := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getLast_eq_getElem]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hs) i (l.length - 1)
      hi (by omega) hlt).le

private theorem upwardPerm_drop_succ {k : ℕ} (hk : k < w.length) (p : Fin n) :
    upwardPerm (w.drop k) p = upwardPerm (w.drop (k + 1)) (transposition w[k].1 p) := by
  rw [List.drop_eq_getElem_cons hk, upwardPerm_cons, Perm.mul_apply]

private theorem crossingsAt_upwardPerm_ne_nil {p : Fin n} (hp : w.crossingsAt p ≠ []) :
    w.crossingsAt (w.upwardPerm p) ≠ [] := fun hnil ↦
  hp (w.upwardPerm.injective (upwardPerm_apply_of_crossingsAt_eq_nil hnil) ▸ hnil)

private theorem mem_crossingsAt_transposition {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) : j ∈ w.crossingsAt (transposition w[j.val].1 p) := by
  rw [mem_crossingsAt] at hj ⊢
  exact hj.elim (fun h ↦ Or.inr (h ▸ transposition_apply_strand _))
    (fun h ↦ Or.inl (h ▸ transposition_apply_strandSucc _))

private theorem crossingTurn_closure_incomingSlot {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) :
    w.closure.crossingTurn (w.closure.crossing j (w.incomingSlot j p)) =
      w.closure.crossing j (w.outgoingSlot j (transposition w[j.val].1 p)) := by
  have hturn := w.closure.crossingTurn_crossing j (w.incomingSlot j p)
  rw [← w.closure.crossing_apply] at hturn
  rw [hturn]
  rcases w.mem_crossingsAt.mp hj with rfl | rfl
  · rw [incomingSlot_strand, transposition_apply_strand, outgoingSlot_strandSucc,
      oppositeCrossingSlot_apply]; rfl
  · rw [incomingSlot_strandSucc, transposition_apply_strandSucc, outgoingSlot_strand,
      oppositeCrossingSlot_apply]; rfl

private def crossingsFrom (k : ℕ) (p : Fin n) : List (Fin w.length) :=
  (w.crossingsAt p).filter fun j ↦ decide (k ≤ j.val)

private theorem mem_crossingsFrom {k : ℕ} {p : Fin n} {j : Fin w.length} :
    j ∈ crossingsFrom w k p ↔ j ∈ w.crossingsAt p ∧ k ≤ j.val := by simp [crossingsFrom]

private theorem sortedLT_crossingsFrom (k : ℕ) (p : Fin n) : (crossingsFrom w k p).SortedLT := by
  rw [List.sortedLT_iff_pairwise]
  exact (List.sortedLT_iff_pairwise.mp (w.sortedLT_crossingsAt p)).filter _

private def heightEdge (k : ℕ) (p : Fin n) : Option (Fin (4 * w.length)) :=
  match crossingsFrom w k p with
  | j :: _ => some (w.closure.edgePair.val (w.closure.crossing j (w.incomingSlot j p)))
  | [] => if hp : w.crossingsAt p ≠ [] then some (w.closingHalfEdge p hp) else none

private theorem heightEdge_of_ne_nil {k : ℕ} {p : Fin n} (h : crossingsFrom w k p ≠ []) :
    heightEdge w k p = some (w.closure.edgePair.val (w.closure.crossing
      ((crossingsFrom w k p).head h) (w.incomingSlot ((crossingsFrom w k p).head h) p))) := by
  obtain ⟨j, tail, hcons⟩ := List.exists_cons_of_ne_nil h; simp [heightEdge, hcons]

private theorem heightEdge_of_eq_nil {k : ℕ} {p : Fin n} (hp : w.crossingsAt p ≠ [])
    (h : crossingsFrom w k p = []) : heightEdge w k p = some (w.closingHalfEdge p hp) := by
  simp [heightEdge, h, hp]

private theorem heightEdge_zero {p : Fin n} (hp : w.crossingsAt p ≠ []) :
    heightEdge w 0 p = some (w.closingHalfEdge p hp) := by
  have hcf : crossingsFrom w 0 p = w.crossingsAt p := by simp [crossingsFrom]
  rw [heightEdge_of_ne_nil w (hcf ▸ hp)]
  simp only [hcf, ← w.edgePair_closingHalfEdge p hp, w.closure.edgePair.apply_apply]

private theorem heightEdge_of_length_le {k : ℕ} (hk : w.length ≤ k) {p : Fin n}
    (hp : w.crossingsAt p ≠ []) : heightEdge w k p = some (w.closingHalfEdge p hp) := by
  refine heightEdge_of_eq_nil w hp (List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦ ?_)
  have := ((mem_crossingsFrom w).mp hj).2; have := j.isLt; omega

private theorem nextCrossing_apply_eq_head_crossingsFrom {p : Fin n} {j : Fin w.length}
    (hj : j ∈ w.crossingsAt p) (hne : crossingsFrom w (j.val + 1) p ≠ []) :
    w.nextCrossing p j = (crossingsFrom w (j.val + 1) p).head hne := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  have hpair := List.pairwise_iff_getElem.mp
    (List.sortedLT_iff_pairwise.mp (w.sortedLT_crossingsAt p))
  have hilt : i + 1 < (w.crossingsAt p).length := by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hm1, hm2⟩ := (mem_crossingsFrom w).mp hm
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hm1
    have hir : i < r := by
      by_contra! hri
      rcases eq_or_lt_of_le hri with rfl | hlt
      · omega
      · have := Fin.lt_def.mp (hpair r i hr hi hlt); omega
    omega
  have hstep : w.nextCrossing p (w.crossingsAt p)[i] = (w.crossingsAt p)[i + 1] := by
    simpa only [Nat.mod_eq_of_lt hilt] using w.nextCrossing_apply_getElem p i hi
  rw [hstep]
  apply le_antisymm
  · obtain ⟨hmin1, hmin2⟩ := (mem_crossingsFrom w).mp (List.head_mem hne)
    obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmin1
    rw [← heq]
    have hir : i + 1 ≤ r := by
      by_contra! hri
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hri) with rfl | hlt
      · rw [← heq] at hmin2; omega
      · have := Fin.lt_def.mp (hpair r i hr hi hlt); rw [← heq] at hmin2; omega
    exact (eq_or_lt_of_le hir).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hpair (i + 1) r hilt hr hlt).le
  · have hlt := Fin.lt_def.mp (hpair i (i + 1) hi hilt (Nat.lt_succ_self i))
    exact sorted_head_le_of_mem (sortedLT_crossingsFrom w _ p) hne
      ((mem_crossingsFrom w).mpr ⟨List.getElem_mem hilt, by omega⟩)

private theorem crossingsFrom_eq_succ_of_notMem {k : ℕ} (hk : k < w.length) {p : Fin n}
    (hnot : (⟨k, hk⟩ : Fin w.length) ∉ w.crossingsAt p) :
    crossingsFrom w k p = crossingsFrom w (k + 1) (transposition w[k].1 p) := by
  have htp : transposition w[k].1 p = p := by
    rw [mem_crossingsAt (j := ⟨k, hk⟩), not_or] at hnot
    rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
  rw [htp]
  refine List.SortedLT.eq_of_mem_iff (sortedLT_crossingsFrom w k p)
    (sortedLT_crossingsFrom w (k + 1) p) fun j ↦ ?_
  simp only [mem_crossingsFrom]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  rcases eq_or_lt_of_le h2 with heq | hlt
  · have hj : j = ⟨k, hk⟩ := Fin.ext heq.symm; exact (hnot (hj ▸ h1)).elim
  · omega

private theorem heightEdge_succ_of_notMem {k : ℕ} (hk : k < w.length) {p : Fin n}
    (hnot : (⟨k, hk⟩ : Fin w.length) ∉ w.crossingsAt p) :
    heightEdge w k p = heightEdge w (k + 1) (transposition w[k].1 p) := by
  have htp : transposition w[k].1 p = p := by
    rw [mem_crossingsAt (j := ⟨k, hk⟩), not_or] at hnot
    rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
  have hcf := crossingsFrom_eq_succ_of_notMem w hk hnot
  rw [htp] at hcf ⊢; rw [heightEdge, heightEdge, hcf]

private theorem heightEdge_crossing_outgoingSlot {j : Fin w.length} {p : Fin n}
    (hj : j ∈ w.crossingsAt p) :
    heightEdge w (j.val + 1) p = some (w.closure.crossing j (w.outgoingSlot j p)) := by
  have hp : w.crossingsAt p ≠ [] := List.ne_nil_of_mem hj
  by_cases hne : crossingsFrom w (j.val + 1) p = []
  · rw [heightEdge_of_eq_nil w hp hne, Option.some.injEq]
    symm
    rw [w.crossing_outgoingSlot_eq_closingHalfEdge_iff hj hp]
    refine ⟨rfl, le_antisymm (le_sorted_getLast_of_mem (w.sortedLT_crossingsAt p) hp hj) ?_⟩
    by_contra! hlt
    exact List.ne_nil_of_mem
      ((mem_crossingsFrom w).mpr ⟨List.getLast_mem hp, Fin.lt_def.mp hlt⟩) hne
  · rw [heightEdge_of_ne_nil w hne, Option.some.injEq,
      ← nextCrossing_apply_eq_head_crossingsFrom w hj hne,
      ← w.edgePair_closure_outgoingSlot hj, w.closure.edgePair.apply_apply]

private theorem heightEdge_succ_of_mem {k : ℕ} (hk : k < w.length) {p : Fin n}
    (hmem : (⟨k, hk⟩ : Fin w.length) ∈ w.crossingsAt p) :
    (heightEdge w k p).map w.closure.toPDCode.componentPerm =
      heightEdge w (k + 1) (transposition w[k].1 p) := by
  set jk : Fin w.length := ⟨k, hk⟩
  have hjk_mem : jk ∈ crossingsFrom w k p := (mem_crossingsFrom w).mpr ⟨hmem, le_rfl⟩
  have hnek : crossingsFrom w k p ≠ [] := List.ne_nil_of_mem hjk_mem
  have hheadk : (crossingsFrom w k p).head hnek = jk :=
    le_antisymm (sorted_head_le_of_mem (sortedLT_crossingsFrom w k p) hnek hjk_mem)
      ((mem_crossingsFrom w).mp (List.head_mem hnek)).2
  rw [heightEdge_of_ne_nil w hnek, Option.map_some, hheadk, PDCode.componentPerm_apply,
    w.closure.edgePair.apply_apply, crossingTurn_closure_incomingSlot w hmem]
  exact (heightEdge_crossing_outgoingSlot w (mem_crossingsAt_transposition w hmem)).symm

private theorem heightEdge_eq_closingHalfEdge_iff {k : ℕ} {p q : Fin n}
    (hq : w.crossingsAt q ≠ []) :
    heightEdge w k p = some (w.closingHalfEdge q hq) ↔
      p = q ∧ (crossingsFrom w k p = [] ∨ ∀ j ∈ w.crossingsAt p, k ≤ j.val) := by
  by_cases hcf : crossingsFrom w k p = []
  · by_cases hp : w.crossingsAt p ≠ []
    · rw [heightEdge_of_eq_nil w hp hcf, Option.some.injEq]
      exact ⟨fun heq ↦ ⟨by by_contra hnepq; exact w.closingHalfEdge_ne hp hq hnepq heq,
        Or.inl hcf⟩, fun ⟨h, _⟩ ↦ by subst h; rfl⟩
    · simp only [heightEdge, hcf, hp, dite_false, reduceCtorEq, false_iff]
      rintro ⟨rfl, -⟩; exact hp hq
  · obtain ⟨hj1, hj2⟩ := (mem_crossingsFrom w).mp (List.head_mem hcf)
    have hp : w.crossingsAt p ≠ [] := List.ne_nil_of_mem hj1
    rw [heightEdge_of_ne_nil w hcf, Option.some.injEq]
    constructor
    · intro heq
      rw [w.edgePair_closure_incomingSlot hj1,
        w.crossing_outgoingSlot_eq_closingHalfEdge_iff
          (w.nextCrossing_symm_mem_crossingsAt_iff.mpr hj1) hq] at heq
      obtain ⟨rfl, hprev⟩ := heq
      have hhead : (crossingsFrom w k p).head hcf = (w.crossingsAt p).head hp := by
        simpa using congrArg (w.nextCrossing p) hprev
      exact ⟨rfl, Or.inr fun m hm ↦ le_trans hj2
        (Fin.le_def.mp (hhead ▸ sorted_head_le_of_mem (w.sortedLT_crossingsAt p) hp hm))⟩
    · rintro ⟨rfl, hemp | hall⟩
      · exact (hcf hemp).elim
      · have hhead : (crossingsFrom w k p).head hcf = (w.crossingsAt p).head hp :=
          le_antisymm (sorted_head_le_of_mem (sortedLT_crossingsFrom w k p) hcf
              ((mem_crossingsFrom w).mpr ⟨List.head_mem hp, hall _ (List.head_mem hp)⟩))
            (sorted_head_le_of_mem (w.sortedLT_crossingsAt p) hp hj1)
        rw [hhead, ← w.edgePair_closingHalfEdge p hp, w.closure.edgePair.apply_apply]

private theorem option_map_perm_pow_succ {α : Type*} (σ : Perm α) (r : ℕ) (o : Option α) :
    o.map ⇑(σ ^ (r + 1)) = (o.map ⇑σ).map ⇑(σ ^ r) := by cases o <;> simp [pow_succ]

private theorem exists_pow_componentPerm_from (d : ℕ) :
    ∀ (k : ℕ), k + d = w.length → ∀ (p : Fin n),
      ∃ m : ℕ,
        ((heightEdge w k p).map ⇑(w.closure.toPDCode.componentPerm ^ m) =
          heightEdge w w.length (upwardPerm (w.drop k) p)) ∧
        (m = 0 ↔ crossingsFrom w k p = []) ∧
        (∀ r : ℕ, 0 < r → r < m → ∀ (q : Fin n) (hq : w.crossingsAt q ≠ []),
          (heightEdge w k p).map ⇑(w.closure.toPDCode.componentPerm ^ r) ≠
            some (w.closingHalfEdge q hq)) := by
  induction d with
  | zero =>
    intro k hk p
    obtain rfl : k = w.length := by omega
    refine ⟨0, by simp, ⟨fun _ ↦ List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦ ?_, fun _ ↦ rfl⟩,
      fun _ h0 hr _ _ ↦ by omega⟩
    have := ((mem_crossingsFrom w).mp hj).2; have := j.isLt; omega
  | succ d ih =>
    intro k hk p
    have hkl : k < w.length := by omega
    by_cases hmem : (⟨k, hkl⟩ : Fin w.length) ∈ w.crossingsAt p
    · set q := transposition w[k].1 p
      obtain ⟨m', hm'1, hm'0, hm'3⟩ := ih (k + 1) (by omega) q
      have hnek : crossingsFrom w k p ≠ [] :=
        List.ne_nil_of_mem ((mem_crossingsFrom w).mpr ⟨hmem, le_rfl⟩)
      refine ⟨m' + 1, ?_, ⟨by omega, fun h ↦ (hnek h).elim⟩, ?_⟩
      · rw [option_map_perm_pow_succ, heightEdge_succ_of_mem w hkl hmem, hm'1,
          upwardPerm_drop_succ w hkl p]
      · intro r hrpos hrm q' hq' heq
        rcases r with _ | r'
        · omega
        · rw [option_map_perm_pow_succ, heightEdge_succ_of_mem w hkl hmem] at heq
          rcases eq_or_lt_of_le (Nat.zero_le r') with rfl | hr'pos
          · simp only [pow_zero, Perm.coe_one, Option.map_id, id_eq] at heq
            obtain ⟨rfl, hemp | hall⟩ := (heightEdge_eq_closingHalfEdge_iff w hq').mp heq
            · have := hm'0.mpr hemp; omega
            · have hle := hall ⟨k, hkl⟩ (mem_crossingsAt_transposition w hmem)
              simp only at hle; omega
          · exact hm'3 r' hr'pos (by omega) q' hq' heq
    · obtain ⟨m', hm'1, hm'0, hm'3⟩ := ih (k + 1) (by omega) (transposition w[k].1 p)
      have heq0 := heightEdge_succ_of_notMem w hkl hmem
      refine ⟨m', by rw [heq0, hm'1, upwardPerm_drop_succ w hkl p],
        by rwa [crossingsFrom_eq_succ_of_notMem w hkl hmem],
        fun r hr1 hr2 q' hq' ↦ by rw [heq0]; exact hm'3 r hr1 hr2 q' hq'⟩

private theorem first_return_closingHalfEdge {p : Fin n} (hp : w.crossingsAt p ≠ []) :
    ∃ m : ℕ, 0 < m ∧
      (w.closure.toPDCode.componentPerm ^ m) (w.closingHalfEdge p hp) =
        w.closingHalfEdge (w.upwardPerm p) (crossingsAt_upwardPerm_ne_nil w hp) ∧
      ∀ r : ℕ, 0 < r → r < m → ∀ (q : Fin n) (hq : w.crossingsAt q ≠ []),
        (w.closure.toPDCode.componentPerm ^ r) (w.closingHalfEdge p hp) ≠
          w.closingHalfEdge q hq := by
  obtain ⟨m, hm1, hm0, hm3⟩ := exists_pow_componentPerm_from w w.length 0 (Nat.zero_add _) p
  have hcf0 : crossingsFrom w 0 p ≠ [] := by simpa [crossingsFrom] using hp
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h ↦ hcf0 (hm0.mp h)
  rw [heightEdge_zero w hp, Option.map_some, List.drop_zero,
    heightEdge_of_length_le w le_rfl (crossingsAt_upwardPerm_ne_nil w hp), Option.some.injEq] at hm1
  refine ⟨m, hmpos, hm1, fun r hr1 hr2 q hq heq ↦ hm3 r hr1 hr2 q hq ?_⟩
  rw [heightEdge_zero w hp, Option.map_some, heq]

private theorem componentPermOutgoing_pow_val (m : ℕ)
    (h : {h : Fin (4 * w.length) // w.closure.orientation h = true}) :
    ((w.closure.componentPermOutgoing ^ m) h).val =
      (w.closure.toPDCode.componentPerm ^ m) h.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, OrientedPDCode.componentPermOutgoing_apply]
    dsimp only; rw [pow_succ', Perm.mul_apply, ih]

private theorem sameCycle_closingHalfEdge_iff {p q : Fin n}
    (hp : w.crossingsAt p ≠ []) (hq : w.crossingsAt q ≠ []) :
    w.closure.componentPermOutgoing.SameCycle
        ⟨w.closingHalfEdge p hp, w.orientation_closingHalfEdge p hp⟩
        ⟨w.closingHalfEdge q hq, w.orientation_closingHalfEdge q hq⟩ ↔
      w.upwardPerm.SameCycle p q := by
  let τ : Perm {a : Fin n // w.crossingsAt a ≠ []} := w.upwardPerm.subtypePerm fun a ↦
    ⟨fun ha hnil ↦ ha ((upwardPerm_apply_of_crossingsAt_eq_nil hnil).symm ▸ hnil),
      crossingsAt_upwardPerm_ne_nil w⟩
  let f : {a : Fin n // w.crossingsAt a ≠ []} →
      {h : Fin (4 * w.length) // w.closure.orientation h = true} :=
    fun a ↦ ⟨w.closingHalfEdge a.val a.property, w.orientation_closingHalfEdge a.val a.property⟩
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext <| by
    by_contra hne; exact w.closingHalfEdge_ne a.property b.property hne (congrArg Subtype.val hab)
  have hstep : ∀ a, w.closure.componentPermOutgoing.SameCycle (f a) (f (τ a)) := fun a ↦
    let ⟨m, _, hm, _⟩ := first_return_closingHalfEdge w a.property
    ⟨m, Subtype.ext (by rw [zpow_natCast, componentPermOutgoing_pow_val, hm]; rfl)⟩
  have hbwd : ∀ (r : ℕ) (a b : {a : Fin n // w.crossingsAt a ≠ []}),
      (w.closure.componentPermOutgoing ^ r) (f a) = f b → τ.SameCycle a b := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro a b hr
      have hr' : (w.closure.toPDCode.componentPerm ^ r) (w.closingHalfEdge a.val a.property) =
          w.closingHalfEdge b.val b.property := by
        simpa only [componentPermOutgoing_pow_val] using congrArg Subtype.val hr
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact hf (by simpa using hr) ▸ SameCycle.refl τ a
      · obtain ⟨m, _, hm, hmid⟩ := first_return_closingHalfEdge w a.property
        rcases lt_trichotomy r m with hlt | rfl | hgt
        · exact (hmid r hrpos hlt b.val b.property hr').elim
        · have hab : τ a = b := hf (Subtype.ext (hm.symm.trans hr'))
          exact hab ▸ sameCycle_apply_right.mpr (SameCycle.refl τ a)
        · refine (sameCycle_apply_right.mpr (SameCycle.refl τ a)).trans
            (ih (r - m) (by omega) (τ a) b (Subtype.ext ?_))
          rw [componentPermOutgoing_pow_val]
          change (w.closure.toPDCode.componentPerm ^ (r - m))
            (w.closingHalfEdge (w.upwardPerm a.val) _) = w.closingHalfEdge b.val b.property
          rw [← hm, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hgt.le, hr']
  have hτ : τ.SameCycle ⟨p, hp⟩ ⟨q, hq⟩ ↔ w.upwardPerm.SameCycle p q := sameCycle_subtypePerm
  rw [← hτ]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ SameCycle.map_of_forall_sameCycle_apply (g := f) hstep h⟩
  rcases le_or_gt 0 k with hk0 | hk0
  · lift k to ℕ using hk0; exact hbwd k ⟨p, hp⟩ ⟨q, hq⟩ (by simpa only [zpow_natCast] using hk)
  · refine (hbwd (-k).toNat ⟨q, hq⟩ ⟨p, hp⟩
      ((w.closure.componentPermOutgoing ^ k).injective ?_)).symm
    have hto : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, hto, ← Perm.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, Perm.one_apply, hk]

/-- Two strand positions map to the same diagram component of `w.closure` if and only if they lie
in the same cycle of `BraidGroup.permHom n w.toBraid`. -/
theorem strandComponent_eq_iff (p q : Fin n) :
    w.strandComponent p = w.strandComponent q ↔ (permHom n w.toBraid).SameCycle p q := by
  rw [← sameCycle_upwardPerm_iff]
  by_cases hp : w.crossingsAt p = [] <;> by_cases hq : w.crossingsAt q = []
  · rw [strandComponent_of_crossingsAt_eq_nil w hp, strandComponent_of_crossingsAt_eq_nil w hq,
      Sum.inr.injEq]
    refine ⟨fun heq ↦ ?_, fun hsc ↦ ?_⟩
    · have hpq : p = q := by
        rw [← w.crossinglessPosition_crossinglessIndex hp, heq,
          w.crossinglessPosition_crossinglessIndex]
      exact hpq ▸ SameCycle.refl _ _
    · obtain rfl : p = q := hsc.eq_of_left (upwardPerm_apply_of_crossingsAt_eq_nil hp); rfl
  · rw [strandComponent_of_crossingsAt_eq_nil w hp, strandComponent_of_crossingsAt_ne_nil w hq,
      OrientedPDCode.componentOfOutgoing_def]
    simp only [reduceCtorEq, false_iff]
    exact fun hsc ↦ hq (hsc.eq_of_left (upwardPerm_apply_of_crossingsAt_eq_nil hp) ▸ hp)
  · rw [strandComponent_of_crossingsAt_ne_nil w hp, strandComponent_of_crossingsAt_eq_nil w hq,
      OrientedPDCode.componentOfOutgoing_def]
    simp only [reduceCtorEq, false_iff]
    exact fun hsc ↦ hp (hsc.eq_of_right (upwardPerm_apply_of_crossingsAt_eq_nil hq) ▸ hq)
  · rw [strandComponent_of_crossingsAt_ne_nil w hp, strandComponent_of_crossingsAt_ne_nil w hq,
      OrientedPDCode.componentOfOutgoing_eq_iff]
    exact sameCycle_closingHalfEdge_iff w hp hq

/-- Every diagram component of `w.closure` is the image under `w.strandComponent` of some strand
position in `Fin n`. -/
theorem strandComponent_surjective : Function.Surjective w.strandComponent := by
  intro c
  rcases w.closure.component_cases c with ⟨h, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨⟨j, slot⟩, hjs⟩ := (crossingSlotEquiv w.length).surjective h.val
    have hor : slot = 1 ∨ slot = 2 := by
      have := h.property; rw [← hjs, orientation_closure, decide_eq_true_eq] at this; exact this
    obtain ⟨p, hj, hval⟩ : ∃ p : Fin n, j ∈ w.crossingsAt p ∧
        h.val = w.closure.crossing j (w.outgoingSlot j p) :=
      hor.elim (fun hs ↦ ⟨strandSucc w[j.val].1, w.mem_crossingsAt_strandSucc j,
          by rw [← hjs, hs, crossing_closure, outgoingSlot_strandSucc]⟩)
        (fun hs ↦ ⟨strand w[j.val].1, w.mem_crossingsAt_strand j,
          by rw [← hjs, hs, crossing_closure, outgoingSlot_strand]⟩)
    obtain ⟨m, hm1, -, -⟩ :=
      exists_pow_componentPerm_from w (w.length - (j.val + 1)) (j.val + 1)
        (by have := j.isLt; omega) p
    set q := upwardPerm (w.drop (j.val + 1)) p
    have hq : w.crossingsAt q ≠ [] := fun hnil ↦ by
      have hsplit : crossingsAt (w.take (j.val + 1) ++ w.drop (j.val + 1)) q = [] := by
        rwa [List.take_append_drop]
      have hfix := upwardPerm_apply_of_crossingsAt_eq_nil
        ((crossingsAt_append_eq_nil_iff _ _ q).mp hsplit).2
      exact List.ne_nil_of_mem hj ((upwardPerm (w.drop (j.val + 1))).injective hfix.symm ▸ hnil)
    rw [heightEdge_crossing_outgoingSlot w hj, Option.map_some,
      heightEdge_of_length_le w le_rfl hq, Option.some.injEq, ← hval] at hm1
    refine ⟨q, ?_⟩
    rw [strandComponent_of_crossingsAt_ne_nil w hq, OrientedPDCode.componentOfOutgoing_eq_iff]
    refine ⟨-(m : ℤ), (w.closure.componentPermOutgoing ^ m).injective (Subtype.ext ?_)⟩
    have hmul : (w.closure.componentPermOutgoing ^ m)
        ((w.closure.componentPermOutgoing ^ (-(m : ℤ)))
          ⟨w.closingHalfEdge q hq, w.orientation_closingHalfEdge q hq⟩) =
        ⟨w.closingHalfEdge q hq, w.orientation_closingHalfEdge q hq⟩ := by
      rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
    rw [hmul, componentPermOutgoing_pow_val, hm1]
  · refine ⟨w.crossinglessPosition i, ?_⟩
    rw [strandComponent_of_crossingsAt_eq_nil w (w.crossingsAt_crossinglessPosition i),
      Sum.inr.injEq]
    exact w.crossinglessPosition_strictMono.injective (w.crossinglessPosition_crossinglessIndex _)

/-- Canonical bijection between the cycle orbits of `BraidGroup.permHom n w.toBraid` on `Fin n` and
the diagram components `w.closure.Component` of the oriented closure PD-code. -/
noncomputable def closureComponentEquiv :
    Quotient (SameCycle.setoid (permHom n w.toBraid)) ≃ w.closure.Component :=
  Equiv.ofBijective
    (Quotient.lift w.strandComponent fun p q hpq ↦ (w.strandComponent_eq_iff p q).mpr hpq)
    ⟨fun c d ↦ Quotient.inductionOn₂ c d fun p q hpq ↦
        Quotient.sound ((w.strandComponent_eq_iff p q).mp hpq),
      fun c ↦ let ⟨p, hp⟩ := w.strandComponent_surjective c; ⟨Quotient.mk _ p, hp⟩⟩

/-- Evaluating `w.closureComponentEquiv` on the cycle orbit of `p` yields `w.strandComponent p`. -/
@[simp, grind =] theorem closureComponentEquiv_mk (p : Fin n) :
    w.closureComponentEquiv (Quotient.mk (SameCycle.setoid (permHom n w.toBraid)) p) =
      w.strandComponent p := (rfl)

/-- The total component count of `w.closure` equals the number of cycle orbits of
`BraidGroup.permHom n w.toBraid` on `Fin n`. -/
@[simp] theorem componentCount_closure :
    w.closure.toPDCode.componentCount = orbitCount (permHom n w.toBraid) := by
  rw [← w.closure.card_component, orbitCount_def]
  exact (Nat.card_congr w.closureComponentEquiv).symm

/-- Flipping a braid word preserves the diagram component count of its closure. -/
theorem componentCount_closure_flip :
    w.flip.closure.toPDCode.componentCount = w.closure.toPDCode.componentCount := by
  rw [componentCount_closure, componentCount_closure, toBraid_flip,
    BraidGroup.orbitCount_permHom_flip]

/-- On `n + 1` strands, the diagram component count of `w.closure` agrees with the Markov braid
component count of `(n, w.toBraid)`. -/
theorem componentCount_closure_eq_markov {n : ℕ} (w : BraidWord (n + 1)) :
    w.closure.toPDCode.componentCount = (⟨n, w.toBraid⟩ : MarkovBraid).componentCount := by
  rw [componentCount_closure, MarkovBraid.componentCount_eq_orbitCount]

/-- On `n + 1` strands, `w.closure` has a single component if and only if any two strand positions
lie in the same cycle of `BraidGroup.permHom (n + 1) w.toBraid`. -/
theorem componentCount_closure_eq_one_iff {n : ℕ} (w : BraidWord (n + 1)) :
    w.closure.toPDCode.componentCount = 1 ↔
      ∀ p q : Fin (n + 1), (permHom (n + 1) w.toBraid).SameCycle p q := by
  rw [componentCount_closure]
  have hpos : 0 < orbitCount (permHom (n + 1) w.toBraid) := Perm.orbitCount_pos _
  rw [← orbitCount_le_one_iff]; omega

/-- On `n + 1` strands, `w.closure` has a single component if and only if the cyclic subgroup
generated by `BraidGroup.permHom (n + 1) w.toBraid` acts pretransitively on `Fin (n + 1)`. -/
theorem componentCount_closure_eq_one_iff_isPretransitive {n : ℕ} (w : BraidWord (n + 1)) :
    w.closure.toPDCode.componentCount = 1 ↔
      MulAction.IsPretransitive
        (Subgroup.zpowers (permHom (n + 1) w.toBraid)) (Fin (n + 1)) := by
  rw [componentCount_closure_eq_one_iff, MulAction.isPretransitive_iff]
  exact ⟨fun h x y ↦ (Perm.sameCycle_iff_mem_orbit_zpowers _).mp (h x y),
    fun h x y ↦ (Perm.sameCycle_iff_mem_orbit_zpowers _).mpr (h x y)⟩

/-- On `n + 1` strands, `w.closure` has a single component if and only if `(n, w.toBraid)`
satisfies `MarkovBraid.IsKnot`. -/
theorem componentCount_closure_eq_one_iff_isKnot {n : ℕ} (w : BraidWord (n + 1)) :
    w.closure.toPDCode.componentCount = 1 ↔ (⟨n, w.toBraid⟩ : MarkovBraid).IsKnot := by
  rw [MarkovBraid.isKnot_iff, componentCount_closure_eq_markov]

end ClosureComponents

section PureAndParity

variable {n : ℕ}

/-- A braid word `w : BraidWord n` is pure if and only if its closure has `n` components. -/
theorem isPure_iff_componentCount_closure_eq (w : BraidWord n) :
    w.IsPure ↔ w.closure.toPDCode.componentCount = n := by
  classical
  rw [isPure_iff, componentCount_closure]
  refine ⟨fun h ↦ by rw [h, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin],
    fun hc ↦ Equiv.ext fun p ↦ ?_⟩
  let σ := permHom n w.toBraid
  have hcard : Fintype.card (Fin n) = Fintype.card (Quotient (SameCycle.setoid σ)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← orbitCount_def, hc]
  have hinj : Function.Injective (Quotient.mk (SameCycle.setoid σ)) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨Quotient.mk_surjective, hcard⟩).1
  exact (hinj (Quotient.sound (sameCycle_apply_right.mpr (SameCycle.refl σ p)))).symm

/-- The empty braid word on `n` strands is pure. -/
theorem isPure_nil : IsPure ([] : BraidWord n) := by simp

/-- Concatenating two pure braid words yields a pure braid word. -/
theorem IsPure.append {u v : BraidWord n} (hu : u.IsPure) (hv : v.IsPure) : (u ++ v).IsPure := by
  rw [isPure_def, toBraid_append]; exact Subgroup.mul_mem _ hu hv

/-- Mirror reflection preserves purity of braid words. -/
theorem isPure_mirror_iff (w : BraidWord n) : w.mirror.IsPure ↔ w.IsPure := by simp [isPure_iff]

/-- Mirroring a pure braid word yields a pure braid word. -/
theorem IsPure.mirror {w : BraidWord n} (hw : w.IsPure) : w.mirror.IsPure :=
  (isPure_mirror_iff w).mpr hw

/-- Reversing letter order preserves purity of braid words. -/
theorem isPure_reverse_iff (w : BraidWord n) : IsPure w.reverse ↔ w.IsPure := by simp [isPure_iff]

/-- Reversing a pure braid word yields a pure braid word. -/
theorem IsPure.reverse {w : BraidWord n} (hw : w.IsPure) : IsPure w.reverse :=
  (isPure_reverse_iff w).mpr hw

/-- Cyclic rotation preserves purity of braid words. -/
theorem isPure_rotate_iff (w : BraidWord n) (k : ℕ) : IsPure (w.rotate k) ↔ w.IsPure := by
  rw [isPure_iff_componentCount_closure_eq, isPure_iff_componentCount_closure_eq,
    closure_rotate, OrientedPDCode.relabel_toPDCode, PDCode.componentCount_relabel]

/-- Cyclically rotating a pure braid word yields a pure braid word. -/
theorem IsPure.rotate {w : BraidWord n} (hw : w.IsPure) (k : ℕ) : IsPure (w.rotate k) :=
  (isPure_rotate_iff w k).mpr hw

/-- Adjoining an uncrossed top strand preserves purity of braid words on `n + 1` strands. -/
theorem isPure_strandIncl_iff {n : ℕ} (w : BraidWord (n + 1)) :
    w.strandIncl.IsPure ↔ w.IsPure := by
  rw [isPure_iff, isPure_iff, toBraid_strandIncl]
  refine ⟨fun h ↦ Equiv.ext fun i ↦ Fin.castSucc_injective _ ?_,
    fun h ↦ Equiv.ext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [h]) i⟩
  simpa only [permHom_strandIncl_castSucc, Perm.one_apply] using
    congrArg (fun σ : Perm (Fin (n + 2)) ↦ σ i.castSucc) h

/-- Including a pure braid word on `n + 1` strands into `n + 2` strands yields a pure word. -/
theorem IsPure.strandIncl {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPure) :
    w.strandIncl.IsPure := (isPure_strandIncl_iff w).mpr hw

/-- Strand-order flip preserves purity of braid words. -/
theorem isPure_flip_iff (w : BraidWord n) : w.flip.IsPure ↔ w.IsPure := by
  rw [isPure_def, isPure_def, toBraid_flip, BraidGroup.mem_pureSubgroup_flip_iff]

/-- Flipping the strand order of a pure braid word yields a pure braid word. -/
theorem IsPure.flip {w : BraidWord n} (hw : w.IsPure) : w.flip.IsPure :=
  (isPure_flip_iff w).mpr hw

/-- The sign of the strand permutation represented by `w` equals `(-1) ^ w.length`. -/
@[simp] theorem sign_permHom_toBraid (w : BraidWord n) :
    Perm.sign (permHom n w.toBraid) = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => simp
  | cons x v ih =>
    have hsign : Perm.sign (transposition x.1) = -1 := by
      rw [transposition_eq_swap, Perm.sign_swap (strand_ne_strandSucc x.1)]
    rw [toBraid_cons, map_mul, map_zpow, permHom_sigma, List.length_cons, pow_succ',
      Perm.sign_mul, ih]
    rcases Int.units_eq_one_or x.2 with h | h <;> simp [h, hsign]

/-- Word length, strand count, and closure component count satisfy
`w.length + n ≡ w.closure.toPDCode.componentCount [MOD 2]`. -/
theorem length_add_modEq_componentCount_closure (w : BraidWord n) :
    Nat.ModEq 2 (w.length + n) w.closure.toPDCode.componentCount := by
  have hsign := sign_permHom_toBraid w
  rw [Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin,
    ← componentCount_closure] at hsign
  have hle : w.closure.toPDCode.componentCount ≤ n := by
    rw [componentCount_closure]; exact (Perm.orbitCount_le_card _).trans_eq (by simp)
  have heven : Even (w.length + (n - w.closure.toPDCode.componentCount)) := by
    rw [← neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1), pow_add, ← hsign,
      ← pow_add, ← two_mul, pow_mul]; simp
  obtain ⟨k, hk⟩ := heven; rw [Nat.ModEq]; omega

/-- Remainder form of length–strand–component parity:
`(w.length + n) % 2 = w.closure.toPDCode.componentCount % 2`. -/
theorem length_add_mod_two_eq_componentCount_closure_mod_two (w : BraidWord n) :
    (w.length + n) % 2 = w.closure.toPDCode.componentCount % 2 :=
  length_add_modEq_componentCount_closure w

private theorem writhe_closure_modEq_length (w : BraidWord n) :
    Int.ModEq 2 w.closure.writhe (w.length : ℤ) := by
  rw [writhe_closure, exponentSum_toBraid, toAdd_ofAdd]
  induction w with
  | nil => simp [Int.ModEq]
  | cons x v ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx : Int.ModEq 2 (x.2 : ℤ) 1 := by
      rcases Int.units_eq_one_or x.2 with h | h <;> rw [h] <;> decide
    simpa only [add_comm (1 : ℤ)] using hx.add ih

/-- Closure writhe, strand count, and closure component count satisfy
`w.closure.writhe + n ≡ w.closure.toPDCode.componentCount [ZMOD 2]`. -/
theorem writhe_closure_add_modEq_componentCount_closure (w : BraidWord n) :
    Int.ModEq 2 (w.closure.writhe + (n : ℤ)) (w.closure.toPDCode.componentCount : ℤ) := by
  have hlen : Int.ModEq 2 ((w.length : ℤ) + (n : ℤ)) (w.closure.toPDCode.componentCount : ℤ) := by
    exact_mod_cast length_add_modEq_componentCount_closure w
  exact ((writhe_closure_modEq_length w).add_right (n : ℤ)).trans hlen

/-- Every pure braid word has even word length. -/
theorem IsPure.even_length {w : BraidWord n} (hw : w.IsPure) : Even w.length := by
  have hmod := length_add_modEq_componentCount_closure w
  rw [(isPure_iff_componentCount_closure_eq w).mp hw, Nat.ModEq] at hmod
  rw [Nat.even_iff]; omega

/-- Every pure braid word has even closure writhe. -/
theorem IsPure.even_writhe_closure {w : BraidWord n} (hw : w.IsPure) :
    Even w.closure.writhe := by
  obtain ⟨k, hk⟩ := hw.even_length
  have hmod := writhe_closure_modEq_length w
  rw [Int.ModEq] at hmod; rw [Int.even_iff]; omega

/-- If `w : BraidWord (n + 1)` closes to a single component, then `w.length + (n + 1)` is odd. -/
theorem odd_length_add_of_componentCount_closure_eq_one {n : ℕ} {w : BraidWord (n + 1)}
    (hc : w.closure.toPDCode.componentCount = 1) : Odd (w.length + (n + 1)) := by
  have hmod := length_add_modEq_componentCount_closure w
  rw [hc, Nat.ModEq] at hmod; exact Nat.odd_iff.mpr hmod

/-- If `w : BraidWord (n + 1)` closes to a single component, then `w.length` is even if and only
if `n + 1` is odd. -/
theorem even_length_iff_odd_of_componentCount_closure_eq_one {n : ℕ} {w : BraidWord (n + 1)}
    (hc : w.closure.toPDCode.componentCount = 1) : Even w.length ↔ Odd (n + 1) := by
  have hmod := length_add_modEq_componentCount_closure w
  rw [hc, Nat.ModEq] at hmod; rw [Nat.even_iff, Nat.odd_iff]; omega

/-- If `w : BraidWord (n + 1)` closes to a single component, then `w.closure.writhe + (n + 1)` is
odd. -/
theorem odd_writhe_closure_add_of_componentCount_closure_eq_one {n : ℕ} {w : BraidWord (n + 1)}
    (hc : w.closure.toPDCode.componentCount = 1) :
    Odd (w.closure.writhe + ((n + 1 : ℕ) : ℤ)) := by
  have hmod := writhe_closure_add_modEq_componentCount_closure w
  rw [hc, Nat.cast_one, Int.ModEq] at hmod; exact Int.odd_iff.mpr hmod

/-- If `w : BraidWord (n + 1)` closes to a single component, then `w.closure.writhe - (n + 1)` is
odd. -/
theorem odd_writhe_closure_sub_of_componentCount_closure_eq_one {n : ℕ} {w : BraidWord (n + 1)}
    (hc : w.closure.toPDCode.componentCount = 1) :
    Odd (w.closure.writhe - ((n + 1 : ℕ) : ℤ)) := by
  obtain ⟨k, hk⟩ := odd_writhe_closure_add_of_componentCount_closure_eq_one hc
  exact ⟨k - (n + 1 : ℕ), by omega⟩

end PureAndParity

end BraidWord

end TauCeti
