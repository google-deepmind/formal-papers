module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Perm.Coxeter

import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Parabolic Double Cosets, Kilmoyer's Theorem, and Howlett–Mackay Factorization

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`, and let `I, J : Set B` be subsets of simple indices. This module develops the structure of
parabolic double cosets `DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)` and the
double-coset quotient `DoubleCoset.Quotient (cs.parabolic I : Set W) (cs.parabolic J)`:

* `(I, J)`-minimal double-coset representatives `cs.IsMinimalDoubleCosetRep I J d`, characterized
  by the absence of left descents in `I` and right descents in `J`, or equivalently by one-sided
  minimality of `d⁻¹` for `I` and `d` for `J`;
* the Kilmoyer index set `cs.kilmoyerSet I J d = {i ∈ I | d⁻¹ * cs.simple i * d ∈ cs.parabolic J}`
  and Kilmoyer's theorem (`cs.mem_kilmoyerSet_iff_exists_simple_eq`, `cs.kilmoyerEquiv`,
  `cs.parabolic_inf_conj_eq_parabolic_kilmoyerSet`), identifying the subgroup intersection
  `cs.parabolic I ⊓ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J)` for `(I, J)`-minimal
  `d` with the standard parabolic subgroup `cs.parabolic (cs.kilmoyerSet I J d)`;
* the Howlett–Mackay triple factorization (`cs.existsUnique_mem_parabolic_isMinimalCosetRep_mul`,
  `cs.doubleCosetTripleEquiv`) and three-way length additivity
  `cs.length (u * d * v) = cs.length u + cs.length d + cs.length v`;
* existence, uniqueness, strict length minimality, and strong Bruhat minimality of the canonical
  `(I, J)`-minimal representative `cs.minimalDoubleCosetRep I J w` in every parabolic double coset,
  packaged as the quotient equivalence `cs.doubleCosetQuotientEquiv I J`.

## Main declarations

* `CoxeterSystem.IsMinimalDoubleCosetRep`: predicate that `d : W` has no left descent in `I` and no
  right descent in `J`.
* `CoxeterSystem.kilmoyerSet`: the Kilmoyer index set
  `{i ∈ I | d⁻¹ * cs.simple i * d ∈ cs.parabolic J}`.
* `CoxeterSystem.mem_kilmoyerSet_iff_exists_simple_eq`, `CoxeterSystem.kilmoyerEquiv`, and
  `CoxeterSystem.parabolic_inf_conj_eq_parabolic_kilmoyerSet`: Kilmoyer's characterization of
  `cs.kilmoyerSet I J d`, canonical index bijection with `cs.kilmoyerSet J I d⁻¹`, and subgroup
  intersection identity `W_I ⊓ d W_J d⁻¹ = W_{K(I, J, d)}`.
* `CoxeterSystem.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep`,
  `CoxeterSystem.length_mul_of_isMinimalDoubleCosetRep`,
  `CoxeterSystem.length_mul_mul_of_isMinimalDoubleCosetRep`,
  `CoxeterSystem.existsUnique_mem_parabolic_isMinimalCosetRep_mul`, and
  `CoxeterSystem.doubleCosetTripleEquiv`: Howlett–Mackay right-minimality of `u * d`, two- and
  three-factor length additivity, and unique triple decomposition of `W_I d W_J`.
* `CoxeterSystem.minimalDoubleCosetRep` and `CoxeterSystem.doubleCosetQuotientEquiv`: the unique
  `(I, J)`-minimal, shortest, and Bruhat-least representative of a parabolic double coset, and the
  resulting equivalence `{d : W // cs.IsMinimalDoubleCosetRep I J d} ≃ W_I \ W / W_J`.

## References

* Mikey Becht, Darij Grinberg, *Triple parabolic cosets have unique Bruhat minima*,
  arXiv:2610.31602 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Minimal double-coset representatives and the Kilmoyer index set -/

section MinimalDoubleCosetRep

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An element `d : W` is an `(I, J)`-minimal double-coset representative if `d` has no left
descent in `I` and no right descent in `J`. -/
def IsMinimalDoubleCosetRep (I J : Set B) (d : W) : Prop :=
  (∀ i ∈ I, ¬ cs.IsLeftDescent d i) ∧ (∀ j ∈ J, ¬ cs.IsRightDescent d j)

/-- Definitional expansion of `CoxeterSystem.IsMinimalDoubleCosetRep`. -/
theorem isMinimalDoubleCosetRep_def (I J : Set B) (d : W) :
    cs.IsMinimalDoubleCosetRep I J d =
      ((∀ i ∈ I, ¬ cs.IsLeftDescent d i) ∧ (∀ j ∈ J, ¬ cs.IsRightDescent d j)) := (rfl)

/-- An element `d : W` satisfies `cs.IsMinimalDoubleCosetRep I J d` if and only if it has no left
descent in `I` and no right descent in `J`. -/
@[grind =]
theorem isMinimalDoubleCosetRep_iff {I J : Set B} {d : W} :
    cs.IsMinimalDoubleCosetRep I J d ↔
      (∀ i ∈ I, ¬ cs.IsLeftDescent d i) ∧ (∀ j ∈ J, ¬ cs.IsRightDescent d j) := Iff.rfl

/-- Characterization of `(I, J)`-minimal double-coset representatives via one-sided minimal coset
representatives of `cs.parabolic I` and `cs.parabolic J`. -/
theorem isMinimalDoubleCosetRep_iff_isMinimalCosetRep {I J : Set B} {d : W} :
    cs.IsMinimalDoubleCosetRep I J d ↔
      cs.IsMinimalCosetRep I d⁻¹ ∧ cs.IsMinimalCosetRep J d := by
  simp [cs.isMinimalDoubleCosetRep_iff, cs.isRightDescent_inv_iff]

/-- Group inversion exchanges `(I, J)`-minimal double-coset representatives with `(J, I)`-minimal
double-coset representatives. -/
@[simp, grind =]
theorem isMinimalDoubleCosetRep_inv_iff {I J : Set B} {d : W} :
    cs.IsMinimalDoubleCosetRep J I d⁻¹ ↔ cs.IsMinimalDoubleCosetRep I J d := by
  rw [cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep, inv_inv, and_comm,
    ← cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep]

/-- The identity element `1 : W` is `(I, J)`-minimal for all `I, J : Set B`. -/
@[simp]
theorem isMinimalDoubleCosetRep_one (I J : Set B) : cs.IsMinimalDoubleCosetRep I J 1 := by
  rw [cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep, inv_one]
  exact ⟨cs.isMinimalCosetRep_one I, cs.isMinimalCosetRep_one J⟩

/-- Monotonicity of `cs.IsMinimalDoubleCosetRep` under shrinking the left and right index sets. -/
theorem IsMinimalDoubleCosetRep.mono {cs : CoxeterSystem M W} {I I' J J' : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    cs.IsMinimalDoubleCosetRep I' J' d :=
  ⟨fun i hi ↦ hd.1 i (hI hi), fun j hj ↦ hd.2 j (hJ hj)⟩

@[simp]
theorem isMinimalDoubleCosetRep_empty_left (J : Set B) (d : W) :
    cs.IsMinimalDoubleCosetRep ∅ J d ↔ cs.IsMinimalCosetRep J d := by
  simp [cs.isMinimalDoubleCosetRep_iff]

@[simp]
theorem isMinimalDoubleCosetRep_empty_right (I : Set B) (d : W) :
    cs.IsMinimalDoubleCosetRep I ∅ d ↔ cs.IsMinimalCosetRep I d⁻¹ := by
  rw [cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep]
  simp

/-- The Kilmoyer index set attached to `(I, J, d)`: those indices `i ∈ I` whose simple reflection
`cs.simple i` conjugates by `d⁻¹` into `cs.parabolic J`. -/
def kilmoyerSet (I J : Set B) (d : W) : Set B :=
  {i ∈ I | d⁻¹ * cs.simple i * d ∈ cs.parabolic J}

/-- Definitional expansion of `CoxeterSystem.kilmoyerSet`. -/
theorem kilmoyerSet_def (I J : Set B) (d : W) :
    cs.kilmoyerSet I J d = {i ∈ I | d⁻¹ * cs.simple i * d ∈ cs.parabolic J} := (rfl)

/-- Membership characterization for `cs.kilmoyerSet I J d`. -/
@[simp, grind =]
theorem mem_kilmoyerSet {I J : Set B} {d : W} {i : B} :
    i ∈ cs.kilmoyerSet I J d ↔ i ∈ I ∧ d⁻¹ * cs.simple i * d ∈ cs.parabolic J := Iff.rfl

/-- The Kilmoyer index set `cs.kilmoyerSet I J d` is always contained in `I`. -/
theorem kilmoyerSet_subset_left (I J : Set B) (d : W) :
    cs.kilmoyerSet I J d ⊆ I :=
  fun _ hi ↦ hi.1

@[simp, grind =]
theorem kilmoyerSet_one (I J : Set B) :
    cs.kilmoyerSet I J 1 = I ∩ J := by
  ext i
  simp

end MinimalDoubleCosetRep

/-! ### Kilmoyer's theorem and Howlett–Mackay triple factorization -/

section KilmoyerAndHowlettMackay

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For an `(I, J)`-minimal element `d`, an index `i` belongs to `cs.kilmoyerSet I J d` if and only
if `i ∈ I` and `cs.simple i * d = d * cs.simple j` for some `j ∈ J`. -/
theorem mem_kilmoyerSet_iff_exists_simple_eq {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {i : B} :
    i ∈ cs.kilmoyerSet I J d ↔ i ∈ I ∧ ∃ j ∈ J, cs.simple i * d = d * cs.simple j := by
  refine ⟨fun ⟨hiI, hmem⟩ ↦ ⟨hiI, ?_⟩, ?_⟩
  · have hdJ : cs.IsMinimalCosetRep J d :=
      (cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep.mp hd).2
    rcases hdJ.simple_mul_or_exists_eq_mul_simple cs i with hmin | h
    · exfalso
      have hlen1 : cs.length (cs.simple i * d) = cs.length d + 1 :=
        cs.not_isLeftDescent_iff.mp (hd.1 i hiI)
      have hlen2 := cs.length_mul_of_isMinimalCosetRep hmin (inv_mem hmem)
      have hmul : (cs.simple i * d) * (d⁻¹ * cs.simple i * d)⁻¹ = d := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, cs.inv_simple, mul_assoc,
          ← mul_assoc d, mul_inv_cancel, one_mul, cs.simple_mul_simple_cancel_left]
      rw [hmul, cs.length_inv] at hlen2
      omega
    · exact h
  · rintro ⟨hiI, j, hjJ, heq⟩
    refine ⟨hiI, ?_⟩
    have hconj : d⁻¹ * cs.simple i * d = cs.simple j := by
      rw [mul_assoc, heq, inv_mul_cancel_left]
    rw [hconj]
    exact cs.simple_mem_parabolic hjJ

/-- For an `(I, J)`-minimal element `d` and each `i ∈ cs.kilmoyerSet I J d`, there is a unique
index `j ∈ J` satisfying `cs.simple i * d = d * cs.simple j`. -/
theorem existsUnique_mem_of_mem_kilmoyerSet {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {i : B} (hi : i ∈ cs.kilmoyerSet I J d) :
    ∃! j, j ∈ J ∧ cs.simple i * d = d * cs.simple j := by
  obtain ⟨-, j, hjJ, heq⟩ := (cs.mem_kilmoyerSet_iff_exists_simple_eq hd).mp hi
  refine ⟨j, ⟨hjJ, heq⟩, fun j' ⟨_, heq'⟩ ↦ cs.simple_injective ?_⟩
  exact mul_left_cancel (heq'.symm.trans heq)

private noncomputable def kilmoyerForward {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (i : cs.kilmoyerSet I J d) :
    cs.kilmoyerSet J I d⁻¹ :=
  let hj := ((cs.mem_kilmoyerSet_iff_exists_simple_eq hd).mp i.property).2
  ⟨hj.choose, (cs.mem_kilmoyerSet_iff_exists_simple_eq
    (cs.isMinimalDoubleCosetRep_inv_iff.mpr hd)).mpr
    ⟨hj.choose_spec.1, i.val, i.property.1, by
      simpa [mul_inv_rev] using (congrArg Inv.inv hj.choose_spec.2).symm⟩⟩

private noncomputable def kilmoyerBackward {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (j : cs.kilmoyerSet J I d⁻¹) :
    cs.kilmoyerSet I J d :=
  let hi := ((cs.mem_kilmoyerSet_iff_exists_simple_eq
    (cs.isMinimalDoubleCosetRep_inv_iff.mpr hd)).mp j.property).2
  ⟨hi.choose, (cs.mem_kilmoyerSet_iff_exists_simple_eq hd).mpr
    ⟨hi.choose_spec.1, j.val, j.property.1, by
      simpa [mul_inv_rev] using (congrArg Inv.inv hi.choose_spec.2).symm⟩⟩

private lemma simple_kilmoyerForward {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (i : cs.kilmoyerSet I J d) :
    cs.simple (kilmoyerForward cs hd i).val = d⁻¹ * cs.simple i.val * d := by
  have hj := ((cs.mem_kilmoyerSet_iff_exists_simple_eq hd).mp i.property).2.choose_spec
  have heq : cs.simple i.val * d = d * cs.simple (kilmoyerForward cs hd i).val := hj.2
  rw [mul_assoc, heq, inv_mul_cancel_left]

private lemma simple_kilmoyerBackward {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (j : cs.kilmoyerSet J I d⁻¹) :
    cs.simple (kilmoyerBackward cs hd j).val = d * cs.simple j.val * d⁻¹ := by
  have hi := ((cs.mem_kilmoyerSet_iff_exists_simple_eq
    (cs.isMinimalDoubleCosetRep_inv_iff.mpr hd)).mp j.property).2.choose_spec
  have heq : cs.simple j.val * d⁻¹ = d⁻¹ * cs.simple (kilmoyerBackward cs hd j).val := hi.2
  calc cs.simple (kilmoyerBackward cs hd j).val
      = d * (d⁻¹ * cs.simple (kilmoyerBackward cs hd j).val) := (mul_inv_cancel_left _ _).symm
    _ = d * (cs.simple j.val * d⁻¹) := by rw [← heq]
    _ = d * cs.simple j.val * d⁻¹ := (mul_assoc _ _ _).symm

/-- Canonical bijection `cs.kilmoyerSet I J d ≃ cs.kilmoyerSet J I d⁻¹` for an `(I, J)`-minimal
representative `d`, sending each `i ∈ cs.kilmoyerSet I J d` to the unique `j ∈ J` satisfying
`cs.simple j = d⁻¹ * cs.simple i * d`. -/
noncomputable def kilmoyerEquiv {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d) :
    cs.kilmoyerSet I J d ≃ cs.kilmoyerSet J I d⁻¹ where
  toFun := kilmoyerForward cs hd
  invFun := kilmoyerBackward cs hd
  left_inv i := Subtype.ext <| cs.simple_injective <| by
    rw [simple_kilmoyerBackward, simple_kilmoyerForward]
    group
  right_inv j := Subtype.ext <| cs.simple_injective <| by
    rw [simple_kilmoyerForward, simple_kilmoyerBackward]
    group

/-- The simple reflection indexed by `cs.kilmoyerEquiv hd i` equals `d⁻¹ * cs.simple i.1 * d`. -/
@[simp, grind =]
theorem simple_kilmoyerEquiv_apply {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (i : cs.kilmoyerSet I J d) :
    cs.simple (cs.kilmoyerEquiv hd i).val = d⁻¹ * cs.simple i.val * d :=
  simple_kilmoyerForward cs hd i

/-- The simple reflection indexed by `(cs.kilmoyerEquiv hd).symm j` equals
`d * cs.simple j.1 * d⁻¹`. -/
@[simp, grind =]
theorem simple_kilmoyerEquiv_symm_apply {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (j : cs.kilmoyerSet J I d⁻¹) :
    cs.simple ((cs.kilmoyerEquiv hd).symm j).val = d * cs.simple j.val * d⁻¹ :=
  simple_kilmoyerBackward cs hd j

private lemma exists_leftDescent_mem_of_mem_parabolic_of_ne_one {J : Set B} {u : W}
    (hu : u ∈ cs.parabolic J) (hu₁ : u ≠ 1) :
    ∃ i ∈ J, cs.IsLeftDescent u i := by
  obtain ⟨i, hiJ, hdesc⟩ :=
    cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one (inv_mem hu) (inv_ne_one.mpr hu₁)
  exact ⟨i, hiJ, cs.isRightDescent_inv_iff.mp hdesc⟩

/-- If `d` is `(I, J)`-minimal and `u ∈ cs.parabolic I` is a minimal left coset representative of
`cs.parabolic (cs.kilmoyerSet I J d)`, then `u * d` is a minimal left coset representative of
`cs.parabolic J`. -/
theorem isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {u : W}
    (huI : u ∈ cs.parabolic I) (huK : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) u) :
    cs.IsMinimalCosetRep J (u * d) := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length u = n := ⟨_, rfl⟩
  induction n generalizing u with
  | zero =>
    rw [cs.length_eq_zero_iff.mp hn, one_mul]
    exact (cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep.mp hd).2
  | succ n ih =>
    have hu_ne : u ≠ 1 := fun h ↦ by simp [h] at hn
    obtain ⟨i, hiI, hdesc⟩ := exists_leftDescent_mem_of_mem_parabolic_of_ne_one cs huI hu_ne
    have hu_eq : cs.simple i * (cs.simple i * u * d) = u * d := by
      rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have hu'I : cs.simple i * u ∈ cs.parabolic I :=
      mul_mem (cs.simple_mem_parabolic hiI) huI
    have hu'K : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) (cs.simple i * u) :=
      huK.simple_mul_of_isLeftDescent cs hdesc
    have hlen_u' : cs.length (cs.simple i * u) = n := by
      have := cs.isLeftDescent_iff.mp hdesc; omega
    have ih_ud : cs.IsMinimalCosetRep J (cs.simple i * u * d) := ih hu'I hu'K hlen_u'
    rcases ih_ud.simple_mul_or_exists_eq_mul_simple cs i with hmin | ⟨j, hjJ, heq⟩
    · rwa [hu_eq] at hmin
    · exfalso
      have hdI : cs.IsMinimalCosetRep I d⁻¹ :=
        (cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep.mp hd).1
      rcases hdI.simple_mul_or_exists_eq_mul_simple cs j with hmin_jd | ⟨k, hkI, heq_jk⟩
      · have hprod : (cs.simple j * d⁻¹) * u⁻¹ = (cs.simple i * u * d)⁻¹ := by
          have hu'd : cs.simple i * u * d = u * d * cs.simple j := by
            rw [← hu_eq, heq, mul_assoc (cs.simple i * u * d), cs.simple_mul_simple_self, mul_one]
          rw [hu'd, mul_inv_rev, cs.inv_simple, mul_inv_rev, mul_assoc]
        have hlen1 := cs.length_mul_of_isMinimalCosetRep hmin_jd (inv_mem huI)
        rw [hprod, cs.length_inv, cs.length_inv] at hlen1
        have hlen_u'd :
            cs.length (cs.simple i * u * d) = cs.length (cs.simple i * u) + cs.length d :=
          cs.length_mul_of_forall_not_isLeftDescent hu'I hd.1
        have hlen_jd : cs.length (cs.simple j * d⁻¹) = cs.length d + 1 := by
          have := cs.not_isRightDescent_iff.mp (hd.2 j hjJ)
          rwa [← cs.length_inv (d * cs.simple j), mul_inv_rev, cs.inv_simple] at this
        omega
      · have hdsk : d * cs.simple j = cs.simple k * d := by
          simpa [mul_inv_rev] using congrArg Inv.inv heq_jk
        have hkK : k ∈ cs.kilmoyerSet I J d :=
          (cs.mem_kilmoyerSet_iff_exists_simple_eq hd).mpr ⟨hkI, j, hjJ, hdsk.symm⟩
        have huk : u * cs.simple k = cs.simple i * u := by
          have h1 : u * d = cs.simple i * u * cs.simple k * d := by
            rw [← hu_eq, heq, mul_assoc (cs.simple i * u), hdsk, ← mul_assoc]
          have h2 : u = cs.simple i * u * cs.simple k := mul_right_cancel h1
          calc u * cs.simple k
              = (cs.simple i * u * cs.simple k) * cs.simple k := by rw [← h2]
            _ = cs.simple i * u := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
        have hlen_uk : cs.length (u * cs.simple k) = cs.length u + 1 :=
          cs.not_isRightDescent_iff.mp (cs.isMinimalCosetRep_iff.mp huK k hkK)
        rw [huk] at hlen_uk
        omega

/-- **Kilmoyer's theorem**: for an `(I, J)`-minimal double-coset representative `d`, the subgroup
intersection `W_I ⊓ d W_J d⁻¹` equals the standard parabolic subgroup on `cs.kilmoyerSet I J d`. -/
theorem parabolic_inf_conj_eq_parabolic_kilmoyerSet {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) :
    cs.parabolic I ⊓ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J) =
      cs.parabolic (cs.kilmoyerSet I J d) := by
  refine le_antisymm ?_ ?_
  · intro x ⟨hxI, hxJ⟩
    obtain ⟨⟨u, w⟩, ⟨huK, hwK, rfl⟩, -⟩ :=
      cs.existsUnique_isMinimalCosetRep_mul (cs.kilmoyerSet I J d) x
    have hwI : w ∈ cs.parabolic I :=
      cs.parabolic_mono (cs.kilmoyerSet_subset_left I J d) hwK
    have huI : u ∈ cs.parabolic I := by
      have : u = u * w * w⁻¹ := by rw [mul_inv_cancel_right]
      exact this ▸ mul_mem hxI (inv_mem hwI)
    have hwJ : w ∈ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J) := by
      refine cs.parabolic_le_iff.mpr (fun i hi ↦ ?_) hwK
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
      exact hi.2
    have huJ : u ∈ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J) := by
      have : u = u * w * w⁻¹ := by rw [mul_inv_cancel_right]
      exact this ▸ mul_mem hxJ (inv_mem hwJ)
    have hud_min : cs.IsMinimalCosetRep J (u * d) :=
      cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd huI huK
    have hd_min : cs.IsMinimalCosetRep J d :=
      (cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep.mp hd).2
    have hmem : (u * d)⁻¹ * d ∈ cs.parabolic J := by
      rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at huJ
      have : (u * d)⁻¹ * d = (d⁻¹ * u * d)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      exact this ▸ inv_mem huJ
    have hud_eq : u * d = d := hud_min.eq_of_inv_mul_mem cs hd_min hmem
    have hu1 : u = 1 := mul_right_cancel (hud_eq.trans (one_mul d).symm)
    rwa [hu1, one_mul]
  · refine le_inf (cs.parabolic_mono (cs.kilmoyerSet_subset_left I J d)) ?_
    refine cs.parabolic_le_iff.mpr fun i hi ↦ ?_
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact hi.2

/-- Left-multiplying an `(I, J)`-minimal representative `d` by any `u ∈ cs.parabolic I` adds
Coxeter lengths. -/
theorem length_mul_of_isMinimalDoubleCosetRep {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {u : W} (huI : u ∈ cs.parabolic I) :
    cs.length (u * d) = cs.length u + cs.length d :=
  cs.length_mul_of_forall_not_isLeftDescent huI hd.1

/-- **Howlett–Mackay three-way length additivity**: if `d` is `(I, J)`-minimal, `u ∈ cs.parabolic I`
is `cs.kilmoyerSet I J d`-minimal, and `v ∈ cs.parabolic J`, then
`cs.length (u * d * v) = cs.length u + cs.length d + cs.length v`. -/
theorem length_mul_mul_of_isMinimalDoubleCosetRep {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {u v : W}
    (huI : u ∈ cs.parabolic I) (huK : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) u)
    (hvJ : v ∈ cs.parabolic J) :
    cs.length (u * d * v) = cs.length u + cs.length d + cs.length v := by
  rw [cs.length_mul_of_isMinimalCosetRep
      (cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd huI huK) hvJ,
    cs.length_mul_of_isMinimalDoubleCosetRep hd huI]

/-- **Howlett–Mackay triple factorization**: for an `(I, J)`-minimal element `d`, every element `w`
in the double coset `W_I d W_J` admits a unique pair `(u, v) : W × W` with `u ∈ cs.parabolic I`,
`cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) u`, `v ∈ cs.parabolic J`, and `w = u * d * v`. -/
theorem existsUnique_mem_parabolic_isMinimalCosetRep_mul {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {w : W}
    (hw : w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    ∃! p : W × W,
      p.1 ∈ cs.parabolic I ∧
      cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) p.1 ∧
      p.2 ∈ cs.parabolic J ∧
      w = p.1 * d * p.2 := by
  obtain ⟨x, hxI, y, hyJ, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hw
  obtain ⟨⟨u, k⟩, ⟨huK, hkK, hxk⟩, -⟩ :=
    cs.existsUnique_isMinimalCosetRep_mul (cs.kilmoyerSet I J d) x
  have hkI : k ∈ cs.parabolic I :=
    cs.parabolic_mono (cs.kilmoyerSet_subset_left I J d) hkK
  have huI : u ∈ cs.parabolic I := by
    have hu_eq : u = x * k⁻¹ := by rw [hxk, mul_inv_cancel_right]
    exact hu_eq ▸ mul_mem hxI (inv_mem hkI)
  have hk_inf : k ∈ cs.parabolic I ⊓
      Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J) := by
    rwa [cs.parabolic_inf_conj_eq_parabolic_kilmoyerSet hd]
  have hkd : d⁻¹ * k * d ∈ cs.parabolic J := by
    have hk_map : k ∈ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J) := hk_inf.2
    rwa [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at hk_map
  refine ⟨(u, d⁻¹ * k * d * y), ⟨huI, huK, mul_mem hkd hyJ, ?_⟩, ?_⟩
  · calc x * d * y
        = u * k * d * y := by rw [hxk]
      _ = u * d * (d⁻¹ * k * d * y) := by
          simp only [mul_assoc, mul_inv_cancel_left]
  · rintro ⟨u', v'⟩ ⟨hu'I, hu'K, hv'J, heq⟩
    have hmin1 := cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd huI huK
    have hmin2 := cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd hu'I hu'K
    have hw_eq : u * d * (d⁻¹ * k * d * y) = u' * d * v' := by
      calc u * d * (d⁻¹ * k * d * y)
          = x * d * y := by rw [hxk]; simp only [mul_assoc, mul_inv_cancel_left]
        _ = u' * d * v' := heq
    obtain ⟨_, -, huniqJ⟩ := cs.existsUnique_isMinimalCosetRep_mul J (u' * d * v')
    have h1 := huniqJ (u * d, d⁻¹ * k * d * y) ⟨hmin1, mul_mem hkd hyJ, hw_eq.symm⟩
    have h2 := huniqJ (u' * d, v') ⟨hmin2, hv'J, rfl⟩
    have hpair := h2.trans h1.symm
    rw [Prod.mk.injEq] at hpair ⊢
    exact ⟨mul_right_cancel hpair.1, hpair.2⟩

private lemma minimalCosetRep_mul_inv_mem_and_isMinimalCosetRep {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) {w : W}
    (hw : w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    cs.minimalCosetRep J w * d⁻¹ ∈ cs.parabolic I ∧
      cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) (cs.minimalCosetRep J w * d⁻¹) := by
  obtain ⟨⟨u, v⟩, ⟨huI, huK, hvJ, rfl⟩, -⟩ :=
    cs.existsUnique_mem_parabolic_isMinimalCosetRep_mul hd hw
  have hud : cs.minimalCosetRep J (u * d * v) = u * d := by
    symm
    refine cs.eq_minimalCosetRep_iff.mpr
      ⟨cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd huI huK, ?_⟩
    simpa [mul_assoc] using inv_mem hvJ
  rw [hud, mul_inv_cancel_right]
  exact ⟨huI, huK⟩

private lemma inv_minimalCosetRep_mul_mem_parabolic {J : Set B} (w : W) :
    (cs.minimalCosetRep J w)⁻¹ * w ∈ cs.parabolic J := by
  simpa using inv_mem (cs.inv_mul_minimalCosetRep_mem J w)

/-- Bundled Howlett–Mackay equivalence identifying pairs `(u, v)` of a
`cs.kilmoyerSet I J d`-minimal element `u ∈ cs.parabolic I` and an element `v ∈ cs.parabolic J`
with the double coset `DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)` via
`(u, v) ↦ u * d * v`, with explicit inverse
`w ↦ (cs.minimalCosetRep J w * d⁻¹, (cs.minimalCosetRep J w)⁻¹ * w)`. -/
noncomputable def doubleCosetTripleEquiv {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) :
    {u : W // u ∈ cs.parabolic I ∧ cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) u} ×
        cs.parabolic J ≃
      DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J) where
  toFun p := ⟨p.1.val * d * p.2.val,
    DoubleCoset.mem_doubleCoset.mpr ⟨p.1.val, p.1.property.1, p.2.val, p.2.property, rfl⟩⟩
  invFun w :=
    (⟨cs.minimalCosetRep J w.val * d⁻¹,
      minimalCosetRep_mul_inv_mem_and_isMinimalCosetRep cs hd w.property⟩,
     ⟨(cs.minimalCosetRep J w.val)⁻¹ * w.val, inv_minimalCosetRep_mul_mem_parabolic cs w.val⟩)
  left_inv := fun ⟨u, v⟩ ↦ by
    have hud : cs.minimalCosetRep J (u.val * d * v.val) = u.val * d := by
      symm
      refine cs.eq_minimalCosetRep_iff.mpr
        ⟨cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd u.property.1 u.property.2, ?_⟩
      simp [mul_assoc]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only
      rw [hud, mul_inv_cancel_right]
    · dsimp only
      rw [hud, inv_mul_cancel_left]
  right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
    dsimp only
    group

/-- Applying `cs.doubleCosetTripleEquiv hd` to `(u, v)` evaluates to `u * d * v` in `W`. -/
@[simp, grind =]
theorem doubleCosetTripleEquiv_apply_coe {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d)
    (p : {u : W // u ∈ cs.parabolic I ∧ cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) u} ×
      cs.parabolic J) :
    (cs.doubleCosetTripleEquiv hd p : W) = p.1.val * d * p.2.val := (rfl)

/-- The first component of `(cs.doubleCosetTripleEquiv hd).symm w` evaluates to
`cs.minimalCosetRep J w.1 * d⁻¹`. -/
@[simp, grind =]
theorem fst_doubleCosetTripleEquiv_symm_apply {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d)
    (w : DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    (((cs.doubleCosetTripleEquiv hd).symm w).1 : W) = cs.minimalCosetRep J w.val * d⁻¹ := (rfl)

/-- The second component of `(cs.doubleCosetTripleEquiv hd).symm w` evaluates to
`(cs.minimalCosetRep J w.1)⁻¹ * w.1`. -/
@[simp, grind =]
theorem snd_doubleCosetTripleEquiv_symm_apply {I J : Set B} {d : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d)
    (w : DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    (((cs.doubleCosetTripleEquiv hd).symm w).2 : W) = (cs.minimalCosetRep J w.val)⁻¹ * w.val :=
      (rfl)

end KilmoyerAndHowlettMackay

/-! ### Shortest and Bruhat-least double-coset representatives -/

section BruhatAndQuotient

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every parabolic double coset `DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)`
contains an `(I, J)`-minimal representative. -/
theorem exists_isMinimalDoubleCosetRep (I J : Set B) (w : W) :
    ∃ d ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J),
      cs.IsMinimalDoubleCosetRep I J d := by
  classical
  have hex : ∃ n : ℕ, ∃ d,
      d ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) ∧ cs.length d = n :=
    ⟨cs.length w, w, DoubleCoset.mem_doubleCoset_self (cs.parabolic I) (cs.parabolic J) w, rfl⟩
  obtain ⟨d, hd_mem, hd_len⟩ := Nat.find_spec hex
  refine ⟨d, hd_mem, ⟨fun i hi hdesc ↦ ?_, fun j hj hdesc ↦ ?_⟩⟩
  · have hmem' : cs.simple i * d ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) :=
      (DoubleCoset.mul_mem_doubleCoset_iff (cs.simple_mem_parabolic hi)).mpr hd_mem
    have hle : cs.length d ≤ cs.length (cs.simple i * d) := by
      rw [hd_len]
      exact Nat.find_le ⟨cs.simple i * d, hmem', rfl⟩
    exact hle.not_gt hdesc
  · obtain ⟨x, hx, y, hy, heq⟩ := DoubleCoset.mem_doubleCoset.mp hd_mem
    have hmem' : d * cs.simple j ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) :=
      DoubleCoset.mem_doubleCoset.mpr
        ⟨x, hx, y * cs.simple j, mul_mem hy (cs.simple_mem_parabolic hj), by rw [heq, mul_assoc]⟩
    have hle : cs.length d ≤ cs.length (d * cs.simple j) := by
      rw [hd_len]
      exact Nat.find_le ⟨d * cs.simple j, hmem', rfl⟩
    exact hle.not_gt hdesc

section DotMinimality

variable {cs}

/-- An `(I, J)`-minimal representative `d` has Coxeter length less than or equal to every element
in its `(I, J)`-double coset. -/
theorem IsMinimalDoubleCosetRep.length_le_of_mem_doubleCoset {I J : Set B} {d w : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d)
    (hw : w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    cs.length d ≤ cs.length w := by
  obtain ⟨⟨u, v⟩, ⟨huI, huK, hvJ, rfl⟩, -⟩ :=
    cs.existsUnique_mem_parabolic_isMinimalCosetRep_mul hd hw
  rw [cs.length_mul_mul_of_isMinimalDoubleCosetRep hd huI huK hvJ]
  omega

/-- An element `w` in the `(I, J)`-double coset of an `(I, J)`-minimal representative `d` has the
same Coxeter length as `d` if and only if `w = d`. -/
theorem IsMinimalDoubleCosetRep.length_eq_iff_of_mem_doubleCoset {I J : Set B} {d w : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d)
    (hw : w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    cs.length w = cs.length d ↔ w = d := by
  refine ⟨fun hlen ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨p, ⟨huI, huK, hvJ, rfl⟩, -⟩ :=
    cs.existsUnique_mem_parabolic_isMinimalCosetRep_mul hd hw
  rcases p with ⟨u, v⟩
  dsimp only at huI huK hvJ hlen ⊢
  rw [cs.length_mul_mul_of_isMinimalDoubleCosetRep hd huI huK hvJ] at hlen
  have hu1 : u = 1 := cs.length_eq_zero_iff.mp (by omega)
  have hv1 : v = 1 := cs.length_eq_zero_iff.mp (by omega)
  rw [hu1, hv1, one_mul, mul_one]

/-- Every element `w ≠ d` in the `(I, J)`-double coset of an `(I, J)`-minimal representative `d`
has strictly greater Coxeter length than `d`. -/
theorem IsMinimalDoubleCosetRep.length_lt_of_mem_doubleCoset_of_ne {I J : Set B} {d w : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d)
    (hw : w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) (hne : w ≠ d) :
    cs.length d < cs.length w :=
  lt_of_le_of_ne (hd.length_le_of_mem_doubleCoset hw)
    (Ne.symm (mt (hd.length_eq_iff_of_mem_doubleCoset hw).mp hne))

/-- An `(I, J)`-minimal representative `d` precedes every element of its `(I, J)`-double coset in
the strong Bruhat order `cs.BruhatLE`. -/
theorem IsMinimalDoubleCosetRep.bruhatLE_of_mem_doubleCoset {I J : Set B} {d w : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d)
    (hw : w ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    cs.BruhatLE d w := by
  obtain ⟨⟨u, v⟩, ⟨huI, huK, hvJ, rfl⟩, -⟩ :=
    cs.existsUnique_mem_parabolic_isMinimalCosetRep_mul hd hw
  have hdI : cs.IsMinimalCosetRep I d⁻¹ :=
    (cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep.mp hd).1
  have h1 : cs.BruhatLE d (u * d) := by
    have hinv : cs.BruhatLE d⁻¹ (d⁻¹ * u⁻¹) := hdI.bruhatLE_mul cs (inv_mem huI)
    simpa [mul_inv_rev] using hinv.inv
  have hudJ : cs.IsMinimalCosetRep J (u * d) :=
    cs.isMinimalCosetRep_mul_of_isMinimalDoubleCosetRep hd huI huK
  exact h1.trans (hudJ.bruhatLE_mul cs hvJ)

/-- Uniqueness of `(I, J)`-minimal double-coset representatives: any two `(I, J)`-minimal elements
lying in the same `(I, J)`-double coset are equal. -/
theorem IsMinimalDoubleCosetRep.eq_of_mem_doubleCoset {I J : Set B} {d d' : W}
    (hd : cs.IsMinimalDoubleCosetRep I J d) (hd' : cs.IsMinimalDoubleCosetRep I J d')
    (hmem : d' ∈ DoubleCoset.doubleCoset d (cs.parabolic I) (cs.parabolic J)) :
    d' = d := by
  have hmem' : d ∈ DoubleCoset.doubleCoset d' (cs.parabolic I) (cs.parabolic J) := by
    rw [DoubleCoset.doubleCoset_eq_of_mem hmem]
    exact DoubleCoset.mem_doubleCoset_self (cs.parabolic I) (cs.parabolic J) d
  exact (hd'.bruhatLE_of_mem_doubleCoset hmem').antisymm (hd.bruhatLE_of_mem_doubleCoset hmem)

end DotMinimality

/-- The unique `(I, J)`-minimal representative of the parabolic double coset
`DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)`. -/
noncomputable def minimalDoubleCosetRep (I J : Set B) (w : W) : W :=
  (cs.exists_isMinimalDoubleCosetRep I J w).choose

theorem minimalDoubleCosetRep_def (I J : Set B) (w : W) :
    cs.minimalDoubleCosetRep I J w = (cs.exists_isMinimalDoubleCosetRep I J w).choose := (rfl)

/-- `cs.minimalDoubleCosetRep I J w` lies in the `(I, J)`-double coset of `w`. -/
theorem minimalDoubleCosetRep_mem_doubleCoset (I J : Set B) (w : W) :
    cs.minimalDoubleCosetRep I J w ∈
      DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) :=
  (cs.exists_isMinimalDoubleCosetRep I J w).choose_spec.1

/-- `cs.minimalDoubleCosetRep I J w` is `(I, J)`-minimal. -/
theorem isMinimalDoubleCosetRep_minimalDoubleCosetRep (I J : Set B) (w : W) :
    cs.IsMinimalDoubleCosetRep I J (cs.minimalDoubleCosetRep I J w) :=
  (cs.exists_isMinimalDoubleCosetRep I J w).choose_spec.2

/-- Uniqueness characterization of `cs.minimalDoubleCosetRep I J w` as the unique `(I, J)`-minimal
element in `DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)`. -/
theorem eq_minimalDoubleCosetRep_iff {I J : Set B} {d w : W} :
    d = cs.minimalDoubleCosetRep I J w ↔
      cs.IsMinimalDoubleCosetRep I J d ∧
        d ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) := by
  refine ⟨?_, fun ⟨hd, hmem⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w,
      cs.minimalDoubleCosetRep_mem_doubleCoset I J w⟩
  · refine (cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w).eq_of_mem_doubleCoset hd ?_
    rw [DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset I J w)]
    exact hmem

/-- An `(I, J)`-minimal representative is fixed by `cs.minimalDoubleCosetRep I J`. -/
theorem IsMinimalDoubleCosetRep.minimalDoubleCosetRep_eq {cs : CoxeterSystem M W}
    {I J : Set B} {d : W} (hd : cs.IsMinimalDoubleCosetRep I J d) :
    cs.minimalDoubleCosetRep I J d = d :=
  (cs.eq_minimalDoubleCosetRep_iff.mpr
    ⟨hd, DoubleCoset.mem_doubleCoset_self (cs.parabolic I) (cs.parabolic J) d⟩).symm

@[simp]
theorem minimalDoubleCosetRep_eq_self_iff {I J : Set B} {w : W} :
    cs.minimalDoubleCosetRep I J w = w ↔ cs.IsMinimalDoubleCosetRep I J w :=
  ⟨fun h ↦ h ▸ cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w,
    fun h ↦ h.minimalDoubleCosetRep_eq⟩

/-- Selecting the `(I, J)`-minimal double-coset representative is idempotent. -/
@[simp, grind =]
theorem minimalDoubleCosetRep_idem (I J : Set B) (w : W) :
    cs.minimalDoubleCosetRep I J (cs.minimalDoubleCosetRep I J w) =
      cs.minimalDoubleCosetRep I J w :=
  (cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w).minimalDoubleCosetRep_eq

@[simp, grind =]
theorem minimalDoubleCosetRep_one (I J : Set B) :
    cs.minimalDoubleCosetRep I J 1 = 1 :=
  (cs.isMinimalDoubleCosetRep_one I J).minimalDoubleCosetRep_eq

/-- Two elements share the same `(I, J)`-minimal double-coset representative if and only if they
lie in the same `(I, J)`-double coset. -/
theorem minimalDoubleCosetRep_eq_iff {I J : Set B} {v w : W} :
    cs.minimalDoubleCosetRep I J v = cs.minimalDoubleCosetRep I J w ↔
      v ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) := by
  refine ⟨fun h ↦ ?_, fun h ↦ cs.eq_minimalDoubleCosetRep_iff.mpr
    ⟨cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J v, ?_⟩⟩
  · have h1 := DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset I J v)
    have h2 := DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset I J w)
    have hvw : DoubleCoset.doubleCoset v (cs.parabolic I) (cs.parabolic J) =
        DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) :=
      h1.symm.trans ((congrArg (fun d ↦ DoubleCoset.doubleCoset d (cs.parabolic I)
        (cs.parabolic J)) h).trans h2)
    rw [← hvw]
    exact DoubleCoset.mem_doubleCoset_self (cs.parabolic I) (cs.parabolic J) v
  · rw [← DoubleCoset.doubleCoset_eq_of_mem h]
    exact cs.minimalDoubleCosetRep_mem_doubleCoset I J v

/-- `cs.minimalDoubleCosetRep I J w` lies below `w` in the strong Bruhat order. -/
theorem minimalDoubleCosetRep_bruhatLE (I J : Set B) (w : W) :
    cs.BruhatLE (cs.minimalDoubleCosetRep I J w) w := by
  refine (cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w).bruhatLE_of_mem_doubleCoset ?_
  rw [DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset I J w)]
  exact DoubleCoset.mem_doubleCoset_self (cs.parabolic I) (cs.parabolic J) w

/-- `cs.minimalDoubleCosetRep I J w` has Coxeter length at most `cs.length w`. -/
theorem length_minimalDoubleCosetRep_le (I J : Set B) (w : W) :
    cs.length (cs.minimalDoubleCosetRep I J w) ≤ cs.length w :=
  (cs.minimalDoubleCosetRep_bruhatLE I J w).length_le

/-- Group inversion intertwines `(I, J)`-minimal double-coset representatives with `(J, I)`-minimal
double-coset representatives. -/
@[simp, grind =]
theorem minimalDoubleCosetRep_inv (I J : Set B) (w : W) :
    cs.minimalDoubleCosetRep J I w⁻¹ = (cs.minimalDoubleCosetRep I J w)⁻¹ := by
  symm
  refine cs.eq_minimalDoubleCosetRep_iff.mpr
    ⟨cs.isMinimalDoubleCosetRep_inv_iff.mpr
      (cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w),
     ?_⟩
  exact DoubleCoset.inv_mem_doubleCoset_inv_iff.mpr (cs.minimalDoubleCosetRep_mem_doubleCoset I J w)

/-- Canonical equivalence between the subtype `{d : W // cs.IsMinimalDoubleCosetRep I J d}` of
`(I, J)`-minimal representatives and the parabolic double-coset quotient
`DoubleCoset.Quotient (cs.parabolic I : Set W) (cs.parabolic J)`. -/
noncomputable def doubleCosetQuotientEquiv (I J : Set B) :
    {d : W // cs.IsMinimalDoubleCosetRep I J d} ≃
      DoubleCoset.Quotient (cs.parabolic I : Set W) (cs.parabolic J) where
  toFun d := DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d.val
  invFun q :=
    Quotient.liftOn' q
      (fun w ↦ ⟨cs.minimalDoubleCosetRep I J w,
        cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w⟩)
      fun v w hvw ↦ Subtype.ext <| cs.minimalDoubleCosetRep_eq_iff.mpr <| by
        change DoubleCoset.doubleCoset v (cs.parabolic I) (cs.parabolic J) =
          DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) at hvw
        rw [← hvw]
        exact DoubleCoset.mem_doubleCoset_self (cs.parabolic I) (cs.parabolic J) v
  left_inv d := Subtype.ext d.property.minimalDoubleCosetRep_eq
  right_inv q := q.inductionOn fun w ↦
    (TauCeti.doubleCosetMk_eq_mk_iff_mem (cs.parabolic I) (cs.parabolic J) w _).mpr
      (cs.minimalDoubleCosetRep_mem_doubleCoset I J w)

/-- `cs.doubleCosetQuotientEquiv I J` sends `d` to its `(I, J)`-double coset class. -/
@[simp, grind =]
theorem doubleCosetQuotientEquiv_apply (I J : Set B)
    (d : {d : W // cs.IsMinimalDoubleCosetRep I J d}) :
    cs.doubleCosetQuotientEquiv I J d =
      DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d.val := (rfl)

/-- `(cs.doubleCosetQuotientEquiv I J).symm` sends the double coset of `w` to
`cs.minimalDoubleCosetRep I J w`. -/
@[simp, grind =]
theorem doubleCosetQuotientEquiv_symm_apply_mk (I J : Set B) (w : W) :
    ((cs.doubleCosetQuotientEquiv I J).symm
      (DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) w) : W) =
      cs.minimalDoubleCosetRep I J w := (rfl)

end BruhatAndQuotient

/-! ### Non-vacuity and separation witness on `Equiv.Perm (Fin 4)` -/

section NonVacuity

private lemma not_isRightDescent_simple_of_ne {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {a b : B} (hab : a ≠ b) :
    ¬ cs.IsRightDescent (cs.simple a) b := fun hd ↦ by
  have hlen := cs.isRightDescent_iff.mp hd
  rw [cs.length_simple] at hlen
  have h1 : cs.simple a * cs.simple b = 1 := cs.length_eq_zero_iff.mp (by omega)
  exact hab (cs.simple_injective ((mul_eq_one_iff_eq_inv.mp h1).trans (cs.inv_simple b)))

/-- Concrete non-vacuity and separation witness on the symmetric group `Equiv.Perm (Fin 4)`
equipped with `TauCeti.permCoxeterSystem 4` (type `A₃` on `Fin 3`): for `I = {0, 1}` and `J = {0}`,
the non-identity simple reflection `d = s₂` is `(I, J)`-minimal while `s₀ s₂` is not, its Kilmoyer
index set is the proper nonempty subset `K(I, J, d) = {0} ⊂ I`, the Kilmoyer subgroup intersection
`W_I ⊓ d W_J d⁻¹ = W_{0}` is nontrivial, the Howlett–Mackay product `s₁ s₂ s₀` achieves additive
length `1 + 1 + 1 = 3` strictly above `d` in the strong Bruhat order, and `1` and `d` represent
distinct double cosets in `W_I \ W / W_J`. -/
theorem exists_kilmoyerSet_and_doubleCoset_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 4
    ∃ (I J : Set (Fin 3)) (d u v : Equiv.Perm (Fin 4)),
      Nontrivial (Equiv.Perm (Fin 4)) ∧
      d ≠ 1 ∧
      cs.IsMinimalDoubleCosetRep I J d ∧
      ¬ cs.IsMinimalDoubleCosetRep I J (cs.simple 0 * d) ∧
      cs.kilmoyerSet I J d = {0} ∧
      cs.parabolic I ⊓ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J) =
        cs.parabolic {0} ∧
      cs.simple 0 ∈ cs.parabolic {0} ∧ cs.simple 0 ≠ 1 ∧
      u ∈ cs.parabolic I ∧
      cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) u ∧
      v ∈ cs.parabolic J ∧
      cs.length (u * d * v) = 3 ∧
      cs.BruhatLE d (u * d * v) ∧
      DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) 1 ≠
        DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d := by
  let cs := TauCeti.permCoxeterSystem 4
  let I : Set (Fin 3) := {0, 1}
  let J : Set (Fin 3) := {0}
  let d : Equiv.Perm (Fin 4) := cs.simple 2
  have hd_min : cs.IsMinimalDoubleCosetRep I J d := by
    rw [cs.isMinimalDoubleCosetRep_iff_isMinimalCosetRep, cs.inv_simple]
    refine ⟨cs.isMinimalCosetRep_iff.mpr fun i hi ↦ ?_,
      cs.isMinimalCosetRep_iff.mpr fun j hj ↦ ?_⟩
    · rcases hi with rfl | rfl <;> exact not_isRightDescent_simple_of_ne cs (by decide)
    · rcases hj with rfl
      exact not_isRightDescent_simple_of_ne cs (by decide)
  have hnot_min : ¬ cs.IsMinimalDoubleCosetRep I J (cs.simple 0 * d) := fun h ↦ by
    have hnot0 : ¬ cs.IsLeftDescent d 0 := hd_min.1 0 (Or.inl rfl)
    have hnot0' : ¬ cs.IsLeftDescent (cs.simple 0 * (cs.simple 0 * d)) 0 := by
      rwa [← mul_assoc, cs.simple_mul_simple_self, one_mul]
    exact h.1 0 (Or.inl rfl) (cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr hnot0')
  have hcomm02 : cs.simple 0 * d = d * cs.simple 0 :=
    (cs.commute_simple_of_eq_two (TauCeti.coxeterMatrixA_eq_two (Or.inl (by decide)))).eq
  have hkil : cs.kilmoyerSet I J d = {0} := by
    ext i
    rw [cs.mem_kilmoyerSet_iff_exists_simple_eq hd_min, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hiI, j, hjJ, heq⟩
      rcases hjJ with rfl
      rcases hiI with rfl | rfl
      · rfl
      · exfalso
        have h10 : cs.simple (1 : Fin 3) = cs.simple 0 :=
          mul_right_cancel (heq.trans hcomm02.symm)
        exact absurd (cs.simple_injective h10) (by decide)
    · rintro rfl
      exact ⟨Or.inl rfl, 0, rfl, hcomm02⟩
  have hinf :
      cs.parabolic I ⊓ Subgroup.map (MulAut.conj d).toMonoidHom (cs.parabolic J) =
        cs.parabolic {0} := by
    rw [cs.parabolic_inf_conj_eq_parabolic_kilmoyerSet hd_min, hkil]
  have huI : cs.simple 1 ∈ cs.parabolic I := cs.simple_mem_parabolic (Or.inr rfl)
  have huK : cs.IsMinimalCosetRep (cs.kilmoyerSet I J d) (cs.simple 1) := by
    rw [hkil, cs.isMinimalCosetRep_iff]
    rintro i rfl
    exact not_isRightDescent_simple_of_ne cs (by decide)
  have hvJ : cs.simple 0 ∈ cs.parabolic J := cs.simple_mem_parabolic rfl
  have hlen : cs.length (cs.simple 1 * d * cs.simple 0) = 3 := by
    rw [cs.length_mul_mul_of_isMinimalDoubleCosetRep hd_min huI huK hvJ,
      cs.length_simple, cs.length_simple, cs.length_simple]
  have hbruhat : cs.BruhatLE d (cs.simple 1 * d * cs.simple 0) :=
    hd_min.bruhatLE_of_mem_doubleCoset
      (DoubleCoset.mem_doubleCoset.mpr ⟨cs.simple 1, huI, cs.simple 0, hvJ, rfl⟩)
  have hne_mk : DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) 1 ≠
      DoubleCoset.mk (cs.parabolic I) (cs.parabolic J) d := fun heq ↦
    cs.simple_ne_one 2
      ((cs.isMinimalDoubleCosetRep_one I J).eq_of_mem_doubleCoset hd_min
        ((TauCeti.doubleCosetMk_eq_mk_iff_mem (cs.parabolic I) (cs.parabolic J) 1 d).mp heq.symm))
  exact ⟨I, J, d, cs.simple 1, cs.simple 0, inferInstance, cs.simple_ne_one 2, hd_min, hnot_min,
    hkil, hinf, cs.simple_mem_parabolic (Set.mem_singleton 0), cs.simple_ne_one 0, huI, huK, hvJ,
    hlen, hbruhat, hne_mk⟩

end NonVacuity

end CoxeterSystem
