module

public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.CharP.Defs

import Mathlib.Algebra.CharP.Subring

/-!
# Amalgamated Algebras Along an Ideal

Given a ring homomorphism `f : A →+* B` and a two-sided ideal `J : Ideal B` (automatic whenever `B`
is commutative), D'Anna, Finocchiaro, and Fontana's *amalgamated algebra along an ideal*
$A \bowtie^f J$ is the subring of `A × B` consisting of pairs `(a, f a + j)` with `a : A` and
`j ∈ J`, equivalently `{(a, b) : A × B | b - f a ∈ J}`. Its image under the second projection is the
intermediate subring $f(A) + J \le B$ (`PaperLib.RingHom.amalgamatedCodomain f J`), which shares the
characteristic of `B`, while $A \bowtie^f J$ shares the characteristic of `A` and is nontrivial
whenever `A` is nontrivial.

Specializing `f = RingHom.id A` gives D'Anna–Fontana's *amalgamated duplication*
$A \bowtie I$ (`PaperLib.Ideal.amalgamatedDuplication I`), while specializing
`f = TrivSqZeroExt.inlHom A M` and `J = TrivSqZeroExt.kerIdeal A M` identifies the Nagata
idealization (trivial square-zero extension) `TrivSqZeroExt A M` with an amalgamated algebra via
`PaperLib.TrivSqZeroExt.amalgamatedRingEquiv`.

## Main definitions

- `PaperLib.RingHom.amalgamatedCodomain`, `PaperLib.RingHom.amalgamatedCodomainRestrict`,
  `PaperLib.RingHom.amalgamatedCodomainBotEquiv`, `PaperLib.RingHom.amalgamatedCodomainIdEquiv`:
  the intermediate subring $f(A) + J \le B$, corestriction of `f`, and boundary/identity
  equivalences.
- `PaperLib.RingHom.amalgamatedSubring`, `PaperLib.RingHom.mkAmalgamated`: the amalgamated algebra
  $A \bowtie^f J \le A \times B$ and its element constructor `(a, f a + j)`.
- `PaperLib.RingHom.amalgamatedFst`, `PaperLib.RingHom.amalgamatedDiag`,
  `PaperLib.RingHom.amalgamatedSnd`: the first projection, diagonal section, and surjective second
  projection onto $f(A) + J$.
- `PaperLib.RingHom.amalgamatedSubringTopEquiv`,
  `PaperLib.RingHom.amalgamatedSubringOfComapEqBotEquiv`,
  `PaperLib.RingHom.amalgamatedSubringBotEquiv`: boundary and injectivity equivalences for
  $A \bowtie^f J$.
- `PaperLib.Ideal.amalgamatedDuplication`: D'Anna–Fontana amalgamated duplication $A \bowtie I$.
- `PaperLib.TrivSqZeroExt.amalgamatedRingEquiv`: Nagata idealization ring equivalence
  $A \oplus M \simeq+* A \bowtie^{\iota_1} \ker(\pi)$.

## Main results

- `PaperLib.RingHom.mem_amalgamatedCodomain_iff`, `PaperLib.RingHom.range_le_amalgamatedCodomain`,
  `PaperLib.RingHom.amalgamatedCodomain_mono`, `PaperLib.RingHom.amalgamatedCodomain_top`,
  `PaperLib.RingHom.amalgamatedCodomain_bot`, `PaperLib.RingHom.charP_amalgamatedCodomain_iff`,
  `PaperLib.RingHom.ringChar_amalgamatedCodomain`: membership, monotonicity, boundary, and
  characteristic preservation for $f(A) + J$.
- `PaperLib.RingHom.mem_amalgamatedSubring_iff`, `PaperLib.RingHom.mkAmalgamated_pow`,
  `PaperLib.RingHom.exists_mkAmalgamated_eq`, `PaperLib.RingHom.amalgamatedSubring_mono`,
  `PaperLib.RingHom.amalgamatedSubring_top`, `PaperLib.RingHom.amalgamatedFst_surjective`,
  `PaperLib.RingHom.amalgamatedDiag_injective`, `PaperLib.RingHom.amalgamatedSnd_surjective`,
  `PaperLib.RingHom.mem_ker_amalgamatedFst_iff`, `PaperLib.RingHom.mem_ker_amalgamatedSnd_iff`,
  `PaperLib.RingHom.amalgamatedSnd_injective_iff`,
  `PaperLib.RingHom.instNontrivialAmalgamatedSubring`,
  `PaperLib.RingHom.charP_amalgamatedSubring_iff`,
  `PaperLib.RingHom.ringChar_amalgamatedSubring`: element characterization, power formula,
  projection/kernel/section properties, nontriviality, and characteristic preservation for
  $A \bowtie^f J$.
- `PaperLib.TrivSqZeroExt.amalgamatedFst_amalgamatedRingEquiv`,
  `PaperLib.TrivSqZeroExt.amalgamatedRingEquiv_inl`,
  `PaperLib.TrivSqZeroExt.amalgamatedRingEquiv_inr`: compatibility of the Nagata idealization
  equivalence with projections and inclusions.

## References

- Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009, pp. 155–172,
  DOI `10.1515/9783110213188.155`.
- Jung Wook Lim and Dong Yeol Oh, *S-Noetherian properties on amalgamated algebras along an ideal*,
  Journal of Pure and Applied Algebra (2013), DOI `10.1016/j.jpaa.2013.11.003`.
- Samir Kabbaj, Khalid Louartiti, and Mohammed Tamekkante, *Bi-amalgamated algebras along ideals*,
  Journal of Commutative Algebra **9** (2017), no. 1, 65–87, DOI `10.1216/jca-2017-9-1-65`.
* Mohammad Hamoda, Mohammed Issoual, *On weakly $(m,n)-$closed $\delta-$primary ideals of
  commutative rings*, arXiv:2212.01916 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace RingHom

section AmalgamatedCodomain

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (J : Ideal B) [J.IsTwoSided]

/-- The subring $f(A) + J \le B$ associated to a ring homomorphism `f : A →+* B` and a two-sided
ideal `J : Ideal B`, consisting of elements `b : B` satisfying `∃ a : A, b - f a ∈ J`. -/
@[expose] def amalgamatedCodomain : Subring B where
  carrier := {b : B | ∃ a : A, b - f a ∈ J}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro b₁ b₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    refine ⟨a₁ + a₂, ?_⟩
    rw [map_add, show b₁ + b₂ - (f a₁ + f a₂) = (b₁ - f a₁) + (b₂ - f a₂) by abel]
    exact J.add_mem h₁ h₂
  neg_mem' := by
    rintro b ⟨a, h⟩
    refine ⟨-a, ?_⟩
    rw [map_neg, show -b - -f a = -(b - f a) by abel]
    exact J.neg_mem h
  mul_mem' := by
    rintro b₁ b₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    refine ⟨a₁ * a₂, ?_⟩
    rw [map_mul, show b₁ * b₂ - f a₁ * f a₂ = (b₁ - f a₁) * b₂ + f a₁ * (b₂ - f a₂) by
      rw [sub_mul, mul_sub]; abel]
    exact J.add_mem (J.mul_mem_right b₂ h₁) (J.mul_mem_left (f a₁) h₂)

/-- Carrier characterization of `PaperLib.RingHom.amalgamatedCodomain`. -/
theorem amalgamatedCodomain_def :
    (amalgamatedCodomain f J : Set B) = {b : B | ∃ a : A, b - f a ∈ J} :=
  rfl

variable {f J} in
/-- An element `b : B` belongs to `amalgamatedCodomain f J` if and only if `b = f a + j` for some
`a : A` and `j ∈ J`. -/
@[grind =]
theorem mem_amalgamatedCodomain_iff {b : B} :
    b ∈ amalgamatedCodomain f J ↔ ∃ a : A, ∃ j ∈ J, b = f a + j := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, b - f a, ha, (add_sub_cancel (f a) b).symm⟩
  · rintro ⟨a, j, hj, rfl⟩
    exact ⟨a, by simpa using hj⟩

variable {f J} in
/-- Membership characterization of `amalgamatedCodomain f J` in difference form. -/
theorem mem_amalgamatedCodomain_iff_sub {b : B} :
    b ∈ amalgamatedCodomain f J ↔ ∃ a : A, b - f a ∈ J :=
  Iff.rfl

/-- Every value `f a` belongs to `amalgamatedCodomain f J`. -/
theorem apply_mem_amalgamatedCodomain (a : A) : f a ∈ amalgamatedCodomain f J :=
  ⟨a, by simp⟩

variable {f} in
/-- Every element `j ∈ J` belongs to `amalgamatedCodomain f J`. -/
theorem mem_amalgamatedCodomain_of_mem {j : B} (hj : j ∈ J) :
    j ∈ amalgamatedCodomain f J :=
  ⟨0, by simpa using hj⟩

/-- Every sum `f a + j` with `a : A` and `j ∈ J` belongs to `amalgamatedCodomain f J`. -/
theorem apply_add_mem_amalgamatedCodomain (a : A) {j : B} (hj : j ∈ J) :
    f a + j ∈ amalgamatedCodomain f J :=
  ⟨a, by simpa using hj⟩

/-- The ring homomorphism `A →+* amalgamatedCodomain f J` obtained by corestricting `f` to
$f(A) + J$. -/
@[expose] def amalgamatedCodomainRestrict : A →+* amalgamatedCodomain f J :=
  f.codRestrict (amalgamatedCodomain f J) (apply_mem_amalgamatedCodomain f J)

/-- Definitional unfolding of `PaperLib.RingHom.amalgamatedCodomainRestrict`. -/
theorem amalgamatedCodomainRestrict_def :
    amalgamatedCodomainRestrict f J =
      f.codRestrict (amalgamatedCodomain f J) (apply_mem_amalgamatedCodomain f J) :=
  rfl

/-- Coercing `amalgamatedCodomainRestrict f J a` to `B` yields `f a`. -/
@[simp, grind =]
theorem coe_amalgamatedCodomainRestrict (a : A) :
    (amalgamatedCodomainRestrict f J a : B) = f a :=
  rfl

/-- Composing the subring inclusion of `amalgamatedCodomain f J` with
`amalgamatedCodomainRestrict f J` recovers `f`. -/
theorem subtype_comp_amalgamatedCodomainRestrict :
    (amalgamatedCodomain f J).subtype.comp (amalgamatedCodomainRestrict f J) = f :=
  rfl

/-- The range of `f` is contained in `amalgamatedCodomain f J`. -/
theorem range_le_amalgamatedCodomain :
    f.range ≤ amalgamatedCodomain f J := by
  rintro _ ⟨a, rfl⟩
  exact apply_mem_amalgamatedCodomain f J a

/-- Monotonicity of `amalgamatedCodomain f` in the two-sided ideal `J`. -/
theorem amalgamatedCodomain_mono {J₁ J₂ : Ideal B} [J₁.IsTwoSided] [J₂.IsTwoSided]
    (h : J₁ ≤ J₂) :
    amalgamatedCodomain f J₁ ≤ amalgamatedCodomain f J₂ := by
  rintro b ⟨a, hb⟩
  exact ⟨a, h hb⟩

/-- The amalgamated codomain along `⊤` is all of `B`. -/
@[simp]
theorem amalgamatedCodomain_top : amalgamatedCodomain f (⊤ : Ideal B) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ ⟨0, trivial⟩

/-- The amalgamated codomain along `⊥` coincides with `f.range`. -/
@[simp]
theorem amalgamatedCodomain_bot : amalgamatedCodomain f (⊥ : Ideal B) = f.range := by
  ext b
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (sub_eq_zero.mp ha).symm⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, sub_eq_zero.mpr ha.symm⟩⟩

/-- Ring equivalence identifying `amalgamatedCodomain f ⊥` with `f.range`. -/
@[expose] def amalgamatedCodomainBotEquiv :
    amalgamatedCodomain f (⊥ : Ideal B) ≃+* f.range :=
  RingEquiv.subringCongr (amalgamatedCodomain_bot f)

/-- Coercion to `B` of `amalgamatedCodomainBotEquiv f x`. -/
@[simp, grind =]
theorem coe_amalgamatedCodomainBotEquiv (x : amalgamatedCodomain f (⊥ : Ideal B)) :
    (amalgamatedCodomainBotEquiv f x : B) = x :=
  rfl

/-- Coercion to `B` of `(amalgamatedCodomainBotEquiv f).symm x`. -/
@[simp, grind =]
theorem coe_amalgamatedCodomainBotEquiv_symm (x : f.range) :
    ((amalgamatedCodomainBotEquiv f).symm x : B) = x :=
  rfl

/-- For the identity homomorphism on `A`, `amalgamatedCodomain (RingHom.id A) I` is the top
subring `⊤`. -/
@[simp]
theorem amalgamatedCodomain_id (I : Ideal A) [I.IsTwoSided] :
    amalgamatedCodomain (_root_.RingHom.id A) I = ⊤ := by
  ext a
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨a, by simp⟩⟩

/-- Canonical ring isomorphism identifying `amalgamatedCodomain (RingHom.id A) I` with `A`. -/
@[expose] def amalgamatedCodomainIdEquiv (I : Ideal A) [I.IsTwoSided] :
    amalgamatedCodomain (_root_.RingHom.id A) I ≃+* A where
  toFun y := y.val
  invFun a := ⟨a, a, by simp⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional characterization of `amalgamatedCodomainIdEquiv` as the subring inclusion. -/
theorem amalgamatedCodomainIdEquiv_def (I : Ideal A) [I.IsTwoSided] :
    (amalgamatedCodomainIdEquiv I : amalgamatedCodomain (_root_.RingHom.id A) I →+* A) =
      (amalgamatedCodomain (_root_.RingHom.id A) I).subtype :=
  rfl

/-- Applying `amalgamatedCodomainIdEquiv I` returns the underlying element `(y : A)`. -/
@[simp, grind =]
theorem amalgamatedCodomainIdEquiv_apply {I : Ideal A} [I.IsTwoSided]
    (y : amalgamatedCodomain (_root_.RingHom.id A) I) :
    amalgamatedCodomainIdEquiv I y = (y : A) :=
  rfl

/-- Coercing `(amalgamatedCodomainIdEquiv I).symm a` to `A` returns `a`. -/
@[simp, grind =]
theorem amalgamatedCodomainIdEquiv_symm_apply {I : Ideal A} [I.IsTwoSided] (a : A) :
    ((amalgamatedCodomainIdEquiv I).symm a : A) = a :=
  rfl

/-- `RingHomInvPair` instance for `amalgamatedCodomainIdEquiv I` and its inverse. -/
instance instRingHomInvPairAmalgamatedCodomainIdEquiv (I : Ideal A) [I.IsTwoSided] :
    RingHomInvPair
      (amalgamatedCodomainIdEquiv I : amalgamatedCodomain (_root_.RingHom.id A) I →+* A)
      ((amalgamatedCodomainIdEquiv I).symm : A →+* amalgamatedCodomain (_root_.RingHom.id A) I) :=
  RingHomInvPair.of_ringEquiv (amalgamatedCodomainIdEquiv I)

/-- Symmetric `RingHomInvPair` instance for `(amalgamatedCodomainIdEquiv I).symm`. -/
instance instRingHomInvPairAmalgamatedCodomainIdEquivSymm (I : Ideal A) [I.IsTwoSided] :
    RingHomInvPair
      ((amalgamatedCodomainIdEquiv I).symm : A →+* amalgamatedCodomain (_root_.RingHom.id A) I)
      (amalgamatedCodomainIdEquiv I : amalgamatedCodomain (_root_.RingHom.id A) I →+* A) :=
  RingHomInvPair.symm
    (amalgamatedCodomainIdEquiv I : amalgamatedCodomain (_root_.RingHom.id A) I →+* A)
    ((amalgamatedCodomainIdEquiv I).symm : A →+* amalgamatedCodomain (_root_.RingHom.id A) I)

/-- The subring `amalgamatedCodomain f J` has characteristic `p` if and only if `B` has
characteristic `p`. -/
theorem charP_amalgamatedCodomain_iff (p : ℕ) :
    CharP (amalgamatedCodomain f J) p ↔ CharP B p :=
  SubsemiringClass.charP_iff

/-- The ring characteristic of `amalgamatedCodomain f J` equals `ringChar B`. -/
theorem ringChar_amalgamatedCodomain :
    ringChar (amalgamatedCodomain f J) = ringChar B := by
  rw [ringChar.eq_iff, charP_amalgamatedCodomain_iff]
  exact ringChar.charP B

end AmalgamatedCodomain

section AmalgamatedSubring

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (J : Ideal B) [J.IsTwoSided]

/-- The amalgamated algebra along an ideal $A \bowtie^f J$, realized as the subring of `A × B`
consisting of pairs `(a, b)` with `b - f a ∈ J`. -/
@[expose] def amalgamatedSubring : Subring (A × B) where
  carrier := {x : A × B | x.2 - f x.1 ∈ J}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x.2 + y.2) - f (x.1 + y.1) ∈ J
    rw [map_add, show x.2 + y.2 - (f x.1 + f y.1) = (x.2 - f x.1) + (y.2 - f y.1) by abel]
    exact J.add_mem hx hy
  neg_mem' := by
    intro x hx
    change -x.2 - f (-x.1) ∈ J
    rw [map_neg, show -x.2 - -f x.1 = -(x.2 - f x.1) by abel]
    exact J.neg_mem hx
  mul_mem' := by
    intro x y hx hy
    change x.2 * y.2 - f (x.1 * y.1) ∈ J
    rw [map_mul, show x.2 * y.2 - f x.1 * f y.1 = (x.2 - f x.1) * y.2 + f x.1 * (y.2 - f y.1) by
      rw [sub_mul, mul_sub]; abel]
    exact J.add_mem (J.mul_mem_right y.2 hx) (J.mul_mem_left (f x.1) hy)

/-- Carrier characterization of `PaperLib.RingHom.amalgamatedSubring`. -/
theorem amalgamatedSubring_def :
    (amalgamatedSubring f J : Set (A × B)) = {x : A × B | x.2 - f x.1 ∈ J} :=
  rfl

variable {f J} in
/-- A pair `x : A × B` lies in `amalgamatedSubring f J` if and only if `x.2 = f x.1 + j` for some
`j ∈ J`. -/
@[grind =]
theorem mem_amalgamatedSubring_iff {x : A × B} :
    x ∈ amalgamatedSubring f J ↔ ∃ j ∈ J, x.2 = f x.1 + j := by
  constructor
  · intro hx
    exact ⟨x.2 - f x.1, hx, (add_sub_cancel (f x.1) x.2).symm⟩
  · rintro ⟨j, hj, h⟩
    change x.2 - f x.1 ∈ J
    simpa [h] using hj

variable {f J} in
/-- Membership characterization of `amalgamatedSubring f J` in difference form. -/
theorem mem_amalgamatedSubring_iff_sub {x : A × B} :
    x ∈ amalgamatedSubring f J ↔ x.2 - f x.1 ∈ J :=
  Iff.rfl

/-- Constructor for elements `(a, f a + j)` of `amalgamatedSubring f J` from `a : A` and
`hj : j ∈ J`. -/
@[expose] def mkAmalgamated (a : A) {j : B} (hj : j ∈ J) : amalgamatedSubring f J :=
  ⟨(a, f a + j), by simpa [mem_amalgamatedSubring_iff_sub] using hj⟩

/-- Definitional unfolding of `PaperLib.RingHom.mkAmalgamated`. -/
theorem mkAmalgamated_def (a : A) {j : B} (hj : j ∈ J) :
    mkAmalgamated f J a hj = ⟨(a, f a + j), by simpa [mem_amalgamatedSubring_iff_sub] using hj⟩ :=
  rfl

/-- Coercing `mkAmalgamated f J a hj` to `A × B` yields `(a, f a + j)`. -/
@[simp, grind =]
theorem mkAmalgamated_coe (a : A) {j : B} (hj : j ∈ J) :
    ((mkAmalgamated f J a hj : amalgamatedSubring f J) : A × B) = (a, f a + j) :=
  rfl

/-- The first coordinate of `mkAmalgamated f J a hj` is `a`. -/
@[grind =]
theorem mkAmalgamated_fst (a : A) {j : B} (hj : j ∈ J) :
    ((mkAmalgamated f J a hj : amalgamatedSubring f J) : A × B).1 = a :=
  rfl

/-- The second coordinate of `mkAmalgamated f J a hj` is `f a + j`. -/
@[grind =]
theorem mkAmalgamated_snd (a : A) {j : B} (hj : j ∈ J) :
    ((mkAmalgamated f J a hj : amalgamatedSubring f J) : A × B).2 = f a + j :=
  rfl

/-- Constructing an amalgamated element from `0 : A` and `0 ∈ J` yields `0`. -/
@[simp, grind =]
theorem mkAmalgamated_zero : mkAmalgamated f J 0 J.zero_mem = 0 := by
  ext <;> simp

/-- Constructing an amalgamated element from `1 : A` and `0 ∈ J` yields `1`. -/
@[simp, grind =]
theorem mkAmalgamated_one : mkAmalgamated f J 1 J.zero_mem = 1 := by
  ext <;> simp

/-- Addition of `mkAmalgamated` elements adds the base elements and ideal perturbations. -/
@[simp, grind =]
theorem mkAmalgamated_add (a₁ a₂ : A) {j₁ j₂ : B} (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J) :
    mkAmalgamated f J a₁ hj₁ + mkAmalgamated f J a₂ hj₂ =
      mkAmalgamated f J (a₁ + a₂) (J.add_mem hj₁ hj₂) := by
  ext <;> simp [add_add_add_comm]

/-- For `a : A` and `j ∈ J`, `(f a + j) ^ m - f (a ^ m)` belongs to the two-sided ideal `J`. -/
theorem pow_add_sub_map_pow_mem (a : A) {j : B} (hj : j ∈ J) (m : ℕ) :
    (f a + j) ^ m - f (a ^ m) ∈ J := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, map_mul]
    have hsplit :
        (f a + j) ^ m * (f a + j) - f (a ^ m) * f a =
          ((f a + j) ^ m - f (a ^ m)) * (f a + j) + f (a ^ m) * j := by
      rw [sub_mul, mul_add, mul_add]
      abel
    rw [hsplit]
    exact J.add_mem (J.mul_mem_right (f a + j) ih) (J.mul_mem_left (f (a ^ m)) hj)

/-- Powers of `mkAmalgamated f J a hj` act coordinatewise as `(a ^ m, (f a + j) ^ m)`. -/
@[simp, grind =]
theorem mkAmalgamated_pow (a : A) {j : B} (hj : j ∈ J) (m : ℕ) :
    (mkAmalgamated f J a hj) ^ m =
      ⟨(a ^ m, (f a + j) ^ m), pow_add_sub_map_pow_mem f J a hj m⟩ := by
  ext <;> simp

/-- `mkAmalgamated f J a hj` equals `0` if and only if both `a = 0` and `j = 0`. -/
@[simp, grind =]
theorem mkAmalgamated_eq_zero_iff (a : A) {j : B} (hj : j ∈ J) :
    mkAmalgamated f J a hj = 0 ↔ a = 0 ∧ j = 0 := by
  constructor
  · intro h
    have h1 : a = 0 := congrArg (fun x : amalgamatedSubring f J ↦ (x : A × B).1) h
    have h2 : f a + j = 0 := congrArg (fun x : amalgamatedSubring f J ↦ (x : A × B).2) h
    rw [h1, map_zero, zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact mkAmalgamated_zero f J

/-- Every element of `amalgamatedSubring f J` has the form `mkAmalgamated f J a hj`. -/
theorem exists_mkAmalgamated_eq (x : amalgamatedSubring f J) :
    ∃ (a : A) (j : B) (hj : j ∈ J), mkAmalgamated f J a hj = x :=
  ⟨(x : A × B).1, (x : A × B).2 - f (x : A × B).1, x.property,
    Subtype.ext (Prod.ext rfl (add_sub_cancel (f (x : A × B).1) (x : A × B).2))⟩

/-- Monotonicity of `amalgamatedSubring f` in the two-sided ideal `J`. -/
theorem amalgamatedSubring_mono {J₁ J₂ : Ideal B} [J₁.IsTwoSided] [J₂.IsTwoSided]
    (h : J₁ ≤ J₂) :
    amalgamatedSubring f J₁ ≤ amalgamatedSubring f J₂ :=
  fun _ hx ↦ h hx

/-- Amalgamation along the improper ideal `⊤` equals `⊤ : Subring (A × B)`. -/
@[simp]
theorem amalgamatedSubring_top : amalgamatedSubring f (⊤ : Ideal B) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ trivial

/-- Ring equivalence identifying `amalgamatedSubring f ⊤` with `A × B`. -/
@[expose] def amalgamatedSubringTopEquiv :
    amalgamatedSubring f (⊤ : Ideal B) ≃+* A × B where
  toFun x := x.val
  invFun p := ⟨p, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Evaluating `amalgamatedSubringTopEquiv f x` returns `x.val`. -/
@[simp, grind =]
theorem amalgamatedSubringTopEquiv_apply (x : amalgamatedSubring f (⊤ : Ideal B)) :
    amalgamatedSubringTopEquiv f x = x.val :=
  rfl

/-- Coercing `(amalgamatedSubringTopEquiv f).symm p` to `A × B` returns `p`. -/
@[simp, grind =]
theorem coe_amalgamatedSubringTopEquiv_symm (p : A × B) :
    ((amalgamatedSubringTopEquiv f).symm p : A × B) = p :=
  rfl

end AmalgamatedSubring

section StructuralMaps

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (J : Ideal B) [J.IsTwoSided]

/-- The first projection `amalgamatedSubring f J →+* A` mapping `(a, b)` to `a`. -/
@[expose] def amalgamatedFst : amalgamatedSubring f J →+* A :=
  (_root_.RingHom.fst A B).comp (amalgamatedSubring f J).subtype

/-- Definitional unfolding of `PaperLib.RingHom.amalgamatedFst`. -/
theorem amalgamatedFst_def :
    amalgamatedFst f J = (_root_.RingHom.fst A B).comp (amalgamatedSubring f J).subtype :=
  rfl

/-- Applying `amalgamatedFst f J` to `x` extracts the first coordinate `(x : A × B).1`. -/
@[simp, grind =]
theorem amalgamatedFst_apply (x : amalgamatedSubring f J) :
    amalgamatedFst f J x = (x : A × B).1 :=
  rfl

/-- `amalgamatedFst f J` evaluates to `a` on `mkAmalgamated f J a hj`. -/
@[grind =]
theorem amalgamatedFst_mkAmalgamated (a : A) {j : B} (hj : j ∈ J) :
    amalgamatedFst f J (mkAmalgamated f J a hj) = a :=
  rfl

/-- The diagonal ring homomorphism `A →+* amalgamatedSubring f J` sending `a ↦ (a, f a)`. -/
@[expose] def amalgamatedDiag : A →+* amalgamatedSubring f J :=
  (_root_.RingHom.prod (_root_.RingHom.id A) f).codRestrict (amalgamatedSubring f J)
    (fun a ↦ by simp [mem_amalgamatedSubring_iff_sub])

/-- Definitional unfolding of `PaperLib.RingHom.amalgamatedDiag`. -/
theorem amalgamatedDiag_def :
    amalgamatedDiag f J =
      (_root_.RingHom.prod (_root_.RingHom.id A) f).codRestrict (amalgamatedSubring f J)
        (fun a ↦ by simp [mem_amalgamatedSubring_iff_sub]) :=
  rfl

/-- Coercing `amalgamatedDiag f J a` to `A × B` yields `(a, f a)`. -/
@[simp, grind =]
theorem coe_amalgamatedDiag (a : A) :
    ((amalgamatedDiag f J a : amalgamatedSubring f J) : A × B) = (a, f a) :=
  rfl

/-- Expressing `amalgamatedDiag f J a` via `mkAmalgamated` with perturbation `0`. -/
theorem amalgamatedDiag_eq_mkAmalgamated (a : A) :
    amalgamatedDiag f J a = mkAmalgamated f J a J.zero_mem := by
  ext <;> simp

/-- `amalgamatedDiag f J` is a right inverse section to `amalgamatedFst f J` on `RingHom`s. -/
@[simp, grind =]
theorem amalgamatedFst_comp_amalgamatedDiag :
    (amalgamatedFst f J).comp (amalgamatedDiag f J) = _root_.RingHom.id A :=
  rfl

/-- `amalgamatedFst f J (amalgamatedDiag f J a) = a` for every `a : A`. -/
@[grind =]
theorem amalgamatedFst_amalgamatedDiag (a : A) :
    amalgamatedFst f J (amalgamatedDiag f J a) = a :=
  rfl

/-- `amalgamatedDiag f J` is a right inverse to `amalgamatedFst f J`. -/
theorem amalgamatedFst_rightInverse :
    Function.RightInverse (amalgamatedDiag f J) (amalgamatedFst f J) :=
  amalgamatedFst_amalgamatedDiag f J

/-- The first projection `amalgamatedFst f J : amalgamatedSubring f J →+* A` is surjective. -/
theorem amalgamatedFst_surjective : Function.Surjective (amalgamatedFst f J) :=
  (amalgamatedFst_rightInverse f J).surjective

/-- The diagonal embedding `amalgamatedDiag f J : A →+* amalgamatedSubring f J` is injective. -/
theorem amalgamatedDiag_injective : Function.Injective (amalgamatedDiag f J) :=
  (amalgamatedFst_rightInverse f J).injective

/-- The second projection `amalgamatedSubring f J →+* amalgamatedCodomain f J` mapping `(a, b)` to
`b ∈ f(A) + J`. -/
@[expose] def amalgamatedSnd : amalgamatedSubring f J →+* amalgamatedCodomain f J :=
  ((_root_.RingHom.snd A B).comp (amalgamatedSubring f J).subtype).codRestrict
    (amalgamatedCodomain f J) fun x ↦
      mem_amalgamatedCodomain_iff_sub.mpr ⟨(x : A × B).1, x.property⟩

/-- Definitional unfolding of `PaperLib.RingHom.amalgamatedSnd`. -/
theorem amalgamatedSnd_def :
    amalgamatedSnd f J =
      ((_root_.RingHom.snd A B).comp (amalgamatedSubring f J).subtype).codRestrict
        (amalgamatedCodomain f J) fun x ↦
          mem_amalgamatedCodomain_iff_sub.mpr ⟨(x : A × B).1, x.property⟩ :=
  rfl

/-- Coercing `amalgamatedSnd f J x` to `B` yields `(x : A × B).2`. -/
@[simp, grind =]
theorem coe_amalgamatedSnd (x : amalgamatedSubring f J) :
    (amalgamatedSnd f J x : B) = (x : A × B).2 :=
  rfl

/-- Coercing `amalgamatedSnd f J (mkAmalgamated f J a hj)` to `B` yields `f a + j`. -/
@[grind =]
theorem coe_amalgamatedSnd_mkAmalgamated (a : A) {j : B} (hj : j ∈ J) :
    (amalgamatedSnd f J (mkAmalgamated f J a hj) : B) = f a + j :=
  rfl

/-- Composing `amalgamatedSnd f J` with `amalgamatedDiag f J` gives
`amalgamatedCodomainRestrict f J`. -/
@[simp, grind =]
theorem amalgamatedSnd_comp_amalgamatedDiag :
    (amalgamatedSnd f J).comp (amalgamatedDiag f J) = amalgamatedCodomainRestrict f J :=
  rfl

/-- The second projection `amalgamatedSnd f J : amalgamatedSubring f J →+* amalgamatedCodomain f J`
is surjective. -/
theorem amalgamatedSnd_surjective : Function.Surjective (amalgamatedSnd f J) := by
  rintro ⟨b, a, hb⟩
  exact ⟨⟨(a, b), hb⟩, Subtype.ext rfl⟩

/-- `RingHomSurjective` instance for `PaperLib.RingHom.amalgamatedFst f J`. -/
instance instRingHomSurjectiveAmalgamatedFst :
    RingHomSurjective (amalgamatedFst f J) :=
  ⟨amalgamatedFst_surjective f J⟩

/-- `RingHomSurjective` instance for `PaperLib.RingHom.amalgamatedSnd f J`. -/
instance instRingHomSurjectiveAmalgamatedSnd :
    RingHomSurjective (amalgamatedSnd f J) :=
  ⟨amalgamatedSnd_surjective f J⟩

/-- Coordinate characterization of membership in `_root_.RingHom.ker (amalgamatedFst f J)`. -/
theorem mem_ker_amalgamatedFst_iff {x : amalgamatedSubring f J} :
    x ∈ _root_.RingHom.ker (amalgamatedFst f J) ↔ (x : A × B).1 = 0 ∧ (x : A × B).2 ∈ J := by
  rw [_root_.RingHom.mem_ker, amalgamatedFst_apply]
  refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
  have hmem : (x : A × B).2 - f (x : A × B).1 ∈ J := x.property
  rwa [hx, map_zero, sub_zero] at hmem

/-- Coordinate characterization of membership in `_root_.RingHom.ker (amalgamatedSnd f J)`. -/
theorem mem_ker_amalgamatedSnd_iff {x : amalgamatedSubring f J} :
    x ∈ _root_.RingHom.ker (amalgamatedSnd f J) ↔
      (x : A × B).1 ∈ J.comap f ∧ (x : A × B).2 = 0 := by
  rw [_root_.RingHom.mem_ker, Subtype.ext_iff, coe_amalgamatedSnd, ZeroMemClass.coe_zero,
    Ideal.mem_comap]
  refine ⟨fun hx ↦ ⟨?_, hx⟩, fun hx ↦ hx.2⟩
  have hmem : (x : A × B).2 - f (x : A × B).1 ∈ J := x.property
  rw [hx, zero_sub] at hmem
  exact J.neg_mem_iff.mp hmem

/-- The second projection `amalgamatedSnd f J` is injective if and only if `J.comap f = ⊥`. -/
theorem amalgamatedSnd_injective_iff :
    Function.Injective (amalgamatedSnd f J) ↔ J.comap f = ⊥ := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj
    refine le_bot_iff.mp fun a ha ↦ ?_
    rw [Ideal.mem_comap] at ha
    have hmem : (a, (0 : B)) ∈ amalgamatedSubring f J := by
      rw [mem_amalgamatedSubring_iff_sub]
      change (0 : B) - f a ∈ J
      rw [zero_sub]
      exact J.neg_mem ha
    have hx : (⟨(a, 0), hmem⟩ : amalgamatedSubring f J) = 0 :=
      hinj _ (Subtype.ext rfl)
    exact congrArg (fun z : amalgamatedSubring f J ↦ (z : A × B).1) hx
  · intro hbot x hx
    have hx' : x ∈ _root_.RingHom.ker (amalgamatedSnd f J) := hx
    rw [mem_ker_amalgamatedSnd_iff, hbot, Ideal.mem_bot] at hx'
    exact Subtype.ext (Prod.ext hx'.1 hx'.2)

/-- When `J.comap f = ⊥`, `amalgamatedSnd f J` induces a ring isomorphism
`amalgamatedSubring f J ≃+* amalgamatedCodomain f J`. -/
@[expose] noncomputable def amalgamatedSubringOfComapEqBotEquiv {f : A →+* B} {J : Ideal B}
    [J.IsTwoSided] (h : J.comap f = ⊥) :
    amalgamatedSubring f J ≃+* amalgamatedCodomain f J :=
  RingEquiv.ofBijective (amalgamatedSnd f J)
    ⟨(amalgamatedSnd_injective_iff f J).mpr h, amalgamatedSnd_surjective f J⟩

/-- Evaluating `amalgamatedSubringOfComapEqBotEquiv h` equals `amalgamatedSnd f J`. -/
@[simp, grind =]
theorem amalgamatedSubringOfComapEqBotEquiv_apply {f : A →+* B} {J : Ideal B} [J.IsTwoSided]
    (h : J.comap f = ⊥) (x : amalgamatedSubring f J) :
    amalgamatedSubringOfComapEqBotEquiv h x = amalgamatedSnd f J x :=
  rfl

/-- The second coordinate of `(amalgamatedSubringOfComapEqBotEquiv h).symm y` is `y`. -/
@[simp, grind =]
theorem amalgamatedSubringOfComapEqBotEquiv_symm_snd {f : A →+* B} {J : Ideal B} [J.IsTwoSided]
    (h : J.comap f = ⊥) (y : amalgamatedCodomain f J) :
    ((amalgamatedSubringOfComapEqBotEquiv h).symm y : A × B).2 = y := by
  have hy := (amalgamatedSubringOfComapEqBotEquiv h).apply_symm_apply y
  rw [amalgamatedSubringOfComapEqBotEquiv_apply] at hy
  exact congrArg Subtype.val hy

/-- Applying `(amalgamatedSubringOfComapEqBotEquiv h).symm` to `amalgamatedSnd f J x` returns
`x`. -/
@[simp]
theorem amalgamatedSubringOfComapEqBotEquiv_symm_apply {f : A →+* B} {J : Ideal B} [J.IsTwoSided]
    (h : J.comap f = ⊥) (x : amalgamatedSubring f J) :
    (amalgamatedSubringOfComapEqBotEquiv h).symm (amalgamatedSnd f J x) = x :=
  (amalgamatedSubringOfComapEqBotEquiv h).symm_apply_apply x

/-- Ring equivalence identifying `amalgamatedSubring f ⊥` with `A`. -/
@[expose] def amalgamatedSubringBotEquiv : amalgamatedSubring f (⊥ : Ideal B) ≃+* A where
  toFun := amalgamatedFst f (⊥ : Ideal B)
  invFun := amalgamatedDiag f (⊥ : Ideal B)
  left_inv x := Subtype.ext (Prod.ext rfl (by
    have hx : (x : A × B).2 - f (x : A × B).1 = 0 := Ideal.mem_bot.mp x.property
    exact (sub_eq_zero.mp hx).symm))
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Evaluating `amalgamatedSubringBotEquiv f x` returns `(x : A × B).1`. -/
@[simp, grind =]
theorem amalgamatedSubringBotEquiv_apply (x : amalgamatedSubring f (⊥ : Ideal B)) :
    amalgamatedSubringBotEquiv f x = (x : A × B).1 :=
  rfl

/-- Evaluating `(amalgamatedSubringBotEquiv f).symm a` returns `amalgamatedDiag f ⊥ a`. -/
@[simp, grind =]
theorem amalgamatedSubringBotEquiv_symm_apply (a : A) :
    (amalgamatedSubringBotEquiv f).symm a = amalgamatedDiag f (⊥ : Ideal B) a :=
  rfl

/-- Whenever `A` is nontrivial, the amalgamated algebra `amalgamatedSubring f J` is nontrivial. -/
instance instNontrivialAmalgamatedSubring [Nontrivial A] :
    Nontrivial (amalgamatedSubring f J) :=
  (amalgamatedFst_surjective f J).nontrivial

/-- The amalgamated subring `amalgamatedSubring f J` has characteristic `p` if and only if `A` has
characteristic `p`. -/
theorem charP_amalgamatedSubring_iff (p : ℕ) :
    CharP (amalgamatedSubring f J) p ↔ CharP A p := by
  refine ⟨fun h ↦ ((amalgamatedDiag f J).charP_iff (amalgamatedDiag_injective f J) p).mpr h,
    fun _ ↦ (charP_iff _ _).mpr fun n ↦ ?_⟩
  rw [← map_natCast (amalgamatedDiag f J), ← map_zero (amalgamatedDiag f J),
    (amalgamatedDiag_injective f J).eq_iff, CharP.cast_eq_zero_iff A p]

/-- The ring characteristic of `amalgamatedSubring f J` equals `ringChar A`. -/
theorem ringChar_amalgamatedSubring :
    ringChar (amalgamatedSubring f J) = ringChar A := by
  rw [ringChar.eq_iff, charP_amalgamatedSubring_iff]
  exact ringChar.charP A

end StructuralMaps

end RingHom

namespace Ideal

variable {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]

/-- D'Anna–Fontana's amalgamated duplication $A \bowtie I$ of a ring `A` along a two-sided ideal
`I : Ideal A`, defined as `PaperLib.RingHom.amalgamatedSubring (RingHom.id A) I`. -/
@[expose] def amalgamatedDuplication : Subring (A × A) :=
  PaperLib.RingHom.amalgamatedSubring (_root_.RingHom.id A) I

/-- Definitional unfolding of `PaperLib.Ideal.amalgamatedDuplication`. -/
theorem amalgamatedDuplication_def :
    amalgamatedDuplication I = PaperLib.RingHom.amalgamatedSubring (_root_.RingHom.id A) I :=
  rfl

variable {I} in
/-- A pair `x : A × A` belongs to `amalgamatedDuplication I` if and only if `x.2 = x.1 + i` for
some `i ∈ I`. -/
@[grind =]
theorem mem_amalgamatedDuplication_iff {x : A × A} :
    x ∈ amalgamatedDuplication I ↔ ∃ i ∈ I, x.2 = x.1 + i :=
  PaperLib.RingHom.mem_amalgamatedSubring_iff

end Ideal

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt
open PaperLib.TrivSqZeroExt (mem_kerIdeal_iff inr_mem_kerIdeal)

section AmalgamatedEquiv

variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsCentralScalar A M]

/-- Canonical ring isomorphism identifying the Nagata idealization `TrivSqZeroExt A M` ($A \oplus
M$) with the amalgamated algebra
`PaperLib.RingHom.amalgamatedSubring (TrivSqZeroExt.inlHom A M) (TrivSqZeroExt.kerIdeal A M)`,
sending `x` to `(x.fst, x)` and `(a, x)` back to `x`. -/
@[expose] def amalgamatedRingEquiv :
    _root_.TrivSqZeroExt A M ≃+*
      PaperLib.RingHom.amalgamatedSubring (inlHom A M) (kerIdeal A M) where
  toFun x := ⟨(x.fst, x), by
    rw [PaperLib.RingHom.mem_amalgamatedSubring_iff_sub]; simp [mem_kerIdeal_iff]⟩
  invFun y := (y : A × _root_.TrivSqZeroExt A M).2
  left_inv _ := rfl
  right_inv y := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    have hy :
        (y : A × _root_.TrivSqZeroExt A M).2 - inl (y : A × _root_.TrivSqZeroExt A M).1 ∈
          kerIdeal A M :=
      y.property
    rw [mem_kerIdeal_iff, fst_sub, fst_inl, sub_eq_zero] at hy
    exact hy
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Definitional unfolding of `PaperLib.TrivSqZeroExt.amalgamatedRingEquiv`. -/
theorem amalgamatedRingEquiv_def :
    amalgamatedRingEquiv A M =
      { toFun := fun x ↦
          ⟨(x.fst, x), by
            rw [PaperLib.RingHom.mem_amalgamatedSubring_iff_sub]; simp [mem_kerIdeal_iff]⟩
        invFun := fun y ↦ (y : A × _root_.TrivSqZeroExt A M).2
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by
          refine Subtype.ext (Prod.ext ?_ rfl)
          have hy :
              (y : A × _root_.TrivSqZeroExt A M).2 - inl (y : A × _root_.TrivSqZeroExt A M).1 ∈
                kerIdeal A M :=
            y.property
          rw [mem_kerIdeal_iff, fst_sub, fst_inl, sub_eq_zero] at hy
          exact hy
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl } :=
  rfl

variable {A M}

/-- Coercing `amalgamatedRingEquiv A M x` to `A × TrivSqZeroExt A M` yields `(x.fst, x)`. -/
@[simp, grind =]
theorem amalgamatedRingEquiv_apply (x : _root_.TrivSqZeroExt A M) :
    (amalgamatedRingEquiv A M x : A × _root_.TrivSqZeroExt A M) = (x.fst, x) :=
  rfl

/-- The inverse of `amalgamatedRingEquiv A M` sends `y` to `(y : A × TrivSqZeroExt A M).2`. -/
@[simp, grind =]
theorem amalgamatedRingEquiv_symm_apply
    (y : PaperLib.RingHom.amalgamatedSubring (inlHom A M) (kerIdeal A M)) :
    (amalgamatedRingEquiv A M).symm y = (y : A × _root_.TrivSqZeroExt A M).2 :=
  rfl

/-- Composing `amalgamatedRingEquiv A M` with `PaperLib.RingHom.amalgamatedFst` extracts
`x.fst`. -/
@[grind =]
theorem amalgamatedFst_amalgamatedRingEquiv (x : _root_.TrivSqZeroExt A M) :
    PaperLib.RingHom.amalgamatedFst (inlHom A M) (kerIdeal A M) (amalgamatedRingEquiv A M x) =
      x.fst :=
  rfl

/-- `amalgamatedRingEquiv A M` sends `inl a` to `PaperLib.RingHom.amalgamatedDiag`. -/
@[simp, grind =]
theorem amalgamatedRingEquiv_inl (a : A) :
    amalgamatedRingEquiv A M (inl a) =
      PaperLib.RingHom.amalgamatedDiag (inlHom A M) (kerIdeal A M) a := by
  ext <;> simp

/-- `amalgamatedRingEquiv A M` sends `inr m` to `mkAmalgamated 0 (inr_mem_kerIdeal m)`. -/
@[simp, grind =]
theorem amalgamatedRingEquiv_inr (m : M) :
    amalgamatedRingEquiv A M (inr m) =
      PaperLib.RingHom.mkAmalgamated (inlHom A M) (kerIdeal A M) 0 (inr_mem_kerIdeal m) := by
  ext <;> simp

end AmalgamatedEquiv

end TrivSqZeroExt

end PaperLib
