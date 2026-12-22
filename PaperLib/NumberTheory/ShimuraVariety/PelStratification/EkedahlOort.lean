module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Ekedahl–Oort Weyl Representatives, Oort Final Sequences, and Stratum Dimensions

This module develops the group-theoretic Coxeter combinatorics of Ekedahl–Oort Weyl
representatives and the Siegel modular combinatorics of Oort's elementary and symplectic final
sequences:

* **Left minimal Weyl representatives `{}^J W` (`namespace PaperLib.CoxeterSystem`)**: building
  directly on `CoxeterSystem.IsMinimalCosetRep` and `CoxeterSystem.minimalCosetRep` from
  `TauCeti.GroupTheory.Coxeter.Parabolic`, we define `PaperLib.CoxeterSystem.IsLeftMinimalCosetRep`
  and the canonical right-coset projection `PaperLib.CoxeterSystem.leftMinimalCosetRep`, prove
  unique factorization `w = u * v` (`u ∈ cs.parabolic J`, `v ∈ {}^J W`) with length additivity,
  construct the length- and Bruhat-order-preserving inversion bijection
  `PaperLib.CoxeterSystem.leftMinimalCosetRepEquiv :
  {w // IsLeftMinimalCosetRep cs J w} ≃ {u // cs.IsMinimalCosetRep J u}` together with the
  right-coset quotient bijection `PaperLib.CoxeterSystem.leftMinimalCosetRepEquivQuotient`,
  establish Bruhat extrema (`1` and `leftMinimalCosetRep cs J w₀`), and give concrete type-$A_3$
  unitary `(2, 2)` Grassmannian non-vacuity witnesses on `TauCeti.permCoxeterSystem 4`.
* **Oort elementary and symplectic final sequences (`namespace PaperLib.EkedahlOort`)**: on
  canonical functions `φ : Fin (g + 1) → ℕ`, we define `PaperLib.EkedahlOort.IsElementarySeq`,
  construct the binary step encoding `PaperLib.EkedahlOort.elementarySeqEquivBool :
  {φ // IsElementarySeq φ} ≃ (Fin g → Bool)` and deduce cardinality `2 ^ g` (`Nat.card` and
  `Set.ncard`), define the canonical symplectic final extension
  `PaperLib.EkedahlOort.finalExtension` and prove its elementary step property and symplectic
  complementarity `finalExtension φ i.rev + i.val = finalExtension φ i + g`, and establish exact
  formulas, bounds, and extremal characterizations for `PaperLib.EkedahlOort.siegelDim`,
  `PaperLib.EkedahlOort.pRank`, and `PaperLib.EkedahlOort.aNumber` on
  `PaperLib.EkedahlOort.superspecialSeq` and `PaperLib.EkedahlOort.ordinarySeq`, together with
  genus-$2$ non-vacuity witnesses.

## Main declarations

- `PaperLib.CoxeterSystem.IsLeftMinimalCosetRep`, `PaperLib.CoxeterSystem.leftMinimalCosetRep`,
  `PaperLib.CoxeterSystem.leftMinimalCosetRepEquiv`,
  `PaperLib.CoxeterSystem.leftMinimalCosetRepEquivQuotient`
- `PaperLib.CoxeterSystem.length_eq_add_length_leftMinimalCosetRep`,
  `PaperLib.CoxeterSystem.IsLongest.bruhatLE_leftMinimalCosetRep`
- `PaperLib.EkedahlOort.IsElementarySeq`, `PaperLib.EkedahlOort.stepIndicator`,
  `PaperLib.EkedahlOort.elementarySeqOfBool`, `PaperLib.EkedahlOort.elementarySeqEquivBool`
- `PaperLib.EkedahlOort.finalExtension`, `PaperLib.EkedahlOort.finalExtension_rev_add`,
  `PaperLib.EkedahlOort.IsElementarySeq.finalExtension`
- `PaperLib.EkedahlOort.siegelDim`, `PaperLib.EkedahlOort.pRank`,
  `PaperLib.EkedahlOort.aNumber`, `PaperLib.EkedahlOort.superspecialSeq`,
  `PaperLib.EkedahlOort.ordinarySeq`
- `PaperLib.EkedahlOort.siegelDim_eq_sum_sub_mul_step`, `PaperLib.EkedahlOort.siegelDim_le`,
  `PaperLib.EkedahlOort.pRank_add_aNumber_le`, `PaperLib.EkedahlOort.pRank_eq_iff_eq_ordinarySeq`,
  `PaperLib.EkedahlOort.aNumber_eq_iff_eq_superspecialSeq`
-/

public section

/-! ### 1. Left minimal Weyl representatives `{}^J W` on Coxeter systems -/

namespace PaperLib.CoxeterSystem

section Basic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An element `w : W` is a **`J`-reduced left minimal coset representative** (belonging to
`{}^J W`, the Moonen–Wedhorn index set of Ekedahl–Oort Weyl representatives for a Levi subset
`J ⊆ B`) when `w` has no left descent in `J`, i.e., `ℓ (s_j w) > ℓ w` for every `j ∈ J`. -/
@[expose]
def IsLeftMinimalCosetRep (J : Set B) (w : W) : Prop :=
  ∀ j ∈ J, ¬ cs.IsLeftDescent w j

/-- Propositional unfolding of `PaperLib.CoxeterSystem.IsLeftMinimalCosetRep`. -/
theorem isLeftMinimalCosetRep_def (J : Set B) (w : W) :
    IsLeftMinimalCosetRep cs J w = ∀ j ∈ J, ¬ cs.IsLeftDescent w j := rfl

/-- Characterization of `PaperLib.CoxeterSystem.IsLeftMinimalCosetRep` by absence of left
descents in `J`. -/
@[grind =]
theorem isLeftMinimalCosetRep_iff {J : Set B} {w : W} :
    IsLeftMinimalCosetRep cs J w ↔ ∀ j ∈ J, ¬ cs.IsLeftDescent w j := Iff.rfl

/-- Group inversion exchanges left minimal coset representatives `{}^J W` and right-descent-free
minimal left-coset representatives `W^J`: `w ∈ {}^J W` if and only if `w⁻¹ ∈ W^J`. -/
theorem isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep {J : Set B} {w : W} :
    IsLeftMinimalCosetRep cs J w ↔ cs.IsMinimalCosetRep J w⁻¹ := by
  simp only [isLeftMinimalCosetRep_iff, _root_.CoxeterSystem.isMinimalCosetRep_iff,
    _root_.CoxeterSystem.isRightDescent_inv_iff]

/-- An element is a minimal left-coset representative in `W^J` if and only if its inverse lies in
`{}^J W`. -/
theorem isMinimalCosetRep_iff_inv_isLeftMinimalCosetRep {J : Set B} {u : W} :
    cs.IsMinimalCosetRep J u ↔ IsLeftMinimalCosetRep cs J u⁻¹ := by
  rw [isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep, inv_inv]

/-- Equivalently, `w ∈ {}^J W` if and only if `w` has minimal Coxeter length in its right coset
`W_J w`. -/
theorem isLeftMinimalCosetRep_iff_forall_length_le {J : Set B} {w : W} :
    IsLeftMinimalCosetRep cs J w ↔ ∀ u ∈ cs.parabolic J, cs.length w ≤ cs.length (u * w) := by
  refine ⟨fun hw u hu ↦ ?_, fun h ↦ (isLeftMinimalCosetRep_iff cs).mpr fun j hj hd ↦ ?_⟩
  · rw [cs.length_mul_of_forall_not_isLeftDescent hu hw]
    exact Nat.le_add_left _ _
  · exact (h _ (cs.simple_mem_parabolic hj)).not_gt (cs.isLeftDescent_iff.mp hd ▸ lt_add_one _)

/-- The identity element `1 : W` belongs to `{}^J W` for every `J ⊆ B`. -/
theorem isLeftMinimalCosetRep_one (J : Set B) : IsLeftMinimalCosetRep cs J 1 :=
  fun j _ ↦ cs.not_isLeftDescent_one j

/-- Lengths add when multiplying a parabolic element `u ∈ W_J` on the left of a representative
`v ∈ {}^J W`. -/
theorem IsLeftMinimalCosetRep.length_parabolic_mul {cs : CoxeterSystem M W} {J : Set B}
    {u v : W} (hu : u ∈ cs.parabolic J) (hv : IsLeftMinimalCosetRep cs J v) :
    cs.length (u * v) = cs.length u + cs.length v :=
  cs.length_mul_of_forall_not_isLeftDescent hu hv

/-- Left minimal coset representatives are unique in each right coset `W_J w`: if `u, v ∈ {}^J W`
satisfy `v * u⁻¹ ∈ W_J`, then `u = v`. -/
theorem IsLeftMinimalCosetRep.eq_of_mul_inv_mem {cs : CoxeterSystem M W} {J : Set B} {u v : W}
    (hu : IsLeftMinimalCosetRep cs J u) (hv : IsLeftMinimalCosetRep cs J v)
    (h : v * u⁻¹ ∈ cs.parabolic J) : u = v := by
  have hu' := (isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep cs).mp hu
  have hv' := (isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep cs).mp hv
  have hmem : (u⁻¹)⁻¹ * v⁻¹ ∈ cs.parabolic J := by
    simpa [mul_inv_rev] using inv_mem h
  exact inv_injective (hu'.eq_of_inv_mul_mem cs hv' hmem)

/-- The **canonical left minimal coset representative** `π^J_left(w) = (π^J(w⁻¹))⁻¹ ∈ {}^J W` of
the right coset `W_J w`, dual by group inversion to `CoxeterSystem.minimalCosetRep`. -/
@[expose]
noncomputable def leftMinimalCosetRep (J : Set B) (w : W) : W :=
  (cs.minimalCosetRep J w⁻¹)⁻¹

/-- Definitional unfolding of `PaperLib.CoxeterSystem.leftMinimalCosetRep`. -/
theorem leftMinimalCosetRep_def (J : Set B) (w : W) :
    leftMinimalCosetRep cs J w = (cs.minimalCosetRep J w⁻¹)⁻¹ := rfl

/-- Inverting `leftMinimalCosetRep cs J w` recovers `cs.minimalCosetRep J w⁻¹`. -/
@[simp]
theorem inv_leftMinimalCosetRep (J : Set B) (w : W) :
    (leftMinimalCosetRep cs J w)⁻¹ = cs.minimalCosetRep J w⁻¹ := inv_inv _

/-- The canonical projection `leftMinimalCosetRep cs J w` belongs to `{}^J W`. -/
theorem isLeftMinimalCosetRep_leftMinimalCosetRep (J : Set B) (w : W) :
    IsLeftMinimalCosetRep cs J (leftMinimalCosetRep cs J w) := by
  rw [isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep, inv_leftMinimalCosetRep]
  exact cs.isMinimalCosetRep_minimalCosetRep J w⁻¹

/-- The quotient factor `w * (leftMinimalCosetRep cs J w)⁻¹` lies in the standard parabolic
subgroup `cs.parabolic J`, so `w` and `leftMinimalCosetRep cs J w` represent the same right coset
`W_J w`. -/
theorem mul_inv_leftMinimalCosetRep_mem (J : Set B) (w : W) :
    w * (leftMinimalCosetRep cs J w)⁻¹ ∈ cs.parabolic J := by
  simpa [leftMinimalCosetRep] using cs.inv_mul_minimalCosetRep_mem J w⁻¹

/-- **Uniqueness characterization of `leftMinimalCosetRep`.** An element `v : W` equals
`leftMinimalCosetRep cs J w` if and only if `v ∈ {}^J W` and `w * v⁻¹ ∈ W_J`. -/
theorem eq_leftMinimalCosetRep_iff {J : Set B} {v w : W} :
    v = leftMinimalCosetRep cs J w ↔
      IsLeftMinimalCosetRep cs J v ∧ w * v⁻¹ ∈ cs.parabolic J := by
  constructor
  · rintro rfl
    exact ⟨isLeftMinimalCosetRep_leftMinimalCosetRep cs J w,
      mul_inv_leftMinimalCosetRep_mem cs J w⟩
  · rintro ⟨hv, hw⟩
    have hv' : cs.IsMinimalCosetRep J v⁻¹ :=
      (isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep cs).mp hv
    have hw' : (w⁻¹)⁻¹ * v⁻¹ ∈ cs.parabolic J := by simpa using hw
    have heq := (cs.eq_minimalCosetRep_iff).mpr ⟨hv', hw'⟩
    exact inv_injective (by simpa [leftMinimalCosetRep_def] using heq)

/-- A left minimal coset representative is fixed by `leftMinimalCosetRep cs J`. -/
theorem IsLeftMinimalCosetRep.leftMinimalCosetRep_eq {cs : CoxeterSystem M W} {J : Set B} {v : W}
    (hv : IsLeftMinimalCosetRep cs J v) :
    leftMinimalCosetRep cs J v = v :=
  ((eq_leftMinimalCosetRep_iff cs).mpr ⟨hv, by simp⟩).symm

/-- An element `w : W` is fixed by `leftMinimalCosetRep cs J` if and only if it lies in `{}^J W`.
-/
@[simp]
theorem leftMinimalCosetRep_eq_self_iff {J : Set B} {w : W} :
    leftMinimalCosetRep cs J w = w ↔ IsLeftMinimalCosetRep cs J w :=
  ⟨fun h ↦ h ▸ isLeftMinimalCosetRep_leftMinimalCosetRep cs J w,
    fun h ↦ h.leftMinimalCosetRep_eq⟩

/-- Projection to `{}^J W` is idempotent. -/
@[simp]
theorem leftMinimalCosetRep_idem (J : Set B) (w : W) :
    leftMinimalCosetRep cs J (leftMinimalCosetRep cs J w) = leftMinimalCosetRep cs J w :=
  (isLeftMinimalCosetRep_leftMinimalCosetRep cs J w).leftMinimalCosetRep_eq

/-- The canonical left minimal coset representative of the identity `1` is `1`. -/
@[simp]
theorem leftMinimalCosetRep_one (J : Set B) :
    leftMinimalCosetRep cs J 1 = 1 :=
  (isLeftMinimalCosetRep_one cs J).leftMinimalCosetRep_eq

/-- Two elements have the same left minimal coset representative if and only if they lie in the
same right coset of `cs.parabolic J`. -/
theorem leftMinimalCosetRep_eq_leftMinimalCosetRep_iff {J : Set B} {v w : W} :
    leftMinimalCosetRep cs J v = leftMinimalCosetRep cs J w ↔
      w * v⁻¹ ∈ cs.parabolic J := by
  rw [leftMinimalCosetRep_def, leftMinimalCosetRep_def, inv_inj,
    cs.minimalCosetRep_eq_minimalCosetRep_iff, inv_inv]
  exact ⟨fun h ↦ by simpa using inv_mem h, fun h ↦ by simpa using inv_mem h⟩

/-- Left-multiplying by a parabolic element `p ∈ W_J` does not change the left minimal coset
representative. -/
@[simp]
theorem leftMinimalCosetRep_parabolic_mul {J : Set B} {p : W} (hp : p ∈ cs.parabolic J) (w : W) :
    leftMinimalCosetRep cs J (p * w) = leftMinimalCosetRep cs J w := by
  rw [leftMinimalCosetRep_eq_leftMinimalCosetRep_iff]
  rw [mul_inv_rev, mul_inv_cancel_left]
  exact inv_mem hp

/-- **Unique parabolic–Ekedahl–Oort factorization.** Every `w : W` factors uniquely as `w = u * v`
with `u ∈ cs.parabolic J` and `v ∈ {}^J W`; explicitly `u = w * (leftMinimalCosetRep cs J w)⁻¹` and
`v = leftMinimalCosetRep cs J w`. -/
theorem existsUnique_mem_parabolic_mul_isLeftMinimalCosetRep (J : Set B) (w : W) :
    ∃! p : W × W,
      p.1 ∈ cs.parabolic J ∧ IsLeftMinimalCosetRep cs J p.2 ∧ w = p.1 * p.2 :=
  cs.existsUnique_mem_parabolic_mul J w

/-- **Length additivity of the right-coset factorization.** For every `w : W`, the Coxeter length
splits as `ℓ w = ℓ (w * (π^J_left w)⁻¹) + ℓ (π^J_left w)`. -/
theorem length_eq_add_length_leftMinimalCosetRep (J : Set B) (w : W) :
    cs.length w =
      cs.length (w * (leftMinimalCosetRep cs J w)⁻¹) + cs.length (leftMinimalCosetRep cs J w) := by
  have h := cs.length_mul_of_forall_not_isLeftDescent
    (mul_inv_leftMinimalCosetRep_mem cs J w)
    (isLeftMinimalCosetRep_leftMinimalCosetRep cs J w)
  rwa [inv_mul_cancel_right] at h

/-- **Inversion duality `^J W ≃ W^J`.** Group inversion `w ↦ w⁻¹` restricts to an equivalence
between left minimal coset representatives `{}^J W` and minimal left-coset representatives
`W^J`. -/
@[expose]
def leftMinimalCosetRepEquiv (J : Set B) :
    {w : W // IsLeftMinimalCosetRep cs J w} ≃ {u : W // cs.IsMinimalCosetRep J u} where
  toFun w := ⟨w.val⁻¹, (isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep cs).mp w.property⟩
  invFun u := ⟨u.val⁻¹, (isMinimalCosetRep_iff_inv_isLeftMinimalCosetRep cs).mp u.property⟩
  left_inv w := Subtype.ext (inv_inv w.val)
  right_inv u := Subtype.ext (inv_inv u.val)

/-- Coercing the forward image under `leftMinimalCosetRepEquiv` to `W` returns `w⁻¹`. -/
@[simp, grind =]
theorem leftMinimalCosetRepEquiv_apply_coe (J : Set B)
    (w : {w : W // IsLeftMinimalCosetRep cs J w}) :
    (leftMinimalCosetRepEquiv cs J w : W) = (w : W)⁻¹ := rfl

/-- Coercing the inverse image under `leftMinimalCosetRepEquiv` to `W` returns `u⁻¹`. -/
@[simp, grind =]
theorem leftMinimalCosetRepEquiv_symm_apply_coe (J : Set B)
    (u : {u : W // cs.IsMinimalCosetRep J u}) :
    ((leftMinimalCosetRepEquiv cs J).symm u : W) = (u : W)⁻¹ := rfl

/-- Group inversion `^J W ≃ W^J` preserves Coxeter length (Ekedahl–Oort dimension). -/
theorem length_leftMinimalCosetRepEquiv (J : Set B)
    (w : {w : W // IsLeftMinimalCosetRep cs J w}) :
    cs.length (leftMinimalCosetRepEquiv cs J w : W) = cs.length (w : W) :=
  cs.length_inv w.val

/-- Group inversion `^J W ≃ W^J` is an order isomorphism for the strong Bruhat order. -/
theorem bruhatLE_leftMinimalCosetRepEquiv_iff (J : Set B)
    (w₁ w₂ : {w : W // IsLeftMinimalCosetRep cs J w}) :
    cs.BruhatLE (leftMinimalCosetRepEquiv cs J w₁ : W)
        (leftMinimalCosetRepEquiv cs J w₂ : W) ↔
      cs.BruhatLE (w₁ : W) (w₂ : W) :=
  cs.bruhatLE_inv_iff

/-- **Canonical bijection `^J W ≃ W_J \ W`.** Right-coset projection identifies left minimal
coset representatives with the quotient `Quotient (QuotientGroup.rightRel (cs.parabolic J))` of
right cosets of `cs.parabolic J`, with explicit section induced by `leftMinimalCosetRep cs J`. -/
@[expose]
noncomputable def leftMinimalCosetRepEquivQuotient (J : Set B) :
    {w : W // IsLeftMinimalCosetRep cs J w} ≃
      Quotient (QuotientGroup.rightRel (cs.parabolic J)) where
  toFun w := Quotient.mk'' w.val
  invFun := Quotient.lift
    (fun w ↦ ⟨leftMinimalCosetRep cs J w, isLeftMinimalCosetRep_leftMinimalCosetRep cs J w⟩)
    (fun _ _ hab ↦ Subtype.ext <|
      (leftMinimalCosetRep_eq_leftMinimalCosetRep_iff cs).mpr
        ((QuotientGroup.rightRel_apply).mp hab))
  left_inv w := Subtype.ext w.property.leftMinimalCosetRep_eq
  right_inv q := Quotient.inductionOn q fun w ↦ Quotient.sound' <|
    (QuotientGroup.rightRel_apply).mpr (mul_inv_leftMinimalCosetRep_mem cs J w)

/-- Forward application of `leftMinimalCosetRepEquivQuotient` sends `w` to its right coset. -/
@[simp]
theorem leftMinimalCosetRepEquivQuotient_apply (J : Set B)
    (w : {w : W // IsLeftMinimalCosetRep cs J w}) :
    leftMinimalCosetRepEquivQuotient cs J w = Quotient.mk'' (w : W) := rfl

/-- Inverse application of `leftMinimalCosetRepEquivQuotient` on a right coset returns its
canonical representative `leftMinimalCosetRep cs J w`. -/
@[simp]
theorem leftMinimalCosetRepEquivQuotient_symm_mk (J : Set B) (w : W) :
    ((leftMinimalCosetRepEquivQuotient cs J).symm (Quotient.mk'' w) : W) =
      leftMinimalCosetRep cs J w := rfl

/-- Every left minimal coset representative lies below every element of its right coset `W_J v` in
the strong Bruhat order. -/
theorem IsLeftMinimalCosetRep.bruhatLE_parabolic_mul {cs : CoxeterSystem M W} {J : Set B}
    {u v : W} (hu : u ∈ cs.parabolic J) (hv : IsLeftMinimalCosetRep cs J v) :
    cs.BruhatLE v (u * v) := by
  rw [← cs.bruhatLE_inv_iff, mul_inv_rev]
  exact ((isLeftMinimalCosetRep_iff_inv_isMinimalCosetRep cs).mp hv).bruhatLE_mul cs (inv_mem hu)

/-- The canonical projection `leftMinimalCosetRep cs J w` lies below `w` in the Bruhat order. -/
theorem leftMinimalCosetRep_bruhatLE (J : Set B) (w : W) :
    cs.BruhatLE (leftMinimalCosetRep cs J w) w := by
  rw [← cs.bruhatLE_inv_iff, inv_leftMinimalCosetRep]
  exact cs.minimalCosetRep_bruhatLE J w⁻¹

/-- Projection `w ↦ leftMinimalCosetRep cs J w` is monotone with respect to the strong Bruhat
order. -/
theorem BruhatLE.leftMinimalCosetRep {cs : CoxeterSystem M W} {v w : W} (J : Set B)
    (h : cs.BruhatLE v w) :
    cs.BruhatLE (leftMinimalCosetRep cs J v) (leftMinimalCosetRep cs J w) := by
  rw [← cs.bruhatLE_inv_iff, inv_leftMinimalCosetRep, inv_leftMinimalCosetRep]
  exact h.inv.minimalCosetRep J

/-- **Unique Bruhat minimum in `{}^J W`.** An element `v : W` belongs to `{}^J W` and lies below
every representative `w ∈ {}^J W` in the strong Bruhat order if and only if `v = 1` (which has
Coxeter length `0`). -/
theorem eq_one_iff_forall_isLeftMinimalCosetRep_bruhatLE {J : Set B} {v : W} :
    (IsLeftMinimalCosetRep cs J v ∧ ∀ w, IsLeftMinimalCosetRep cs J w → cs.BruhatLE v w) ↔
      v = 1 :=
  ⟨fun ⟨_, h⟩ ↦ (cs.bruhatLE_one_iff).mp (h 1 (isLeftMinimalCosetRep_one cs J)),
    fun h ↦ h ▸ ⟨isLeftMinimalCosetRep_one cs J, fun w _ ↦ cs.one_bruhatLE w⟩⟩

/-- **Bruhat maximum in `{}^J W` from the longest element.** When `w₀` is the longest element of
`(W, S)`, its canonical projection `leftMinimalCosetRep cs J w₀ ∈ {}^J W` lies above every
representative `w ∈ {}^J W` in the strong Bruhat order. -/
theorem IsLongest.bruhatLE_leftMinimalCosetRep {cs : CoxeterSystem M W} {w₀ : W}
    (hw₀ : cs.IsLongest w₀) (J : Set B) {w : W} (hw : IsLeftMinimalCosetRep cs J w) :
    cs.BruhatLE w (leftMinimalCosetRep cs J w₀) := by
  have hle : cs.BruhatLE (leftMinimalCosetRep cs J w) (leftMinimalCosetRep cs J w₀) :=
    BruhatLE.leftMinimalCosetRep J (hw₀.bruhatLE w)
  rwa [hw.leftMinimalCosetRep_eq] at hle

/-- **Uniqueness of the Bruhat maximum in `{}^J W`.** When `w₀` is the longest element of
`(W, S)`, an element `v ∈ {}^J W` lies above all elements of `{}^J W` in the strong Bruhat order
if and only if `v = leftMinimalCosetRep cs J w₀`. -/
theorem IsLongest.eq_leftMinimalCosetRep_iff_forall_bruhatLE {cs : CoxeterSystem M W} {w₀ : W}
    (hw₀ : cs.IsLongest w₀) {J : Set B} {v : W} (hv : IsLeftMinimalCosetRep cs J v) :
    (∀ w, IsLeftMinimalCosetRep cs J w → cs.BruhatLE w v) ↔
      v = leftMinimalCosetRep cs J w₀ :=
  ⟨fun h ↦ (IsLongest.bruhatLE_leftMinimalCosetRep hw₀ J hv).antisymm
    (h _ (isLeftMinimalCosetRep_leftMinimalCosetRep cs J w₀)),
    fun h _ hw ↦ h ▸ IsLongest.bruhatLE_leftMinimalCosetRep hw₀ J hw⟩

end Basic

section UnitaryGrassmannianWitness

/-- In the type-$A_3$ Weyl Coxeter system `TauCeti.permCoxeterSystem 4` (`Equiv.Perm (Fin 4)`) with
Levi subset `J = {0, 2}` (modelling unitary `(2, 2)` Grassmannian cosets `S_2 × S_2 \ S_4`), the
middle simple reflection `s₁ = (1 2)` belongs to `{}^J W` with positive Coxeter length `1`. -/
theorem exists_isLeftMinimalCosetRep_permCoxeterSystem_four_pos :
    ∃ w : Equiv.Perm (Fin 4),
      IsLeftMinimalCosetRep (TauCeti.permCoxeterSystem 4) ({0, 2} : Set (Fin 3)) w ∧
        0 < (TauCeti.permCoxeterSystem 4).length w := by
  refine ⟨(TauCeti.permCoxeterSystem 4).simple 1, ?_, ?_⟩
  · rw [isLeftMinimalCosetRep_iff]
    intro j hj
    rw [← _root_.CoxeterSystem.isRightDescent_inv_iff, _root_.CoxeterSystem.inv_simple,
      TauCeti.permCoxeterSystem_simple, TauCeti.isRightDescent_permCoxeterSystem_iff, Fin.lt_def,
      TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    rcases hj with rfl | rfl <;> decide
  · rw [(TauCeti.permCoxeterSystem 4).length_simple]
    exact Nat.zero_lt_one

/-- In `TauCeti.permCoxeterSystem 4` with Levi subset `J = {0, 2}`, the first simple reflection
`s₀ = (0 1)` does **not** belong to `{}^J W` since `0 ∈ J` is a left descent of `s₀`. -/
theorem exists_not_isLeftMinimalCosetRep_permCoxeterSystem_four :
    ∃ w : Equiv.Perm (Fin 4),
      ¬ IsLeftMinimalCosetRep (TauCeti.permCoxeterSystem 4) ({0, 2} : Set (Fin 3)) w := by
  refine ⟨(TauCeti.permCoxeterSystem 4).simple 0, fun h ↦ ?_⟩
  have hd : (TauCeti.permCoxeterSystem 4).IsLeftDescent
      ((TauCeti.permCoxeterSystem 4).simple 0) 0 := by
    rw [(TauCeti.permCoxeterSystem 4).isLeftDescent_iff,
      (TauCeti.permCoxeterSystem 4).simple_mul_simple_self,
      (TauCeti.permCoxeterSystem 4).length_one,
      (TauCeti.permCoxeterSystem 4).length_simple]
  exact h 0 (Set.mem_insert 0 {2}) hd

end UnitaryGrassmannianWitness

end PaperLib.CoxeterSystem

/-! ### 2. Oort elementary and symplectic final sequences (`namespace PaperLib.EkedahlOort`) -/

namespace PaperLib.EkedahlOort

section ElementarySeq

/-- An **Oort elementary sequence** of genus `g` is a map `φ : Fin (g + 1) → ℕ` anchored at
`φ 0 = 0` whose consecutive increments lie in `{0, 1}`, i.e.,
`φ i.castSucc ≤ φ i.succ ∧ φ i.succ ≤ φ i.castSucc + 1` for every `i : Fin g`. -/
@[expose]
def IsElementarySeq {g : ℕ} (φ : Fin (g + 1) → ℕ) : Prop :=
  φ 0 = 0 ∧ ∀ i : Fin g, φ i.castSucc ≤ φ i.succ ∧ φ i.succ ≤ φ i.castSucc + 1

/-- Propositional unfolding of `PaperLib.EkedahlOort.IsElementarySeq`. -/
theorem isElementarySeq_def {g : ℕ} (φ : Fin (g + 1) → ℕ) :
    IsElementarySeq φ =
      (φ 0 = 0 ∧ ∀ i : Fin g, φ i.castSucc ≤ φ i.succ ∧ φ i.succ ≤ φ i.castSucc + 1) :=
  rfl

/-- Characterization of `PaperLib.EkedahlOort.IsElementarySeq` by `φ 0 = 0` and unit-step
bounds. -/
@[grind =]
theorem isElementarySeq_iff {g : ℕ} {φ : Fin (g + 1) → ℕ} :
    IsElementarySeq φ ↔
      φ 0 = 0 ∧ ∀ i : Fin g, φ i.castSucc ≤ φ i.succ ∧ φ i.succ ≤ φ i.castSucc + 1 :=
  Iff.rfl

/-- Any Oort elementary sequence vanishes at `0`. -/
theorem IsElementarySeq.apply_zero {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    φ 0 = 0 :=
  hφ.1

/-- Adjacent entries of an Oort elementary sequence satisfy `φ i.castSucc ≤ φ i.succ`. -/
theorem IsElementarySeq.castSucc_le_succ {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ)
    (i : Fin g) : φ i.castSucc ≤ φ i.succ :=
  (hφ.2 i).1

/-- Adjacent entries of an Oort elementary sequence satisfy `φ i.succ ≤ φ i.castSucc + 1`. -/
theorem IsElementarySeq.succ_le_castSucc_add_one {g : ℕ} {φ : Fin (g + 1) → ℕ}
    (hφ : IsElementarySeq φ) (i : Fin g) : φ i.succ ≤ φ i.castSucc + 1 :=
  (hφ.2 i).2

/-- Every Oort elementary sequence is monotone (`φ i ≤ φ j` for `i ≤ j`). -/
theorem IsElementarySeq.monotone {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    Monotone φ :=
  Fin.monotone_iff_le_succ.mpr hφ.castSucc_le_succ

/-- Every Oort elementary sequence satisfies `φ i ≤ i.val` at every index `i : Fin (g + 1)`. -/
theorem IsElementarySeq.apply_le_val {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ)
    (i : Fin (g + 1)) : φ i ≤ i.val := by
  induction i using Fin.induction with
  | zero => simp [hφ.apply_zero]
  | succ i ih =>
    have hstep := hφ.succ_le_castSucc_add_one i
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ]
    omega

/-- Each step increment `φ i.succ - φ i.castSucc` of an Oort elementary sequence is at most `1`. -/
theorem IsElementarySeq.sub_le_one {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ)
    (i : Fin g) : φ i.succ - φ i.castSucc ≤ 1 := by
  have hstep := hφ.succ_le_castSucc_add_one i
  omega

/-- Each step of an Oort elementary sequence satisfies either `φ i.succ = φ i.castSucc` or
`φ i.succ = φ i.castSucc + 1`. -/
theorem IsElementarySeq.succ_eq_or_eq_add_one {g : ℕ} {φ : Fin (g + 1) → ℕ}
    (hφ : IsElementarySeq φ) (i : Fin g) :
    φ i.succ = φ i.castSucc ∨ φ i.succ = φ i.castSucc + 1 := by
  have hle := hφ.castSucc_le_succ i
  have hstep := hφ.succ_le_castSucc_add_one i
  omega

/-- Over any `k`-step interval `i ≤ j`, an Oort elementary sequence grows by at most `j - i`:
`φ j ≤ φ i + (j.val - i.val)`. -/
theorem IsElementarySeq.apply_le_add_sub {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ)
    {i j : Fin (g + 1)} (hij : i ≤ j) : φ j ≤ φ i + (j.val - i.val) := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.mp hij
    simp
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    · have hij' : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      have h1 := ih hij'
      have h2 := hφ.succ_le_castSucc_add_one j
      have hle : i.val ≤ j.val := hij'
      rw [Fin.val_castSucc] at h1
      rw [Fin.val_succ]
      omega

end ElementarySeq

section BinaryEncoding

/-- The **binary step indicator** `δ_φ : Fin g → Bool` of a sequence `φ : Fin (g + 1) → ℕ`,
recording whether `φ` strictly increases at step `i` (`φ i.castSucc < φ i.succ`). -/
@[expose]
def stepIndicator {g : ℕ} (φ : Fin (g + 1) → ℕ) : Fin g → Bool :=
  fun i ↦ decide (φ i.castSucc < φ i.succ)

/-- Definitional unfolding of `PaperLib.EkedahlOort.stepIndicator`. -/
theorem stepIndicator_def {g : ℕ} (φ : Fin (g + 1) → ℕ) :
    stepIndicator φ = fun i ↦ decide (φ i.castSucc < φ i.succ) := rfl

/-- Evaluation of `PaperLib.EkedahlOort.stepIndicator φ` at index `i`. -/
@[simp, grind =]
theorem stepIndicator_apply {g : ℕ} (φ : Fin (g + 1) → ℕ) (i : Fin g) :
    stepIndicator φ i = decide (φ i.castSucc < φ i.succ) := rfl

/-- For an Oort elementary sequence `φ`, the `0`/`1` numerical value of `stepIndicator φ i` equals
the exact increment `φ i.succ - φ i.castSucc`. -/
theorem IsElementarySeq.ite_stepIndicator_eq_sub {g : ℕ} {φ : Fin (g + 1) → ℕ}
    (hφ : IsElementarySeq φ) (i : Fin g) :
    (if stepIndicator φ i then 1 else 0) = φ i.succ - φ i.castSucc := by
  rw [stepIndicator_apply]
  rcases hφ.succ_eq_or_eq_add_one i with h | h <;> simp [h]

/-- The **cumulative elementary sequence** `φ_δ : Fin (g + 1) → ℕ` reconstructed from a binary step
vector `δ : Fin g → Bool`, defined by `φ_δ k = ∑_{j < k} (if δ j then 1 else 0)`. -/
@[expose]
def elementarySeqOfBool {g : ℕ} (δ : Fin g → Bool) : Fin (g + 1) → ℕ :=
  fun k ↦ ∑ j : Fin g with j.val < k.val, if δ j then 1 else 0

/-- Definitional unfolding of `PaperLib.EkedahlOort.elementarySeqOfBool`. -/
theorem elementarySeqOfBool_def {g : ℕ} (δ : Fin g → Bool) :
    elementarySeqOfBool δ = fun k ↦ ∑ j : Fin g with j.val < k.val, if δ j then 1 else 0 := rfl

/-- Evaluation of `PaperLib.EkedahlOort.elementarySeqOfBool δ` at index `k`. -/
@[simp, grind =]
theorem elementarySeqOfBool_apply {g : ℕ} (δ : Fin g → Bool) (k : Fin (g + 1)) :
    elementarySeqOfBool δ k = ∑ j : Fin g with j.val < k.val, if δ j then 1 else 0 := rfl

/-- At index `0`, `elementarySeqOfBool δ` vanishes. -/
theorem elementarySeqOfBool_zero {g : ℕ} (δ : Fin g → Bool) :
    elementarySeqOfBool δ 0 = 0 := by
  rw [elementarySeqOfBool_apply]
  simp

/-- Stepping from `i.castSucc` to `i.succ` in `elementarySeqOfBool δ` adds the `i`-th indicator
`if δ i then 1 else 0`. -/
theorem elementarySeqOfBool_succ {g : ℕ} (δ : Fin g → Bool) (i : Fin g) :
    elementarySeqOfBool δ i.succ =
      elementarySeqOfBool δ i.castSucc + (if δ i then 1 else 0) := by
  simp only [elementarySeqOfBool_apply, Fin.val_succ, Fin.val_castSucc]
  have hset : Finset.filter (fun j : Fin g ↦ j.val < i.val + 1) Finset.univ =
      insert i (Finset.filter (fun j : Fin g ↦ j.val < i.val) Finset.univ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · exact add_comm _ _
  · simp

/-- Every binary vector `δ : Fin g → Bool` defines an Oort elementary sequence
`elementarySeqOfBool δ`. -/
theorem isElementarySeq_elementarySeqOfBool {g : ℕ} (δ : Fin g → Bool) :
    IsElementarySeq (elementarySeqOfBool δ) := by
  refine ⟨elementarySeqOfBool_zero δ, fun i ↦ ?_⟩
  rw [elementarySeqOfBool_succ]
  cases δ i <;> simp

/-- Telescoping recovery: every Oort elementary sequence equals `elementarySeqOfBool` of its own
step indicator. -/
theorem IsElementarySeq.elementarySeqOfBool_stepIndicator {g : ℕ} {φ : Fin (g + 1) → ℕ}
    (hφ : IsElementarySeq φ) :
    elementarySeqOfBool (stepIndicator φ) = φ := by
  ext k
  induction k using Fin.induction with
  | zero => rw [elementarySeqOfBool_zero, hφ.apply_zero]
  | succ i ih =>
    rw [elementarySeqOfBool_succ, ih, hφ.ite_stepIndicator_eq_sub i]
    have hle := hφ.castSucc_le_succ i
    omega

/-- Taking the step indicator of `elementarySeqOfBool δ` recovers `δ`. -/
@[simp]
theorem stepIndicator_elementarySeqOfBool {g : ℕ} (δ : Fin g → Bool) :
    stepIndicator (elementarySeqOfBool δ) = δ := by
  ext i
  rw [stepIndicator_apply, elementarySeqOfBool_succ]
  cases δ i <;> simp

/-- **Binary encoding bijection for Oort elementary sequences.** Sending `φ` to `stepIndicator φ`
and reconstructing via `elementarySeqOfBool` gives an explicit equivalence between genus-`g` Oort
elementary sequences and `{0, 1}^g` (`Fin g → Bool`). -/
@[expose]
def elementarySeqEquivBool (g : ℕ) :
    {φ : Fin (g + 1) → ℕ // IsElementarySeq φ} ≃ (Fin g → Bool) where
  toFun φ := stepIndicator φ.val
  invFun δ := ⟨elementarySeqOfBool δ, isElementarySeq_elementarySeqOfBool δ⟩
  left_inv φ := Subtype.ext φ.property.elementarySeqOfBool_stepIndicator
  right_inv δ := stepIndicator_elementarySeqOfBool δ

/-- Forward application of `PaperLib.EkedahlOort.elementarySeqEquivBool`. -/
@[simp, grind =]
theorem elementarySeqEquivBool_apply {g : ℕ}
    (φ : {φ : Fin (g + 1) → ℕ // IsElementarySeq φ}) :
    elementarySeqEquivBool g φ = stepIndicator φ.val := rfl

/-- Coercing the inverse image under `PaperLib.EkedahlOort.elementarySeqEquivBool` gives
`elementarySeqOfBool δ`. -/
@[simp, grind =]
theorem elementarySeqEquivBool_symm_apply_coe {g : ℕ} (δ : Fin g → Bool) :
    ((elementarySeqEquivBool g).symm δ : Fin (g + 1) → ℕ) = elementarySeqOfBool δ := rfl

/-- **Exact cardinality of Oort elementary sequences (`Nat.card`).** There are `2 ^ g` Oort
elementary sequences of genus `g`. -/
theorem card_elementarySeq (g : ℕ) :
    Nat.card {φ : Fin (g + 1) → ℕ // IsElementarySeq φ} = 2 ^ g := by
  rw [Nat.card_congr (elementarySeqEquivBool g), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- **Exact set cardinality of Oort elementary sequences (`Set.ncard`).** The set of genus-`g` Oort
elementary sequences has `Set.ncard` equal to `2 ^ g`. -/
theorem ncard_elementarySeq (g : ℕ) :
    {φ : Fin (g + 1) → ℕ | IsElementarySeq φ}.ncard = 2 ^ g := by
  rw [Set.ncard_ofPred, card_elementarySeq]

end BinaryEncoding

section FinalExtension

/-- The **canonical symplectic final extension** `φ̃ : Fin (2 * g + 1) → ℕ` of a genus-`g` sequence
`φ : Fin (g + 1) → ℕ`, given by `φ i` for `i ≤ g` and `φ (2 * g - i) + (i - g)` for `g < i ≤ 2 * g`.
-/
@[expose]
def finalExtension {g : ℕ} (φ : Fin (g + 1) → ℕ) (i : Fin (2 * g + 1)) : ℕ :=
  if h : i.val ≤ g then
    φ ⟨i.val, Nat.lt_succ_of_le h⟩
  else
    φ ⟨2 * g - i.val, by omega⟩ + (i.val - g)

/-- Definitional unfolding of `PaperLib.EkedahlOort.finalExtension`. -/
theorem finalExtension_def {g : ℕ} (φ : Fin (g + 1) → ℕ) (i : Fin (2 * g + 1)) :
    finalExtension φ i =
      if h : i.val ≤ g then φ ⟨i.val, Nat.lt_succ_of_le h⟩
      else φ ⟨2 * g - i.val, by omega⟩ + (i.val - g) :=
  rfl

/-- On indices `i ≤ g`, `finalExtension φ i` agrees with `φ`. -/
theorem finalExtension_of_le {g : ℕ} (φ : Fin (g + 1) → ℕ) {i : Fin (2 * g + 1)}
    (hi : i.val ≤ g) :
    finalExtension φ i = φ ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  rw [finalExtension_def, dite_eq_left hi]

/-- On indices `g ≤ i`, `finalExtension φ i` also equals `φ (2 * g - i) + (i - g)` (including at the
matching boundary `i = g`). -/
theorem finalExtension_of_ge {g : ℕ} (φ : Fin (g + 1) → ℕ) {i : Fin (2 * g + 1)}
    (hi : g ≤ i.val) :
    finalExtension φ i = φ ⟨2 * g - i.val, by omega⟩ + (i.val - g) := by
  rw [finalExtension_def]
  split_ifs with hle
  · have hfin : (⟨i.val, Nat.lt_succ_of_le hle⟩ : Fin (g + 1)) = ⟨2 * g - i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
    omega
  · rfl

/-- At index `0`, `finalExtension φ 0` equals `φ 0`. -/
@[simp]
theorem finalExtension_zero {g : ℕ} (φ : Fin (g + 1) → ℕ) :
    finalExtension φ 0 = φ 0 := by
  rw [finalExtension_of_le φ (by simp)]
  rfl

/-- For an Oort elementary sequence `φ`, its symplectic final extension vanishes at `0`. -/
theorem IsElementarySeq.finalExtension_zero {g : ℕ} {φ : Fin (g + 1) → ℕ}
    (hφ : IsElementarySeq φ) :
    finalExtension φ 0 = 0 := by
  rw [EkedahlOort.finalExtension_zero, hφ.apply_zero]

/-- At the right endpoint `2 * g`, `finalExtension φ (Fin.last (2 * g))` equals `φ 0 + g`. -/
@[simp]
theorem finalExtension_last {g : ℕ} (φ : Fin (g + 1) → ℕ) :
    finalExtension φ (Fin.last (2 * g)) = φ 0 + g := by
  rw [finalExtension_of_ge φ (by rw [Fin.val_last]; omega)]
  have hfin : (⟨2 * g - (Fin.last (2 * g)).val, by simp⟩ : Fin (g + 1)) = 0 :=
    Fin.ext (by simp)
  rw [hfin, Fin.val_last]
  omega

/-- For an Oort elementary sequence `φ` of genus `g`, `finalExtension φ (Fin.last (2 * g)) = g`. -/
theorem IsElementarySeq.finalExtension_last {g : ℕ} {φ : Fin (g + 1) → ℕ}
    (hφ : IsElementarySeq φ) :
    finalExtension φ (Fin.last (2 * g)) = g := by
  rw [EkedahlOort.finalExtension_last, hφ.apply_zero, zero_add]

/-- **Symplectic complementarity of `finalExtension`.** For every sequence `φ : Fin (g + 1) → ℕ`
and every `i : Fin (2 * g + 1)`, `finalExtension φ i.rev + i.val = finalExtension φ i + g`. -/
theorem finalExtension_rev_add {g : ℕ} (φ : Fin (g + 1) → ℕ) (i : Fin (2 * g + 1)) :
    finalExtension φ i.rev + i.val = finalExtension φ i + g := by
  have hrev : i.rev.val = 2 * g - i.val := by
    rw [Fin.val_rev]
    omega
  rcases le_total i.val g with hle | hge
  · have hrev_ge : g ≤ i.rev.val := by omega
    rw [finalExtension_of_le φ hle, finalExtension_of_ge φ hrev_ge]
    have hfin : (⟨2 * g - i.rev.val, by omega⟩ : Fin (g + 1)) = ⟨i.val, Nat.lt_succ_of_le hle⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
    omega
  · have hrev_le : i.rev.val ≤ g := by omega
    rw [finalExtension_of_ge φ hge, finalExtension_of_le φ hrev_le]
    have hfin : (⟨i.rev.val, Nat.lt_succ_of_le hrev_le⟩ : Fin (g + 1)) =
        ⟨2 * g - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin]
    omega

/-- **Elementary step property of `finalExtension`.** If `φ` is an Oort elementary sequence of
genus `g`, then its canonical symplectic extension `finalExtension φ : Fin (2 * g + 1) → ℕ` is an
Oort elementary sequence of length `2 * g` (`0 ≤ φ̃(i + 1) - φ̃(i) ≤ 1` and `φ̃(0) = 0`). -/
theorem IsElementarySeq.finalExtension {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    IsElementarySeq (EkedahlOort.finalExtension φ) := by
  refine ⟨hφ.finalExtension_zero, fun i ↦ ?_⟩
  by_cases hi : i.val < g
  · let j : Fin g := ⟨i.val, hi⟩
    have h1 : EkedahlOort.finalExtension φ i.castSucc = φ j.castSucc := by
      rw [finalExtension_of_le φ (by simp [hi.le])]
      rfl
    have h2 : EkedahlOort.finalExtension φ i.succ = φ j.succ := by
      rw [finalExtension_of_le φ (by simp [Nat.succ_le_of_lt hi])]
      rfl
    rw [h1, h2]
    exact hφ.2 j
  · have hge : g ≤ i.val := le_of_not_gt hi
    let m : Fin g := ⟨2 * g - 1 - i.val, by omega⟩
    have h1 : EkedahlOort.finalExtension φ i.castSucc = φ m.succ + (i.val - g) := by
      rw [finalExtension_of_ge φ (by simp [hge])]
      have hfin : (⟨2 * g - i.castSucc.val, by rw [Fin.val_castSucc]; omega⟩ : Fin (g + 1)) =
          m.succ := Fin.ext (by simp [m]; have := i.isLt; omega)
      rw [hfin, Fin.val_castSucc]
    have h2 : EkedahlOort.finalExtension φ i.succ = φ m.castSucc + (i.val + 1 - g) := by
      rw [finalExtension_of_ge φ (by rw [Fin.val_succ]; omega)]
      have hfin : (⟨2 * g - i.succ.val, by rw [Fin.val_succ]; omega⟩ : Fin (g + 1)) =
          m.castSucc := Fin.ext (by simp [m]; have := i.isLt; omega)
      rw [hfin, Fin.val_succ]
    rw [h1, h2]
    have hm1 := hφ.castSucc_le_succ m
    have hm2 := hφ.succ_le_castSucc_add_one m
    omega

end FinalExtension

section SiegelInvariants

/-- The **Siegel Ekedahl–Oort dimension** `dim_EO(φ) = ∑_{i=1}^g φ(i)` of a sequence
`φ : Fin (g + 1) → ℕ`. -/
@[expose]
def siegelDim {g : ℕ} (φ : Fin (g + 1) → ℕ) : ℕ :=
  ∑ i : Fin g, φ i.succ

/-- Definitional unfolding of `PaperLib.EkedahlOort.siegelDim`. -/
theorem siegelDim_def {g : ℕ} (φ : Fin (g + 1) → ℕ) :
    siegelDim φ = ∑ i : Fin g, φ i.succ := rfl

/-- The **$p$-rank** `f(φ) = |{1 ≤ i ≤ g | φ(i) = i}|` of a sequence `φ : Fin (g + 1) → ℕ`. -/
@[expose]
def pRank {g : ℕ} (φ : Fin (g + 1) → ℕ) : ℕ :=
  ({i : Fin g | φ i.succ = i.val + 1} : Finset (Fin g)).card

/-- Definitional unfolding of `PaperLib.EkedahlOort.pRank`. -/
theorem pRank_def {g : ℕ} (φ : Fin (g + 1) → ℕ) :
    pRank φ = ({i : Fin g | φ i.succ = i.val + 1} : Finset (Fin g)).card := rfl

/-- The **$a$-number** `a(φ) = g - φ(g)` of a sequence `φ : Fin (g + 1) → ℕ`. -/
@[expose]
def aNumber {g : ℕ} (φ : Fin (g + 1) → ℕ) : ℕ :=
  g - φ (Fin.last g)

/-- Definitional unfolding of `PaperLib.EkedahlOort.aNumber`. -/
theorem aNumber_def {g : ℕ} (φ : Fin (g + 1) → ℕ) :
    aNumber φ = g - φ (Fin.last g) := rfl

/-- Exact non-clamping identity for `aNumber`: for every Oort elementary sequence `φ` of genus `g`,
`φ (Fin.last g) ≤ g` and therefore `φ (Fin.last g) + aNumber φ = g`. -/
theorem IsElementarySeq.last_add_aNumber {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    φ (Fin.last g) + aNumber φ = g := by
  have hle : φ (Fin.last g) ≤ g := by simpa using hφ.apply_le_val (Fin.last g)
  rw [aNumber_def]
  omega

/-- The **superspecial sequence** `φ_ss(i) = 0` of genus `g`. -/
@[expose]
def superspecialSeq (g : ℕ) : Fin (g + 1) → ℕ :=
  0

/-- Definitional unfolding of `PaperLib.EkedahlOort.superspecialSeq`. -/
theorem superspecialSeq_def (g : ℕ) : superspecialSeq g = 0 :=
  rfl

/-- Evaluation of `PaperLib.EkedahlOort.superspecialSeq g` at any index `i`. -/
@[simp, grind =]
theorem superspecialSeq_apply (g : ℕ) (i : Fin (g + 1)) : superspecialSeq g i = 0 :=
  rfl

/-- The **ordinary sequence** `φ_ord(i) = i` of genus `g`. -/
@[expose]
def ordinarySeq (g : ℕ) : Fin (g + 1) → ℕ :=
  fun i ↦ i.val

/-- Definitional unfolding of `PaperLib.EkedahlOort.ordinarySeq`. -/
theorem ordinarySeq_def (g : ℕ) : ordinarySeq g = fun i ↦ i.val :=
  rfl

/-- Evaluation of `PaperLib.EkedahlOort.ordinarySeq g` at any index `i`. -/
@[simp, grind =]
theorem ordinarySeq_apply (g : ℕ) (i : Fin (g + 1)) : ordinarySeq g i = i.val :=
  rfl

/-- The superspecial sequence `superspecialSeq g` is an Oort elementary sequence. -/
theorem isElementarySeq_superspecialSeq (g : ℕ) : IsElementarySeq (superspecialSeq g) :=
  ⟨rfl, fun _ ↦ ⟨le_rfl, Nat.zero_le 1⟩⟩

/-- The ordinary sequence `ordinarySeq g` is an Oort elementary sequence. -/
theorem isElementarySeq_ordinarySeq (g : ℕ) : IsElementarySeq (ordinarySeq g) :=
  ⟨rfl, fun i ↦ ⟨Nat.le_succ i.val, le_rfl⟩⟩

/-- Every sequence `φ : Fin (g + 1) → ℕ` lies componentwise above `superspecialSeq g`. -/
theorem superspecialSeq_le {g : ℕ} (φ : Fin (g + 1) → ℕ) : superspecialSeq g ≤ φ :=
  fun _ ↦ Nat.zero_le _

/-- Uniqueness of the componentwise minimum: an Oort elementary sequence lies below every Oort
elementary sequence if and only if it equals `superspecialSeq g`. -/
theorem eq_superspecialSeq_iff_forall_le {g : ℕ} {φ : Fin (g + 1) → ℕ} :
    (IsElementarySeq φ ∧ ∀ ψ, IsElementarySeq ψ → φ ≤ ψ) ↔ φ = superspecialSeq g :=
  ⟨fun ⟨_, h⟩ ↦ le_antisymm (h _ (isElementarySeq_superspecialSeq g)) (superspecialSeq_le φ),
    fun h ↦ h ▸ ⟨isElementarySeq_superspecialSeq g, fun ψ _ ↦ superspecialSeq_le ψ⟩⟩

/-- Every Oort elementary sequence `φ` lies componentwise below `ordinarySeq g`. -/
theorem IsElementarySeq.le_ordinarySeq {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    φ ≤ ordinarySeq g :=
  hφ.apply_le_val

/-- Uniqueness of the componentwise maximum: an Oort elementary sequence lies above every Oort
elementary sequence if and only if it equals `ordinarySeq g`. -/
theorem eq_ordinarySeq_iff_forall_ge {g : ℕ} {φ : Fin (g + 1) → ℕ} :
    (IsElementarySeq φ ∧ ∀ ψ, IsElementarySeq ψ → ψ ≤ φ) ↔ φ = ordinarySeq g :=
  ⟨fun ⟨hφ, h⟩ ↦ le_antisymm hφ.le_ordinarySeq (h _ (isElementarySeq_ordinarySeq g)),
    fun h ↦ h ▸ ⟨isElementarySeq_ordinarySeq g, fun _ hψ ↦ hψ.le_ordinarySeq⟩⟩

/-- The Siegel Ekedahl–Oort dimension of `superspecialSeq g` is `0`. -/
@[simp]
theorem siegelDim_superspecialSeq (g : ℕ) : siegelDim (superspecialSeq g) = 0 := by
  simp [siegelDim_def]

/-- The $p$-rank of `superspecialSeq g` is `0`. -/
@[simp]
theorem pRank_superspecialSeq (g : ℕ) : pRank (superspecialSeq g) = 0 := by
  simp [pRank_def]

/-- The $a$-number of `superspecialSeq g` is `g`. -/
@[simp]
theorem aNumber_superspecialSeq (g : ℕ) : aNumber (superspecialSeq g) = g := by
  simp [aNumber_def]

private lemma two_mul_sum_fin_succ_val (g : ℕ) :
    2 * (∑ i : Fin g, (i.val + 1)) = g * (g + 1) := by
  induction g with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [mul_add, ih]
    ring

private lemma sum_fin_succ_val (g : ℕ) :
    (∑ i : Fin g, (i.val + 1)) = g * (g + 1) / 2 := by
  rw [← two_mul_sum_fin_succ_val g, Nat.mul_div_right _ (by omega)]

/-- The Siegel Ekedahl–Oort dimension of `ordinarySeq g` is `g * (g + 1) / 2`. -/
@[simp]
theorem siegelDim_ordinarySeq (g : ℕ) : siegelDim (ordinarySeq g) = g * (g + 1) / 2 := by
  simpa [siegelDim_def] using sum_fin_succ_val g

/-- The $p$-rank of `ordinarySeq g` is `g`. -/
@[simp]
theorem pRank_ordinarySeq (g : ℕ) : pRank (ordinarySeq g) = g := by
  simp [pRank_def]

/-- The $a$-number of `ordinarySeq g` is `0`. -/
@[simp]
theorem aNumber_ordinarySeq (g : ℕ) : aNumber (ordinarySeq g) = 0 := by
  simp [aNumber_def]

/-- **Weighted step formula for the Siegel Ekedahl–Oort dimension.** For every Oort elementary
sequence `φ` of genus `g`, `siegelDim φ = ∑ j : Fin g, (g - j.val) * (φ j.succ - φ j.castSucc)`. -/
theorem siegelDim_eq_sum_sub_mul_step {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    siegelDim φ = ∑ j : Fin g, (g - j.val) * (φ j.succ - φ j.castSucc) := by
  have htel := congrArg siegelDim hφ.elementarySeqOfBool_stepIndicator.symm
  rw [htel, siegelDim_def]
  simp_rw [elementarySeqOfBool_apply, Fin.val_succ, hφ.ite_stepIndicator_eq_sub, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hbij : (Finset.filter (fun i : Fin g ↦ j.val < i.val + 1) Finset.univ).card =
      (Finset.Ico j.val g).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
    · obtain ⟨hjm, hmg⟩ := Finset.mem_Ico.mp hm
      exact ⟨⟨m, hmg⟩, by simp; omega, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- **Sharp upper bound on `siegelDim`.** Every Oort elementary sequence `φ` of genus `g` satisfies
`siegelDim φ ≤ g * (g + 1) / 2`. -/
theorem siegelDim_le {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    siegelDim φ ≤ g * (g + 1) / 2 := by
  rw [← siegelDim_ordinarySeq g, siegelDim_def, siegelDim_def]
  exact Finset.sum_le_sum fun i _ ↦ hφ.apply_le_val i.succ

/-- If an Oort elementary sequence attains `φ k = k.val`, then `φ` reaches every intermediate
maximum `φ m = m.val` for all `m ≤ k`. -/
theorem IsElementarySeq.apply_eq_val_of_le {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ)
    {m k : Fin (g + 1)} (hmk : m ≤ k) (hk : φ k = k.val) : φ m = m.val := by
  have h1 : φ m ≤ m.val := hφ.apply_le_val m
  have h2 : φ k ≤ φ m + (k.val - m.val) := hφ.apply_le_add_sub hmk
  have hle : m.val ≤ k.val := hmk
  omega

/-- The $p$-rank of an Oort elementary sequence is bounded above by its terminal value
`φ (Fin.last g)`. -/
theorem pRank_le_last {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    pRank φ ≤ φ (Fin.last g) := by
  rw [pRank_def]
  have hsub : ({i : Fin g | φ i.succ = i.val + 1} : Finset (Fin g)).card ≤
      (Finset.range (φ (Fin.last g))).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ ?_) fun _ _ _ _ h ↦ Fin.ext h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    have hmon : φ i.succ ≤ φ (Fin.last g) := hφ.monotone (Fin.le_last i.succ)
    omega
  simpa using hsub

/-- **Combined $p$-rank and $a$-number bound.** Every Oort elementary sequence `φ` of genus `g`
satisfies `pRank φ + aNumber φ ≤ g`. -/
theorem pRank_add_aNumber_le {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    pRank φ + aNumber φ ≤ g := by
  have h1 := pRank_le_last hφ
  have h2 := hφ.last_add_aNumber
  omega

/-- **Characterization of the ordinary stratum by $p$-rank.** For an Oort elementary sequence `φ`
of genus `g`, `pRank φ = g` if and only if `φ = ordinarySeq g`. -/
theorem pRank_eq_iff_eq_ordinarySeq {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    pRank φ = g ↔ φ = ordinarySeq g := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ pRank_ordinarySeq g⟩
  rw [pRank_def] at hp
  have huniv : ({i : Fin g | φ i.succ = i.val + 1} : Finset (Fin g)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hp)
  ext k
  induction k using Fin.induction with
  | zero => exact hφ.apply_zero
  | succ i _ =>
    have hi : i ∈ ({i : Fin g | φ i.succ = i.val + 1} : Finset (Fin g)) := by simp [huniv]
    simpa using hi

/-- **Characterization of the superspecial stratum by $a$-number.** For an Oort elementary sequence
`φ` of genus `g`, `aNumber φ = g` if and only if `φ = superspecialSeq g`. -/
theorem aNumber_eq_iff_eq_superspecialSeq {g : ℕ} {φ : Fin (g + 1) → ℕ} (hφ : IsElementarySeq φ) :
    aNumber φ = g ↔ φ = superspecialSeq g := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ aNumber_superspecialSeq g⟩
  have hlast : φ (Fin.last g) = 0 := by
    have hsum := hφ.last_add_aNumber
    omega
  ext k
  exact Nat.eq_zero_of_le_zero ((hφ.monotone (Fin.le_last k)).trans hlast.le)

end SiegelInvariants

section GenusTwoWitnesses

/-- In genus `2` (`Fin 3 → ℕ`), the non-ordinary supersingular-type sequence `![0, 0, 1]` and the
almost-ordinary sequence `![0, 1, 1]` are distinct intermediate Oort elementary sequences of
dimensions `1` and `2`, whereas `![0, 2, 2]` violates the unit-step condition and is not an Oort
elementary sequence. -/
private theorem genus_two_elementarySeq_witnesses :
    IsElementarySeq (![0, 0, 1] : Fin 3 → ℕ) ∧
      siegelDim (![0, 0, 1] : Fin 3 → ℕ) = 1 ∧
      pRank (![0, 0, 1] : Fin 3 → ℕ) = 0 ∧
      aNumber (![0, 0, 1] : Fin 3 → ℕ) = 1 ∧
      IsElementarySeq (![0, 1, 1] : Fin 3 → ℕ) ∧
      siegelDim (![0, 1, 1] : Fin 3 → ℕ) = 2 ∧
      pRank (![0, 1, 1] : Fin 3 → ℕ) = 1 ∧
      aNumber (![0, 1, 1] : Fin 3 → ℕ) = 1 ∧
      ¬ IsElementarySeq (![0, 2, 2] : Fin 3 → ℕ) := by
  simp only [isElementarySeq_iff, siegelDim_def, pRank_def, aNumber_def]
  decide

end GenusTwoWitnesses

end PaperLib.EkedahlOort
