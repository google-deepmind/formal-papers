module

public import TauCeti.GroupTheory.DoubleCoset.Finite
public import TauCeti.GroupTheory.DoubleCoset.Inv

import TauCeti.GroupTheory.DoubleCoset.Identity

/-!
# Double-Coset Set Realization, Quotient Inversion, and Self-Inverse Parity

For subgroups `H, K ≤ G`, this module develops the injectivity and pairwise-disjointness API of
Mathlib's set-realization map `DoubleCoset.quotToDoubleCoset : H \ G / K → Set G`, right and
two-sided subgroup membership invariance for `DoubleCoset.doubleCoset`, the constructive quotient
inversion equivalence `PaperLib.DoubleCoset.quotientInvEquiv : H \ G / K ≃ K \ G / H` together
with left finite-index finiteness and the right-subgroup index sum formula, and the theory of
self-inverse double cosets `PaperLib.DoubleCoset.IsSelfInverse` in `H \ G / H` including parity
modulo `2` and the existence of non-identity self-inverse classes when `H \ G / H` is finite of
even cardinality. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.DoubleCoset.quotientInvEquiv`: constructive equivalence `H \ G / K ≃ K \ G / H`
  induced by group inversion `g ↦ g⁻¹`.
- `PaperLib.DoubleCoset.instFiniteQuotientOfFiniteIndexLeft`: `Finite (H \ G / K)` when `H` has
  finite index in `G` (scoped in `PaperLib.DoubleCoset`).
- `PaperLib.DoubleCoset.IsSelfInverse`: predicate for double-coset classes in `H \ G / H` fixed by
  `PaperLib.DoubleCoset.quotientInvEquiv H H`.

## Main results

- `PaperLib.DoubleCoset.quotToDoubleCoset_mk`, `PaperLib.DoubleCoset.quotToDoubleCoset_nonempty`,
  `PaperLib.DoubleCoset.quotToDoubleCoset_injective`,
  `PaperLib.DoubleCoset.quotToDoubleCoset_inj`,
  `PaperLib.DoubleCoset.pairwise_disjoint_quotToDoubleCoset`: evaluation, nonemptiness,
  injectivity, and pairwise disjointness of `DoubleCoset.quotToDoubleCoset`.
- `PaperLib.DoubleCoset.mem_mul_doubleCoset_iff`,
  `PaperLib.DoubleCoset.mul_mem_mul_doubleCoset_iff`: right-subgroup and two-sided subgroup
  invariance of membership in `H a K`.
- `PaperLib.DoubleCoset.quotientInvEquiv_def`, `PaperLib.DoubleCoset.quotientInvEquiv_mk`,
  `PaperLib.DoubleCoset.quotientInvEquiv_symm`, `PaperLib.DoubleCoset.quotientInvEquiv_trans`,
  `PaperLib.DoubleCoset.quotientInvEquiv_mk_one`,
  `PaperLib.DoubleCoset.quotToDoubleCoset_quotientInvEquiv`,
  `PaperLib.DoubleCoset.card_quotient_comm`,
  `PaperLib.Subgroup.sum_card_quotToDoubleCoset_div_card_right_eq_index`: evaluation, algebraic,
  and cardinality laws for `PaperLib.DoubleCoset.quotientInvEquiv`.
- `PaperLib.DoubleCoset.quotientInvEquiv_involutive`, `PaperLib.DoubleCoset.isSelfInverse_def`,
  `PaperLib.DoubleCoset.isSelfInverse_iff`,
  `PaperLib.DoubleCoset.isSelfInverse_iff_quotToDoubleCoset_inv`,
  `PaperLib.DoubleCoset.isSelfInverse_mk_iff_inv_mem`,
  `PaperLib.DoubleCoset.isSelfInverse_mk_iff_inv_eq`, `PaperLib.DoubleCoset.isSelfInverse_mk_one`,
  `PaperLib.DoubleCoset.isSelfInverse_mk_of_sq_mem`: involution property and characterizations of
  `PaperLib.DoubleCoset.IsSelfInverse`.
- `PaperLib.DoubleCoset.even_card_not_isSelfInverse`,
  `PaperLib.DoubleCoset.card_quotient_modEq_card_isSelfInverse`,
  `PaperLib.DoubleCoset.exists_ne_mk_one_isSelfInverse_of_even_card`: parity of non-self-inverse
  and self-inverse double-coset counts on finite `H \ G / H`.

## References

* [A. Krieg, *Hecke algebras*][krieg1990] (1990), Memoirs of the American Mathematical Society
  87(435), x+158, Ch. I, doi:10.1090/memo/0435, MR1027069.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* J. J. Rotman, *An Introduction to the Theory of Groups* (1995), Springer New York, NY,
  doi:10.1007/978-1-4612-4176-8, ISBN 978-1-4612-8686-8.

## Tags

double coset, quotient inversion, self-inverse, Hecke algebra
-/

public section

open DoubleCoset (Quotient doubleCoset doubleCoset_eq_of_mem doubleCoset_inv mem_doubleCoset
  mem_doubleCoset_self mem_quotToDoubleCoset_iff mk mk_eq_of_doubleCoset_eq mk_out_eq_mul
  mul_mem_doubleCoset_iff quotToDoubleCoset)
open Function
open scoped Pointwise

namespace PaperLib.DoubleCoset

section PartitionAndInversion

variable {G : Type*} [Group G]

/-- Evaluating `DoubleCoset.quotToDoubleCoset H K` on the class `DoubleCoset.mk H K a` of `a ∈ G`
recovers the subset `doubleCoset a H K`. -/
@[simp, grind =]
theorem quotToDoubleCoset_mk (H K : Subgroup G) (a : G) :
    quotToDoubleCoset H K (mk H K a) = doubleCoset a (H : Set G) K :=
  doubleCoset_eq_of_mem (mem_doubleCoset.mpr (mk_out_eq_mul H K a))

/-- Every double-coset class `q ∈ H \ G / K` realizes via `DoubleCoset.quotToDoubleCoset` to a
nonempty subset of `G`. -/
theorem quotToDoubleCoset_nonempty {H K : Subgroup G} (q : Quotient (H : Set G) K) :
    (quotToDoubleCoset H K q).Nonempty :=
  q.inductionOn fun a ↦ by
    rw [quotToDoubleCoset_mk]
    exact ⟨a, mem_doubleCoset_self H K a⟩

/-- The set-realization map `DoubleCoset.quotToDoubleCoset H K : H \ G / K → Set G` is
injective. -/
theorem quotToDoubleCoset_injective (H K : Subgroup G) :
    Injective (quotToDoubleCoset H K) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with | h a =>
  induction q₂ using Quotient.inductionOn with | h b =>
  rw [quotToDoubleCoset_mk, quotToDoubleCoset_mk] at h
  exact mk_eq_of_doubleCoset_eq h

/-- Two double-coset classes in `H \ G / K` have equal set realizations if and only if they are
equal. -/
@[simp, grind =]
theorem quotToDoubleCoset_inj {H K : Subgroup G} {q₁ q₂ : Quotient (H : Set G) K} :
    quotToDoubleCoset H K q₁ = quotToDoubleCoset H K q₂ ↔ q₁ = q₂ :=
  (quotToDoubleCoset_injective H K).eq_iff

/-- Distinct double-coset classes in `H \ G / K` realize to pairwise disjoint subsets of `G`. -/
theorem pairwise_disjoint_quotToDoubleCoset (H K : Subgroup G) :
    Pairwise (Disjoint on quotToDoubleCoset H K) :=
  fun q₁ q₂ h ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    h (((mem_quotToDoubleCoset_iff q₁ x).mp hx₁).symm.trans
      ((mem_quotToDoubleCoset_iff q₂ x).mp hx₂))

/-- Membership in `doubleCoset a H K` is invariant under right multiplication by elements of the
right subgroup `K` (for any left subset `H : Set G`). -/
-- Not `@[simp]`: `simpNF` rejects rewriting `z * k ∈ doubleCoset a H K` because `simp` simplifies
-- double-coset membership to orbit membership.
theorem mem_mul_doubleCoset_iff {H : Set G} {K : Subgroup G} {k : G} (hk : k ∈ K) {a z : G} :
    z * k ∈ doubleCoset a H (K : Set G) ↔ z ∈ doubleCoset a H (K : Set G) := by
  have key {c w : G} (hc : c ∈ K) (hw : w ∈ doubleCoset a H (K : Set G)) :
      w * c ∈ doubleCoset a H (K : Set G) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp hw
    exact mem_doubleCoset.mpr ⟨x, hx, y * c, K.mul_mem hy hc, by simp only [mul_assoc]⟩
  exact ⟨fun h ↦ by simpa using key (K.inv_mem hk) h, key hk⟩

/-- Membership in `doubleCoset a H K` is invariant under simultaneous left multiplication by
`h ∈ H` and right multiplication by `k ∈ K`. -/
theorem mul_mem_mul_doubleCoset_iff {H K : Subgroup G} {h k : G} (hh : h ∈ H) (hk : k ∈ K)
    {a z : G} :
    h * z * k ∈ doubleCoset a (H : Set G) K ↔ z ∈ doubleCoset a (H : Set G) K :=
  (mem_mul_doubleCoset_iff hk).trans (mul_mem_doubleCoset_iff hh)

/-- Group inversion `g ↦ g⁻¹` descends to a canonical equivalence `H \ G / K ≃ K \ G / H`
exchanging the flanking subgroups. -/
def quotientInvEquiv (H K : Subgroup G) :
    Quotient (H : Set G) K ≃ Quotient (K : Set G) H where
  toFun := _root_.Quotient.map' (·⁻¹) fun x y hxy ↦
    (doubleCoset_inv H K x).symm.trans ((congrArg Inv.inv hxy).trans (doubleCoset_inv H K y))
  invFun := _root_.Quotient.map' (·⁻¹) fun x y hxy ↦
    (doubleCoset_inv K H x).symm.trans ((congrArg Inv.inv hxy).trans (doubleCoset_inv K H y))
  left_inv q := q.inductionOn fun g ↦ congrArg (mk H K) (inv_inv g)
  right_inv q := q.inductionOn fun g ↦ congrArg (mk K H) (inv_inv g)

/-- Definitional unfolding of the forward map of `PaperLib.DoubleCoset.quotientInvEquiv` via
`Quotient.map' (·⁻¹)`. -/
theorem quotientInvEquiv_def (H K : Subgroup G) :
    ⇑(quotientInvEquiv H K) = _root_.Quotient.map' (·⁻¹) fun x y hxy ↦
      (doubleCoset_inv H K x).symm.trans
        ((congrArg Inv.inv hxy).trans (doubleCoset_inv H K y)) := by
  rfl

/-- `PaperLib.DoubleCoset.quotientInvEquiv H K` sends the class of `g` in `H \ G / K` to the
class of `g⁻¹` in `K \ G / H`. -/
@[simp, grind =]
theorem quotientInvEquiv_mk (H K : Subgroup G) (g : G) :
    quotientInvEquiv H K (mk H K g) = mk K H g⁻¹ := by
  rfl

/-- The inverse of `PaperLib.DoubleCoset.quotientInvEquiv H K` is
`PaperLib.DoubleCoset.quotientInvEquiv K H`. -/
@[simp]
theorem quotientInvEquiv_symm (H K : Subgroup G) :
    (quotientInvEquiv H K).symm = quotientInvEquiv K H := by
  rfl

/-- Composing `PaperLib.DoubleCoset.quotientInvEquiv H K` with
`PaperLib.DoubleCoset.quotientInvEquiv K H` yields `Equiv.refl`. -/
@[simp]
theorem quotientInvEquiv_trans (H K : Subgroup G) :
    (quotientInvEquiv H K).trans (quotientInvEquiv K H) = Equiv.refl (Quotient (H : Set G) K) :=
  Equiv.self_trans_symm (quotientInvEquiv H K)

/-- `PaperLib.DoubleCoset.quotientInvEquiv H K` maps the identity double-coset class `mk H K 1`
to `mk K H 1`. -/
-- Not `@[simp]`: `quotientInvEquiv_mk` and `inv_one` already simplify the left-hand side.
theorem quotientInvEquiv_mk_one (H K : Subgroup G) :
    quotientInvEquiv H K (mk H K 1) = mk K H 1 := by
  simp

/-- Set-realization intertwines `PaperLib.DoubleCoset.quotientInvEquiv` with pointwise set
inversion: `quotToDoubleCoset K H (quotientInvEquiv H K q) = (quotToDoubleCoset H K q)⁻¹`. -/
@[simp]
theorem quotToDoubleCoset_quotientInvEquiv (H K : Subgroup G) (q : Quotient (H : Set G) K) :
    quotToDoubleCoset K H (quotientInvEquiv H K q) = (quotToDoubleCoset H K q)⁻¹ :=
  q.inductionOn fun g ↦ by simp

/-- Exchanging the flanking subgroups preserves the `Nat.card` cardinality of the double-coset
quotient (both sides being `0` when infinite). -/
theorem card_quotient_comm (H K : Subgroup G) :
    Nat.card (Quotient (H : Set G) K) = Nat.card (Quotient (K : Set G) H) :=
  Nat.card_congr (quotientInvEquiv H K)

/-- The double-coset quotient `H \ G / K` is finite whenever the left subgroup `H` has finite
index in `G` (scoped in `PaperLib.DoubleCoset`). -/
scoped instance instFiniteQuotientOfFiniteIndexLeft (H K : Subgroup G) [H.FiniteIndex] :
    Finite (Quotient (H : Set G) K) :=
  Finite.of_equiv (Quotient (K : Set G) H) (quotientInvEquiv K H)

end PartitionAndInversion

end PaperLib.DoubleCoset

namespace PaperLib.Subgroup

variable {G : Type*} [Group G]

/-- For a finite group `G`, each double coset `H g K` is a union of `|H g K| / |K|` left cosets of
`K`, and summing these multiplicities over `H \ G / K` equals `K.index`. -/
theorem sum_card_quotToDoubleCoset_div_card_right_eq_index [Finite G] (H K : Subgroup G)
    [Fintype (Quotient (H : Set G) K)] :
    ∑ q, Nat.card (quotToDoubleCoset H K q) / Nat.card K = K.index := by
  let instK : Fintype (Quotient (K : Set G) H) :=
    Fintype.ofEquiv _ (PaperLib.DoubleCoset.quotientInvEquiv H K)
  rw [← _root_.Subgroup.sum_card_quotToDoubleCoset_div_card_eq_index K H]
  refine Fintype.sum_equiv (PaperLib.DoubleCoset.quotientInvEquiv H K) _ _ fun q ↦ ?_
  have hcard : Nat.card (quotToDoubleCoset H K q) =
      Nat.card (quotToDoubleCoset K H (PaperLib.DoubleCoset.quotientInvEquiv H K q)) := by
    rw [PaperLib.DoubleCoset.quotToDoubleCoset_quotientInvEquiv, ← Set.image_inv_eq_inv,
      Nat.card_image_of_injective inv_injective]
  rw [hcard]

end PaperLib.Subgroup

namespace PaperLib.DoubleCoset

section SelfInverse

variable {G : Type*} [Group G]

/-- When the left and right subgroups coincide, `PaperLib.DoubleCoset.quotientInvEquiv H H` is an
involution on `H \ G / H`. -/
theorem quotientInvEquiv_involutive (H : Subgroup G) :
    Involutive (quotientInvEquiv H H) :=
  (quotientInvEquiv H H).left_inv

/-- A double-coset class `q ∈ H \ G / H` is self-inverse if it is fixed by the quotient inversion
involution `PaperLib.DoubleCoset.quotientInvEquiv H H`. -/
def IsSelfInverse {H : Subgroup G} (q : Quotient (H : Set G) H) : Prop :=
  quotientInvEquiv H H q = q

/-- Definitional equality for `PaperLib.DoubleCoset.IsSelfInverse`. -/
theorem isSelfInverse_def {H : Subgroup G} (q : Quotient (H : Set G) H) :
    IsSelfInverse q = (quotientInvEquiv H H q = q) := by
  rfl

/-- Logical characterization of `PaperLib.DoubleCoset.IsSelfInverse` as fixed-point membership
under `PaperLib.DoubleCoset.quotientInvEquiv H H`. -/
@[simp, grind =]
theorem isSelfInverse_iff {H : Subgroup G} {q : Quotient (H : Set G) H} :
    IsSelfInverse q ↔ quotientInvEquiv H H q = q := by
  rfl

/-- A double-coset class `q ∈ H \ G / H` is self-inverse if and only if its set realization is
invariant under group inversion: `(quotToDoubleCoset H H q)⁻¹ = quotToDoubleCoset H H q`. -/
theorem isSelfInverse_iff_quotToDoubleCoset_inv {H : Subgroup G} {q : Quotient (H : Set G) H} :
    IsSelfInverse q ↔ (quotToDoubleCoset H H q)⁻¹ = quotToDoubleCoset H H q := by
  rw [isSelfInverse_iff, ← quotToDoubleCoset_inj (H := H) (K := H),
    quotToDoubleCoset_quotientInvEquiv]

/-- For `g ∈ G`, the double-coset class `mk H H g` is self-inverse if and only if
`g⁻¹ ∈ doubleCoset g H H`. -/
theorem isSelfInverse_mk_iff_inv_mem {H : Subgroup G} {g : G} :
    IsSelfInverse (mk H H g) ↔ g⁻¹ ∈ doubleCoset g (H : Set G) H := by
  rw [isSelfInverse_iff, quotientInvEquiv_mk, TauCeti.doubleCosetMk_eq_mk_iff_mem]

/-- For `g ∈ G`, the double-coset class `mk H H g` is self-inverse if and only if
`(doubleCoset g H H)⁻¹ = doubleCoset g H H`. -/
theorem isSelfInverse_mk_iff_inv_eq {H : Subgroup G} {g : G} :
    IsSelfInverse (mk H H g) ↔ (doubleCoset g (H : Set G) H)⁻¹ = doubleCoset g (H : Set G) H := by
  rw [isSelfInverse_iff_quotToDoubleCoset_inv, quotToDoubleCoset_mk]

/-- The identity double-coset class `mk H H 1` is self-inverse for every subgroup `H ≤ G`. -/
theorem isSelfInverse_mk_one (H : Subgroup G) :
    IsSelfInverse (mk H H 1) := by
  simp

/-- Every `g ∈ G` satisfying `g ^ 2 ∈ H` represents a self-inverse double-coset class in
`H \ G / H`. -/
theorem isSelfInverse_mk_of_sq_mem {H : Subgroup G} {g : G} (hg : g ^ 2 ∈ H) :
    IsSelfInverse (mk H H g) := by
  rw [isSelfInverse_mk_iff_inv_mem, mem_doubleCoset]
  refine ⟨(g ^ 2)⁻¹, H.inv_mem hg, 1, H.one_mem, ?_⟩
  rw [sq, mul_inv_rev, mul_one, mul_assoc, inv_mul_cancel, mul_one]

end SelfInverse

section Witness

-- Non-vacuity and non-tautology witness on `Multiplicative ℤ` with the trivial subgroup `⊥`:
-- the class of `Multiplicative.ofAdd 0` is self-inverse whereas the class of
-- `Multiplicative.ofAdd 1` is not self-inverse.
example :
    IsSelfInverse (mk (⊥ : Subgroup (Multiplicative ℤ)) ⊥ (Multiplicative.ofAdd 0)) ∧
      ¬ IsSelfInverse (mk (⊥ : Subgroup (Multiplicative ℤ)) ⊥ (Multiplicative.ofAdd 1)) ∧
      (∃ q : Quotient ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ))
          (⊥ : Subgroup (Multiplicative ℤ)), IsSelfInverse q) ∧
      (∃ q : Quotient ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ))
          (⊥ : Subgroup (Multiplicative ℤ)), ¬ IsSelfInverse q) := by
  have h0 : IsSelfInverse (mk (⊥ : Subgroup (Multiplicative ℤ)) ⊥ (Multiplicative.ofAdd 0)) :=
    isSelfInverse_mk_one _
  have h1 : ¬ IsSelfInverse (mk (⊥ : Subgroup (Multiplicative ℤ)) ⊥ (Multiplicative.ofAdd 1)) := by
    rw [isSelfInverse_mk_iff_inv_mem, mem_doubleCoset]
    rintro ⟨a, ha, b, hb, hab⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot] at ha hb
    subst ha hb
    rw [one_mul, mul_one] at hab
    have hneg : (-1 : ℤ) = 1 := Multiplicative.toAdd.injective hab
    omega
  exact ⟨h0, h1, ⟨_, h0⟩, ⟨_, h1⟩⟩

end Witness

section Parity

variable {G : Type*} [Group G]

/-- Fixed-point-free involutions on finite types have even cardinality. -/
private lemma even_card_of_involutive_ne {α : Type*} [Finite α] (τ : α → α)
    (hinv : Involutive τ) (hne : ∀ x, τ x ≠ x) :
    Even (Nat.card α) := by
  let e : α ≃ Fin (Nat.card α) := Finite.equivFin α
  let σ : Fin (Nat.card α) → Fin (Nat.card α) := fun i ↦ e (τ (e.symm i))
  have hσ_inv : Involutive σ := fun i ↦ by simp [σ, hinv (e.symm i)]
  have hσ_ne : ∀ i, σ i ≠ i := fun i hi ↦
    hne (e.symm i) (e.injective (by simpa [σ] using hi))
  let S : Finset (Fin (Nat.card α)) := Finset.univ.filter fun i ↦ i < σ i
  let T : Finset (Fin (Nat.card α)) := Finset.univ.filter fun i ↦ ¬ i < σ i
  have hsum : S.card + T.card = Nat.card α := by
    simpa [S, T] using (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      fun i : Fin (Nat.card α) ↦ i < σ i)
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ hσ_inv.injective h)
      (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hσ_inv i]
      exact lt_asymm hi.2
    · rw [Finset.mem_filter] at hj
      refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ_inv j⟩
      rw [hσ_inv j]
      exact (lt_or_gt_of_ne (hσ_ne j)).resolve_right hj.2
  exact ⟨S.card, by omega⟩

/-- Whenever `H \ G / H` is finite, the subtype of non-self-inverse classes in `H \ G / H` has
even cardinality. -/
theorem even_card_not_isSelfInverse (H : Subgroup G) [Finite (Quotient (H : Set G) H)] :
    Even (Nat.card {q : Quotient (H : Set G) H // ¬ IsSelfInverse q}) := by
  refine even_card_of_involutive_ne
    (fun u ↦ ⟨quotientInvEquiv H H u.val, fun h ↦ u.property ?_⟩)
    (fun u ↦ Subtype.ext (quotientInvEquiv_involutive H u.val))
    (fun u hu ↦ u.property (congrArg Subtype.val hu))
  rw [isSelfInverse_iff] at h ⊢
  calc
    quotientInvEquiv H H u.val = quotientInvEquiv H H (quotientInvEquiv H H u.val) := h.symm
    _ = u.val := quotientInvEquiv_involutive H u.val

/-- Whenever `H \ G / H` is finite, its cardinality is congruent modulo `2` to the cardinality of
the subtype of self-inverse double-coset classes. -/
theorem card_quotient_modEq_card_isSelfInverse (H : Subgroup G)
    [Finite (Quotient (H : Set G) H)] :
    Nat.card (Quotient (H : Set G) H) ≡
      Nat.card {q : Quotient (H : Set G) H // IsSelfInverse q} [MOD 2] := by
  classical
  have hcompl : Nat.card (Quotient (H : Set G) H) =
      Nat.card {q : Quotient (H : Set G) H // IsSelfInverse q} +
        Nat.card {q : Quotient (H : Set G) H // ¬ IsSelfInverse q} := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (@IsSelfInverse G _ H)).symm]
  obtain ⟨k, hk⟩ := even_card_not_isSelfInverse H
  rw [Nat.ModEq, hcompl, hk]
  omega

/-- If `H \ G / H` is finite of even cardinality, there exists a self-inverse double-coset class
`q ≠ mk H H 1`. -/
theorem exists_ne_mk_one_isSelfInverse_of_even_card {H : Subgroup G}
    [Finite (Quotient (H : Set G) H)] (heven : Even (Nat.card (Quotient (H : Set G) H))) :
    ∃ q : Quotient (H : Set G) H, q ≠ mk H H 1 ∧ IsSelfInverse q := by
  let q₀ : {q : Quotient (H : Set G) H // IsSelfInverse q} :=
    ⟨mk H H 1, isSelfInverse_mk_one H⟩
  have hpos : 0 < Nat.card {q : Quotient (H : Set G) H // IsSelfInverse q} :=
    @Nat.card_pos _ ⟨q₀⟩ _
  have hmod := card_quotient_modEq_card_isSelfInverse H
  obtain ⟨m, hm⟩ := heven
  rw [Nat.ModEq, hm] at hmod
  have hgt : 1 < Nat.card {q : Quotient (H : Set G) H // IsSelfInverse q} := by omega
  have hnt : Nontrivial {q : Quotient (H : Set G) H // IsSelfInverse q} :=
    Finite.one_lt_card_iff_nontrivial.mp hgt
  obtain ⟨⟨q, hq⟩, hne⟩ := @exists_ne _ hnt q₀
  exact ⟨q, fun h ↦ hne (Subtype.ext h), hq⟩

end Parity

end PaperLib.DoubleCoset
