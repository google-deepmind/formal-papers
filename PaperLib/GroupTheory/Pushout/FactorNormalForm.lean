module

public import PaperLib.GroupTheory.Pushout.Amalgamated
public import Mathlib.Algebra.Group.ULift

/-!
# Serre Normal Forms, Iterated Three-Factor Pushouts, and Factor-Swapping Involutions

This module develops alternating reduced-word APIs and Serre right-base normal forms for indexed
amalgamated free products `Monoid.PushoutI`, an iterated three-factor universal pushout isomorphism
`Group.IsPushoutSquare.threeFactorPushoutIEquiv`, and the Bellingeri–Paris order-two
factor-swapping automorphism criteria on universal pushout squares of groups
`Group.IsPushoutSquare`.

## Main declarations

- `Monoid.PushoutI.IsAlternatingWord`, `Monoid.PushoutI.isAlternatingWord_def`,
  `Monoid.PushoutI.isAlternatingWord_iff`, `Monoid.PushoutI.IsAlternatingWord.toWord`: alternating
  word predicate in `Σ i, G i` with entries outside `(φ x.1).range`, plus list-constructor APIs
  and `Monoid.CoprodI.Word` conversion.
- `Monoid.PushoutI.alternatingProd_notMem_range_base`,
  `Monoid.PushoutI.alternatingProd_ne_one`,
  `Monoid.PushoutI.exists_alternatingProd_eq_of_notMem_range_base`,
  `Monoid.PushoutI.map_fst_eq_of_alternatingProd_eq`: non-membership of nonempty alternating
  products in `(base φ).range`, alternating factorization off `(base φ).range`, and uniqueness of
  factor-index sequences.
- `Monoid.PushoutI.existsUnique_serreNormalForm`,
  `Monoid.PushoutI.mem_range_base_iff_nil_of_serreNormalForm`,
  `Monoid.PushoutI.exists_leftTransversal_one`: Serre's right-base normal form with respect to
  left-coset transversals containing `1`.
- `Group.ThreeFactorPushout.instGroupFinCons`, `Group.ThreeFactorPushout.instGroupFinZeroElim`,
  `Group.IsPushoutSquare.uliftDown`, `Group.IsPushoutSquare.threeFactorPushoutIEquiv`: canonical
  isomorphism between a three-factor `Monoid.PushoutI` and an iterated binary pushout, with
  `@[simp]` evaluation lemmas on `of 0`, `of 1`, `of 2`, `base`, and `.symm`.
- `Monoid.PushoutI.factorSwap`, `Monoid.PushoutI.mem_range_base_of_apply_eq`,
  `Monoid.PushoutI.exists_mul_inv_of_apply_eq_inv`,
  `Group.IsPushoutSquare.mem_range_comp_of_apply_eq`,
  `Group.IsPushoutSquare.exists_mul_inv_of_apply_eq_inv`: factor-swap involutions and
  Bellingeri–Paris order-two fixed-point and skew-fixed-point (`ψ x = x⁻¹`) characterizations.
- `Monoid.PushoutI.eqLocus_factorSwap_punit_int_eq_bot`,
  `Monoid.PushoutI.factorSwap_punit_int_of_mul_inv`,
  `Monoid.PushoutI.eqLocus_factorSwap_powTwo_eq_range_base`: concrete witnesses on
  `Multiplicative ℤ * Multiplicative ℤ` over `PUnit` and `ℤ *_{2ℤ} ℤ`, plus sharpness
  counterexamples.

## References

* Tushar Kanta Naik, Neha Nanda, Mahender Singh, *Virtual planar braid groups and permutations*,
  arXiv:2109.13035 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Monoid.PushoutI

section AlternatingWord

variable {ι H : Type*} {G : ι → Type*} [Group H] [∀ i, Group (G i)]

/-- A list `l : List (Σ i, G i)` is an alternating reduced word for an indexed group span
`φ : ∀ i, H →* G i` if adjacent entries lie in distinct factors (`a.1 ≠ b.1`) and no entry lies
in the amalgamated subgroup `(φ x.1).range`. -/
def IsAlternatingWord (φ : ∀ i, H →* G i) (l : List (Σ i, G i)) : Prop :=
  l.IsChain (fun a b ↦ a.1 ≠ b.1) ∧ ∀ x ∈ l, x.2 ∉ (φ x.1).range

/-- Definitional unfolding of `Monoid.PushoutI.IsAlternatingWord`. -/
lemma isAlternatingWord_def (φ : ∀ i, H →* G i) (l : List (Σ i, G i)) :
    IsAlternatingWord φ l =
      (l.IsChain (fun a b ↦ a.1 ≠ b.1) ∧ ∀ x ∈ l, x.2 ∉ (φ x.1).range) :=
  rfl

/-- Characterization of `Monoid.PushoutI.IsAlternatingWord` as an adjacent-distinctness chain
whose entries avoid `(φ x.1).range`. -/
@[simp, grind =]
lemma isAlternatingWord_iff (φ : ∀ i, H →* G i) (l : List (Σ i, G i)) :
    IsAlternatingWord φ l ↔
      l.IsChain (fun a b ↦ a.1 ≠ b.1) ∧ ∀ x ∈ l, x.2 ∉ (φ x.1).range :=
  Iff.rfl

/-- The empty word is alternating. -/
theorem isAlternatingWord_nil (φ : ∀ i, H →* G i) :
    IsAlternatingWord φ ([] : List (Σ i, G i)) :=
  ⟨List.isChain_nil, fun _ hx ↦ (List.not_mem_nil hx).elim⟩

/-- A singleton word `[x]` is alternating if and only if `x.2 ∉ (φ x.1).range`. -/
theorem isAlternatingWord_singleton (φ : ∀ i, H →* G i) (x : Σ i, G i) :
    IsAlternatingWord φ [x] ↔ x.2 ∉ (φ x.1).range := by
  simp [isAlternatingWord_iff]

/-- Cons characterization of `IsAlternatingWord`. -/
theorem isAlternatingWord_cons (φ : ∀ i, H →* G i) (x : Σ i, G i) (l : List (Σ i, G i)) :
    IsAlternatingWord φ (x :: l) ↔
      (∀ y ∈ l.head?, x.1 ≠ y.1) ∧ x.2 ∉ (φ x.1).range ∧ IsAlternatingWord φ l := by
  simp only [isAlternatingWord_iff, List.isChain_cons, List.forall_mem_cons]
  tauto

/-- Two-step cons characterization of `IsAlternatingWord`. -/
theorem isAlternatingWord_cons_cons (φ : ∀ i, H →* G i)
    (x y : Σ i, G i) (l : List (Σ i, G i)) :
    IsAlternatingWord φ (x :: y :: l) ↔
      x.1 ≠ y.1 ∧ x.2 ∉ (φ x.1).range ∧ IsAlternatingWord φ (y :: l) := by
  rw [isAlternatingWord_cons]
  simp only [List.head?_cons, Option.mem_some_iff, forall_eq']

/-- The tail of an alternating word is alternating. -/
theorem IsAlternatingWord.tail {φ : ∀ i, H →* G i} {x : Σ i, G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ (x :: l)) : IsAlternatingWord φ l :=
  (isAlternatingWord_cons φ x l).mp h |>.2.2

/-- Every letter of an alternating word is non-identity in its factor group. -/
theorem IsAlternatingWord.ne_one {φ : ∀ i, H →* G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ l) {x : Σ i, G i} (hx : x ∈ l) : x.2 ≠ 1 :=
  fun hx1 ↦ h.2 x hx (hx1 ▸ (φ x.1).range.one_mem)

/-- Reversing a word preserves `IsAlternatingWord`. -/
theorem isAlternatingWord_reverse (φ : ∀ i, H →* G i) (l : List (Σ i, G i)) :
    IsAlternatingWord φ l.reverse ↔ IsAlternatingWord φ l := by
  simp only [isAlternatingWord_iff, List.isChain_reverse, List.mem_reverse]
  constructor <;> rintro ⟨hc, hm⟩ <;> exact ⟨hc.imp fun _ _ h ↦ h.symm, hm⟩

/-- If `l` is an alternating word, then `l.reverse` is also alternating. -/
theorem IsAlternatingWord.reverse {φ : ∀ i, H →* G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ l) : IsAlternatingWord φ l.reverse :=
  (isAlternatingWord_reverse φ l).mpr h

/-- Concatenation characterization of `IsAlternatingWord`. -/
theorem isAlternatingWord_append (φ : ∀ i, H →* G i) (l₁ l₂ : List (Σ i, G i)) :
    IsAlternatingWord φ (l₁ ++ l₂) ↔
      IsAlternatingWord φ l₁ ∧ IsAlternatingWord φ l₂ ∧
        ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, x.1 ≠ y.1 := by
  simp only [isAlternatingWord_iff, List.isChain_append, List.mem_append]
  constructor
  · rintro ⟨⟨hc₁, hc₂, hconn⟩, hm⟩
    exact ⟨⟨hc₁, fun x hx ↦ hm x (Or.inl hx)⟩, ⟨hc₂, fun y hy ↦ hm y (Or.inr hy)⟩, hconn⟩
  · rintro ⟨⟨hc₁, hm₁⟩, ⟨hc₂, hm₂⟩, hconn⟩
    exact ⟨⟨hc₁, hc₂, hconn⟩, fun x hx ↦ hx.elim (hm₁ x) (hm₂ x)⟩

/-- Concatenating two alternating words whose boundary indices differ yields an alternating word. -/
theorem IsAlternatingWord.append {φ : ∀ i, H →* G i} {l₁ l₂ : List (Σ i, G i)}
    (h₁ : IsAlternatingWord φ l₁) (h₂ : IsAlternatingWord φ l₂)
    (hconn : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, x.1 ≠ y.1) :
    IsAlternatingWord φ (l₁ ++ l₂) :=
  (isAlternatingWord_append φ l₁ l₂).mpr ⟨h₁, h₂, hconn⟩

/-- Reversing an alternating word and inverting each letter preserves `IsAlternatingWord`. -/
theorem IsAlternatingWord.reverse_map_inv {φ : ∀ i, H →* G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ l) :
    IsAlternatingWord φ (l.reverse.map fun x : Σ i, G i ↦ ⟨x.1, x.2⁻¹⟩) := by
  have hrev := h.reverse
  refine ⟨(List.isChain_map _).mpr hrev.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  simpa only [inv_mem_iff] using hrev.2 x hx

/-- Convert an alternating word to a reduced coproduct word `Monoid.CoprodI.Word G`. -/
def IsAlternatingWord.toWord {φ : ∀ i, H →* G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ l) : Monoid.CoprodI.Word G where
  toList := l
  ne_one _ hx := h.ne_one hx
  chain_ne := h.1

/-- The underlying list of `h.toWord` is `l`. -/
@[simp]
lemma IsAlternatingWord.toWord_toList {φ : ∀ i, H →* G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ l) : h.toWord.toList = l :=
  rfl

/-- The reduced coproduct word `h.toWord` satisfies `Monoid.PushoutI.Reduced φ`. -/
lemma IsAlternatingWord.reduced_toWord {φ : ∀ i, H →* G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ l) : Reduced φ h.toWord :=
  fun _ hx ↦ h.2 _ hx

/-- Evaluating `ofCoprodI` on `h.toWord.prod` equals `(l.map fun x ↦ of x.1 x.2).prod`. -/
@[simp]
lemma IsAlternatingWord.ofCoprodI_toWord_prod {φ : ∀ i, H →* G i} {l : List (Σ i, G i)}
    (h : IsAlternatingWord φ l) :
    ofCoprodI (φ := φ) h.toWord.prod = (l.map fun x ↦ of (φ := φ) x.1 x.2).prod := by
  rw [Monoid.CoprodI.Word.prod, map_list_prod, List.map_map]
  rfl

/-- A nonempty alternating reduced word over an injective group span has product outside
`(base φ).range`. -/
theorem alternatingProd_notMem_range_base {φ : ∀ i, H →* G i}
    (hφ : ∀ i, Function.Injective (φ i)) {l : List (Σ i, G i)}
    (hl : IsAlternatingWord φ l) (hne : l ≠ []) :
    (l.map fun x ↦ of (φ := φ) x.1 x.2).prod ∉ (base φ).range := by
  intro hmem
  rw [← hl.ofCoprodI_toWord_prod] at hmem
  have hempty : hl.toWord = Monoid.CoprodI.Word.empty :=
    hl.reduced_toWord.eq_empty_of_mem_range hφ hmem
  exact hne (by rw [← hl.toWord_toList, hempty]; rfl)

/-- A nonempty alternating reduced word over an injective group span has non-identity product. -/
theorem alternatingProd_ne_one {φ : ∀ i, H →* G i}
    (hφ : ∀ i, Function.Injective (φ i)) {l : List (Σ i, G i)}
    (hl : IsAlternatingWord φ l) (hne : l ≠ []) :
    (l.map fun x ↦ of (φ := φ) x.1 x.2).prod ≠ 1 :=
  fun h1 ↦ alternatingProd_notMem_range_base hφ hl hne (h1 ▸ (base φ).range.one_mem)

private lemma notMem_range_of_isComplement_right {K : Type*} [Group K] {R S : Set K}
    (h1 : 1 ∈ S) (hRS : Subgroup.IsComplement R S) {g : K} (hgS : g ∈ S) (hg1 : g ≠ 1)
    {H₀ : Subgroup K} (hHR : (H₀ : Set K) = R) : g ∉ H₀ := by
  intro hgH
  have hR1 : (1 : K) ∈ R := hHR ▸ H₀.one_mem
  have hgR : g ∈ R := hHR ▸ hgH
  have heq : (⟨⟨1, hR1⟩, ⟨g, hgS⟩⟩ : R × S) = ⟨⟨g, hgR⟩, ⟨1, h1⟩⟩ :=
    hRS.1 ((one_mul g).trans (mul_one g).symm)
  exact hg1 (congrArg (fun p : R × S ↦ (p.1 : K)) heq).symm

/-- Every element `g : PushoutI φ` outside `(base φ).range` is the product of a nonempty
alternating reduced word `l`. -/
theorem exists_alternatingProd_eq_of_notMem_range_base {φ : ∀ i, H →* G i}
    (hφ : ∀ i, Function.Injective (φ i)) {g : PushoutI φ} (hg : g ∉ (base φ).range) :
    ∃ l : List (Σ i, G i),
      l ≠ [] ∧ IsAlternatingWord φ l ∧ (l.map fun x ↦ of (φ := φ) x.1 x.2).prod = g := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hφ
  set w : NormalWord d := NormalWord.equiv g
  have hwprod : w.prod = g := NormalWord.equiv.symm_apply_apply g
  have hmem_not : ∀ x ∈ w.toList, x.2 ∉ (φ x.1).range := by
    rintro ⟨i, a⟩ ha
    exact notMem_range_of_isComplement_right (d.one_mem i) (d.compl i)
      (w.normalized i a ha) (w.ne_one ⟨i, a⟩ ha) rfl
  rcases hlist : w.toList with _ | ⟨⟨i, a⟩, t⟩
  · exfalso
    apply hg
    refine ⟨w.head, ?_⟩
    rw [← hwprod, NormalWord.prod, Monoid.CoprodI.Word.prod, hlist]
    simp
  · refine ⟨⟨i, φ i w.head * a⟩ :: t, List.cons_ne_nil _ _, ?_, ?_⟩
    · rw [isAlternatingWord_cons]
      have hchain : (⟨i, a⟩ :: t).IsChain (fun u v ↦ u.1 ≠ v.1) := hlist ▸ w.chain_ne
      have ht : IsAlternatingWord φ t :=
        ⟨(List.isChain_cons.mp hchain).2, fun y hy ↦
          hmem_not y (hlist ▸ List.mem_cons_of_mem _ hy)⟩
      have ha_not : a ∉ (φ i).range := hmem_not ⟨i, a⟩ (hlist ▸ List.mem_cons_self)
      refine ⟨fun y hy ↦ (List.isChain_cons.mp hchain).1 y hy, ?_, ht⟩
      intro hmem
      apply ha_not
      have hsub := (φ i).range.mul_mem (inv_mem (MonoidHom.mem_range.mpr ⟨w.head, rfl⟩)) hmem
      simpa only [inv_mul_cancel_left] using hsub
    · calc
        ((⟨i, φ i w.head * a⟩ :: t).map fun x ↦ of (φ := φ) x.1 x.2).prod
            = of i (φ i w.head * a) * (t.map fun x ↦ of (φ := φ) x.1 x.2).prod := by
          simp only [List.map_cons, List.prod_cons]
        _ = base φ w.head * (of i a * (t.map fun x ↦ of (φ := φ) x.1 x.2).prod) := by
          rw [map_mul, of_apply_eq_base, mul_assoc]
        _ = base φ w.head * ofCoprodI w.toWord.prod := by
          congr 1
          rw [Monoid.CoprodI.Word.prod, map_list_prod, List.map_map, hlist]
          simp only [List.map_cons, List.prod_cons, Function.comp_def, ofCoprodI_of]
        _ = g := hwprod

/-- Two alternating reduced words with equal products in `Monoid.PushoutI φ` traverse the exact
same sequence of factor indices. -/
theorem map_fst_eq_of_alternatingProd_eq {φ : ∀ i, H →* G i}
    (hφ : ∀ i, Function.Injective (φ i))
    {l₁ l₂ : List (Σ i, G i)} (hl₁ : IsAlternatingWord φ l₁) (hl₂ : IsAlternatingWord φ l₂)
    (heq : (l₁.map fun x ↦ of (φ := φ) x.1 x.2).prod =
      (l₂.map fun x ↦ of (φ := φ) x.1 x.2).prod) :
    l₁.map Sigma.fst = l₂.map Sigma.fst := by
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hφ
  obtain ⟨w₁, hw₁prod, hw₁map⟩ := hl₁.reduced_toWord.exists_normalWord_prod_eq d
  obtain ⟨w₂, hw₂prod, hw₂map⟩ := hl₂.reduced_toWord.exists_normalWord_prod_eq d
  have hw : w₁ = w₂ := NormalWord.prod_injective
    (by rw [hw₁prod, hw₂prod, hl₁.ofCoprodI_toWord_prod, hl₂.ofCoprodI_toWord_prod, heq])
  rw [← hl₁.toWord_toList, ← hw₁map, hw, hw₂map, hl₂.toWord_toList]

end AlternatingWord

section SerreNormalForm

variable {ι H : Type*} {G : ι → Type*} [Group H] [∀ i, Group (G i)]

private lemma isComplement_range_inv {K : Type*} [Group K] {R T : Set K}
    (hT : Subgroup.IsComplement T R) (hR : ∀ x : K, x ∈ R → x⁻¹ ∈ R) :
    Subgroup.IsComplement R {x : K | x⁻¹ ∈ T} := by
  let S : Set K := {x : K | x⁻¹ ∈ T}
  let e₁ : R × S ≃ T × R :=
    { toFun := fun p ↦ (⟨p.2.val⁻¹, p.2.property⟩, ⟨p.1.val⁻¹, hR p.1.val p.1.property⟩)
      invFun := fun q ↦ (⟨q.2.val⁻¹, hR q.2.val q.2.property⟩,
        ⟨q.1.val⁻¹, show (q.1.val⁻¹)⁻¹ ∈ T by rw [inv_inv]; exact q.1.property⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp }
  let e₂ : K ≃ K := Equiv.inv K
  have hcomp : (e₂ ∘ fun p : R × S ↦ p.1.val * p.2.val) =
      (fun q : T × R ↦ q.1.val * q.2.val) ∘ e₁ := by
    ext ⟨⟨r, _⟩, ⟨s, _⟩⟩
    exact mul_inv_rev r s
  rw [Subgroup.IsComplement, ← e₂.comp_bijective, hcomp, Equiv.bijective_comp]
  exact hT

private lemma notMem_range_of_mem_leftTransversal {φ : ∀ i, H →* G i}
    {T : ∀ i, Set (G i)} (hT1 : ∀ i, 1 ∈ T i)
    (hT : ∀ i, Subgroup.IsComplement (T i) (φ i).range)
    {i : ι} {g : G i} (hg : g ∈ T i \ {1}) : g ∉ (φ i).range := by
  intro hgR
  have heq : (⟨⟨g, hg.1⟩, ⟨1, (φ i).range.one_mem⟩⟩ : T i × (φ i).range) =
      ⟨⟨1, hT1 i⟩, ⟨g, hgR⟩⟩ :=
    (hT i).1 ((mul_one g).trans (one_mul g).symm)
  exact hg.2 (congrArg (fun p : T i × (φ i).range ↦ (p.1 : G i)) heq)

/-- Every word `l` whose adjacent entries lie in distinct factors and whose entries lie in
`T i \ {1}` for left-coset transversals `T i` containing `1` is an alternating reduced word. -/
theorem isAlternatingWord_of_mem_leftTransversal {φ : ∀ i, H →* G i}
    {T : ∀ i, Set (G i)} (hT1 : ∀ i, 1 ∈ T i)
    (hT : ∀ i, Subgroup.IsComplement (T i) (φ i).range)
    {l : List (Σ i, G i)} (hchain : l.IsChain (fun a b ↦ a.1 ≠ b.1))
    (hmem : ∀ x ∈ l, x.2 ∈ T x.1 \ {1}) :
    IsAlternatingWord φ l :=
  ⟨hchain, fun x hx ↦ notMem_range_of_mem_leftTransversal hT1 hT (hmem x hx)⟩

/-- Every indexed group span admits a family of left-coset transversals containing `1`. -/
theorem exists_leftTransversal_one (φ : ∀ i, H →* G i) :
    ∃ T : ∀ i, Set (G i), (∀ i, 1 ∈ T i) ∧ (∀ i, Subgroup.IsComplement (T i) (φ i).range) := by
  choose T hT using fun i ↦ (φ i).range.exists_isComplement_left 1
  exact ⟨T, fun i ↦ (hT i).2, fun i ↦ (hT i).1⟩

private noncomputable def invTransversal {φ : ∀ i, H →* G i}
    (hφ : ∀ i, Function.Injective (φ i))
    {T : ∀ i, Set (G i)} (hT1 : ∀ i, 1 ∈ T i)
    (hT : ∀ i, Subgroup.IsComplement (T i) (φ i).range) :
    NormalWord.Transversal φ where
  injective := hφ
  set i := {x : G i | x⁻¹ ∈ T i}
  one_mem i := show (1 : G i)⁻¹ ∈ T i by rw [inv_one]; exact hT1 i
  compl i := isComplement_range_inv (hT i) (fun _ hx ↦ inv_mem hx)

private lemma inv_list_prod_map_of (φ : ∀ i, H →* G i) (l : List (Σ i, G i)) :
    (l.map fun x ↦ of (φ := φ) x.1 x.2).prod⁻¹ =
      ((l.reverse.map (fun x : Σ i, G i ↦ (⟨x.1, x.2⁻¹⟩ : Σ i, G i))).map
        fun x ↦ of (φ := φ) x.1 x.2).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one] at ih ⊢
    rw [ih, ← map_inv]

/-- **Serre's right-base normal form**: given left-coset transversals `T i` to `(φ i).range`
containing `1` for an injective group span `φ`, every `g : PushoutI φ` has a unique representation
`(l, h)` with `l : List (Σ i, G i)` alternating (`l.IsChain (fun a b ↦ a.1 ≠ b.1)` and
`∀ x ∈ l, x.2 ∈ T x.1 \ {1}`), `h : H`, and `g = (l.map fun x ↦ of x.1 x.2).prod * base φ h`. -/
theorem existsUnique_serreNormalForm {φ : ∀ i, H →* G i}
    (hφ : ∀ i, Function.Injective (φ i))
    {T : ∀ i, Set (G i)} (hT1 : ∀ i, 1 ∈ T i)
    (hT : ∀ i, Subgroup.IsComplement (T i) (φ i).range)
    (g : PushoutI φ) :
    ∃! p : List (Σ i, G i) × H,
      p.1.IsChain (fun a b ↦ a.1 ≠ b.1) ∧
        (∀ x ∈ p.1, x.2 ∈ T x.1 \ {1}) ∧
        g = (p.1.map fun x ↦ of (φ := φ) x.1 x.2).prod * base φ p.2 := by
  classical
  let d : NormalWord.Transversal φ := invTransversal hφ hT1 hT
  let w : NormalWord d := NormalWord.equiv g⁻¹
  have hwprod : w.prod = g⁻¹ := NormalWord.equiv.symm_apply_apply g⁻¹
  let l : List (Σ i, G i) := w.toList.reverse.map fun x : Σ i, G i ↦ ⟨x.1, x.2⁻¹⟩
  have hchain : l.IsChain (fun a b ↦ a.1 ≠ b.1) :=
    (List.isChain_map _).mpr (List.isChain_reverse.mpr (w.chain_ne.imp fun _ _ h ↦ h.symm))
  have hmem : ∀ x ∈ l, x.2 ∈ T x.1 \ {1} := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx' : x ∈ w.toList := List.mem_reverse.mp hx
    refine ⟨w.normalized x.1 x.2 hx', ?_⟩
    simpa only [Set.mem_singleton_iff, inv_eq_one] using w.ne_one x hx'
  have hprod_eq : g = (l.map fun x ↦ of (φ := φ) x.1 x.2).prod * base φ w.head⁻¹ := by
    have hofw : ofCoprodI (φ := φ) w.toWord.prod =
        (w.toList.map fun x ↦ of (φ := φ) x.1 x.2).prod := by
      rw [Monoid.CoprodI.Word.prod, map_list_prod, List.map_map]
      rfl
    have hinv := congrArg Inv.inv hwprod
    rw [inv_inv] at hinv
    rw [← hinv, NormalWord.prod, hofw, mul_inv_rev, map_inv, inv_list_prod_map_of]
  refine ⟨(l, w.head⁻¹), ⟨hchain, hmem, hprod_eq⟩, ?_⟩
  rintro ⟨l', h'⟩ ⟨hchain', hmem', hprod'⟩
  let w' : NormalWord d :=
    { toList := l'.reverse.map fun x : Σ i, G i ↦ ⟨x.1, x.2⁻¹⟩
      ne_one := fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        simpa only [ne_eq, Set.mem_singleton_iff, inv_eq_one] using
          (hmem' x (List.mem_reverse.mp hx)).2
      chain_ne := (List.isChain_map _).mpr
        (List.isChain_reverse.mpr (hchain'.imp fun _ _ h ↦ h.symm))
      head := h'⁻¹
      normalized := fun i a ha ↦ by
        obtain ⟨⟨j, b⟩, hx, hmk⟩ := List.mem_map.mp ha
        cases hmk
        change (b⁻¹)⁻¹ ∈ T j
        rw [inv_inv]
        exact (hmem' ⟨j, b⟩ (List.mem_reverse.mp hx)).1 }
  have hw'_prod : w'.prod = w.prod := by
    have hofw' : ofCoprodI (φ := φ) w'.toWord.prod =
        (w'.toList.map fun x ↦ of (φ := φ) x.1 x.2).prod := by
      rw [Monoid.CoprodI.Word.prod, map_list_prod, List.map_map]
      rfl
    rw [hwprod, hprod', mul_inv_rev, ← map_inv, inv_list_prod_map_of]
    rw [NormalWord.prod, hofw']
  have hww' : w' = w := NormalWord.prod_injective hw'_prod
  have hh : h' = w.head⁻¹ := by
    have hhead : h'⁻¹ = w.head := congrArg NormalWord.head hww'
    rw [← inv_inv h', hhead]
  have hl : l' = l := by
    have hlist : w'.toList = w.toList := congrArg (fun u : NormalWord d ↦ u.toList) hww'
    have hmap := congrArg (List.map fun x : Σ i, G i ↦ (⟨x.1, x.2⁻¹⟩ : Σ i, G i)) hlist
    have hrev : l'.reverse = w.toList.map fun x : Σ i, G i ↦ ⟨x.1, x.2⁻¹⟩ := by
      simpa [w', List.map_map, Function.comp_def] using hmap
    simpa [l, List.reverse_reverse, List.map_reverse] using congrArg List.reverse hrev
  exact Prod.ext hl hh

/-- In Serre's right-base normal form `g = (l.map fun x ↦ of x.1 x.2).prod * base φ h`, the
element `g` belongs to `(base φ).range` if and only if `l = []`. -/
theorem mem_range_base_iff_nil_of_serreNormalForm {φ : ∀ i, H →* G i}
    (hφ : ∀ i, Function.Injective (φ i))
    {T : ∀ i, Set (G i)} (hT1 : ∀ i, 1 ∈ T i)
    (hT : ∀ i, Subgroup.IsComplement (T i) (φ i).range)
    {g : PushoutI φ} {l : List (Σ i, G i)} {h : H}
    (hchain : l.IsChain (fun a b ↦ a.1 ≠ b.1))
    (hmem : ∀ x ∈ l, x.2 ∈ T x.1 \ {1})
    (hg : g = (l.map fun x ↦ of (φ := φ) x.1 x.2).prod * base φ h) :
    g ∈ (base φ).range ↔ l = [] := by
  constructor
  · rintro ⟨h', hh'⟩
    have huniq := (existsUnique_serreNormalForm hφ hT1 hT g).unique
      (y₁ := (l, h)) (y₂ := ([], h'))
      ⟨hchain, hmem, hg⟩
      ⟨List.isChain_nil, fun _ hx ↦ (List.not_mem_nil hx).elim, by
        simp only [List.map_nil, List.prod_nil, one_mul, hh']⟩
    exact congrArg Prod.fst huniq
  · rintro rfl
    exact ⟨h, by simpa only [List.map_nil, List.prod_nil, one_mul] using hg.symm⟩

end SerreNormalForm

end Monoid.PushoutI

namespace Group

namespace ThreeFactorPushout

universe u

/-- Canonical group structure on a `Fin (n + 1)`-indexed family built with `Fin.cons`. -/
@[instance_reducible]
scoped instance instGroupFinCons {n : ℕ} {G₀ : Type u} {G : Fin n → Type u}
    [Group G₀] [∀ i, Group (G i)] (i : Fin (n + 1)) :
    Group (Fin.cons (α := fun _ ↦ Type u) G₀ G i) :=
  Fin.cases (motive := fun i ↦ Group (Fin.cons (α := fun _ ↦ Type u) G₀ G i))
    ‹Group G₀› (fun j ↦ ‹∀ i, Group (G i)› j) i

/-- Vacuous group structure on a `Fin 0`-indexed family built with `finZeroElim`. -/
@[instance_reducible]
scoped instance instGroupFinZeroElim (i : Fin 0) :
    Group (finZeroElim (α := fun _ ↦ Type u) i) :=
  finZeroElim (α := fun j ↦ Group (finZeroElim (α := fun _ ↦ Type u) j)) i

end ThreeFactorPushout

section ThreeFactorPushout

open scoped Group.ThreeFactorPushout

universe uH u u₁₂ uG

/-- Lowering the target universe of a `Group.IsPushoutSquare` via `ULift`. -/
theorem IsPushoutSquare.uliftDown {G₀ G₁ G₂ G : Type*}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₁₂ uG} i₁ i₂ j₁ j₂) :
    IsPushoutSquare.{u₁₂} i₁ i₂ j₁ j₂ := by
  rw [isPushoutSquare_iff]
  refine ⟨h.isCommutingSquare, fun {K} _ f₁ f₂ hf ↦ ?_⟩
  let e : K ≃* ULift.{uG} K := (MulEquiv.ulift).symm
  obtain ⟨Φ', ⟨hΦ₁', hΦ₂'⟩, huniq⟩ :=
    h.existsUnique ((e : K →* ULift.{uG} K).comp f₁)
      ((e : K →* ULift.{uG} K).comp f₂) (hf.comp (e : K →* ULift.{uG} K))
  refine ⟨(e.symm : ULift.{uG} K →* K).comp Φ', ⟨?_, ?_⟩, fun Ψ ⟨hΨ₁, hΨ₂⟩ ↦ ?_⟩
  · ext x; exact congrArg ULift.down (DFunLike.congr_fun hΦ₁' x)
  · ext y; exact congrArg ULift.down (DFunLike.congr_fun hΦ₂' y)
  · have hΨ' : (e : K →* ULift.{uG} K).comp Ψ = Φ' :=
      huniq ((e : K →* ULift.{uG} K).comp Ψ) ⟨by rw [MonoidHom.comp_assoc, hΨ₁],
        by rw [MonoidHom.comp_assoc, hΨ₂]⟩
    ext g; exact congrArg ULift.down (DFunLike.congr_fun hΨ' g)

/-- Canonical group isomorphism between the three-factor amalgamated pushout
`Monoid.PushoutI (Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim)))` and an iterated binary
pushout apex `G` built from `Group.IsPushoutSquare i₁ i₂ k₁ k₂` (apex `G₁₂`) followed by
`Group.IsPushoutSquare i₀ (k₁.comp i₁) j₀ j₁₂` (apex `G`). -/
noncomputable def IsPushoutSquare.threeFactorPushoutIEquiv
    {H : Type uH} {G₀ G₁ G₂ : Type u} {G₁₂ : Type u₁₂} {G : Type uG}
    [Group H] [Group G₀] [Group G₁] [Group G₂] [Group G₁₂] [Group G]
    {i₀ : H →* G₀} {i₁ : H →* G₁} {i₂ : H →* G₂}
    {k₁ : G₁ →* G₁₂} {k₂ : G₂ →* G₁₂}
    {j₀ : G₀ →* G} {j₁₂ : G₁₂ →* G}
    (h12 : IsPushoutSquare.{max u₁₂ (max u uH)} i₁ i₂ k₁ k₂)
    (h0 : IsPushoutSquare.{max uG (max u uH)} i₀ (k₁.comp i₁) j₀ j₁₂) :
    Monoid.PushoutI (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
      (Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) ≃* G := by
  let Gfam : Fin 3 → Type u := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim))
  let φ : ∀ i : Fin 3, H →* Gfam i := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))
  let P := Monoid.PushoutI φ
  let of₀ : G₀ →* P := Monoid.PushoutI.of (φ := φ) 0
  let of₁ : G₁ →* P := Monoid.PushoutI.of (φ := φ) 1
  let of₂ : G₂ →* P := Monoid.PushoutI.of (φ := φ) 2
  let fwdFam : ∀ i : Fin 3, Gfam i →* G :=
    Fin.cases (motive := fun i ↦ Gfam i →* G) j₀
      (Fin.cases (j₁₂.comp k₁) (Fin.cases (j₁₂.comp k₂) finZeroElim))
  have hfwdComm : ∀ i : Fin 3, (fwdFam i).comp (φ i) = j₀.comp i₀ := by
    intro i
    refine Fin.cases rfl (Fin.cases ?_ (Fin.cases ?_ finZeroElim)) i
    · ext x
      change j₁₂ (k₁ (i₁ x)) = j₀ (i₀ x)
      rw [← MonoidHom.comp_apply k₁ i₁, ← h0.isCommutingSquare.apply_eq x]
    · ext x
      change j₁₂ (k₂ (i₂ x)) = j₀ (i₀ x)
      rw [← h12.isCommutingSquare.apply_eq x, ← MonoidHom.comp_apply k₁ i₁,
        ← h0.isCommutingSquare.apply_eq x]
  let fwd : P →* G := Monoid.PushoutI.lift fwdFam (j₀.comp i₀) hfwdComm
  have hfwd₀ (x : G₀) : fwd (of₀ x) = j₀ x :=
    Monoid.PushoutI.lift_of fwdFam (j₀.comp i₀) hfwdComm (i := 0) x
  have hfwd₁ (x : G₁) : fwd (of₁ x) = j₁₂ (k₁ x) :=
    Monoid.PushoutI.lift_of fwdFam (j₀.comp i₀) hfwdComm (i := 1) x
  have hfwd₂ (y : G₂) : fwd (of₂ y) = j₁₂ (k₂ y) :=
    Monoid.PushoutI.lift_of fwdFam (j₀.comp i₀) hfwdComm (i := 2) y
  let uP : P ≃* ULift.{u₁₂} P := (MulEquiv.ulift).symm
  have hkPComm : i₁.IsCommutingSquare i₂
      ((uP : P →* ULift.{u₁₂} P).comp of₁) ((uP : P →* ULift.{u₁₂} P).comp of₂) := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro x
    exact congrArg uP ((Monoid.PushoutI.of_apply_eq_base φ 1 x).trans
      (Monoid.PushoutI.of_apply_eq_base φ 2 x).symm)
  let kP' : G₁₂ →* ULift.{u₁₂} P :=
    h12.desc ((uP : P →* ULift.{u₁₂} P).comp of₁) ((uP : P →* ULift.{u₁₂} P).comp of₂) hkPComm
  let kP : G₁₂ →* P := (uP.symm : ULift.{u₁₂} P →* P).comp kP'
  have hkP₁ (x : G₁) : kP (k₁ x) = of₁ x := by
    change uP.symm (kP' (k₁ x)) = of₁ x
    rw [h12.desc_apply_left]
    exact uP.symm_apply_apply (of₁ x)
  have hkP₂ (y : G₂) : kP (k₂ y) = of₂ y := by
    change uP.symm (kP' (k₂ y)) = of₂ y
    rw [h12.desc_apply_right]
    exact uP.symm_apply_apply (of₂ y)
  let uPG : P ≃* ULift.{uG} P := (MulEquiv.ulift).symm
  have hbwdComm : i₀.IsCommutingSquare (k₁.comp i₁)
      ((uPG : P →* ULift.{uG} P).comp of₀) ((uPG : P →* ULift.{uG} P).comp kP) := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro x
    change uPG (of₀ (i₀ x)) = uPG (kP (k₁ (i₁ x)))
    rw [hkP₁]
    exact congrArg uPG ((Monoid.PushoutI.of_apply_eq_base φ 0 x).trans
      (Monoid.PushoutI.of_apply_eq_base φ 1 x).symm)
  let bwd' : G →* ULift.{uG} P :=
    h0.desc ((uPG : P →* ULift.{uG} P).comp of₀) ((uPG : P →* ULift.{uG} P).comp kP) hbwdComm
  let bwd : G →* P := (uPG.symm : ULift.{uG} P →* P).comp bwd'
  have hbwd₀ (x : G₀) : bwd (j₀ x) = of₀ x := by
    change uPG.symm (bwd' (j₀ x)) = of₀ x
    rw [h0.desc_apply_left]
    exact uPG.symm_apply_apply (of₀ x)
  have hbwd₁₂ (z : G₁₂) : bwd (j₁₂ z) = kP z := by
    change uPG.symm (bwd' (j₁₂ z)) = kP z
    rw [h0.desc_apply_right]
    exact uPG.symm_apply_apply (kP z)
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · have h₀ : (bwd.comp fwd).comp of₀ = of₀ := MonoidHom.ext fun x ↦ by
      change bwd (fwd (of₀ x)) = of₀ x; rw [hfwd₀, hbwd₀]
    have h₁ : (bwd.comp fwd).comp of₁ = of₁ := MonoidHom.ext fun x ↦ by
      change bwd (fwd (of₁ x)) = of₁ x; rw [hfwd₁, hbwd₁₂, hkP₁]
    have h₂ : (bwd.comp fwd).comp of₂ = of₂ := MonoidHom.ext fun y ↦ by
      change bwd (fwd (of₂ y)) = of₂ y; rw [hfwd₂, hbwd₁₂, hkP₂]
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    match i with
    | ⟨0, _⟩ => exact h₀
    | ⟨1, _⟩ => exact h₁
    | ⟨2, _⟩ => exact h₂
  · have h12' : IsPushoutSquare.{u₁₂} i₁ i₂ k₁ k₂ := h12.uliftDown.{u₁₂, max u uH}
    have h0' : IsPushoutSquare.{uG} i₀ (k₁.comp i₁) j₀ j₁₂ := h0.uliftDown.{uG, max u uH}
    refine h0'.hom_ext (MonoidHom.ext fun x ↦ ?_) (h12'.hom_ext (MonoidHom.ext fun x ↦ ?_)
      (MonoidHom.ext fun y ↦ ?_))
    · change fwd (bwd (j₀ x)) = j₀ x; rw [hbwd₀, hfwd₀]
    · change fwd (bwd (j₁₂ (k₁ x))) = j₁₂ (k₁ x); rw [hbwd₁₂, hkP₁, hfwd₁]
    · change fwd (bwd (j₁₂ (k₂ y))) = j₁₂ (k₂ y); rw [hbwd₁₂, hkP₂, hfwd₂]

section ThreeFactorSimp

variable {H : Type uH} {G₀ G₁ G₂ : Type u} {G₁₂ : Type u₁₂} {G : Type uG}
  [Group H] [Group G₀] [Group G₁] [Group G₂] [Group G₁₂] [Group G]
  {i₀ : H →* G₀} {i₁ : H →* G₁} {i₂ : H →* G₂}
  {k₁ : G₁ →* G₁₂} {k₂ : G₂ →* G₁₂}
  {j₀ : G₀ →* G} {j₁₂ : G₁₂ →* G}
  (h12 : IsPushoutSquare.{max u₁₂ (max u uH)} i₁ i₂ k₁ k₂)
  (h0 : IsPushoutSquare.{max uG (max u uH)} i₀ (k₁.comp i₁) j₀ j₁₂)

/-- Evaluating `threeFactorPushoutIEquiv` on `of 0 x` yields `j₀ x`. -/
@[simp]
theorem IsPushoutSquare.threeFactorPushoutIEquiv_of_zero (x : G₀) :
    h12.threeFactorPushoutIEquiv h0
      (Monoid.PushoutI.of
        (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
        (φ := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) 0 x) = j₀ x := by
  dsimp only [threeFactorPushoutIEquiv]
  rw [MonoidHom.toMulEquiv_apply]
  exact Monoid.PushoutI.lift_of
    (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim))) _ _ _ (i := 0) x

/-- Evaluating `threeFactorPushoutIEquiv` on `of 1 x` yields `j₁₂ (k₁ x)`. -/
@[simp]
theorem IsPushoutSquare.threeFactorPushoutIEquiv_of_one (x : G₁) :
    h12.threeFactorPushoutIEquiv h0
      (Monoid.PushoutI.of
        (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
        (φ := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) 1 x) = j₁₂ (k₁ x) := by
  dsimp only [threeFactorPushoutIEquiv]
  rw [MonoidHom.toMulEquiv_apply]
  exact Monoid.PushoutI.lift_of
    (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim))) _ _ _ (i := 1) x

/-- Evaluating `threeFactorPushoutIEquiv` on `of 2 y` yields `j₁₂ (k₂ y)`. -/
@[simp]
theorem IsPushoutSquare.threeFactorPushoutIEquiv_of_two (y : G₂) :
    h12.threeFactorPushoutIEquiv h0
      (Monoid.PushoutI.of
        (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
        (φ := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) 2 y) = j₁₂ (k₂ y) := by
  dsimp only [threeFactorPushoutIEquiv]
  rw [MonoidHom.toMulEquiv_apply]
  exact Monoid.PushoutI.lift_of
    (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim))) _ _ _ (i := 2) y

/-- Evaluating `threeFactorPushoutIEquiv` on `base _ z` yields `j₀ (i₀ z)`. -/
@[simp]
theorem IsPushoutSquare.threeFactorPushoutIEquiv_base (z : H) :
    h12.threeFactorPushoutIEquiv h0
      (Monoid.PushoutI.base
        (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
        (Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) z) = j₀ (i₀ z) := by
  dsimp only [threeFactorPushoutIEquiv]
  rw [MonoidHom.toMulEquiv_apply]
  exact Monoid.PushoutI.lift_base _ _ _ z

/-- Evaluating `(threeFactorPushoutIEquiv).symm` on `j₀ x` yields `of 0 x`. -/
@[simp]
theorem IsPushoutSquare.threeFactorPushoutIEquiv_symm_apply_left (x : G₀) :
    (h12.threeFactorPushoutIEquiv h0).symm (j₀ x) =
      Monoid.PushoutI.of
        (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
        (φ := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) 0 x := by
  apply (h12.threeFactorPushoutIEquiv h0).injective
  rw [MulEquiv.apply_symm_apply, threeFactorPushoutIEquiv_of_zero]

/-- Evaluating `(threeFactorPushoutIEquiv).symm` on `j₁₂ (k₁ x)` yields `of 1 x`. -/
@[simp]
theorem IsPushoutSquare.threeFactorPushoutIEquiv_symm_apply_comp_left (x : G₁) :
    (h12.threeFactorPushoutIEquiv h0).symm (j₁₂ (k₁ x)) =
      Monoid.PushoutI.of
        (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
        (φ := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) 1 x := by
  apply (h12.threeFactorPushoutIEquiv h0).injective
  rw [MulEquiv.apply_symm_apply, threeFactorPushoutIEquiv_of_one]

/-- Evaluating `(threeFactorPushoutIEquiv).symm` on `j₁₂ (k₂ y)` yields `of 2 y`. -/
@[simp]
theorem IsPushoutSquare.threeFactorPushoutIEquiv_symm_apply_comp_right (y : G₂) :
    (h12.threeFactorPushoutIEquiv h0).symm (j₁₂ (k₂ y)) =
      Monoid.PushoutI.of
        (G := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim)))
        (φ := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))) 2 y := by
  apply (h12.threeFactorPushoutIEquiv h0).injective
  rw [MulEquiv.apply_symm_apply, threeFactorPushoutIEquiv_of_two]

end ThreeFactorSimp

/-- When `i₀`, `i₁`, and `i₂` are injective, the three-factor span
`Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))` is pointwise injective. -/
theorem IsPushoutSquare.threeFactorSpan_injective
    {H : Type uH} {G₀ G₁ G₂ : Type u} [Group H] [Group G₀] [Group G₁] [Group G₂]
    {i₀ : H →* G₀} {i₁ : H →* G₁} {i₂ : H →* G₂}
    (hi₀ : Function.Injective i₀) (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) :
    let Gfam : Fin 3 → Type u := Fin.cons G₀ (Fin.cons G₁ (Fin.cons G₂ finZeroElim))
    let φ : ∀ j : Fin 3, H →* Gfam j := Fin.cons i₀ (Fin.cons i₁ (Fin.cons i₂ finZeroElim))
    ∀ i : Fin 3, Function.Injective (fun x : H ↦ φ i x) := by
  intro Gfam φ i
  match i with
  | ⟨0, _⟩ => exact hi₀
  | ⟨1, _⟩ => exact hi₁
  | ⟨2, _⟩ => exact hi₂

end ThreeFactorPushout

end Group

namespace Monoid.PushoutI

section FactorSwap

variable {H : Type*} {G : Bool → Type*} [Monoid H] [∀ b, Monoid (G b)]
  {φ : ∀ b : Bool, H →* G b}

/-- Canonical order-two factor-swapping automorphism on `Monoid.PushoutI φ` induced by a
multiplicative isomorphism `e : G false ≃* G true` intertwining `φ false` and `φ true`. -/
def factorSwap (e : G false ≃* G true)
    (he : (e : G false →* G true).comp (φ false) = φ true) :
    MulAut (PushoutI φ) :=
  let f : ∀ b : Bool, G b →* PushoutI φ :=
    Bool.rec (motive := fun b ↦ G b →* PushoutI φ)
      ((of (φ := φ) true).comp (e : G false →* G true))
      ((of (φ := φ) false).comp (e.symm : G true →* G false))
  have hf : ∀ b : Bool, (f b).comp (φ b) = base φ := by
    intro b
    cases b
    · rw [show f false = (of (φ := φ) true).comp (e : G false →* G true) from rfl,
        MonoidHom.comp_assoc, he, of_comp_eq_base]
    · ext h
      have hh' : e.symm (φ true h) = φ false h :=
        e.symm_apply_eq.mpr (DFunLike.congr_fun he h).symm
      change of (φ := φ) false (e.symm (φ true h)) = base φ h
      rw [hh', of_apply_eq_base]
  let g : PushoutI φ →* PushoutI φ := lift f (base φ) hf
  have hgg : g.comp g = MonoidHom.id (PushoutI φ) := by
    refine hom_ext_nonempty fun b ↦ ?_
    cases b
    · ext x
      change g (g (of false x)) = of false x
      simp only [g, lift_of, f]
      exact congrArg (of (φ := φ) false) (e.symm_apply_apply x)
    · ext y
      change g (g (of true y)) = of true y
      simp only [g, lift_of, f]
      exact congrArg (of (φ := φ) true) (e.apply_symm_apply y)
  MonoidHom.toMulEquiv g g hgg hgg

/-- `factorSwap` sends `of false x` to `of true (e x)`. -/
@[simp]
theorem factorSwap_of_false (e : G false ≃* G true)
    (he : (e : G false →* G true).comp (φ false) = φ true) (x : G false) :
    factorSwap e he (of false x) = of true (e x) := by
  simp only [factorSwap, MonoidHom.toMulEquiv_apply]
  exact lift_of _ _ _ x

/-- `factorSwap` sends `of true y` to `of false (e.symm y)`. -/
@[simp]
theorem factorSwap_of_true (e : G false ≃* G true)
    (he : (e : G false →* G true).comp (φ false) = φ true) (y : G true) :
    factorSwap e he (of true y) = of false (e.symm y) := by
  simp only [factorSwap, MonoidHom.toMulEquiv_apply]
  exact lift_of _ _ _ y

/-- `factorSwap` fixes the amalgamated base image `base φ h` pointwise. -/
@[simp]
theorem factorSwap_base (e : G false ≃* G true)
    (he : (e : G false →* G true).comp (φ false) = φ true) (h : H) :
    factorSwap e he (base φ h) = base φ h := by
  simp only [factorSwap, MonoidHom.toMulEquiv_apply]
  exact lift_base _ _ _ h

/-- `factorSwap` is an involution: `factorSwap e he * factorSwap e he = 1`. -/
@[simp]
theorem factorSwap_mul_self (e : G false ≃* G true)
    (he : (e : G false →* G true).comp (φ false) = φ true) :
    factorSwap e he * factorSwap e he = 1 := by
  ext x
  induction x using PushoutI.induction_on with
  | of b g => cases b <;> simp [MulAut.mul_apply]
  | base h => simp [MulAut.mul_apply]
  | mul x y hx hy =>
    simp only [MulAut.mul_apply, map_mul, MulAut.one_apply] at hx hy ⊢
    rw [hx, hy]

end FactorSwap

section BellingeriParisPushoutI

variable {H : Type*} {G : Bool → Type*} [Group H] [∀ b, Group (G b)]
  {φ : ∀ b : Bool, H →* G b}

/-- For `factorSwap`, the image of `(of false).range` is `(of true).range`. -/
theorem map_factorSwap_range_of_false (e : G false ≃* G true)
    (he : (e : G false →* G true).comp (φ false) = φ true) :
    (of (φ := φ) false).range.map (factorSwap e he).toMonoidHom = (of (φ := φ) true).range := by
  ext y
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨e x, by rw [← hy, factorSwap_of_false]⟩,
    fun ⟨y, hy⟩ ↦ ⟨of false (e.symm y), ⟨e.symm y, rfl⟩, by simpa using hy⟩⟩

/-- For `factorSwap`, the image of `(of true).range` is `(of false).range`. -/
theorem map_factorSwap_range_of_true (e : G false ≃* G true)
    (he : (e : G false →* G true).comp (φ false) = φ true) :
    (of (φ := φ) true).range.map (factorSwap e he).toMonoidHom = (of (φ := φ) false).range := by
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨_, ⟨y, rfl⟩, hx⟩ ↦ ⟨e.symm y, by rw [← hx, factorSwap_of_true]⟩,
    fun ⟨x, hx⟩ ↦ ⟨of true (e x), ⟨e x, rfl⟩, by simpa using hx⟩⟩

/-- Any automorphism `σ : MulAut (PushoutI φ)` swapping `(of false).range` and `(of true).range`
over an injective span preserves `(base φ).range`. -/
theorem range_base_map_eq_of_swap_range (hφ : ∀ b, Function.Injective (φ b))
    {σ : MulAut (PushoutI φ)}
    (hft : (of (φ := φ) false).range.map σ.toMonoidHom = (of (φ := φ) true).range)
    (htf : (of (φ := φ) true).range.map σ.toMonoidHom = (of (φ := φ) false).range) :
    (base φ).range.map σ.toMonoidHom = (base φ).range := by
  rw [← inf_of_range_eq_base_range hφ Bool.false_ne_true,
    Subgroup.map_inf_eq _ _ σ.toMonoidHom σ.injective, hft, htf, inf_comm]

private lemma mem_range_base_iff_apply_mem_range_base (hφ : ∀ b, Function.Injective (φ b))
    {σ : MulAut (PushoutI φ)}
    (hft : (of (φ := φ) false).range.map σ.toMonoidHom = (of (φ := φ) true).range)
    (htf : (of (φ := φ) true).range.map σ.toMonoidHom = (of (φ := φ) false).range)
    (x : PushoutI φ) :
    σ x ∈ (base φ).range ↔ x ∈ (base φ).range := by
  have hmap := range_base_map_eq_of_swap_range hφ hft htf
  refine ⟨fun hx ↦ ?_, fun hx ↦ hmap ▸ Subgroup.mem_map_of_mem σ.toMonoidHom hx⟩
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hmap.symm ▸ hx)
  exact (σ.injective hyx) ▸ hy

private lemma exists_flipped_alternatingProd_eq_apply (hφ : ∀ b, Function.Injective (φ b))
    {σ : MulAut (PushoutI φ)}
    (hft : (of (φ := φ) false).range.map σ.toMonoidHom = (of (φ := φ) true).range)
    (htf : (of (φ := φ) true).range.map σ.toMonoidHom = (of (φ := φ) false).range)
    {l : List (Σ b : Bool, G b)} (hl : IsAlternatingWord φ l) :
    ∃ l' : List (Σ b : Bool, G b),
      l'.map Sigma.fst = l.map (fun x ↦ !x.1) ∧
      IsAlternatingWord φ l' ∧
      (l'.map fun x ↦ of (φ := φ) x.1 x.2).prod = σ (l.map fun x ↦ of (φ := φ) x.1 x.2).prod := by
  have hletter : ∀ b : Bool, ∀ a : G b, a ∉ (φ b).range →
      ∃ a' : G (!b), a' ∉ (φ (!b)).range ∧ σ (of b a) = of (!b) a' := by
    intro b a ha
    have hσmem : σ (of b a) ∈ (of (!b)).range := by
      cases b
      · exact hft ▸ Subgroup.mem_map_of_mem σ.toMonoidHom ⟨a, rfl⟩
      · exact htf ▸ Subgroup.mem_map_of_mem σ.toMonoidHom ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := hσmem
    refine ⟨a', ?_, ha'.symm⟩
    rintro ⟨h, rfl⟩
    have hbase : σ (of b a) ∈ (base φ).range := ⟨h, by rw [← ha', of_apply_eq_base]⟩
    rw [mem_range_base_iff_apply_mem_range_base hφ hft htf] at hbase
    obtain ⟨h₀, hh₀⟩ := hbase
    exact ha ⟨h₀, of_injective hφ b ((of_apply_eq_base φ b h₀).trans hh₀)⟩
  induction l with
  | nil => exact ⟨[], rfl, isAlternatingWord_nil φ, by simp⟩
  | cons x t ih =>
    obtain ⟨a', ha'not, hσx⟩ := hletter x.1 x.2 (hl.2 x List.mem_cons_self)
    obtain ⟨t', ht'map, ht'alt, ht'prod⟩ := ih hl.tail
    refine ⟨⟨!x.1, a'⟩ :: t', by simp [ht'map], ?_, ?_⟩
    · rw [isAlternatingWord_cons]
      refine ⟨fun y hy hxy ↦ ?_, ha'not, ht'alt⟩
      have hhead : (t'.map Sigma.fst).head? = some y.1 := by
        rw [List.head?_map, hy, Option.map_some]
      rw [ht'map] at hhead
      cases ht : t with
      | nil => simp [ht] at hhead
      | cons z ts =>
        simp only [ht, List.map_cons, List.head?_cons, Option.some.injEq] at hhead
        exact ((isAlternatingWord_cons φ x t).mp hl).1 z (by simp [ht])
          (Bool.not_inj (hxy.trans hhead.symm))
    · simp only [List.map_cons, List.prod_cons, map_mul, hσx, ht'prod]

/-- **Bellingeri–Paris fixed-point theorem** on `Monoid.PushoutI`: if an automorphism `σ` swaps
the factor ranges `(of false).range` and `(of true).range` over an injective `Bool`-indexed span
`φ`, then every fixed point of `σ` lies in `(base φ).range`. -/
theorem mem_range_base_of_apply_eq (hφ : ∀ b, Function.Injective (φ b))
    {σ : MulAut (PushoutI φ)}
    (hft : (of (φ := φ) false).range.map σ.toMonoidHom = (of (φ := φ) true).range)
    (htf : (of (φ := φ) true).range.map σ.toMonoidHom = (of (φ := φ) false).range)
    {g : PushoutI φ} (hg : σ g = g) :
    g ∈ (base φ).range := by
  by_contra hnot
  obtain ⟨l, hlne, hlalt, hlprod⟩ := exists_alternatingProd_eq_of_notMem_range_base hφ hnot
  obtain ⟨l', hl'map, hl'alt, hl'prod⟩ :=
    exists_flipped_alternatingProd_eq_apply hφ hft htf hlalt
  have hfst := map_fst_eq_of_alternatingProd_eq hφ hl'alt hlalt (by rw [hl'prod, hlprod, hg])
  rw [hl'map] at hfst
  cases l with
  | nil => exact hlne rfl
  | cons x t =>
    simp only [List.map_cons, List.cons.injEq] at hfst
    exact Bool.not_ne_self x.1 hfst.1

private lemma isAlternatingWord_concat_replace_last
    {m : List (Σ i, G i)} {b : Bool} {a a' : G b}
    (hm : IsAlternatingWord φ (m ++ [⟨b, a⟩])) (ha' : a' ∉ (φ b).range) :
    IsAlternatingWord φ (m ++ [⟨b, a'⟩]) := by
  rw [isAlternatingWord_append] at hm ⊢
  refine ⟨hm.1, (isAlternatingWord_singleton φ ⟨b, a'⟩).mpr ha', fun x hx y hy ↦ ?_⟩
  simp only [List.head?_cons, Option.mem_some_iff] at hy
  subst hy
  exact hm.2.2 x hx ⟨b, a⟩ (by simp)

private lemma exists_mul_inv_of_apply_eq_inv_aux (hφ : ∀ b, Function.Injective (φ b))
    {σ : MulAut (PushoutI φ)} (hσ2 : σ * σ = 1)
    (hft : (of (φ := φ) false).range.map σ.toMonoidHom = (of (φ := φ) true).range)
    (htf : (of (φ := φ) true).range.map σ.toMonoidHom = (of (φ := φ) false).range) :
    ∀ n : ℕ, ∀ x : PushoutI φ, σ x = x⁻¹ →
      (x ∈ (base φ).range ∨
        ∃ l : List (Σ b : Bool, G b),
          l ≠ [] ∧ l.length ≤ n ∧ IsAlternatingWord φ l ∧
          (l.map fun p ↦ of (φ := φ) p.1 p.2).prod = x) →
      ∃ y : PushoutI φ, ∃ z ∈ (base φ).range, σ z = z⁻¹ ∧ x = y * z * (σ y)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hx_rep
    rcases hx_rep with hxbase | ⟨l, hlne, hllen, hlalt, hlprod⟩
    · exact ⟨1, x, hxbase, hx, by simp⟩
    · have hσ_inv : ∀ y : PushoutI φ, σ (σ y) = y := fun y ↦ by
        have h := DFunLike.congr_fun hσ2 y
        simpa [MulAut.mul_apply] using h
      obtain ⟨l', hl'map, hl'alt, hl'prod⟩ :=
        exists_flipped_alternatingProd_eq_apply hφ hft htf hlalt
      have hlinv_alt : IsAlternatingWord φ
          (l.reverse.map fun p : Σ b : Bool, G b ↦ ⟨p.1, p.2⁻¹⟩) :=
        hlalt.reverse_map_inv
      have hfst_eq := map_fst_eq_of_alternatingProd_eq hφ hl'alt hlinv_alt
        (by rw [hl'prod, hlprod, hx, ← hlprod, inv_list_prod_map_of])
      rw [hl'map, List.map_map, Function.comp_def] at hfst_eq
      rcases l with _ | ⟨⟨b₁, a₁⟩, tl⟩
      · exact (hlne rfl).elim
      · rcases htl : tl.reverse with _ | ⟨⟨b₂, a₂⟩, m_rev⟩
        · have htl_nil : tl = [] := List.reverse_eq_nil_iff.mp htl
          subst htl_nil
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
            List.cons.injEq] at hfst_eq
          exact (Bool.not_ne_self b₁ hfst_eq.1).elim
        · have htl_eq : tl = m_rev.reverse ++ [⟨b₂, a₂⟩] := by
            have hrev := congrArg List.reverse htl
            simpa only [List.reverse_reverse, List.reverse_cons] using hrev
          have hhead_eq : b₂ = !b₁ := by
            have hhead := congrArg List.head? hfst_eq
            have hrev : (⟨b₁, a₁⟩ :: tl).reverse = ⟨b₂, a₂⟩ :: (m_rev ++ [⟨b₁, a₁⟩]) := by
              rw [List.reverse_cons, htl]; rfl
            rw [hrev] at hhead
            have hhead' : some b₂ = some (!b₁) := by
              simpa only [List.map_cons, List.head?_cons] using hhead.symm
            exact Option.some.inj hhead'
          subst hhead_eq
          let m := m_rev.reverse
          have hm_len : m.length + 2 ≤ n := by
            have hlen' := hllen
            rw [List.length_cons, htl_eq, List.length_append, List.length_singleton] at hlen'
            exact hlen'
          let u : PushoutI φ := of b₁ a₁
          have hσu_mem : σ u ∈ (of (!b₁)).range := by
            cases b₁
            · exact hft ▸ Subgroup.mem_map_of_mem σ.toMonoidHom ⟨a₁, rfl⟩
            · exact htf ▸ Subgroup.mem_map_of_mem σ.toMonoidHom ⟨a₁, rfl⟩
          obtain ⟨a₁', ha₁'⟩ := hσu_mem
          let x' : PushoutI φ := u⁻¹ * x * σ u
          have hx' : σ x' = x'⁻¹ := by
            simp only [x', map_mul, map_inv, hσ_inv, hx, mul_inv_rev, inv_inv, mul_assoc]
          have htl_alt : IsAlternatingWord φ (m ++ [⟨!b₁, a₂⟩]) := htl_eq ▸ hlalt.tail
          let v : PushoutI φ := (m.map fun p ↦ of (φ := φ) p.1 p.2).prod
          have hx'_eq : x' = v * of (!b₁) (a₂ * a₁') := by
            have hl_prod_split : x = u * v * of (!b₁) a₂ := by
              rw [← hlprod, htl_eq]
              simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons,
                List.prod_append, List.prod_nil, mul_one, mul_assoc, u, v, m]
            dsimp only [x']
            rw [hl_prod_split, ← ha₁', map_mul]
            simp only [mul_assoc, inv_mul_cancel_left]
          have hx'_rep : x' ∈ (base φ).range ∨
              ∃ l₀ : List (Σ b : Bool, G b),
                l₀ ≠ [] ∧ l₀.length ≤ m.length + 1 ∧ IsAlternatingWord φ l₀ ∧
                (l₀.map fun p ↦ of (φ := φ) p.1 p.2).prod = x' := by
            by_cases hprod_mem : a₂ * a₁' ∈ (φ (!b₁)).range
            · obtain ⟨h₀, hh₀⟩ := hprod_mem
              have hbase_eq : of (!b₁) (a₂ * a₁') = base φ h₀ := by
                rw [← hh₀, of_apply_eq_base]
              rcases hm_rev : m.reverse with _ | ⟨⟨bm, am⟩, m₀_rev⟩
              · have hm_nil : m = [] := List.reverse_eq_nil_iff.mp hm_rev
                left
                refine ⟨h₀, ?_⟩
                rw [hx'_eq]
                dsimp only [v]
                rw [hm_nil, List.map_nil, List.prod_nil, one_mul, hbase_eq]
              · right
                have hm_eq : m = m₀_rev.reverse ++ [⟨bm, am⟩] := by
                  have hrev := congrArg List.reverse hm_rev
                  simpa only [List.reverse_reverse, List.reverse_cons] using hrev
                let m₀ := m₀_rev.reverse
                have hm_alt : IsAlternatingWord φ (m₀ ++ [⟨bm, am⟩]) := by
                  rw [← hm_eq]
                  exact (isAlternatingWord_append φ m [⟨!b₁, a₂⟩]).mp htl_alt |>.1
                have ham_not : am * φ bm h₀ ∉ (φ bm).range := by
                  intro hmem
                  apply hm_alt.2 ⟨bm, am⟩ (by simp)
                  have h1 := (φ bm).range.mul_mem hmem (inv_mem ⟨h₀, rfl⟩)
                  simpa only [mul_inv_cancel_right] using h1
                refine ⟨m₀ ++ [⟨bm, am * φ bm h₀⟩], by simp, ?_, ?_, ?_⟩
                · have hm_len_eq : m₀.length + 1 = m.length := by
                    rw [hm_eq, List.length_append, List.length_singleton]
                  simp only [List.length_append, List.length_singleton]
                  omega
                · exact isAlternatingWord_concat_replace_last hm_alt ham_not
                · rw [hx'_eq, hbase_eq]
                  dsimp only [v]
                  rw [hm_eq]
                  dsimp only [m₀]
                  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
                    List.prod_cons, List.prod_nil, mul_one, map_mul, of_apply_eq_base, mul_assoc]
            · right
              refine ⟨m ++ [⟨!b₁, a₂ * a₁'⟩], by simp, by simp,
                isAlternatingWord_concat_replace_last htl_alt hprod_mem, ?_⟩
              rw [hx'_eq]
              simp only [v, List.map_append, List.map_cons, List.map_nil, List.prod_append,
                List.prod_cons, List.prod_nil, mul_one]
          obtain ⟨y', z, hz_mem, hσz, hx'decomp⟩ :=
            ih (m.length + 1) (by omega) x' hx' hx'_rep
          refine ⟨u * y', z, hz_mem, hσz, ?_⟩
          have hx_rec : x = u * x' * (σ u)⁻¹ := by
            dsimp only [x']
            rw [mul_assoc u (u⁻¹ * x * σ u), mul_inv_cancel_right, ← mul_assoc, mul_inv_cancel,
              one_mul]
          rw [hx_rec, hx'decomp, map_mul, mul_inv_rev]
          simp only [mul_assoc]

/-- **Bellingeri–Paris skew-fixed-point decomposition** on `Monoid.PushoutI`: if an order-two
automorphism `σ` (`σ * σ = 1`) swaps `(of false).range` and `(of true).range` over an injective
`Bool`-indexed span `φ`, then every `x` satisfying `σ x = x⁻¹` decomposes as `x = y * z * (σ y)⁻¹`
for some `y : PushoutI φ` and `z ∈ (base φ).range` with `σ z = z⁻¹`. -/
theorem exists_mul_inv_of_apply_eq_inv (hφ : ∀ b, Function.Injective (φ b))
    {σ : MulAut (PushoutI φ)} (hσ2 : σ * σ = 1)
    (hft : (of (φ := φ) false).range.map σ.toMonoidHom = (of (φ := φ) true).range)
    (htf : (of (φ := φ) true).range.map σ.toMonoidHom = (of (φ := φ) false).range)
    {x : PushoutI φ} (hx : σ x = x⁻¹) :
    ∃ y : PushoutI φ, ∃ z ∈ (base φ).range, σ z = z⁻¹ ∧ x = y * z * (σ y)⁻¹ := by
  by_cases hmem : x ∈ (base φ).range
  · exact ⟨1, x, hmem, hx, by simp⟩
  · obtain ⟨l, hlne, hlalt, hlprod⟩ := exists_alternatingProd_eq_of_notMem_range_base hφ hmem
    exact exists_mul_inv_of_apply_eq_inv_aux hφ hσ2 hft htf l.length x hx
      (Or.inr ⟨l, hlne, le_rfl, hlalt, hlprod⟩)

end BellingeriParisPushoutI

end Monoid.PushoutI

namespace Group

section BellingeriParisSquare

universe u

private lemma mem_range_comp_of_pushoutI_bridge {G₀ : Type*} {G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (e₀ : G₀ ≃* i₁.range) (i₂' : i₁.range →* G₂)
    (hi₂' : i₂' = i₂.comp (e₀.symm : i₁.range →* G₀))
    (he₀ : e₀ = MonoidHom.ofInjective hi₁)
    (φ : ∀ b : Bool, i₁.range →* Bool.rec G₁ G₂ b)
    (hφ0 : φ false = i₁.range.subtype) (hφ1 : φ true = i₂')
    {ψ : MulAut G} (hψ2 : ψ * ψ = 1)
    (hψ12 : j₁.range.map ψ.toMonoidHom = j₂.range)
    (hψ21 : j₂.range.map ψ.toMonoidHom = j₁.range) :
    (∀ g : G, ψ g = g → g ∈ (j₁.comp i₁).range) ∧
      (∀ x : G, ψ x = x⁻¹ →
        ∃ y : G, ∃ z ∈ (j₁.comp i₁).range, ψ z = z⁻¹ ∧ x = y * z * (ψ y)⁻¹) := by
  have h' : IsPushoutSquare.{u} i₁.range.subtype i₂' j₁ j₂ := by
    refine h.of_mulEquiv (e₀ := e₀) (e₁ := MulEquiv.refl G₁) (e₂ := MulEquiv.refl G₂)
      (e := MulEquiv.refl G) ?_ ?_ rfl rfl
    · ext x; rw [he₀]; rfl
    · ext x; rw [hi₂']; exact (congrArg i₂ (e₀.symm_apply_apply x)).symm
  have hφ : ∀ b : Bool, Function.Injective (φ b) :=
    Bool.rec (hφ0 ▸ i₁.range.subtype_injective)
      (hφ1 ▸ hi₂' ▸ (hi₂.comp e₀.symm.injective))
  have h'φ : IsPushoutSquare.{u} (φ false) (φ true) j₁ j₂ := by
    rw [hφ0, hφ1]; exact h'
  have hp := isPushoutSquare_pushoutI.{u} (G := Bool.rec G₁ G₂) φ
  let θ := hp.mulEquiv h'φ
  have hθ₁ : (θ : _ →* G).comp (Monoid.PushoutI.of (φ := φ) false) = j₁ :=
    hp.mulEquiv_comp_left h'φ
  have hθ₂ : (θ : _ →* G).comp (Monoid.PushoutI.of (φ := φ) true) = j₂ :=
    hp.mulEquiv_comp_right h'φ
  let σ : MulAut (Monoid.PushoutI (G := Bool.rec G₁ G₂) φ) := θ.trans (ψ.trans θ.symm)
  have hσ2 : σ * σ = 1 := by
    ext z
    have hψz : ψ (ψ (θ z)) = θ z := by
      simpa [MulAut.mul_apply] using DFunLike.congr_fun hψ2 (θ z)
    simp [σ, MulAut.mul_apply, hψz]
  have h1 : (Monoid.PushoutI.of (φ := φ) false).range.map (θ : _ →* G) = j₁.range := by
    rw [MonoidHom.map_range, hθ₁]
  have h2 : (Monoid.PushoutI.of (φ := φ) true).range.map (θ : _ →* G) = j₂.range := by
    rw [MonoidHom.map_range, hθ₂]
  have hmap : σ.toMonoidHom = (θ.symm : G →* _).comp (ψ.toMonoidHom.comp (θ : _ →* G)) := rfl
  have hσ12 : (Monoid.PushoutI.of (φ := φ) false).range.map σ.toMonoidHom =
      (Monoid.PushoutI.of (φ := φ) true).range := by
    rw [hmap, ← Subgroup.map_map, ← Subgroup.map_map, h1, hψ12, ← h2, Subgroup.map_map]
    simp
  have hσ21 : (Monoid.PushoutI.of (φ := φ) true).range.map σ.toMonoidHom =
      (Monoid.PushoutI.of (φ := φ) false).range := by
    rw [hmap, ← Subgroup.map_map, ← Subgroup.map_map, h2, hψ21, ← h1, Subgroup.map_map]
    simp
  have hbase_mem : ∀ z₀ ∈ (Monoid.PushoutI.base φ).range, θ z₀ ∈ (j₁.comp i₁).range := by
    rintro z₀ ⟨w₀, hw₀⟩
    have hθ₁x : ∀ y, θ (Monoid.PushoutI.of (φ := φ) false y) = j₁ y :=
      fun y ↦ DFunLike.congr_fun hθ₁ y
    have hzw : θ z₀ = j₁ (i₁ (e₀.symm w₀)) := by
      rw [← hw₀, ← Monoid.PushoutI.of_apply_eq_base φ false w₀, hθ₁x, hφ0]
      have heq : (i₁.range.subtype : i₁.range →* G₁) w₀ = i₁ (e₀.symm w₀) := by
        rw [he₀]
        exact (congrArg i₁.range.subtype (MonoidHom.ofInjective hi₁ |>.apply_symm_apply w₀)).symm
      rw [heq]
    exact ⟨e₀.symm w₀, hzw.symm⟩
  refine ⟨fun g hg ↦ ?_, fun x hx ↦ ?_⟩
  · have hσfix : σ (θ.symm g) = θ.symm g := by simp [σ, hg]
    have hmem := Monoid.PushoutI.mem_range_base_of_apply_eq hφ hσ12 hσ21 hσfix
    simpa only [θ.apply_symm_apply] using hbase_mem (θ.symm g) hmem
  · have hσinv : σ (θ.symm x) = (θ.symm x)⁻¹ := by simp [σ, hx]
    obtain ⟨y₀, z₀, hz₀, hσz₀, hdecomp⟩ :=
      Monoid.PushoutI.exists_mul_inv_of_apply_eq_inv hφ hσ2 hσ12 hσ21 hσinv
    refine ⟨θ y₀, θ z₀, hbase_mem z₀ hz₀, ?_, ?_⟩
    · have hz₀' : ψ (θ z₀) = θ (σ z₀) := by simp [σ]
      rw [hz₀', hσz₀, map_inv]
    · have hy₀' : ψ (θ y₀) = θ (σ y₀) := by simp [σ]
      simpa only [θ.apply_symm_apply, map_mul, map_inv, hy₀'] using congrArg θ hdecomp

/-- **Bellingeri–Paris fixed-point theorem** for universal pushout squares of groups: if `ψ` is
an order-two automorphism of `G` swapping `j₁.range` and `j₂.range` along an injective span
`(i₁, i₂)`, then every element fixed by `ψ` belongs to `(j₁.comp i₁).range`. -/
theorem IsPushoutSquare.mem_range_comp_of_apply_eq {G₀ : Type*} {G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {ψ : MulAut G} (hψ2 : ψ * ψ = 1)
    (hψ12 : j₁.range.map ψ.toMonoidHom = j₂.range)
    (hψ21 : j₂.range.map ψ.toMonoidHom = j₁.range)
    {g : G} (hg : ψ g = g) :
    g ∈ (j₁.comp i₁).range :=
  (mem_range_comp_of_pushoutI_bridge h hi₁ hi₂ (MonoidHom.ofInjective hi₁)
    (i₂.comp ((MonoidHom.ofInjective hi₁).symm : i₁.range →* G₀)) rfl rfl
    (Bool.rec (motive := fun b ↦ i₁.range →* Bool.rec G₁ G₂ b) i₁.range.subtype
      (i₂.comp ((MonoidHom.ofInjective hi₁).symm : i₁.range →* G₀))) rfl rfl
    hψ2 hψ12 hψ21).1 g hg

/-- **Bellingeri–Paris skew-fixed-point decomposition** for universal pushout squares of groups: if
`ψ` is an order-two automorphism of `G` swapping `j₁.range` and `j₂.range` along an injective span
`(i₁, i₂)`, then every element `x : G` with `ψ x = x⁻¹` decomposes as `x = y * z * (ψ y)⁻¹` with
`y : G`, `z ∈ (j₁.comp i₁).range`, and `ψ z = z⁻¹`. -/
theorem IsPushoutSquare.exists_mul_inv_of_apply_eq_inv {G₀ : Type*} {G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {ψ : MulAut G} (hψ2 : ψ * ψ = 1)
    (hψ12 : j₁.range.map ψ.toMonoidHom = j₂.range)
    (hψ21 : j₂.range.map ψ.toMonoidHom = j₁.range)
    {x : G} (hx : ψ x = x⁻¹) :
    ∃ y : G, ∃ z ∈ (j₁.comp i₁).range, ψ z = z⁻¹ ∧ x = y * z * (ψ y)⁻¹ :=
  (mem_range_comp_of_pushoutI_bridge h hi₁ hi₂ (MonoidHom.ofInjective hi₁)
    (i₂.comp ((MonoidHom.ofInjective hi₁).symm : i₁.range →* G₀)) rfl rfl
    (Bool.rec (motive := fun b ↦ i₁.range →* Bool.rec G₁ G₂ b) i₁.range.subtype
      (i₂.comp ((MonoidHom.ofInjective hi₁).symm : i₁.range →* G₀))) rfl rfl
    hψ2 hψ12 hψ21).2 x hx

end BellingeriParisSquare

end Group

section ConcreteWitnesses

namespace Monoid.PushoutI

private lemma injective_punit_span (b : Bool) :
    Function.Injective
      (Bool.rec (motive := fun _ ↦ PUnit.{1} →* Multiplicative ℤ)
        (1 : PUnit.{1} →* Multiplicative ℤ) 1 b) :=
  fun x y _ ↦ Subsingleton.elim x y

private lemma eqLocus_factorSwap_eq_bot_of_subsingleton {H G₀ : Type*} [Group H] [Subsingleton H]
    [Group G₀] (φ : ∀ _ : Bool, H →* G₀) (hφ0 : φ false = 1) (hφ1 : φ true = 1) :
    (factorSwap (G := fun _ : Bool ↦ G₀) (φ := φ)
      (MulEquiv.refl G₀) (by rw [hφ0, hφ1]; ext; simp)).toMonoidHom.eqLocus
      (MonoidHom.id _) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have hinj : ∀ b : Bool, Function.Injective (φ b) := fun _ x y _ ↦ Subsingleton.elim x y
  have hft : (of (G := fun _ : Bool ↦ G₀) (φ := φ) false).range.map
      (factorSwap (G := fun _ : Bool ↦ G₀) (φ := φ)
        (MulEquiv.refl G₀) (by rw [hφ0, hφ1]; ext; simp)).toMonoidHom =
      (of (G := fun _ : Bool ↦ G₀) (φ := φ) true).range :=
    map_factorSwap_range_of_false _ _
  have htf : (of (G := fun _ : Bool ↦ G₀) (φ := φ) true).range.map
      (factorSwap (G := fun _ : Bool ↦ G₀) (φ := φ)
        (MulEquiv.refl G₀) (by rw [hφ0, hφ1]; ext; simp)).toMonoidHom =
      (of (G := fun _ : Bool ↦ G₀) (φ := φ) false).range :=
    map_factorSwap_range_of_true _ _
  have hmem := mem_range_base_of_apply_eq hinj hft htf hg
  obtain ⟨u, rfl⟩ := hmem
  rw [Subgroup.mem_bot, ← of_apply_eq_base (G := fun _ : Bool ↦ G₀) φ false u, hφ0,
    MonoidHom.one_apply, map_one]

private lemma eqLocus_factorSwap_symm_eq_range_base {H G₀ : Type*} [Group H] [Group G₀]
    (i : H →* G₀) (hi : Function.Injective i) (φ : ∀ _ : Bool, H →* G₀)
    (hφ0 : φ false = i) (hφ1 : φ true = i) :
    (factorSwap (G := fun _ : Bool ↦ G₀) (φ := φ)
      (MulEquiv.refl G₀) (by rw [hφ0, hφ1]; rfl)).toMonoidHom.eqLocus (MonoidHom.id _) =
      (base (G := fun _ : Bool ↦ G₀) φ).range := by
  have hinj : ∀ b : Bool, Function.Injective (φ b) :=
    Bool.rec (hφ0 ▸ hi) (hφ1 ▸ hi)
  refine le_antisymm ?_ ?_
  · intro g hg
    have hft : (of (G := fun _ : Bool ↦ G₀) (φ := φ) false).range.map
        (factorSwap (G := fun _ : Bool ↦ G₀) (φ := φ)
          (MulEquiv.refl G₀) (by rw [hφ0, hφ1]; rfl)).toMonoidHom =
        (of (G := fun _ : Bool ↦ G₀) (φ := φ) true).range :=
      map_factorSwap_range_of_false _ _
    have htf : (of (G := fun _ : Bool ↦ G₀) (φ := φ) true).range.map
        (factorSwap (G := fun _ : Bool ↦ G₀) (φ := φ)
          (MulEquiv.refl G₀) (by rw [hφ0, hφ1]; rfl)).toMonoidHom =
        (of (G := fun _ : Bool ↦ G₀) (φ := φ) false).range :=
      map_factorSwap_range_of_true _ _
    exact mem_range_base_of_apply_eq hinj hft htf hg
  · rintro _ ⟨h, rfl⟩
    exact factorSwap_base _ _ h

private lemma factorSwap_mul_inv_of_symm {H G₀ : Type*} [Group H] [Group G₀]
    (φ : ∀ _ : Bool, H →* G₀) (hφ : φ false = φ true) (a : G₀) :
    let swap := factorSwap (G := fun _ : Bool ↦ G₀) (φ := φ) (MulEquiv.refl G₀) (by rw [hφ]; rfl)
    let x : PushoutI (G := fun _ : Bool ↦ G₀) φ := of false a * (of true a)⁻¹
    swap x = x⁻¹ ∧
      (1 : PushoutI (G := fun _ : Bool ↦ G₀) φ) ∈
        ((of (G := fun _ : Bool ↦ G₀) (φ := φ) false).comp (φ false)).range ∧
      swap (1 : PushoutI (G := fun _ : Bool ↦ G₀) φ) = (1 : _)⁻¹ ∧
      x = of false a * 1 * (swap (of false a))⁻¹ := by
  intro swap x
  refine ⟨?_, Subgroup.one_mem _, by simp, ?_⟩
  · simp [x, swap, mul_inv_rev]
  · simp [x, swap]

/-- The canonical factor-swap involution on the free product `Multiplicative ℤ * Multiplicative ℤ`
realized as the `PUnit`-amalgamated pushout along `Bool.rec 1 1` has trivial fixed subgroup `⊥`. -/
theorem eqLocus_factorSwap_punit_int_eq_bot :
    let swap : MulAut (PushoutI (G := fun _ : Bool ↦ Multiplicative ℤ)
        (Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1)) :=
      factorSwap (G := fun _ : Bool ↦ Multiplicative ℤ)
        (φ := Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1)
        (MulEquiv.refl (Multiplicative ℤ)) rfl
    swap.toMonoidHom.eqLocus (MonoidHom.id _) = ⊥ := by
  refine eqLocus_factorSwap_eq_bot_of_subsingleton _ rfl rfl

/-- In the free product `Multiplicative ℤ * Multiplicative ℤ` realized over `PUnit`, every element
`of false a * (of true a)⁻¹` is inverted by the factor-swap involution `swap` and decomposes as
`of false a * 1 * (swap (of false a))⁻¹` with `1 ∈ ((of false).comp (φ false)).range`. -/
theorem factorSwap_punit_int_of_mul_inv (a : Multiplicative ℤ) :
    let swap : MulAut (PushoutI (G := fun _ : Bool ↦ Multiplicative ℤ)
        (Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1)) :=
      factorSwap (G := fun _ : Bool ↦ Multiplicative ℤ)
        (φ := Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1)
        (MulEquiv.refl (Multiplicative ℤ)) rfl
    let x : PushoutI (G := fun _ : Bool ↦ Multiplicative ℤ)
        (Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1) :=
      of false a * (of true a)⁻¹
    swap x = x⁻¹ ∧
      (1 : PushoutI (G := fun _ : Bool ↦ Multiplicative ℤ)
        (Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1)) ∈
        ((of (G := fun _ : Bool ↦ Multiplicative ℤ)
          (φ := Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1) false).comp
          (Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1 false)).range ∧
      swap (1 : PushoutI (G := fun _ : Bool ↦ Multiplicative ℤ)
        (Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1)) = (1 : _)⁻¹ ∧
      x = of false a * 1 * (swap (of false a))⁻¹ := by
  refine factorSwap_mul_inv_of_symm _ rfl a

/-- Non-triviality witness: in `Multiplicative ℤ * Multiplicative ℤ` over `PUnit`, the skew-fixed
element `of false (Multiplicative.ofAdd 1) * (of true (Multiplicative.ofAdd 1))⁻¹` is not `1`. -/
theorem punit_int_of_false_mul_of_true_inv_ne_one :
    of (G := fun _ : Bool ↦ Multiplicative ℤ)
        (φ := Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1) false (Multiplicative.ofAdd 1) *
      (of (G := fun _ : Bool ↦ Multiplicative ℤ)
        (φ := Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1) true
        (Multiplicative.ofAdd 1))⁻¹ ≠ 1 := by
  let l : List (Σ _ : Bool, Multiplicative ℤ) :=
    [⟨false, Multiplicative.ofAdd 1⟩, ⟨true, (Multiplicative.ofAdd 1)⁻¹⟩]
  have halt : IsAlternatingWord (G := fun _ : Bool ↦ Multiplicative ℤ)
      (Bool.rec (1 : PUnit.{1} →* Multiplicative ℤ) 1) l := by
    rw [isAlternatingWord_cons_cons, isAlternatingWord_singleton]
    refine ⟨Bool.false_ne_true, ?_, ?_⟩
    · rintro ⟨⟨⟩, h⟩; exact absurd h (by decide)
    · rintro ⟨⟨⟩, h⟩; exact absurd h (by decide)
  have hne := alternatingProd_ne_one (G := fun _ : Bool ↦ Multiplicative ℤ)
    injective_punit_span halt (List.cons_ne_nil _ _)
  simpa only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_inv]
    using hne

/-- Intended-domain witness with nontrivial amalgamated subgroup: in the Klein bottle amalgamated
product `ℤ *_{2ℤ} ℤ`, the fixed subgroup of the factor-swap involution equals `(base _).range`
(which is nontrivial). -/
theorem eqLocus_factorSwap_powTwo_eq_range_base :
    let swap : MulAut (PushoutI (G := fun _ : Bool ↦ Multiplicative ℤ)
        (Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2))) :=
      factorSwap (G := fun _ : Bool ↦ Multiplicative ℤ)
        (φ := Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2))
        (MulEquiv.refl (Multiplicative ℤ)) rfl
    swap.toMonoidHom.eqLocus (MonoidHom.id _) =
        (base (G := fun _ : Bool ↦ Multiplicative ℤ)
          (Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2))).range ∧
      (base (G := fun _ : Bool ↦ Multiplicative ℤ)
        (Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2))).range ≠ ⊥ := by
  have hinj_sq : Function.Injective (powMonoidHom (α := Multiplicative ℤ) 2) := by
    intro a b hab
    rw [powMonoidHom_apply, powMonoidHom_apply] at hab
    apply Multiplicative.toAdd.injective
    have := congrArg Multiplicative.toAdd hab
    simp only [toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at this
    omega
  refine ⟨eqLocus_factorSwap_symm_eq_range_base (powMonoidHom 2) hinj_sq _ rfl rfl, ?_⟩
  intro hbot
  have hmem : base (G := fun _ : Bool ↦ Multiplicative ℤ)
      (Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2))
      (Multiplicative.ofAdd 1) ∈ (⊥ : Subgroup _) :=
    hbot ▸ ⟨Multiplicative.ofAdd 1, rfl⟩
  rw [Subgroup.mem_bot] at hmem
  have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 :=
    base_injective (fun b ↦ by cases b <;> exact hinj_sq) (hmem.trans (map_one (base _)).symm)
  exact absurd h1 (by decide)

private def nonInjSpan :
    ∀ b : Bool, Multiplicative ℤ →* Bool.rec (motive := fun _ ↦ Type) PUnit.{1}
      (Equiv.Perm (Fin 3)) b
  | false => 1
  | true => zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)

private lemma exists_nonInjective_aux
    (φ : ∀ b : Bool, Multiplicative ℤ →*
      Bool.rec (motive := fun _ ↦ Type) PUnit.{1} (Equiv.Perm (Fin 3)) b)
    (hφ0 : ∀ x, φ false x = (1 : PUnit.{1}))
    (hφ1 : φ true = zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)) :
    ∃ (H : Type) (G : Bool → Type) (_ : Group H) (_ : ∀ b, Group (G b))
      (φ' : ∀ b, H →* G b) (l : List (Σ b, G b)),
      l ≠ [] ∧ IsAlternatingWord φ' l ∧
      (l.map fun x ↦ of (φ := φ') x.1 x.2).prod ∈ (base φ').range := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc_not : c ∉ (φ true).range := by
    rintro ⟨n, hn⟩
    have hpow : (Equiv.swap (0 : Fin 3) 1) ^ Multiplicative.toAdd n = c := by
      simpa only [hφ1, zpowersHom_apply] using hn
    have hc_order : c ^ 2 ≠ 1 := by decide
    have hswap_sq : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by decide
    have hpow2 : ((Equiv.swap (0 : Fin 3) 1) ^ Multiplicative.toAdd n) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hswap_sq, one_zpow]
    rw [hpow] at hpow2
    exact hc_order hpow2
  have hswap01 : of (G := Bool.rec (motive := fun _ ↦ Type) PUnit.{1} (Equiv.Perm (Fin 3)))
      (φ := φ) true (Equiv.swap 0 1) = 1 := by
    have h1 : φ true (Multiplicative.ofAdd 1) = Equiv.swap 0 1 := by simp [hφ1]
    rw [← h1, of_apply_eq_base, ← of_apply_eq_base (φ := φ) false]
    have hunit : φ false (Multiplicative.ofAdd 1) =
        (1 : Bool.rec (motive := fun _ ↦ Type) PUnit.{1} (Equiv.Perm (Fin 3)) false) :=
      hφ0 (Multiplicative.ofAdd 1)
    rw [hunit, map_one]
  have hswap12 : of (G := Bool.rec (motive := fun _ ↦ Type) PUnit.{1} (Equiv.Perm (Fin 3)))
      (φ := φ) true (Equiv.swap 1 2) = 1 := by
    have hconj : Equiv.swap (1 : Fin 3) 2 = c * Equiv.swap 0 1 * c⁻¹ := by decide
    rw [hconj, map_mul, map_mul, map_inv, hswap01, mul_one, mul_inv_cancel]
  have hprod1 : of (G := Bool.rec (motive := fun _ ↦ Type) PUnit.{1} (Equiv.Perm (Fin 3)))
      (φ := φ) true c = 1 := by
    simp only [c, map_mul, hswap01, hswap12, mul_one]
  refine ⟨Multiplicative ℤ, Bool.rec (motive := fun _ ↦ Type) PUnit.{1} (Equiv.Perm (Fin 3)),
    inferInstance, inferInstance, φ, [⟨true, c⟩],
    List.cons_ne_nil _ _, (isAlternatingWord_singleton φ ⟨true, c⟩).mpr hc_not, ?_⟩
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hprod1]
    using (base φ).range.one_mem

/-- Sharpness witness for `Monoid.PushoutI.alternatingProd_notMem_range_base`: dropping
injectivity of `φ` allows a single-letter alternating word `[⟨true, (0 1 2)⟩]` to have product `1`
inside `(base φ).range`. -/
theorem exists_nonInjective_alternatingProd_eq_one :
    ∃ (H : Type) (G : Bool → Type) (_ : Group H) (_ : ∀ b, Group (G b))
      (φ : ∀ b, H →* G b) (l : List (Σ b, G b)),
      l ≠ [] ∧ IsAlternatingWord φ l ∧
      (l.map fun x ↦ of (φ := φ) x.1 x.2).prod ∈ (base φ).range :=
  exists_nonInjective_aux nonInjSpan (fun _ ↦ rfl) rfl

end Monoid.PushoutI

private lemma exists_nontrivial_fixed_notMem_aux {H G₀ : Type} [Group H] [Subsingleton H]
    [Group G₀] (φ : ∀ _ : Bool, H →* G₀) (hφ0 : φ false = 1) (a : G₀) (ha : a ≠ 1) :
    ∃ (G₀' G₁ G₂ G : Type) (_ : Group G₀') (_ : Group G₁) (_ : Group G₂) (_ : Group G)
      (i₁ : G₀' →* G₁) (i₂ : G₀' →* G₂) (j₁ : G₁ →* G) (j₂ : G₂ →* G) (ψ : MulAut G) (g : G),
      Group.IsPushoutSquare.{0} i₁ i₂ j₁ j₂ ∧
      Function.Injective i₁ ∧ Function.Injective i₂ ∧ ψ * ψ = 1 ∧ ψ g = g ∧
      g ∉ (j₁.comp i₁).range := by
  exact ⟨H, G₀, G₀, Monoid.PushoutI φ, inferInstance, inferInstance, inferInstance, inferInstance,
    φ false, φ true, Monoid.PushoutI.of (φ := φ) false, Monoid.PushoutI.of (φ := φ) true, 1,
    Monoid.PushoutI.of (φ := φ) false a, Group.isPushoutSquare_pushoutI φ,
    (fun x y _ ↦ Subsingleton.elim x y), (fun x y _ ↦ Subsingleton.elim x y),
    mul_one 1, rfl, by
      rintro ⟨u, hu⟩
      have hfa : Monoid.PushoutI.of (φ := φ) false a = Monoid.PushoutI.of (φ := φ) false 1 := by
        rw [← hu, MonoidHom.comp_apply, hφ0, MonoidHom.one_apply]
      have ha1 : a = 1 :=
        Monoid.PushoutI.of_injective (fun _ x y _ ↦ Subsingleton.elim x y) false hfa
      exact ha ha1⟩

/-- Sharpness witness for `Group.IsPushoutSquare.mem_range_comp_of_apply_eq`: dropping the
factor-swapping condition allows the trivial involution `ψ = 1` on `Multiplicative ℤ *
Multiplicative ℤ` to fix an element outside `(j₁.comp i₁).range`. -/
theorem Group.IsPushoutSquare.exists_nontrivial_fixed_notMem_range_comp_of_not_swap :
    ∃ (G₀ G₁ G₂ G : Type) (_ : Group G₀) (_ : Group G₁) (_ : Group G₂) (_ : Group G)
      (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (j₁ : G₁ →* G) (j₂ : G₂ →* G) (ψ : MulAut G) (g : G),
      Group.IsPushoutSquare.{0} i₁ i₂ j₁ j₂ ∧
      Function.Injective i₁ ∧ Function.Injective i₂ ∧ ψ * ψ = 1 ∧ ψ g = g ∧
      g ∉ (j₁.comp i₁).range :=
  exists_nontrivial_fixed_notMem_aux (H := PUnit.{1}) (G₀ := Multiplicative ℤ)
    (Bool.rec 1 1) rfl (Multiplicative.ofAdd 1) (by decide)

end ConcreteWitnesses
