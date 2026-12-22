module

public import PaperLib.GroupTheory.Monoid.Rewriting.KnuthBendix
public import PaperLib.GroupTheory.Semigroup.Bicyclic
public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import Mathlib.Algebra.PresentedMonoid.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Special Monoids, Minimal Invertible Pieces, Adjan's Closure, and Biprefix Codes

Foundations for special monoids $\mathrm{Mon}\langle A \mid R = 1 \rangle$, minimal invertible
pieces with respect to arbitrary monoid homomorphisms $\pi : A^* \to M$, Adjan's
$(\mathcal{A})$-closure $U(R)$, prefix/suffix/biprefix codes and overlap-free word sets,
right-unit and unit-group generation in special monoids, and sharpness witnesses (the
four-generator three-relator counterexample where Adjan's overlap code fails to detect
invertible generators, and the convergent overlap-free one-relator base case).

## Main declarations

* `SpecialMonoidRel`, `SpecialMonoid`, `SpecialMonoid.mk`, `SpecialMonoid.of`,
  `SpecialMonoid.mk_eq_one_of_mem`, `SpecialMonoid.lift`, `SpecialMonoid.ext`,
  `SpecialMonoid.relatorPrefixes`, `SpecialMonoid.relatorMinimalPieces`,
  `SpecialMonoid.finite_relatorMinimalPieces`,
  `SpecialMonoid.rightUnitSubmonoid_eq_closure_prefixes`,
  `SpecialMonoid.units_eq_closure_minimal_pieces`.
* `FreeMonoid.IsMinimalInvertible`, `FreeMonoid.existsUnique_prod_isMinimalInvertible`,
  `FreeMonoid.minInvertiblePieces`, `FreeMonoid.minInvertiblePieces_prod`,
  `FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces`,
  `FreeMonoid.minInvertiblePieces_unique`, `FreeMonoid.minInvertiblePieces_prefix_isUnit_iff`.
* `FreeMonoid.HasPropertyA`, `FreeMonoid.adjanClosure`, `FreeMonoid.hasPropertyA_adjanClosure`,
  `FreeMonoid.subset_adjanClosure`, `FreeMonoid.adjanClosure_le_iff`,
  `FreeMonoid.isUnit_of_mem_adjanClosure`.
* `FreeMonoid.IsPrefixCode`, `FreeMonoid.IsSuffixCode`, `FreeMonoid.IsBiprefixCode`,
  `FreeMonoid.IsOverlapFree`, `FreeMonoid.irreducibleBase`,
  `FreeMonoid.isBiprefixCode_irreducibleBase`, `FreeMonoid.closure_irreducibleBase_eq`,
  `FreeMonoid.freeMonoidEquivOfIsPrefixCode`, `FreeMonoid.adjanCode`,
  `FreeMonoid.isBiprefixCode_adjanCode`, `FreeMonoid.freeMonoidEquivAdjanClosure`,
  `FreeMonoid.adjanClosure_eq_of_isOverlapFree`, `FreeMonoid.adjanCode_eq_self_of_isOverlapFree`.
* `SpecialMonoid.adjanCounterexampleRels`, `SpecialMonoid.isOverlapFree_adjanCounterexampleRels`,
  `SpecialMonoid.adjanCounterexample_adjanCode_eq`,
  `SpecialMonoid.adjanCounterexample_of_two_eq_one`,
  `SpecialMonoid.adjanCounterexampleMulEquivBicyclic`,
  `SpecialMonoid.adjanCounterexample_not_isUnit_zero_and_one`,
  `SpecialMonoid.adjanCounterexample_not_isMinimalInvertible_cdd`,
  `SpecialMonoid.isConvergentSystem_singleton_of_isOverlapFree`.

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### 1. Special Monoids -/

/-- The defining relation of a special monoid on `FreeMonoid α`: every word `u ∈ R` is related
to `1`. -/
def SpecialMonoidRel {α : Type u} (R : Set (FreeMonoid α)) :
    FreeMonoid α → FreeMonoid α → Prop :=
  fun u v ↦ u ∈ R ∧ v = 1

/-- Definitional unfolding of `SpecialMonoidRel`. -/
theorem specialMonoidRel_def {α : Type u} (R : Set (FreeMonoid α)) :
    SpecialMonoidRel R = fun u v ↦ u ∈ R ∧ v = 1 := rfl

@[simp, grind =]
theorem specialMonoidRel_iff {α : Type u} {R : Set (FreeMonoid α)} {u v : FreeMonoid α} :
    SpecialMonoidRel R u v ↔ u ∈ R ∧ v = 1 := Iff.rfl

/-- The **special monoid** $\mathrm{Mon}\langle \alpha \mid R = 1 \rangle$ defined as the
presented monoid with defining relations `u = 1` for all `u ∈ R`. -/
def SpecialMonoid {α : Type u} (R : Set (FreeMonoid α)) : Type u :=
  PresentedMonoid (SpecialMonoidRel R)

namespace SpecialMonoid

section Basic
variable {α : Type u} (R : Set (FreeMonoid α))

/-- Definitional unfolding of `SpecialMonoid`. -/
theorem def_eq : SpecialMonoid R = PresentedMonoid (SpecialMonoidRel R) := rfl

/-- Canonical monoid structure on `SpecialMonoid R`. -/
instance instMonoid : Monoid (SpecialMonoid R) :=
  inferInstanceAs <| Monoid (PresentedMonoid (SpecialMonoidRel R))

/-- The canonical quotient monoid homomorphism `FreeMonoid α →* SpecialMonoid R`. -/
def mk : FreeMonoid α →* SpecialMonoid R := PresentedMonoid.mk (SpecialMonoidRel R)

/-- Definitional unfolding of `SpecialMonoid.mk`. -/
theorem mk_def : mk R = PresentedMonoid.mk (SpecialMonoidRel R) := rfl

/-- The canonical generator map `α → SpecialMonoid R`. -/
def of (a : α) : SpecialMonoid R := PresentedMonoid.of (SpecialMonoidRel R) a

/-- Definitional unfolding of `SpecialMonoid.of`. -/
theorem of_def (a : α) : of R a = PresentedMonoid.of (SpecialMonoidRel R) a := rfl

@[simp, grind =] theorem mk_of (a : α) : mk R (FreeMonoid.of a) = of R a := rfl

/-- Induction principle for `SpecialMonoid R` along the quotient map `SpecialMonoid.mk R`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : SpecialMonoid R → Prop} (x : SpecialMonoid R)
    (h : ∀ w : FreeMonoid α, C (mk R w)) : C x := PresentedMonoid.inductionOn x h

/-- The canonical quotient homomorphism `SpecialMonoid.mk R` is surjective. -/
theorem surjective_mk : Function.Surjective (mk R) := PresentedMonoid.surjective_mk

variable {R}

/-- Two words map to the same element of `SpecialMonoid R` iff they are related by the congruence
generated by `SpecialMonoidRel R`. -/
theorem mk_eq_mk_iff {u v : FreeMonoid α} :
    mk R u = mk R v ↔ conGen (SpecialMonoidRel R) u v := PresentedMonoid.mk_eq_mk_iff

/-- Every relator `r ∈ R` evaluates to `1` in `SpecialMonoid R`. -/
theorem mk_eq_one_of_mem {r : FreeMonoid α} (hr : r ∈ R) : mk R r = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel ⟨hr, rfl⟩

/-- Universal property of `SpecialMonoid R`: any map `f : α → M` into a monoid `M` sending every
relator `r ∈ R` to `1` lifts to a monoid homomorphism `SpecialMonoid R →* M`. -/
def lift {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ r ∈ R, FreeMonoid.lift f r = 1) : SpecialMonoid R →* M :=
  PresentedMonoid.lift (rels := SpecialMonoidRel R) f fun a _ hab ↦ by
    rcases hab with ⟨ha, rfl⟩; simpa only [map_one] using hf a ha

/-- Definitional unfolding of `SpecialMonoid.lift`. -/
theorem lift_def {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ r ∈ R, FreeMonoid.lift f r = 1) :
    lift f hf = PresentedMonoid.lift (rels := SpecialMonoidRel R) f (fun a _ hab ↦ by
      rcases hab with ⟨ha, rfl⟩; simpa only [map_one] using hf a ha) := rfl

@[simp, grind =]
theorem lift_of {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ r ∈ R, FreeMonoid.lift f r = 1) (a : α) : lift f hf (of R a) = f a := rfl

@[simp, grind =]
theorem lift_mk {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ r ∈ R, FreeMonoid.lift f r = 1) (w : FreeMonoid α) :
    lift f hf (mk R w) = FreeMonoid.lift f w := by
  have hcomp : (lift f hf).comp (mk R) = FreeMonoid.lift f := by ext a; exact lift_of f hf a
  exact DFunLike.congr_fun hcomp w

/-- Two monoid homomorphisms out of `SpecialMonoid R` coincide if they agree on all generators. -/
@[ext]
theorem ext {M : Type v} [Monoid M] {φ ψ : SpecialMonoid R →* M}
    (h : ∀ a : α, φ (of R a) = ψ (of R a)) : φ = ψ :=
  PresentedMonoid.ext (SpecialMonoidRel R) h

end Basic
end SpecialMonoid

/-! ### 2. Invertible Words and Minimal Invertible Pieces -/

namespace FreeMonoid

section MinimalInvertible
variable {α : Type u} {M : Type v} [Monoid M]

private lemma eq_one_of_toList_length_zero {w : FreeMonoid α} (h : w.toList.length = 0) :
    w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp h)

private lemma toList_length_pos_of_ne_one {w : FreeMonoid α} (hw : w ≠ 1) :
    0 < w.toList.length :=
  Nat.pos_of_ne_zero fun h0 ↦ hw (eq_one_of_toList_length_zero h0)

private lemma eq_one_of_mul_eq_one {u v : FreeMonoid α} (h : u * v = 1) : u = 1 ∧ v = 1 := by
  have hlen : u.toList.length + v.toList.length = 0 := by
    have := congrArg (fun w : FreeMonoid α ↦ w.toList.length) h
    simpa only [toList_mul, List.length_append, toList_one, List.length_nil] using this
  exact ⟨eq_one_of_toList_length_zero (by omega), eq_one_of_toList_length_zero (by omega)⟩

private lemma toList_length_lt_of_eq_mul_ne_one_right {u p q : FreeMonoid α}
    (h : u = p * q) (hq : q ≠ 1) : p.toList.length < u.toList.length := by
  have hlen : u.toList.length = p.toList.length + q.toList.length := by
    simpa only [toList_mul, List.length_append] using
      congrArg (fun w : FreeMonoid α ↦ w.toList.length) h
  have := toList_length_pos_of_ne_one hq; omega

private lemma toList_length_lt_of_eq_mul_ne_one_left {u p q : FreeMonoid α}
    (h : u = p * q) (hp : p ≠ 1) : q.toList.length < u.toList.length := by
  have hlen : u.toList.length = p.toList.length + q.toList.length := by
    simpa only [toList_mul, List.length_append] using
      congrArg (fun w : FreeMonoid α ↦ w.toList.length) h
  have := toList_length_pos_of_ne_one hp; omega

/-- A nonempty word `u : FreeMonoid α` is a **minimal invertible piece** with respect to a monoid
homomorphism `π : FreeMonoid α →* M` if `u ≠ 1`, `π u` is a unit in `M`, and no nonempty proper
prefix `p` of `u` has `π p` a unit in `M`. -/
def IsMinimalInvertible (π : FreeMonoid α →* M) (u : FreeMonoid α) : Prop :=
  u ≠ 1 ∧ IsUnit (π u) ∧
    ∀ p q : FreeMonoid α, u = p * q → p ≠ 1 → q ≠ 1 → ¬ IsUnit (π p)

/-- Definitional unfolding of `FreeMonoid.IsMinimalInvertible`. -/
theorem isMinimalInvertible_def (π : FreeMonoid α →* M) (u : FreeMonoid α) :
    IsMinimalInvertible π u =
      (u ≠ 1 ∧ IsUnit (π u) ∧
        ∀ p q : FreeMonoid α, u = p * q → p ≠ 1 → q ≠ 1 → ¬ IsUnit (π p)) := rfl

@[simp, grind =]
theorem isMinimalInvertible_iff {π : FreeMonoid α →* M} {u : FreeMonoid α} :
    IsMinimalInvertible π u ↔
      u ≠ 1 ∧ IsUnit (π u) ∧
        ∀ p q : FreeMonoid α, u = p * q → p ≠ 1 → q ≠ 1 → ¬ IsUnit (π p) := Iff.rfl

/-- Equivalently, a nonempty invertible word `u` is minimal invertible iff no nonempty proper
suffix of `u` is invertible. -/
theorem isMinimalInvertible_iff_suffix {π : FreeMonoid α →* M} {u : FreeMonoid α} :
    IsMinimalInvertible π u ↔
      u ≠ 1 ∧ IsUnit (π u) ∧
        ∀ p q : FreeMonoid α, u = p * q → p ≠ 1 → q ≠ 1 → ¬ IsUnit (π q) := by
  constructor
  · rintro ⟨hne, hu, hpref⟩
    refine ⟨hne, hu, fun p q hpq hp hq hqu ↦ hpref p q hpq hp hq ?_⟩
    rw [hpq, map_mul] at hu
    have hp' : IsUnit ((π p * π q) * (↑hqu.unit⁻¹ : M)) := hu.mul hqu.unit⁻¹.isUnit
    simpa only [mul_assoc, hqu.mul_val_inv, mul_one] using hp'
  · rintro ⟨hne, hu, hsuff⟩
    refine ⟨hne, hu, fun p q hpq hp hq hpu ↦ hsuff p q hpq hp hq ?_⟩
    rw [hpq, map_mul] at hu
    have hq' : IsUnit ((↑hpu.unit⁻¹ : M) * (π p * π q)) := hpu.unit⁻¹.isUnit.mul hu
    simpa only [← mul_assoc, hpu.val_inv_mul, one_mul] using hq'

/-- Two minimal invertible prefixes of the same word must be equal. -/
theorem eq_of_isMinimalInvertible_prefix {π : FreeMonoid α →* M} {u₁ v₁ u₂ v₂ : FreeMonoid α}
    (hu₁ : IsMinimalInvertible π u₁) (hu₂ : IsMinimalInvertible π u₂)
    (heq : u₁ * v₁ = u₂ * v₂) : u₁ = u₂ := by
  rcases PaperLib.FreeMonoid.levi_prefix_or heq with ⟨m, rfl, _⟩ | ⟨m, rfl, _⟩
  · by_cases hm : m = 1
    · rw [hm, mul_one]
    · exact False.elim (hu₂.2.2 u₁ m rfl hu₁.1 hm hu₁.2.1)
  · by_cases hm : m = 1
    · rw [hm, mul_one]
    · exact False.elim (hu₁.2.2 u₂ m rfl hu₂.1 hm hu₂.2.1)

/-- Any two factorizations of the same word into minimal invertible pieces coincide. -/
theorem eq_of_prod_isMinimalInvertible {π : FreeMonoid α →* M}
    {L₁ L₂ : List (FreeMonoid α)}
    (h₁ : ∀ u ∈ L₁, IsMinimalInvertible π u) (h₂ : ∀ u ∈ L₂, IsMinimalInvertible π u)
    (hprod : L₁.prod = L₂.prod) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons v vs =>
      simp only [List.prod_nil, List.prod_cons] at hprod
      exact False.elim ((h₂ v (List.mem_cons_self ..)).1 (eq_one_of_mul_eq_one hprod.symm).1)
  | cons u us ih =>
    cases L₂ with
    | nil =>
      simp only [List.prod_cons, List.prod_nil] at hprod
      exact False.elim ((h₁ u (List.mem_cons_self ..)).1 (eq_one_of_mul_eq_one hprod).1)
    | cons v vs =>
      simp only [List.prod_cons] at hprod
      have huv : u = v :=
        eq_of_isMinimalInvertible_prefix (h₁ u (List.mem_cons_self ..))
          (h₂ v (List.mem_cons_self ..)) hprod
      subst huv; congr 1
      exact ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)) (mul_left_cancel hprod)

/-- Every nonempty invertible word has a minimal invertible prefix. -/
theorem exists_minimalInvertible_prefix {π : FreeMonoid α →* M} {w : FreeMonoid α}
    (hw_ne : w ≠ 1) (hw : IsUnit (π w)) :
    ∃ p q : FreeMonoid α, w = p * q ∧ IsMinimalInvertible π p := by
  suffices ∀ n : ℕ, ∀ w : FreeMonoid α, w.toList.length ≤ n → w ≠ 1 → IsUnit (π w) →
      ∃ p q : FreeMonoid α, w = p * q ∧ IsMinimalInvertible π p from
    this w.toList.length w le_rfl hw_ne hw
  intro n; induction n with
  | zero =>
    intro w hlen hne _
    exact False.elim (hne (eq_one_of_toList_length_zero (Nat.le_zero.mp hlen)))
  | succ n ih =>
    intro w hlen hne hu
    by_cases hmin : ∀ p q : FreeMonoid α, w = p * q → p ≠ 1 → q ≠ 1 → ¬ IsUnit (π p)
    · exact ⟨w, 1, (mul_one w).symm, hne, hu, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨p, q, hpq, hp_ne, hq_ne, hpu⟩
      have hplen : p.toList.length ≤ n := by
        have := toList_length_lt_of_eq_mul_ne_one_right hpq hq_ne; omega
      rcases ih p hplen hp_ne hpu with ⟨p', r, rfl, hmin'⟩
      exact ⟨p', r * q, by rw [hpq, mul_assoc], hmin'⟩

/-- **Unique factorization into minimal invertible pieces**: for every word `w : FreeMonoid α` whose
image `π w` is a unit in `M`, there exists a unique list `L : List (FreeMonoid α)` of minimal
invertible pieces whose product is `w`. -/
theorem existsUnique_prod_isMinimalInvertible (π : FreeMonoid α →* M)
    {w : FreeMonoid α} (hw : IsUnit (π w)) :
    ∃! L : List (FreeMonoid α), (∀ u ∈ L, IsMinimalInvertible π u) ∧ L.prod = w := by
  have hex : ∀ n : ℕ, ∀ w : FreeMonoid α, w.toList.length ≤ n → IsUnit (π w) →
      ∃ L : List (FreeMonoid α), (∀ u ∈ L, IsMinimalInvertible π u) ∧ L.prod = w := by
    intro n; induction n with
    | zero =>
      intro w hlen _
      exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h),
        (eq_one_of_toList_length_zero (Nat.le_zero.mp hlen)).symm⟩
    | succ n ih =>
      intro w hlen hu
      by_cases hw1 : w = 1
      · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), hw1.symm⟩
      · rcases exists_minimalInvertible_prefix hw1 hu with ⟨p, q, hpq, hp_min⟩
        have hqu : IsUnit (π q) := by
          rw [hpq, map_mul] at hu
          have h := hp_min.2.1.unit⁻¹.isUnit.mul hu
          simpa only [← mul_assoc, hp_min.2.1.val_inv_mul, one_mul] using h
        have hqlen : q.toList.length ≤ n := by
          have := toList_length_lt_of_eq_mul_ne_one_left hpq hp_min.1; omega
        rcases ih q hqlen hqu with ⟨L, hL, hLprod⟩
        refine ⟨p :: L, fun u huL ↦ ?_, by rw [List.prod_cons, hLprod, ← hpq]⟩
        rcases List.mem_cons.mp huL with rfl | huL'
        · exact hp_min
        · exact hL u huL'
  rcases hex w.toList.length w le_rfl hw with ⟨L, hL, hLprod⟩
  exact ⟨L, ⟨hL, hLprod⟩, fun L' ⟨hL', hL'prod⟩ ↦
    eq_of_prod_isMinimalInvertible hL' hL (hL'prod.trans hLprod.symm)⟩

/-- The unique decomposition of an invertible word `w` into minimal invertible pieces with respect
to `π : FreeMonoid α →* M`. -/
noncomputable def minInvertiblePieces (π : FreeMonoid α →* M) (w : FreeMonoid α)
    (hw : IsUnit (π w)) : List (FreeMonoid α) :=
  (existsUnique_prod_isMinimalInvertible π hw).exists.choose

/-- Definitional unfolding of `FreeMonoid.minInvertiblePieces`. -/
theorem minInvertiblePieces_def (π : FreeMonoid α →* M) (w : FreeMonoid α)
    (hw : IsUnit (π w)) :
    minInvertiblePieces π w hw =
      (existsUnique_prod_isMinimalInvertible π hw).exists.choose := rfl

/-- Every element of `minInvertiblePieces π w hw` is a minimal invertible piece. -/
theorem isMinimalInvertible_of_mem_minInvertiblePieces {π : FreeMonoid α →* M}
    {w : FreeMonoid α} (hw : IsUnit (π w)) {u : FreeMonoid α}
    (hu : u ∈ minInvertiblePieces π w hw) : IsMinimalInvertible π u :=
  (existsUnique_prod_isMinimalInvertible π hw).exists.choose_spec.1 u hu

/-- The product of `minInvertiblePieces π w hw` recovers `w`. -/
@[simp, grind =]
theorem minInvertiblePieces_prod {π : FreeMonoid α →* M}
    {w : FreeMonoid α} (hw : IsUnit (π w)) :
    (minInvertiblePieces π w hw).prod = w :=
  (existsUnique_prod_isMinimalInvertible π hw).exists.choose_spec.2

/-- Uniqueness characterization of `minInvertiblePieces π w hw`. -/
theorem minInvertiblePieces_unique {π : FreeMonoid α →* M}
    {w : FreeMonoid α} (hw : IsUnit (π w)) {L : List (FreeMonoid α)}
    (hL : ∀ u ∈ L, IsMinimalInvertible π u) (hprod : L.prod = w) :
    L = minInvertiblePieces π w hw :=
  eq_of_prod_isMinimalInvertible hL
    (fun _ hu ↦ isMinimalInvertible_of_mem_minInvertiblePieces hw hu)
    (hprod.trans (minInvertiblePieces_prod hw).symm)

@[simp, grind =]
theorem minInvertiblePieces_one (π : FreeMonoid α →* M) :
    minInvertiblePieces π 1 (by rw [map_one]; exact isUnit_one) = [] :=
  (minInvertiblePieces_unique _ (fun _ h ↦ False.elim (List.not_mem_nil h)) rfl).symm

/-- Multiplicativity of `minInvertiblePieces` on products of invertible words. -/
theorem minInvertiblePieces_mul {π : FreeMonoid α →* M} {w₁ w₂ : FreeMonoid α}
    (hw₁ : IsUnit (π w₁)) (hw₂ : IsUnit (π w₂)) :
    minInvertiblePieces π (w₁ * w₂) (by rw [map_mul]; exact hw₁.mul hw₂) =
      minInvertiblePieces π w₁ hw₁ ++ minInvertiblePieces π w₂ hw₂ := by
  symm
  refine minInvertiblePieces_unique _ (fun u hu ↦ ?_) ?_
  · rcases List.mem_append.mp hu with h | h
    · exact isMinimalInvertible_of_mem_minInvertiblePieces hw₁ h
    · exact isMinimalInvertible_of_mem_minInvertiblePieces hw₂ h
  · rw [List.prod_append, minInvertiblePieces_prod, minInvertiblePieces_prod]

private lemma isUnit_map_list_prod {π : FreeMonoid α →* M} {L : List (FreeMonoid α)}
    (hL : ∀ u ∈ L, IsUnit (π u)) : IsUnit (π L.prod) := by
  induction L with
  | nil => rw [List.prod_nil, map_one]; exact isUnit_one
  | cons u us ih =>
    rw [List.prod_cons, map_mul]
    exact (hL u (List.mem_cons_self ..)).mul (ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))

/-- A prefix `p` of an invertible word `w = p * q` is invertible if and only if `p` is the product
of a list prefix of `minInvertiblePieces π w hw`. -/
theorem minInvertiblePieces_prefix_isUnit_iff {π : FreeMonoid α →* M}
    {w p q : FreeMonoid α} (hw : IsUnit (π w)) (hpq : w = p * q) :
    IsUnit (π p) ↔ ∃ L₁ L₂ : List (FreeMonoid α),
      minInvertiblePieces π w hw = L₁ ++ L₂ ∧ L₁.prod = p ∧ L₂.prod = q := by
  constructor
  · intro hpu
    have hqu : IsUnit (π q) := by
      rw [hpq, map_mul] at hw
      have h := hpu.unit⁻¹.isUnit.mul hw
      simpa only [← mul_assoc, hpu.val_inv_mul, one_mul] using h
    refine ⟨minInvertiblePieces π p hpu, minInvertiblePieces π q hqu, ?_,
      minInvertiblePieces_prod hpu, minInvertiblePieces_prod hqu⟩
    subst hpq; exact minInvertiblePieces_mul hpu hqu
  · rintro ⟨L₁, L₂, hcat, rfl, _⟩
    exact isUnit_map_list_prod fun u hu ↦
      (isMinimalInvertible_of_mem_minInvertiblePieces hw
        (hcat ▸ List.mem_append_left L₂ hu)).2.1

end MinimalInvertible
end FreeMonoid

/-! ### 3. Right-Unit and Unit-Group Generation in Special Monoids -/

namespace SpecialMonoid

section UnitGeneration
variable {α : Type u} (R : Set (FreeMonoid α))

/-- The set of all prefixes of defining relators `r ∈ R` (as words in `FreeMonoid α`). -/
def relatorPrefixes : Set (FreeMonoid α) :=
  {p : FreeMonoid α | ∃ r ∈ R, ∃ q : FreeMonoid α, r = p * q}

/-- Definitional unfolding of `SpecialMonoid.relatorPrefixes`. -/
theorem relatorPrefixes_def :
    relatorPrefixes R = {p : FreeMonoid α | ∃ r ∈ R, ∃ q : FreeMonoid α, r = p * q} := rfl

@[simp, grind =]
theorem mem_relatorPrefixes_iff {p : FreeMonoid α} :
    p ∈ relatorPrefixes R ↔ ∃ r ∈ R, ∃ q : FreeMonoid α, r = p * q := Iff.rfl

/-- The set of images in `SpecialMonoid R` of all prefixes of relators in `R`. -/
def relatorPrefixImages : Set (SpecialMonoid R) := mk R '' relatorPrefixes R

/-- Definitional unfolding of `SpecialMonoid.relatorPrefixImages`. -/
theorem relatorPrefixImages_def :
    relatorPrefixImages R = mk R '' relatorPrefixes R := rfl

@[simp, grind =]
theorem mem_relatorPrefixImages_iff {x : SpecialMonoid R} :
    x ∈ relatorPrefixImages R ↔ ∃ p ∈ relatorPrefixes R, mk R p = x := Iff.rfl

/-- The set of minimal invertible pieces of relators `r ∈ R` in `SpecialMonoid R`. -/
def relatorMinimalPieces : Set (FreeMonoid α) :=
  {u : FreeMonoid α | ∃ r : FreeMonoid α, ∃ hr : r ∈ R,
    u ∈ FreeMonoid.minInvertiblePieces (mk R) r
      (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)}

/-- Definitional unfolding of `SpecialMonoid.relatorMinimalPieces`. -/
theorem relatorMinimalPieces_def :
    relatorMinimalPieces R =
      {u : FreeMonoid α | ∃ r : FreeMonoid α, ∃ hr : r ∈ R,
        u ∈ FreeMonoid.minInvertiblePieces (mk R) r
          (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)} := rfl

@[simp, grind =]
theorem mem_relatorMinimalPieces_iff {u : FreeMonoid α} :
    u ∈ relatorMinimalPieces R ↔
      ∃ r : FreeMonoid α, ∃ hr : r ∈ R,
        u ∈ FreeMonoid.minInvertiblePieces (mk R) r
          (by rw [mk_eq_one_of_mem hr]; exact isUnit_one) := Iff.rfl

/-- When `R` is finite, the set of minimal invertible pieces of relators in `R` is finite. -/
theorem finite_relatorMinimalPieces {R : Set (FreeMonoid α)} (hR : R.Finite) :
    (relatorMinimalPieces R).Finite := by
  classical
  let f : FreeMonoid α → Set (FreeMonoid α) := fun r ↦
    if hr : r ∈ R then
      {u | u ∈ FreeMonoid.minInvertiblePieces (mk R) r
        (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)}
    else ∅
  have hsub : relatorMinimalPieces R ⊆ ⋃ r ∈ R, f r := by
    rintro u ⟨r, hr, hu⟩
    refine Set.mem_biUnion hr ?_
    change u ∈ if hr' : r ∈ R then {u | u ∈ FreeMonoid.minInvertiblePieces (mk R) r
      (by rw [mk_eq_one_of_mem hr']; exact isUnit_one)} else ∅
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    exact hu
  refine Set.Finite.subset (hR.biUnion fun r hr ↦ ?_) hsub
  change (if hr' : r ∈ R then {u | u ∈ FreeMonoid.minInvertiblePieces (mk R) r
      (by rw [mk_eq_one_of_mem hr']; exact isUnit_one)} else ∅).Finite
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact (FreeMonoid.minInvertiblePieces (mk R) r
    (by rw [mk_eq_one_of_mem hr]; exact isUnit_one)).finite_toSet

private theorem prefix_closure_invariant_rewriteStep {u v : FreeMonoid α}
    (hstep : PaperLib.FreeMonoid.RewriteStep (SpecialMonoidRel R) u v) :
    (∀ p q : FreeMonoid α, u = p * q → mk R p ∈ Submonoid.closure (relatorPrefixImages R)) ↔
      (∀ p q : FreeMonoid α, v = p * q → mk R p ∈ Submonoid.closure (relatorPrefixImages R)) := by
  rcases hstep with ⟨w₁, w₂, r, r', ⟨hrR, rfl⟩, rfl, rfl⟩
  rw [mul_one]
  constructor
  · intro hu p q hpq
    rcases PaperLib.FreeMonoid.levi_prefix_or hpq with ⟨m, hpm, hm⟩ | ⟨m, hwm, hm⟩
    · -- p = w₁ * m, w₂ = m * q
      have h := hu (w₁ * r * m) q (by simp only [hm, mul_assoc])
      simpa only [hpm, map_mul, mk_eq_one_of_mem hrR, mul_one] using h
    · -- w₁ = p * m, q = m * w₂
      exact hu p (m * r * w₂) (by rw [hwm, mul_assoc, mul_assoc, mul_assoc])
  · intro hv p q hpq
    have hhpq : w₁ * (r * w₂) = p * q := by simpa only [mul_assoc] using hpq
    rcases PaperLib.FreeMonoid.levi_prefix_or hhpq with ⟨m, hpm, hm⟩ | ⟨m, hwm, _⟩
    · -- p = w₁ * m, r * w₂ = m * q
      rcases PaperLib.FreeMonoid.levi_prefix_or hm with ⟨t, hmt, ht⟩ | ⟨t, hrt, _⟩
      · -- m = r * t, w₂ = t * q
        have h := hv (w₁ * t) q (by rw [mul_assoc, ht])
        simpa only [hpm, hmt, map_mul, mk_eq_one_of_mem hrR, one_mul] using h
      · -- r = m * t
        have hw₁ : mk R w₁ ∈ Submonoid.closure (relatorPrefixImages R) := hv w₁ w₂ rfl
        have hm_pref : mk R m ∈ Submonoid.closure (relatorPrefixImages R) :=
          Submonoid.subset_closure ⟨m, ⟨r, hrR, t, hrt⟩, rfl⟩
        rw [hpm, map_mul]
        exact Submonoid.mul_mem _ hw₁ hm_pref
    · -- w₁ = p * m
      exact hv p (m * w₂) (by rw [hwm, mul_assoc])

/-- In any monoid `M`, if `y ∈ Monoid.rightUnitSubmonoid M` and `x * y` is a unit, then both `x`
and `y` are units (equivalently, `R(M) \ U(M)` is a two-sided ideal of `R(M)`). -/
theorem isUnit_of_mul_isUnit_of_mem_rightUnitSubmonoid {M : Type*} [Monoid M] {x y : M}
    (hy : y ∈ Monoid.rightUnitSubmonoid M) (hxy : IsUnit (x * y)) :
    IsUnit x ∧ IsUnit y := by
  obtain ⟨y', hy'⟩ := Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mp hy
  obtain ⟨u, hu⟩ := hxy
  have hzu : (↑u⁻¹ : M) * (x * y) = 1 := by rw [← hu]; exact u.inv_mul
  have hy_left : ((↑u⁻¹ : M) * x) * y = 1 := by rwa [mul_assoc]
  have hy_unit : IsUnit y :=
    ⟨⟨y, y', hy', by
      have : (↑u⁻¹ : M) * x = y' := by
        calc (↑u⁻¹ : M) * x = ((↑u⁻¹ : M) * x) * 1 := (mul_one _).symm
          _ = ((↑u⁻¹ : M) * x) * (y * y') := by rw [hy']
          _ = (((↑u⁻¹ : M) * x) * y) * y' := (mul_assoc _ _ _).symm
          _ = y' := by rw [hy_left, one_mul]
      rwa [← this]⟩, rfl⟩
  have hx_unit : IsUnit x := by
    have := (hu ▸ u.isUnit : IsUnit (x * y)).mul hy_unit.unit⁻¹.isUnit
    simpa only [mul_assoc, hy_unit.mul_val_inv, mul_one] using this
  exact ⟨hx_unit, hy_unit⟩

/-- **Right-unit generation in special monoids**: the right-unit submonoid
`Monoid.rightUnitSubmonoid (SpecialMonoid R)` is generated as a submonoid by the images of all
prefixes of defining relators in `R`. -/
theorem rightUnitSubmonoid_eq_closure_prefixes :
    Monoid.rightUnitSubmonoid (SpecialMonoid R) = Submonoid.closure (relatorPrefixImages R) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mp hx
    obtain ⟨w₁, rfl⟩ := surjective_mk R x
    obtain ⟨w₂, rfl⟩ := surjective_mk R y
    have hprod : mk R (w₁ * w₂) = 1 := by rw [map_mul, hy]
    have hthue : PaperLib.FreeMonoid.ThueEquiv (SpecialMonoidRel R) 1 (w₁ * w₂) :=
      (PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv (R := SpecialMonoidRel R)).mp
        hprod.symm
    have hbase : ∀ p q : FreeMonoid α, (1 : FreeMonoid α) = p * q →
        mk R p ∈ Submonoid.closure (relatorPrefixImages R) := by
      intro p q hpq
      have hlen : p.toList.length + q.toList.length = 0 := by
        have := congrArg (fun w : FreeMonoid α ↦ w.toList.length) hpq.symm
        simpa only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
          List.length_nil] using this
      have hp1 : p = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
      rw [hp1, map_one]; exact Submonoid.one_mem _
    have hinv : ∀ u v : FreeMonoid α, PaperLib.FreeMonoid.ThueEquiv (SpecialMonoidRel R) u v →
        ((∀ p q : FreeMonoid α, u = p * q →
            mk R p ∈ Submonoid.closure (relatorPrefixImages R)) ↔
          (∀ p q : FreeMonoid α, v = p * q →
            mk R p ∈ Submonoid.closure (relatorPrefixImages R))) := by
      intro u v huv
      induction huv with
      | rel _ _ hab => exact prefix_closure_invariant_rewriteStep R hab
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (hinv 1 (w₁ * w₂) hthue).mp hbase w₁ w₂ rfl
  · rw [Submonoid.closure_le]
    rintro x ⟨p, ⟨r, hrR, q, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one]
    exact ⟨mk R q, by rw [← map_mul, mk_eq_one_of_mem hrR]⟩

private lemma list_prod_mk_mem_closure {S : Set (SpecialMonoid R)} {L : List (FreeMonoid α)}
    (hL : ∀ u ∈ L, mk R u ∈ Submonoid.closure S) :
    mk R L.prod ∈ Submonoid.closure S := by
  induction L with
  | nil => rw [List.prod_nil, map_one]; exact Submonoid.one_mem _
  | cons u us ih =>
    rw [List.prod_cons, map_mul]
    exact Submonoid.mul_mem _ (hL u (List.mem_cons_self ..))
      (ih fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))

/-- **Unit-group generation in special monoids**: the submonoid of units
`IsUnit.submonoid (SpecialMonoid R)` is generated as a submonoid by the images of the minimal
invertible pieces of all defining relators `r ∈ R`. -/
theorem units_eq_closure_minimal_pieces :
    IsUnit.submonoid (SpecialMonoid R) = Submonoid.closure (mk R '' relatorMinimalPieces R) := by
  apply le_antisymm
  · intro x hx
    have hx_unit : IsUnit x := (IsUnit.mem_submonoid_iff x).mp hx
    have hx_ru : x ∈ Monoid.rightUnitSubmonoid (SpecialMonoid R) :=
      Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
        ⟨(↑hx_unit.unit⁻¹ : SpecialMonoid R), hx_unit.mul_val_inv⟩
    rw [rightUnitSubmonoid_eq_closure_prefixes R] at hx_ru
    have hgen : ∀ y ∈ Submonoid.closure (relatorPrefixImages R),
        IsUnit y → y ∈ Submonoid.closure (mk R '' relatorMinimalPieces R) := by
      intro y hy
      induction hy using Submonoid.closure_induction with
      | mem z hz =>
        intro hz_unit
        rcases hz with ⟨p, ⟨r, hrR, q, hrpq⟩, rfl⟩
        have hru : IsUnit (mk R r) := by rw [mk_eq_one_of_mem hrR]; exact isUnit_one
        rcases (FreeMonoid.minInvertiblePieces_prefix_isUnit_iff hru hrpq).mp hz_unit with
          ⟨L₁, L₂, hcat, rfl, _⟩
        exact list_prod_mk_mem_closure R fun u hu ↦
          Submonoid.subset_closure ⟨u, ⟨r, hrR, hcat ▸ List.mem_append_left L₂ hu⟩, rfl⟩
      | one => intro _; exact Submonoid.one_mem _
      | mul a b _ hb iha ihb =>
        intro hab
        have hb_ru : b ∈ Monoid.rightUnitSubmonoid (SpecialMonoid R) :=
          (rightUnitSubmonoid_eq_closure_prefixes R).symm ▸ hb
        have ⟨hau, hbu⟩ := isUnit_of_mul_isUnit_of_mem_rightUnitSubmonoid hb_ru hab
        exact Submonoid.mul_mem _ (iha hau) (ihb hbu)
    exact hgen x hx_ru hx_unit
  · rw [Submonoid.closure_le]
    rintro x ⟨u, ⟨_, _, hu⟩, rfl⟩
    exact (IsUnit.mem_submonoid_iff _).mpr
      (FreeMonoid.isMinimalInvertible_of_mem_minInvertiblePieces _ hu).2.1

end UnitGeneration
end SpecialMonoid

/-! ### 4. Property $(\mathcal{A})$, Adjan's Closure, Biprefix Codes, and Overlap-Free Sets -/

namespace FreeMonoid

section PropertyAAndCodes
variable {α : Type u}

/-- A submonoid `T : Submonoid (FreeMonoid α)` satisfies **property $(\mathcal{A})$** if whenever
`a * b ∈ T` and `b * c ∈ T`, all three factors `a`, `b`, `c` lie in `T`. -/
def HasPropertyA (T : Submonoid (FreeMonoid α)) : Prop :=
  ∀ a b c : FreeMonoid α, a * b ∈ T → b * c ∈ T → a ∈ T ∧ b ∈ T ∧ c ∈ T

/-- Definitional unfolding of `FreeMonoid.HasPropertyA`. -/
theorem hasPropertyA_def (T : Submonoid (FreeMonoid α)) :
    HasPropertyA T = ∀ a b c : FreeMonoid α, a * b ∈ T → b * c ∈ T → a ∈ T ∧ b ∈ T ∧ c ∈ T := rfl

@[simp, grind =]
theorem hasPropertyA_iff {T : Submonoid (FreeMonoid α)} :
    HasPropertyA T ↔ ∀ a b c : FreeMonoid α, a * b ∈ T → b * c ∈ T → a ∈ T ∧ b ∈ T ∧ c ∈ T :=
  Iff.rfl

/-- Property $(\mathcal{A})$ is closed under arbitrary intersections (`sInf`) of submonoids. -/
theorem hasPropertyA_sInf {S : Set (Submonoid (FreeMonoid α))}
    (hS : ∀ T ∈ S, HasPropertyA T) : HasPropertyA (sInf S) := fun a b c hab hbc ↦
  ⟨Submonoid.mem_sInf.mpr fun T hT ↦
      (hS T hT a b c (Submonoid.mem_sInf.mp hab T hT) (Submonoid.mem_sInf.mp hbc T hT)).1,
   Submonoid.mem_sInf.mpr fun T hT ↦
      (hS T hT a b c (Submonoid.mem_sInf.mp hab T hT) (Submonoid.mem_sInf.mp hbc T hT)).2.1,
   Submonoid.mem_sInf.mpr fun T hT ↦
      (hS T hT a b c (Submonoid.mem_sInf.mp hab T hT) (Submonoid.mem_sInf.mp hbc T hT)).2.2⟩

/-- **Adjan's $(\mathcal{A})$-closure** $U(R)$: the smallest submonoid of `FreeMonoid α` containing
`R` and satisfying property $(\mathcal{A})$. -/
def adjanClosure (R : Set (FreeMonoid α)) : Submonoid (FreeMonoid α) :=
  sInf {T : Submonoid (FreeMonoid α) | R ⊆ (T : Set (FreeMonoid α)) ∧ HasPropertyA T}

/-- Definitional unfolding of `FreeMonoid.adjanClosure`. -/
theorem adjanClosure_def (R : Set (FreeMonoid α)) :
    adjanClosure R =
      sInf {T : Submonoid (FreeMonoid α) | R ⊆ (T : Set (FreeMonoid α)) ∧ HasPropertyA T} := rfl

/-- `adjanClosure R` satisfies property $(\mathcal{A})$. -/
theorem hasPropertyA_adjanClosure (R : Set (FreeMonoid α)) : HasPropertyA (adjanClosure R) :=
  hasPropertyA_sInf fun _ hT ↦ hT.2

/-- Every word in `R` belongs to `adjanClosure R`. -/
theorem subset_adjanClosure (R : Set (FreeMonoid α)) :
    R ⊆ (adjanClosure R : Set (FreeMonoid α)) := fun _ hr ↦
  Submonoid.mem_sInf.mpr fun _ hT ↦ hT.1 hr

/-- Universal property of `adjanClosure R`: for any submonoid `T` satisfying property
$(\mathcal{A})$, `adjanClosure R ≤ T` iff `R ⊆ T`. -/
theorem adjanClosure_le_iff {R : Set (FreeMonoid α)} {T : Submonoid (FreeMonoid α)}
    (hT : HasPropertyA T) : adjanClosure R ≤ T ↔ R ⊆ (T : Set (FreeMonoid α)) :=
  ⟨fun hle ↦ (subset_adjanClosure R).trans hle, fun hsub ↦ sInf_le ⟨hsub, hT⟩⟩

/-- For any monoid homomorphism `π : FreeMonoid α →* M`, the preimage of the unit submonoid
`IsUnit.submonoid M` satisfies property $(\mathcal{A})$. -/
theorem hasPropertyA_comap_isUnit {M : Type v} [Monoid M] (π : FreeMonoid α →* M) :
    HasPropertyA ((IsUnit.submonoid M).comap π) := by
  intro a b c hab hbc
  change IsUnit (π (a * b)) at hab
  change IsUnit (π (b * c)) at hbc
  rw [map_mul] at hab hbc
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  have hb_left : ((↑u⁻¹ : M) * π a) * π b = 1 := by
    rw [mul_assoc, ← hu]; exact u.inv_mul
  have hb_right : π b * (π c * (↑v⁻¹ : M)) = 1 := by
    rw [← mul_assoc, ← hv]; exact v.mul_inv
  have hinv_eq : (↑u⁻¹ : M) * π a = π c * (↑v⁻¹ : M) := by
    calc (↑u⁻¹ : M) * π a = ((↑u⁻¹ : M) * π a) * 1 := (mul_one _).symm
      _ = ((↑u⁻¹ : M) * π a) * (π b * (π c * (↑v⁻¹ : M))) := by rw [hb_right]
      _ = (((↑u⁻¹ : M) * π a) * π b) * (π c * (↑v⁻¹ : M)) := (mul_assoc _ _ _).symm
      _ = π c * (↑v⁻¹ : M) := by rw [hb_left, one_mul]
  have hb_unit : IsUnit (π b) :=
    ⟨⟨π b, π c * (↑v⁻¹ : M), hb_right, hinv_eq ▸ hb_left⟩, rfl⟩
  have ha_unit : IsUnit (π a) := by
    have h := (hu ▸ u.isUnit : IsUnit (π a * π b)).mul hb_unit.unit⁻¹.isUnit
    simpa only [mul_assoc, hb_unit.mul_val_inv, mul_one] using h
  have hc_unit : IsUnit (π c) := by
    have h := hb_unit.unit⁻¹.isUnit.mul (hv ▸ v.isUnit : IsUnit (π b * π c))
    simpa only [← mul_assoc, hb_unit.val_inv_mul, one_mul] using h
  exact ⟨ha_unit, hb_unit, hc_unit⟩

/-- **Soundness of Adjan's closure**: for any monoid homomorphism `π : FreeMonoid α →* M` sending
every word in `R` to a unit in `M`, every word in `adjanClosure R` maps to a unit in `M`. -/
theorem isUnit_of_mem_adjanClosure {M : Type v} [Monoid M] (π : FreeMonoid α →* M)
    {R : Set (FreeMonoid α)} (hR : ∀ r ∈ R, IsUnit (π r)) {w : FreeMonoid α}
    (hw : w ∈ adjanClosure R) : IsUnit (π w) :=
  ((adjanClosure_le_iff (hasPropertyA_comap_isUnit π)).mpr fun r hr ↦ hR r hr) hw

/-- A subset `C ⊆ FreeMonoid α` is a **prefix code** if `1 ∉ C` and no element of `C` is a proper
prefix of another element of `C`. -/
def IsPrefixCode (C : Set (FreeMonoid α)) : Prop :=
  (1 : FreeMonoid α) ∉ C ∧ ∀ u ∈ C, ∀ v : FreeMonoid α, v ≠ 1 → u * v ∉ C

/-- Definitional unfolding of `FreeMonoid.IsPrefixCode`. -/
theorem isPrefixCode_def (C : Set (FreeMonoid α)) :
    IsPrefixCode C = ((1 : FreeMonoid α) ∉ C ∧ ∀ u ∈ C, ∀ v : FreeMonoid α, v ≠ 1 → u * v ∉ C) :=
  rfl

@[simp, grind =]
theorem isPrefixCode_iff {C : Set (FreeMonoid α)} :
    IsPrefixCode C ↔ (1 : FreeMonoid α) ∉ C ∧ ∀ u ∈ C, ∀ v : FreeMonoid α, v ≠ 1 → u * v ∉ C :=
  Iff.rfl

/-- A subset `C ⊆ FreeMonoid α` is a **suffix code** if `1 ∉ C` and no element of `C` is a proper
suffix of another element of `C`. -/
def IsSuffixCode (C : Set (FreeMonoid α)) : Prop :=
  (1 : FreeMonoid α) ∉ C ∧ ∀ u ∈ C, ∀ v : FreeMonoid α, v ≠ 1 → v * u ∉ C

/-- Definitional unfolding of `FreeMonoid.IsSuffixCode`. -/
theorem isSuffixCode_def (C : Set (FreeMonoid α)) :
    IsSuffixCode C = ((1 : FreeMonoid α) ∉ C ∧ ∀ u ∈ C, ∀ v : FreeMonoid α, v ≠ 1 → v * u ∉ C) :=
  rfl

@[simp, grind =]
theorem isSuffixCode_iff {C : Set (FreeMonoid α)} :
    IsSuffixCode C ↔ (1 : FreeMonoid α) ∉ C ∧ ∀ u ∈ C, ∀ v : FreeMonoid α, v ≠ 1 → v * u ∉ C :=
  Iff.rfl

/-- A subset `C ⊆ FreeMonoid α` is a **biprefix code** if it is both a prefix code and a suffix
code. -/
def IsBiprefixCode (C : Set (FreeMonoid α)) : Prop := IsPrefixCode C ∧ IsSuffixCode C

/-- Definitional unfolding of `FreeMonoid.IsBiprefixCode`. -/
theorem isBiprefixCode_def (C : Set (FreeMonoid α)) :
    IsBiprefixCode C = (IsPrefixCode C ∧ IsSuffixCode C) := rfl

@[simp, grind =]
theorem isBiprefixCode_iff {C : Set (FreeMonoid α)} :
    IsBiprefixCode C ↔ IsPrefixCode C ∧ IsSuffixCode C := Iff.rfl

/-- A set of words `W ⊆ FreeMonoid α` is **overlap-free** if for all `w₁, w₂ ∈ W`, no nonempty
word `b` can simultaneously be a suffix of `w₁` and a prefix of `w₂` unless `b = w₁ = w₂`
(i.e. `a = 1` and `c = 1` whenever `w₁ = a * b`, `w₂ = b * c`, and `b ≠ 1`). -/
def IsOverlapFree (W : Set (FreeMonoid α)) : Prop :=
  ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ a b c : FreeMonoid α,
    w₁ = a * b → w₂ = b * c → b ≠ 1 → a = 1 ∧ c = 1

/-- Definitional unfolding of `FreeMonoid.IsOverlapFree`. -/
theorem isOverlapFree_def (W : Set (FreeMonoid α)) :
    IsOverlapFree W =
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ a b c : FreeMonoid α,
        w₁ = a * b → w₂ = b * c → b ≠ 1 → a = 1 ∧ c = 1 := rfl

@[simp, grind =]
theorem isOverlapFree_iff {W : Set (FreeMonoid α)} :
    IsOverlapFree W ↔
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ a b c : FreeMonoid α,
        w₁ = a * b → w₂ = b * c → b ≠ 1 → a = 1 ∧ c = 1 := Iff.rfl

/-- Every overlap-free set not containing `1` is a biprefix code. -/
theorem isBiprefixCode_of_isOverlapFree {W : Set (FreeMonoid α)}
    (h1 : (1 : FreeMonoid α) ∉ W) (hof : IsOverlapFree W) : IsBiprefixCode W := by
  refine ⟨⟨h1, fun u hu v hv huv ↦ ?_⟩, ⟨h1, fun u hu v hv hvu ↦ ?_⟩⟩
  · have hu1 : u ≠ 1 := fun h ↦ h1 (h ▸ hu)
    exact hv (hof u hu (u * v) huv 1 u v (one_mul u).symm rfl hu1).2
  · have hu1 : u ≠ 1 := fun h ↦ h1 (h ▸ hu)
    exact hv (hof (v * u) hvu u hu v u 1 rfl (mul_one u).symm hu1).1

/-- The set of irreducible nonempty elements $T^+ \setminus T^+ T^+$ of a submonoid
`T : Submonoid (FreeMonoid α)`. -/
def irreducibleBase (T : Submonoid (FreeMonoid α)) : Set (FreeMonoid α) :=
  {u ∈ T | u ≠ 1 ∧ ∀ p q : FreeMonoid α, u = p * q → p ∈ T → q ∈ T → p = 1 ∨ q = 1}

/-- Definitional unfolding of `FreeMonoid.irreducibleBase`. -/
theorem irreducibleBase_def (T : Submonoid (FreeMonoid α)) :
    irreducibleBase T =
      {u ∈ T | u ≠ 1 ∧ ∀ p q : FreeMonoid α, u = p * q → p ∈ T → q ∈ T → p = 1 ∨ q = 1} := rfl

@[simp, grind =]
theorem mem_irreducibleBase_iff {T : Submonoid (FreeMonoid α)} {u : FreeMonoid α} :
    u ∈ irreducibleBase T ↔
      u ∈ T ∧ u ≠ 1 ∧ ∀ p q : FreeMonoid α, u = p * q → p ∈ T → q ∈ T → p = 1 ∨ q = 1 := Iff.rfl

/-- For any submonoid `T` satisfying property $(\mathcal{A})$, `irreducibleBase T` is a biprefix
code. -/
theorem isBiprefixCode_irreducibleBase {T : Submonoid (FreeMonoid α)} (hT : HasPropertyA T) :
    IsBiprefixCode (irreducibleBase T) := by
  refine ⟨⟨fun h1 ↦ h1.2.1 rfl, fun u hu v hv huv ↦ ?_⟩,
    ⟨fun h1 ↦ h1.2.1 rfl, fun u hu v hv hvu ↦ ?_⟩⟩
  · have hvT : v ∈ T := (hT 1 u v (by rw [one_mul]; exact hu.1) huv.1).2.2
    rcases huv.2.2 u v rfl hu.1 hvT with hu1 | hv1
    · exact hu.2.1 hu1
    · exact hv hv1
  · have hvT : v ∈ T := (hT v u 1 hvu.1 (by rw [mul_one]; exact hu.1)).1
    rcases hvu.2.2 v u rfl hvT hu.1 with hv1 | hu1
    · exact hv hv1
    · exact hu.2.1 hu1

/-- Every submonoid `T : Submonoid (FreeMonoid α)` is generated by its irreducible elements
`irreducibleBase T`. -/
theorem closure_irreducibleBase_eq (T : Submonoid (FreeMonoid α)) :
    Submonoid.closure (irreducibleBase T) = T := by
  apply le_antisymm
  · rw [Submonoid.closure_le]; exact fun _ hu ↦ hu.1
  · intro w hw
    suffices ∀ n : ℕ, ∀ u : FreeMonoid α, u.toList.length ≤ n → u ∈ T →
        u ∈ Submonoid.closure (irreducibleBase T) from this w.toList.length w le_rfl hw
    intro n; induction n with
    | zero =>
      intro u hlen _
      rw [eq_one_of_toList_length_zero (Nat.le_zero.mp hlen)]; exact Submonoid.one_mem _
    | succ n ih =>
      intro u hlen hu
      by_cases hu1 : u = 1
      · rw [hu1]; exact Submonoid.one_mem _
      · by_cases hirr : ∀ p q : FreeMonoid α, u = p * q → p ∈ T → q ∈ T → p = 1 ∨ q = 1
        · exact Submonoid.subset_closure ⟨hu, hu1, hirr⟩
        · push Not at hirr
          rcases hirr with ⟨p, q, rfl, hpT, hqT, hp1, hq1⟩
          have hplen : p.toList.length ≤ n := by
            have := toList_length_lt_of_eq_mul_ne_one_right (u := p * q) rfl hq1; omega
          have hqlen : q.toList.length ≤ n := by
            have := toList_length_lt_of_eq_mul_ne_one_left (u := p * q) rfl hp1; omega
          exact Submonoid.mul_mem _ (ih p hplen hpT) (ih q hqlen hqT)

private lemma eq_of_isPrefixCode_mul {C : Set (FreeMonoid α)} (hC : IsPrefixCode C)
    {u₁ v₁ u₂ v₂ : FreeMonoid α} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (heq : u₁ * v₁ = u₂ * v₂) : u₁ = u₂ := by
  rcases PaperLib.FreeMonoid.levi_prefix_or heq with ⟨m, hm, _⟩ | ⟨m, hm, _⟩
  · by_cases hm1 : m = 1
    · rw [hm, hm1, mul_one]
    · exact False.elim (hC.2 u₁ hu₁ m hm1 (hm ▸ hu₂))
  · by_cases hm1 : m = 1
    · rw [hm, hm1, mul_one]
    · exact False.elim (hC.2 u₂ hu₂ m hm1 (hm ▸ hu₁))

/-- Helper: the canonical evaluation map from `FreeMonoid C` to `Submonoid.closure C` is
bijective whenever `C` is a prefix code. -/
theorem bijective_lift_of_isPrefixCode {C : Set (FreeMonoid α)} (hC : IsPrefixCode C) :
    Function.Bijective
      (FreeMonoid.lift fun c : C ↦
        (⟨c.val, Submonoid.subset_closure c.property⟩ : Submonoid.closure C)) := by
  let φ : FreeMonoid C →* Submonoid.closure C :=
    FreeMonoid.lift fun c : C ↦ ⟨c.val, Submonoid.subset_closure c.property⟩
  constructor
  · intro x y hxy
    have hval : (FreeMonoid.lift (fun c : C ↦ c.val) x : FreeMonoid α) =
        FreeMonoid.lift (fun c : C ↦ c.val) y := by
      have h1 : (Submonoid.subtype (Submonoid.closure C)).comp φ =
          FreeMonoid.lift (fun c : C ↦ c.val) := by ext c; rfl
      have h2 := congrArg (Submonoid.subtype (Submonoid.closure C)) hxy
      change ((Submonoid.subtype (Submonoid.closure C)).comp φ) x =
        ((Submonoid.subtype (Submonoid.closure C)).comp φ) y at h2
      rwa [h1] at h2
    suffices ∀ L₁ L₂ : List C,
        (L₁.map Subtype.val).prod = (L₂.map Subtype.val).prod → L₁ = L₂ by
      have hlift : ∀ z : FreeMonoid C,
          FreeMonoid.lift (fun c : C ↦ c.val) z = (z.toList.map Subtype.val).prod := by
        intro z; induction z with
        | one => simp
        | of c => simp
        | mul a b iha ihb => simp [iha, ihb]
      rw [hlift, hlift] at hval
      exact FreeMonoid.ext (this x.toList y.toList hval)
    intro L₁; induction L₁ with
    | nil =>
      intro L₂ hprod; cases L₂ with
      | nil => rfl
      | cons c cs =>
        simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons] at hprod
        exact False.elim (hC.1 ((eq_one_of_mul_eq_one hprod.symm).1 ▸ c.property))
    | cons c₁ cs₁ ih =>
      intro L₂ hprod; cases L₂ with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons] at hprod
        exact False.elim (hC.1 ((eq_one_of_mul_eq_one hprod).1 ▸ c₁.property))
      | cons c₂ cs₂ =>
        simp only [List.map_cons, List.prod_cons] at hprod
        have hc : c₁ = c₂ := Subtype.ext (eq_of_isPrefixCode_mul hC c₁.property c₂.property hprod)
        subst hc; congr 1
        exact ih cs₂ (mul_left_cancel hprod)
  · rintro ⟨w, hw⟩
    induction hw using Submonoid.closure_induction with
    | mem u hu => exact ⟨FreeMonoid.of ⟨u, hu⟩, by simp⟩
    | one => exact ⟨1, map_one φ⟩
    | mul _ _ _ _ iha ihb =>
      rcases iha with ⟨x, hx⟩; rcases ihb with ⟨y, hy⟩
      exact ⟨x * y, by rw [map_mul, hx, hy]; rfl⟩

/-- Any prefix code `C ⊆ FreeMonoid α` freely generates `Submonoid.closure C`: the canonical
homomorphism `FreeMonoid C →* Submonoid.closure C` is a monoid isomorphism. -/
noncomputable def freeMonoidEquivOfIsPrefixCode {C : Set (FreeMonoid α)}
    (hC : IsPrefixCode C) : FreeMonoid C ≃* Submonoid.closure C :=
  MulEquiv.ofBijective
    (FreeMonoid.lift fun c : C ↦ ⟨c.val, Submonoid.subset_closure c.property⟩)
    (bijective_lift_of_isPrefixCode hC)

@[simp, grind =]
theorem freeMonoidEquivOfIsPrefixCode_of {C : Set (FreeMonoid α)}
    (hC : IsPrefixCode C) (c : C) :
    (freeMonoidEquivOfIsPrefixCode hC (FreeMonoid.of c) : FreeMonoid α) = c.val := rfl

/-- **Adjan's biprefix code** $B(R)$: the irreducible generating set of `adjanClosure R`. -/
def adjanCode (R : Set (FreeMonoid α)) : Set (FreeMonoid α) := irreducibleBase (adjanClosure R)

/-- Definitional unfolding of `FreeMonoid.adjanCode`. -/
theorem adjanCode_def (R : Set (FreeMonoid α)) :
    adjanCode R = irreducibleBase (adjanClosure R) := rfl

/-- `adjanCode R` is a biprefix code. -/
theorem isBiprefixCode_adjanCode (R : Set (FreeMonoid α)) : IsBiprefixCode (adjanCode R) :=
  isBiprefixCode_irreducibleBase (hasPropertyA_adjanClosure R)

/-- `adjanCode R` generates `adjanClosure R`. -/
@[simp, grind =]
theorem closure_adjanCode_eq (R : Set (FreeMonoid α)) :
    Submonoid.closure (adjanCode R) = adjanClosure R :=
  closure_irreducibleBase_eq (adjanClosure R)

/-- `adjanClosure R` is a free monoid freely generated by the biprefix code `adjanCode R`. -/
noncomputable def freeMonoidEquivAdjanClosure (R : Set (FreeMonoid α)) :
    FreeMonoid (adjanCode R) ≃* adjanClosure R :=
  (freeMonoidEquivOfIsPrefixCode (isBiprefixCode_adjanCode R).1).trans
    (MulEquiv.submonoidCongr (closure_adjanCode_eq R))

@[simp, grind =]
theorem freeMonoidEquivAdjanClosure_of (R : Set (FreeMonoid α)) (c : adjanCode R) :
    (freeMonoidEquivAdjanClosure R (FreeMonoid.of c) : FreeMonoid α) = c.val := rfl

private lemma mem_closure_iff_exists_list {W : Set (FreeMonoid α)} {w : FreeMonoid α} :
    w ∈ Submonoid.closure W ↔ ∃ L : List (FreeMonoid α), (∀ u ∈ L, u ∈ W) ∧ L.prod = w := by
  constructor
  · intro hw
    induction hw using Submonoid.closure_induction with
    | mem u hu => exact ⟨[u], by simp [hu], by simp⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul _ _ _ _ ihx ihy =>
      rcases ihx with ⟨L₁, hL₁, rfl⟩; rcases ihy with ⟨L₂, hL₂, rfl⟩
      exact ⟨L₁ ++ L₂, fun u hu ↦ (List.mem_append.mp hu).elim (hL₁ u) (hL₂ u), List.prod_append⟩
  · rintro ⟨L, hL, rfl⟩
    induction L with
    | nil => exact Submonoid.one_mem _
    | cons u us ih =>
      rw [List.prod_cons]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure (hL u (List.mem_cons_self ..)))
        (ih fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))

private lemma mem_closure_of_prefixCode_cancel {W : Set (FreeMonoid α)} (hC : IsPrefixCode W)
    {L₁ L₂ : List (FreeMonoid α)} (hL₁ : ∀ u ∈ L₁, u ∈ W) (hL₂ : ∀ u ∈ L₂, u ∈ W)
    {c : FreeMonoid α} (heq : L₂.prod = L₁.prod * c) : c ∈ Submonoid.closure W := by
  induction L₁ generalizing L₂ with
  | nil =>
    simp only [List.prod_nil, one_mul] at heq
    exact mem_closure_iff_exists_list.mpr ⟨L₂, hL₂, heq⟩
  | cons x xs ih =>
    cases L₂ with
    | nil =>
      simp only [List.prod_nil, List.prod_cons, mul_assoc] at heq
      exact False.elim (hC.1 ((eq_one_of_mul_eq_one heq.symm).1 ▸ hL₁ x (List.mem_cons_self ..)))
    | cons y ys =>
      simp only [List.prod_cons, mul_assoc] at heq
      have hxy : y = x := eq_of_isPrefixCode_mul hC (hL₂ y (List.mem_cons_self ..))
        (hL₁ x (List.mem_cons_self ..)) heq
      subst hxy
      exact ih (fun u hu ↦ hL₁ u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ hL₂ u (List.mem_cons_of_mem _ hu)) (mul_left_cancel heq)

private lemma not_exists_prod_eq_proper_suffix_mul {W : Set (FreeMonoid α)}
    (h1 : (1 : FreeMonoid α) ∉ W) (hof : IsOverlapFree W)
    {w₁ a m z : FreeMonoid α} (hw₁ : w₁ ∈ W) (hsplit : w₁ = a * m)
    (ha : a ≠ 1) (hm : m ≠ 1)
    {L : List (FreeMonoid α)} (hL : ∀ u ∈ L, u ∈ W) (hprod : L.prod = m * z) : False := by
  suffices ∀ n : ℕ, ∀ a m z : FreeMonoid α, m.toList.length ≤ n →
      w₁ = a * m → a ≠ 1 → m ≠ 1 →
      ∀ L : List (FreeMonoid α), (∀ u ∈ L, u ∈ W) → L.prod = m * z → False from
    this m.toList.length a m z le_rfl hsplit ha hm L hL hprod
  intro n; induction n with
  | zero =>
    intro _ m _ hlen _ _ hm_ne _ _ _
    exact hm_ne (eq_one_of_toList_length_zero (Nat.le_zero.mp hlen))
  | succ n ih =>
    intro a m z hlen hsp ha_ne hm_ne L hL' hpr
    cases L with
    | nil =>
      simp only [List.prod_nil] at hpr
      exact hm_ne (eq_one_of_mul_eq_one hpr.symm).1
    | cons w₂ ws₂ =>
      simp only [List.prod_cons] at hpr
      have hw₂W : w₂ ∈ W := hL' w₂ (List.mem_cons_self ..)
      have hw₂_ne : w₂ ≠ 1 := fun h ↦ h1 (h ▸ hw₂W)
      rcases PaperLib.FreeMonoid.levi_prefix_or hpr with ⟨t, rfl, ht⟩ | ⟨t, rfl, _⟩
      · by_cases ht1 : t = 1
        · subst ht1; rw [mul_one] at hsp
          exact ha_ne (hof w₁ hw₁ w₂ hw₂W a w₂ 1 hsp (mul_one w₂).symm hw₂_ne).1
        · have htlen : t.toList.length ≤ n := by
            have := toList_length_lt_of_eq_mul_ne_one_left (u := w₂ * t) rfl hw₂_ne; omega
          have haw₂ : a * w₂ ≠ 1 := fun h ↦ ha_ne (eq_one_of_mul_eq_one h).1
          exact ih (a * w₂) t z htlen (by rw [hsp, mul_assoc]) haw₂ ht1 ws₂
            (fun u hu ↦ hL' u (List.mem_cons_of_mem _ hu)) ht
      · exact ha_ne (hof w₁ hw₁ (m * t) hw₂W a m t hsp rfl hm_ne).1

/-- For any overlap-free set `W` with `1 ∉ W`, `Submonoid.closure W` satisfies property
$(\mathcal{A})$. -/
theorem hasPropertyA_closure_of_isOverlapFree {W : Set (FreeMonoid α)}
    (h1 : (1 : FreeMonoid α) ∉ W) (hof : IsOverlapFree W) :
    HasPropertyA (Submonoid.closure W) := by
  have hpc : IsPrefixCode W := (isBiprefixCode_of_isOverlapFree h1 hof).1
  have hstep : ∀ L₁ L₂ : List (FreeMonoid α), (∀ u ∈ L₁, u ∈ W) → (∀ u ∈ L₂, u ∈ W) →
      ∀ a b c : FreeMonoid α, L₁.prod = a * b → L₂.prod = b * c →
        a ∈ Submonoid.closure W ∧ b ∈ Submonoid.closure W ∧ c ∈ Submonoid.closure W := by
    intro L₁; induction L₁ with
    | nil =>
      intro L₂ _ hL₂ a b c h1eq h2eq
      simp only [List.prod_nil] at h1eq
      obtain ⟨rfl, rfl⟩ := eq_one_of_mul_eq_one h1eq.symm
      rw [one_mul] at h2eq
      exact ⟨Submonoid.one_mem _, Submonoid.one_mem _,
        mem_closure_iff_exists_list.mpr ⟨L₂, hL₂, h2eq⟩⟩
    | cons w₁ ws₁ ih =>
      intro L₂ hL₁ hL₂ a b c h1eq h2eq
      simp only [List.prod_cons] at h1eq
      have hw₁W : w₁ ∈ W := hL₁ w₁ (List.mem_cons_self ..)
      have hws₁W : ∀ u ∈ ws₁, u ∈ W := fun u hu ↦ hL₁ u (List.mem_cons_of_mem _ hu)
      rcases PaperLib.FreeMonoid.levi_prefix_or h1eq with ⟨m, rfl, hm⟩ | ⟨m, hwm, hm⟩
      · have ⟨hmC, hbC, hcC⟩ := ih L₂ hws₁W hL₂ m b c hm h2eq
        exact ⟨Submonoid.mul_mem _ (Submonoid.subset_closure hw₁W) hmC, hbC, hcC⟩
      · by_cases ha1 : a = 1
        · subst ha1; rw [one_mul] at h1eq hwm
          exact ⟨Submonoid.one_mem _,
            mem_closure_iff_exists_list.mpr ⟨w₁ :: ws₁, hL₁, by rw [List.prod_cons, h1eq]⟩,
            mem_closure_of_prefixCode_cancel hpc hL₁ hL₂ (by rw [List.prod_cons, h1eq, h2eq])⟩
        · by_cases hm1 : m = 1
          · subst hm1; rw [mul_one] at hwm; rw [one_mul] at hm; subst hwm hm
            exact ⟨Submonoid.subset_closure hw₁W,
              mem_closure_iff_exists_list.mpr ⟨ws₁, hws₁W, rfl⟩,
              mem_closure_of_prefixCode_cancel hpc hws₁W hL₂ h2eq⟩
          · exact False.elim (not_exists_prod_eq_proper_suffix_mul h1 hof hw₁W hwm ha1 hm1 hL₂
              (by rw [h2eq, hm, mul_assoc]))
  intro a b c hab hbc
  rcases mem_closure_iff_exists_list.mp hab with ⟨L₁, hL₁, hL₁p⟩
  rcases mem_closure_iff_exists_list.mp hbc with ⟨L₂, hL₂, hL₂p⟩
  exact hstep L₁ L₂ hL₁ hL₂ a b c hL₁p hL₂p

/-- If `W ⊆ FreeMonoid α` is overlap-free and `1 ∉ W`, then
`adjanClosure W = Submonoid.closure W`. -/
theorem adjanClosure_eq_of_isOverlapFree {W : Set (FreeMonoid α)}
    (h1 : (1 : FreeMonoid α) ∉ W) (hof : IsOverlapFree W) :
    adjanClosure W = Submonoid.closure W := by
  apply le_antisymm
  · exact (adjanClosure_le_iff (hasPropertyA_closure_of_isOverlapFree h1 hof)).mpr
      Submonoid.subset_closure
  · exact Submonoid.closure_le.mpr (subset_adjanClosure W)

/-- If `W ⊆ FreeMonoid α` is overlap-free and `1 ∉ W`, then Adjan's biprefix code is `W` itself:
`adjanCode W = W`. -/
theorem adjanCode_eq_self_of_isOverlapFree {W : Set (FreeMonoid α)}
    (h1 : (1 : FreeMonoid α) ∉ W) (hof : IsOverlapFree W) :
    adjanCode W = W := by
  rw [adjanCode_def, adjanClosure_eq_of_isOverlapFree h1 hof]
  ext u; rw [mem_irreducibleBase_iff]
  have hpc := (isBiprefixCode_of_isOverlapFree h1 hof).1
  constructor
  · rintro ⟨huC, hu1, hirr⟩
    induction huC using Submonoid.closure_induction with
    | mem _ hx => exact hx
    | one => exact False.elim (hu1 rfl)
    | mul a b ha hb iha ihb =>
      rcases hirr a b rfl ha hb with rfl | rfl
      · rw [one_mul] at hu1 ⊢
        exact ihb hu1 fun p q hpq hp hq ↦ hirr p q (by rw [one_mul, hpq]) hp hq
      · rw [mul_one] at hu1 ⊢
        exact iha hu1 fun p q hpq hp hq ↦ hirr p q (by rw [mul_one, hpq]) hp hq
  · intro huW
    refine ⟨Submonoid.subset_closure huW, fun hu1 ↦ h1 (hu1 ▸ huW), fun p q hpq hpC hqC ↦ ?_⟩
    by_contra hne; push Not at hne; rcases hne with ⟨hp1, hq1⟩
    have hex_pref : ∀ x ∈ Submonoid.closure W, x ≠ 1 →
        ∃ w ∈ W, ∃ t : FreeMonoid α, x = w * t := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem w hw => intro _; exact ⟨w, hw, 1, (mul_one w).symm⟩
      | one => intro h; exact False.elim (h rfl)
      | mul a b _ _ iha ihb =>
        intro hab
        by_cases ha1 : a = 1
        · subst ha1; rw [one_mul] at hab ⊢; exact ihb hab
        · rcases iha ha1 with ⟨w, hw, t, rfl⟩
          exact ⟨w, hw, t * b, mul_assoc w t b⟩
    rcases hex_pref p hpC hp1 with ⟨w, hwW, t, rfl⟩
    have htq1 : t * q ≠ 1 := fun h0 ↦ hq1 (eq_one_of_mul_eq_one h0).2
    exact hpc.2 w hwW (t * q) htq1 (by rw [← mul_assoc, ← hpq]; exact huW)

end PropertyAAndCodes
end FreeMonoid

/-! ### 5. Sharpness Counterexample, Overlap-Free Convergence, and `[Nontrivial]` Witnesses -/

namespace SpecialMonoid

section OverlapFreeOneRelator
variable {α : Type u}

/-- **Overlap-free one-relator base case**: if `r : FreeMonoid α` is nonempty and `{r}` is
overlap-free, then the single-rule string rewriting system `SpecialMonoidRel {r}` is convergent
(terminating and confluent). -/
theorem isConvergentSystem_singleton_of_isOverlapFree {r : FreeMonoid α}
    (hr : r ≠ 1) (hof : FreeMonoid.IsOverlapFree ({r} : Set (FreeMonoid α))) :
    PaperLib.FreeMonoid.IsConvergentSystem (SpecialMonoidRel ({r} : Set (FreeMonoid α))) := by
  have hlen :
      PaperLib.FreeMonoid.IsLengthReducing (SpecialMonoidRel ({r} : Set (FreeMonoid α))) := by
    rintro l s ⟨hl, rfl⟩
    rw [Set.mem_singleton_iff] at hl; subst hl
    simp only [FreeMonoid.toList_one, List.length_nil]
    exact Nat.pos_of_ne_zero fun h0 ↦ hr (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have hterm :
      PaperLib.FreeMonoid.IsTerminatingSystem (SpecialMonoidRel ({r} : Set (FreeMonoid α))) :=
    hlen.isTerminatingSystem
  rw [PaperLib.FreeMonoid.isConvergentSystem_iff_isCriticalPairJoinable hterm]
  intro u v hcp
  rcases hcp with ⟨l₁, r₁, l₂, r₂, a, b, c, ⟨hl₁, rfl⟩, ⟨hl₂, rfl⟩, hb, h1, h2, rfl, rfl⟩ |
      ⟨l₁, r₁, l₂, r₂, a, c, ⟨hl₁, rfl⟩, ⟨hl₂, rfl⟩, h1, rfl, rfl⟩
  · rw [Set.mem_singleton_iff] at hl₁ hl₂
    have ⟨ha1, hc1⟩ := hof l₁ (hl₁ ▸ Set.mem_singleton r) l₂ (hl₂ ▸ Set.mem_singleton r)
      a b c h1 h2 hb
    subst ha1 hc1; exact PaperLib.FreeMonoid.RewriteJoinable.refl _
  · rw [Set.mem_singleton_iff] at hl₁ hl₂
    rw [hl₁, hl₂] at h1
    have hlen_eq : r.toList.length = a.toList.length + r.toList.length + c.toList.length := by
      have := congrArg (fun w : FreeMonoid α ↦ w.toList.length) h1
      simpa only [FreeMonoid.toList_mul, List.length_append] using this
    have ha1 : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    have hc1 : c = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    subst ha1 hc1; exact PaperLib.FreeMonoid.RewriteJoinable.refl _

/-- For a nonempty self-non-overlapping word `r`, Adjan's biprefix code is `{r}`. -/
theorem adjanCode_singleton_of_isOverlapFree {r : FreeMonoid α}
    (hr : r ≠ 1) (hof : FreeMonoid.IsOverlapFree ({r} : Set (FreeMonoid α))) :
    FreeMonoid.adjanCode ({r} : Set (FreeMonoid α)) = {r} :=
  FreeMonoid.adjanCode_eq_self_of_isOverlapFree (fun h ↦ hr h.symm) hof

end OverlapFreeOneRelator

section AdjanCounterexample

/-- The defining relators `{ab, cabd, cdd}` on `Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = d`) for
the multi-relator sharpness counterexample to Adjan's overlap algorithm. -/
def adjanCounterexampleRels : Set (FreeMonoid (Fin 4)) :=
  {FreeMonoid.of 0 * FreeMonoid.of 1,
   FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 3,
   FreeMonoid.of 2 * FreeMonoid.of 3 * FreeMonoid.of 3}

/-- Definitional unfolding of `SpecialMonoid.adjanCounterexampleRels`. -/
theorem adjanCounterexampleRels_def :
    adjanCounterexampleRels =
      {FreeMonoid.of 0 * FreeMonoid.of 1,
       FreeMonoid.of 2 * FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 3,
       FreeMonoid.of 2 * FreeMonoid.of 3 * FreeMonoid.of 3} := rfl

private lemma adjanCounterexampleRels_toList_mem {w : FreeMonoid (Fin 4)}
    (hw : w ∈ adjanCounterexampleRels) :
    w.toList = [0, 1] ∨ w.toList = [2, 0, 1, 3] ∨ w.toList = [2, 3, 3] := by
  rcases hw with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma list_overlap_of_decidable {L₁ L₂ : List (Fin 4)}
    (hcheck : ∀ k ∈ List.range' 1 (min L₁.length L₂.length),
      L₁.drop (L₁.length - k) = L₂.take k → k = L₁.length ∧ k = L₂.length)
    {a b c : List (Fin 4)} (ha : L₁ = a ++ b) (hc : L₂ = b ++ c) (hb : b ≠ []) :
    a = [] ∧ c = [] := by
  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb
  have h1len : L₁.length = a.length + b.length := by rw [ha, List.length_append]
  have h2len : L₂.length = b.length + c.length := by rw [hc, List.length_append]
  have hmem : b.length ∈ List.range' 1 (min L₁.length L₂.length) := by
    rw [List.mem_range']; exact ⟨b.length - 1, by omega, by omega⟩
  have hdrop : L₁.drop (L₁.length - b.length) = b := by
    rw [h1len, show a.length + b.length - b.length = a.length from by omega, ha, List.drop_left]
  have htake : L₂.take b.length = b := by rw [hc, List.take_left]
  have ⟨h1eq, h2eq⟩ := hcheck b.length hmem (hdrop.trans htake.symm)
  exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩

/-- The relator set `{ab, cabd, cdd}` has no nontrivial prefix-suffix overlaps. -/
theorem isOverlapFree_adjanCounterexampleRels :
    FreeMonoid.IsOverlapFree adjanCounterexampleRels := by
  intro w₁ hw₁ w₂ hw₂ a b c h1 h2 hb
  have hl1 : w₁.toList = a.toList ++ b.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h1
  have hl2 : w₂.toList = b.toList ++ c.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h2
  have hbl : b.toList ≠ [] := fun h ↦ hb (FreeMonoid.ext h)
  have hcheck : ∀ L₁ ∈ ([[0, 1], [2, 0, 1, 3], [2, 3, 3]] : List (List (Fin 4))),
      ∀ L₂ ∈ ([[0, 1], [2, 0, 1, 3], [2, 3, 3]] : List (List (Fin 4))),
      ∀ k ∈ List.range' 1 (min L₁.length L₂.length),
      L₁.drop (L₁.length - k) = L₂.take k → k = L₁.length ∧ k = L₂.length := by decide
  have hm₁ : w₁.toList ∈ ([[0, 1], [2, 0, 1, 3], [2, 3, 3]] : List (List (Fin 4))) := by
    rcases adjanCounterexampleRels_toList_mem hw₁ with h | h | h <;> simp [h]
  have hm₂ : w₂.toList ∈ ([[0, 1], [2, 0, 1, 3], [2, 3, 3]] : List (List (Fin 4))) := by
    rcases adjanCounterexampleRels_toList_mem hw₂ with h | h | h <;> simp [h]
  have ⟨hal, hcl⟩ := list_overlap_of_decidable (hcheck w₁.toList hm₁ w₂.toList hm₂) hl1 hl2 hbl
  exact ⟨FreeMonoid.ext hal, FreeMonoid.ext hcl⟩

/-- Adjan's biprefix code for `{ab, cabd, cdd}` equals `{ab, cabd, cdd}` itself. -/
theorem adjanCounterexample_adjanCode_eq :
    FreeMonoid.adjanCode adjanCounterexampleRels = adjanCounterexampleRels := by
  refine FreeMonoid.adjanCode_eq_self_of_isOverlapFree ?_ isOverlapFree_adjanCounterexampleRels
  intro h1; rcases adjanCounterexampleRels_toList_mem h1 with h | h | h <;> simp at h

/-- Neither `c` (`of 2`) nor `d` (`of 3`) belongs to Adjan's closure
`adjanClosure adjanCounterexampleRels`. -/
theorem adjanCounterexample_not_mem_adjanClosure :
    FreeMonoid.of (2 : Fin 4) ∉ FreeMonoid.adjanClosure adjanCounterexampleRels ∧
    FreeMonoid.of (3 : Fin 4) ∉ FreeMonoid.adjanClosure adjanCounterexampleRels := by
  have h1 : (1 : FreeMonoid (Fin 4)) ∉ adjanCounterexampleRels := fun h ↦ by
    rcases adjanCounterexampleRels_toList_mem h with h' | h' | h' <;> simp at h'
  rw [FreeMonoid.adjanClosure_eq_of_isOverlapFree h1 isOverlapFree_adjanCounterexampleRels]
  have hlen_ge_two : ∀ w ∈ Submonoid.closure adjanCounterexampleRels,
      w = 1 ∨ 2 ≤ w.toList.length := by
    intro w hw
    induction hw using Submonoid.closure_induction with
    | mem _ hx =>
      right; rcases adjanCounterexampleRels_toList_mem hx with h | h | h <;> simp [h]
    | one => exact Or.inl rfl
    | mul _ _ _ _ ihx ihy =>
      rcases ihx with rfl | hx2
      · rw [one_mul]; exact ihy
      · right; rw [FreeMonoid.toList_mul, List.length_append]; omega
  constructor <;> intro hmem <;> rcases hlen_ge_two _ hmem with h | h
  · have := congrArg FreeMonoid.toList h; simp at this
  · simp at h
  · have := congrArg FreeMonoid.toList h; simp at this
  · simp at h

/-- In `SpecialMonoid adjanCounterexampleRels`, both `c = of 2` and `d = of 3` equal `1`. -/
theorem adjanCounterexample_of_two_eq_one :
    of adjanCounterexampleRels 2 = 1 ∧ of adjanCounterexampleRels 3 = 1 := by
  have hab : of adjanCounterexampleRels 0 * of adjanCounterexampleRels 1 = 1 := by
    simpa only [map_mul, mk_of] using mk_eq_one_of_mem (R := adjanCounterexampleRels) (Or.inl rfl)
  have hcabd : of adjanCounterexampleRels 2 * of adjanCounterexampleRels 0 *
      of adjanCounterexampleRels 1 * of adjanCounterexampleRels 3 = 1 := by
    simpa only [map_mul, mk_of] using
      mk_eq_one_of_mem (R := adjanCounterexampleRels) (Or.inr (Or.inl rfl))
  have hcdd : of adjanCounterexampleRels 2 * of adjanCounterexampleRels 3 *
      of adjanCounterexampleRels 3 = 1 := by
    simpa only [map_mul, mk_of] using
      mk_eq_one_of_mem (R := adjanCounterexampleRels) (Or.inr (Or.inr rfl))
  have hcd : of adjanCounterexampleRels 2 * of adjanCounterexampleRels 3 = 1 := by
    calc of adjanCounterexampleRels 2 * of adjanCounterexampleRels 3
        = of adjanCounterexampleRels 2 * (of adjanCounterexampleRels 0 *
            of adjanCounterexampleRels 1) * of adjanCounterexampleRels 3 := by rw [hab, mul_one]
      _ = of adjanCounterexampleRels 2 * of adjanCounterexampleRels 0 *
            of adjanCounterexampleRels 1 * of adjanCounterexampleRels 3 := by simp only [mul_assoc]
      _ = 1 := hcabd
  have hd : of adjanCounterexampleRels 3 = 1 := by
    calc of adjanCounterexampleRels 3
        = 1 * of adjanCounterexampleRels 3 := (one_mul _).symm
      _ = of adjanCounterexampleRels 2 * of adjanCounterexampleRels 3 *
            of adjanCounterexampleRels 3 := by rw [hcd]
      _ = 1 := hcdd
  have hc : of adjanCounterexampleRels 2 = 1 := by
    calc of adjanCounterexampleRels 2
        = of adjanCounterexampleRels 2 * 1 := (mul_one _).symm
      _ = of adjanCounterexampleRels 2 * of adjanCounterexampleRels 3 := by rw [hd]
      _ = 1 := hcd
  exact ⟨hc, hd⟩

/-- Canonical monoid isomorphism between `SpecialMonoid adjanCounterexampleRels` and the bicyclic
monoid `Semigroup.BicyclicMonoid`, sending `a ↦ p`, `b ↦ q`, `c ↦ 1`, `d ↦ 1`. -/
def adjanCounterexampleMulEquivBicyclic :
    SpecialMonoid adjanCounterexampleRels ≃* Semigroup.BicyclicMonoid := by
  let f : Fin 4 → Semigroup.BicyclicMonoid
    | 0 => Semigroup.BicyclicMonoid.p
    | 1 => Semigroup.BicyclicMonoid.q
    | 2 => 1
    | 3 => 1
  have hf : ∀ r ∈ adjanCounterexampleRels, FreeMonoid.lift f r = 1 := by
    rintro r (rfl | rfl | rfl) <;> simp [f, Semigroup.BicyclicMonoid.p_mul_q]
  let φ : SpecialMonoid adjanCounterexampleRels →* Semigroup.BicyclicMonoid := lift f hf
  have hab : of adjanCounterexampleRels 0 * of adjanCounterexampleRels 1 = 1 := by
    simpa only [map_mul, mk_of] using mk_eq_one_of_mem (R := adjanCounterexampleRels) (Or.inl rfl)
  let ψMul : Semigroup.BicyclicMonoid →ₙ* SpecialMonoid adjanCounterexampleRels :=
    Semigroup.bicyclicEvalHom 1 (of adjanCounterexampleRels 0) (of adjanCounterexampleRels 1)
      (one_mul 1) (one_mul _) (mul_one _) (one_mul _) (mul_one _) hab
  let ψ : Semigroup.BicyclicMonoid →* SpecialMonoid adjanCounterexampleRels :=
    { toFun := ψMul, map_one' := one_mul 1, map_mul' := ψMul.map_mul' }
  refine MonoidHom.toMulEquiv φ ψ ?_ ?_
  · ext i; fin_cases i
    · change ψMul Semigroup.BicyclicMonoid.p = of adjanCounterexampleRels 0
      exact Semigroup.bicyclicEvalHom_p ..
    · change ψMul Semigroup.BicyclicMonoid.q = of adjanCounterexampleRels 1
      exact Semigroup.bicyclicEvalHom_q ..
    · change ψ 1 = of adjanCounterexampleRels 2
      rw [map_one]; exact adjanCounterexample_of_two_eq_one.1.symm
    · change ψ 1 = of adjanCounterexampleRels 3
      rw [map_one]; exact adjanCounterexample_of_two_eq_one.2.symm
  · refine MonoidHom.ext fun x ↦ ?_
    have hxp : φ (of adjanCounterexampleRels 0) = Semigroup.BicyclicMonoid.p := rfl
    have hxq : φ (of adjanCounterexampleRels 1) = Semigroup.BicyclicMonoid.q := rfl
    have hpow : ∀ (e : SpecialMonoid adjanCounterexampleRels) (n : ℕ),
        φ (Semigroup.relPow 1 e n) = (φ e) ^ n := fun e n ↦ by
      induction n with
      | zero => rw [Semigroup.relPow_zero, pow_zero, map_one]
      | succ n ih => rw [Semigroup.relPow_succ, map_mul, ih, pow_succ]
    change φ (Semigroup.relPow 1 (of adjanCounterexampleRels 1) x.left *
      Semigroup.relPow 1 (of adjanCounterexampleRels 0) x.right) = x
    rw [map_mul, hpow, hpow, hxp, hxq, Semigroup.BicyclicMonoid.q_pow_mul_p_pow]

private lemma not_isUnit_bicyclic_p : ¬ IsUnit Semigroup.BicyclicMonoid.p := by
  rintro ⟨u, hu⟩
  have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
    rw [← hu]; exact u.inv_mul
  have hleft : ((↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p).left = 0 := by
    rw [hmul]; rfl
  have hright : ((↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p).right = 0 := by
    rw [hmul]; rfl
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
    Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right] at hleft hright
  omega

private lemma not_isUnit_bicyclic_q : ¬ IsUnit Semigroup.BicyclicMonoid.q := by
  rintro ⟨u, hu⟩
  have hmul : Semigroup.BicyclicMonoid.q * (↑u⁻¹ : Semigroup.BicyclicMonoid) = 1 := by
    rw [← hu]; exact u.mul_inv
  have hleft : (Semigroup.BicyclicMonoid.q * (↑u⁻¹ : Semigroup.BicyclicMonoid)).left = 0 := by
    rw [hmul]; rfl
  have hright : (Semigroup.BicyclicMonoid.q * (↑u⁻¹ : Semigroup.BicyclicMonoid)).right = 0 := by
    rw [hmul]; rfl
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
    Semigroup.BicyclicMonoid.q_left, Semigroup.BicyclicMonoid.q_right] at hleft hright
  omega

/-- In `SpecialMonoid adjanCounterexampleRels`, neither `a` (`of 0`) nor `b` (`of 1`) is a
two-sided unit, witnessing that `c` and `d` are the only units among the generators of $N$. -/
theorem adjanCounterexample_not_isUnit_zero_and_one :
    ¬ IsUnit (of adjanCounterexampleRels 0) ∧ ¬ IsUnit (of adjanCounterexampleRels 1) :=
  ⟨fun h0 ↦ not_isUnit_bicyclic_p (h0.map adjanCounterexampleMulEquivBicyclic),
   fun h1 ↦ not_isUnit_bicyclic_q (h1.map adjanCounterexampleMulEquivBicyclic)⟩

/-- In `SpecialMonoid adjanCounterexampleRels`, the relator `cdd` is NOT a minimal invertible piece
(since `c = 1` is already a unit), even though `cdd ∈ adjanCode adjanCounterexampleRels`. -/
theorem adjanCounterexample_not_isMinimalInvertible_cdd :
    ¬ FreeMonoid.IsMinimalInvertible (mk adjanCounterexampleRels)
      (FreeMonoid.of 2 * FreeMonoid.of 3 * FreeMonoid.of 3) := by
  intro hmin
  have hc_unit : IsUnit (mk adjanCounterexampleRels (FreeMonoid.of 2)) := by
    rw [mk_of, adjanCounterexample_of_two_eq_one.1]; exact isUnit_one
  exact hmin.2.2 (FreeMonoid.of 2) (FreeMonoid.of 3 * FreeMonoid.of 3) (mul_assoc _ _ _)
    (fun h ↦ by have := congrArg FreeMonoid.toList h; simp at this)
    (fun h ↦ by have := congrArg FreeMonoid.toList h; simp at this) hc_unit

end AdjanCounterexample
end SpecialMonoid

namespace FreeMonoid

section Witnesses

/-- Positive `[Nontrivial]` witness for `FreeMonoid.IsOverlapFree` and `FreeMonoid.IsBiprefixCode`:
`{of true * of false}` on `FreeMonoid Bool` is overlap-free (hence a biprefix code). -/
theorem isOverlapFree_singleton_bool :
    IsOverlapFree ({of true * of false} : Set (FreeMonoid Bool)) := by
  intro w₁ hw₁ w₂ hw₂ a b c h1 h2 hb
  rw [Set.mem_singleton_iff] at hw₁ hw₂; subst hw₁ hw₂
  have hl1 : [true, false] = a.toList ++ b.toList := by
    simpa only [toList_mul, toList_of, List.singleton_append] using congrArg toList h1
  have hl2 : [true, false] = b.toList ++ c.toList := by
    simpa only [toList_mul, toList_of, List.singleton_append] using congrArg toList h2
  have hbl : b.toList ≠ [] := fun h ↦ hb (FreeMonoid.ext h)
  have h1len : 2 = a.toList.length + b.toList.length := by
    have := congrArg List.length hl1; simpa only [List.length_append, List.length_cons,
      List.length_nil] using this
  have h2len : 2 = b.toList.length + c.toList.length := by
    have := congrArg List.length hl2; simpa only [List.length_append, List.length_cons,
      List.length_nil] using this
  have hb_pos : 0 < b.toList.length := List.length_pos_of_ne_nil hbl
  rcases (by omega : b.toList.length = 1 ∨ b.toList.length = 2) with hb1 | hb2
  · have ha1 : a.toList.length = 1 := by omega
    match ha_eq : a.toList, hb_eq : b.toList with
    | [x], [y] =>
      rw [ha_eq, hb_eq] at hl1; rw [hb_eq] at hl2
      injection hl1 with _ htail; injection htail with hy _; subst hy
      injection hl2 with htf _; cases htf
    | [], _ | _ :: _ :: _, _ => simp [ha_eq] at ha1
    | [_], [] | [_], _ :: _ :: _ => simp [hb_eq] at hb1
  · exact ⟨eq_one_of_toList_length_zero (by omega), eq_one_of_toList_length_zero (by omega)⟩

/-- Negative `[Nontrivial]` witness for `FreeMonoid.IsPrefixCode` (and hence `IsBiprefixCode` and
`IsOverlapFree`): `{of true, of true * of false}` is not a prefix code. -/
theorem not_isPrefixCode_pair_bool :
    ¬ IsPrefixCode ({of true, of true * of false} : Set (FreeMonoid Bool)) := fun hpc ↦
  hpc.2 (of true) (Or.inl rfl) (of false)
    (fun h ↦ by have := congrArg toList h; simp at this) (Or.inr rfl)

/-- Negative `[Nontrivial]` witness for `FreeMonoid.IsSuffixCode`: `{of false, of true * of false}`
is not a suffix code. -/
theorem not_isSuffixCode_pair_bool :
    ¬ IsSuffixCode ({of false, of true * of false} : Set (FreeMonoid Bool)) := fun hsc ↦
  hsc.2 (of false) (Or.inl rfl) (of true)
    (fun h ↦ by have := congrArg toList h; simp at this) (Or.inr rfl)

/-- Negative `[Nontrivial]` witness for `FreeMonoid.HasPropertyA`:
`Submonoid.closure {of true * of false, of false * of true}` does not satisfy property
$(\mathcal{A})$. -/
theorem not_hasPropertyA_overlap_closure_bool :
    ¬ HasPropertyA (Submonoid.closure ({of true * of false, of false * of true} :
      Set (FreeMonoid Bool))) := by
  intro hA
  have hmem := (hA (of true) (of false) (of true)
    (Submonoid.subset_closure (Or.inl rfl)) (Submonoid.subset_closure (Or.inr rfl))).1
  have heven : ∀ w ∈ Submonoid.closure ({of true * of false, of false * of true} :
      Set (FreeMonoid Bool)), Even w.toList.length := by
    intro w hw
    induction hw using Submonoid.closure_induction with
    | mem _ hx => rcases hx with rfl | rfl <;> exact ⟨1, rfl⟩
    | one => exact ⟨0, rfl⟩
    | mul _ _ _ _ iha ihb => rw [toList_mul, List.length_append]; exact iha.add ihb
  have h1 := heven (of true) hmem
  simp only [toList_of, List.length_singleton] at h1
  rcases h1 with ⟨k, hk⟩; omega

/-- Positive `[Nontrivial]` witness for `FreeMonoid.IsMinimalInvertible`: `of true * of false` is
a minimal invertible piece in `SpecialMonoid {of true * of false}`, whereas its square is not. -/
theorem isMinimalInvertible_bool_rel_and_not_sq :
    IsMinimalInvertible (SpecialMonoid.mk ({of true * of false} : Set (FreeMonoid Bool)))
      (of true * of false) ∧
    ¬ IsMinimalInvertible (SpecialMonoid.mk ({of true * of false} : Set (FreeMonoid Bool)))
      ((of true * of false) * (of true * of false)) := by
  let R : Set (FreeMonoid Bool) := {of true * of false}
  have htf_one : SpecialMonoid.mk R (of true * of false) = 1 :=
    SpecialMonoid.mk_eq_one_of_mem (Set.mem_singleton _)
  constructor
  · refine ⟨fun h ↦ by have := congrArg toList h; simp at this,
      by rw [htf_one]; exact isUnit_one, fun p q hpq hp1 hq1 hpu ↦ ?_⟩
    have hlen : p.toList.length + q.toList.length = 2 := by
      have := congrArg (fun w : FreeMonoid Bool ↦ w.toList.length) hpq.symm
      simpa only [toList_mul, toList_of, List.length_append, List.length_singleton] using this
    have hp_pos : 0 < p.toList.length := toList_length_pos_of_ne_one hp1
    have hq_pos : 0 < q.toList.length := toList_length_pos_of_ne_one hq1
    have hp_len : p.toList.length = 1 := by omega
    rcases hp_eq : p.toList with _ | ⟨x, _ | _⟩
    · simp [hp_eq] at hp_len
    · have hl : [true, false] = x :: q.toList := by
        have := congrArg toList hpq
        simpa only [toList_mul, toList_of, hp_eq, List.singleton_append] using this
      injection hl with hx _; subst hx
      have hp_of : p = of true := FreeMonoid.ext hp_eq
      subst hp_of
      let f : Bool → Semigroup.BicyclicMonoid
        | true => Semigroup.BicyclicMonoid.p
        | false => Semigroup.BicyclicMonoid.q
      have hf : ∀ r ∈ R, lift f r = 1 := by
        rintro r rfl; simp [f, Semigroup.BicyclicMonoid.p_mul_q]
      have hbp : IsUnit Semigroup.BicyclicMonoid.p := by
        have h := hpu.map (SpecialMonoid.lift f hf)
        rw [SpecialMonoid.mk_of, SpecialMonoid.lift_of] at h; exact h
      rcases hbp with ⟨u, hu⟩
      have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
        rw [← hu]; exact u.inv_mul
      have h1 := congrArg Semigroup.BicyclicMonoid.left hmul
      have h2 := congrArg Semigroup.BicyclicMonoid.right hmul
      simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
        Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right,
        Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.one_right] at h1 h2
      omega
    · simp [hp_eq] at hp_len
  · intro hmin
    exact hmin.2.2 (of true * of false) (of true * of false) rfl
      (fun h ↦ by have := congrArg toList h; simp at this)
      (fun h ↦ by have := congrArg toList h; simp at this)
      (by rw [htf_one]; exact isUnit_one)

end Witnesses
end FreeMonoid
