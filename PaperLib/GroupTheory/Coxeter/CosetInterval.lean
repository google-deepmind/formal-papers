module

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.GroupTheory.Coxeter.DoubleCoset

/-!
# Parabolic Double-Coset Intervals, Bruhat Thickening, and Disassembly

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`, and let `I, J : Set B` be subsets of simple indices. This module develops the strong Bruhat
interval theory for parabolic cosets and double cosets in arbitrary (possibly infinite) Coxeter
groups:

* strict Bruhat order `cs.BruhatLT`, Bruhat intervals `cs.bruhatInterval u v`, Bruhat minima
  `cs.IsBruhatMinimum`, Bruhat maxima `cs.IsBruhatMaximum`, and the Bruhat-interval predicate
  `cs.IsBruhatInterval`, together with finiteness of principal Bruhat lower ideals;
* reflection-step lemmas and Björner–Brenti's product lemma: if `t` is a reflection with
  `x < x * t` and `y < t * y` in the strong Bruhat order, then `x * y < x * t * y`;
* Bruhat-downward closure of standard parabolic subgroups, the non-reduced double-coset reduction
  lemma (every non-length-additive factorization `x * m * y` about a minimal double-coset
  representative `m` admits strictly Bruhat-smaller factors `x' < x`, `y' < y` with
  `x * m * y = x' * m * y'`), and one-sided length additivity for minimal coset representatives;
* chain extension to the parabolic longest element `((cs.parabolicSystem I).longestElement : W)`
  under `[Finite (cs.parabolic I)]` and the sandwich maximum theorem for sets `a · W_I · b`;
* Bruhat thickening for one-sided and double parabolic cosets, showing that finite parabolic double
  cosets admit Bruhat maxima and preserve upper bounds under parabolic multiplication;
* Bruhat disassembly (`w ≤ p * m * q` decomposes as `w = p' * m' * q'` with `p' ≤ p`,
  `m' ≤ m`, `q' ≤ q`) and the folklore theorem that every parabolic double coset `W_I w W_J`
  with finite `W_I` and `W_J` is a Bruhat interval `[m, M]`.

## Main declarations

* `CoxeterSystem.BruhatLT`, `CoxeterSystem.bruhatInterval`, `CoxeterSystem.IsBruhatMinimum`,
  `CoxeterSystem.IsBruhatMaximum`, `CoxeterSystem.IsBruhatInterval`: strict Bruhat order,
  Bruhat intervals, extrema of subsets of `W`, and finiteness of principal lower ideals
  (`CoxeterSystem.finite_bruhatInterval_lower`,
  `CoxeterSystem.not_exists_isBruhatMaximum_of_infinite`).
* `CoxeterSystem.bruhatLT_mul_left_of_length_lt`,
  `CoxeterSystem.bruhatLT_mul_right_of_length_lt`, and
  `CoxeterSystem.bruhatLT_mul_mul_of_bruhatLT`: reflection steps and Björner–Brenti's product
  lemma.
* `CoxeterSystem.mem_parabolic_of_bruhatLE`,
  `CoxeterSystem.isBruhatMinimum_doubleCoset_minimalDoubleCosetRep`,
  `CoxeterSystem.existsUnique_minLength_doubleCoset`, and
  `CoxeterSystem.exists_bruhatLT_mul_bruhatLT_of_length_ne`: parabolic downward closure and the
  non-reduced double-coset reduction lemma.
* `CoxeterSystem.exists_chain_longestElement_of_mem_parabolic` and
  `CoxeterSystem.isBruhatMaximum_mul_parabolic_mul`: chain extension to the parabolic longest
  element and the Bruhat maximum of `a · W_I · b`.
* `CoxeterSystem.bruhatLE_of_isBruhatMaximum_rightCoset`,
  `CoxeterSystem.bruhatLE_of_isBruhatMaximum_leftCoset`,
  `CoxeterSystem.exists_isBruhatMaximum_doubleCoset`, and
  `CoxeterSystem.bruhatLE_of_isBruhatMaximum_doubleCoset`: one-sided and double-coset Bruhat
  thickening.
* `CoxeterSystem.exists_mul_mul_eq_of_bruhatLE_mul_mul`,
  `CoxeterSystem.doubleCoset_eq_bruhatInterval_of_isBruhatMinimum_of_isBruhatMaximum`, and
  `CoxeterSystem.isBruhatInterval_doubleCoset`: Bruhat disassembly and the double-coset interval
  theorem.

## References

* Mikey Becht, Darij Grinberg, *Triple parabolic cosets have unique Bruhat minima*,
  arXiv:2610.31602 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Strict Bruhat order, Bruhat intervals, and Bruhat extrema -/

section BruhatInterval

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Strict strong Bruhat order on `W`: `u < w` when `cs.BruhatLE u w` and `u ≠ w`. -/
def BruhatLT (u w : W) : Prop := cs.BruhatLE u w ∧ u ≠ w

/-- Definitional expansion of `CoxeterSystem.BruhatLT`. -/
theorem bruhatLT_def (u w : W) : cs.BruhatLT u w = (cs.BruhatLE u w ∧ u ≠ w) := (rfl)

/-- Characterization of `cs.BruhatLT u w` as `cs.BruhatLE u w ∧ u ≠ w`. -/
@[grind =]
theorem bruhatLT_iff {u w : W} : cs.BruhatLT u w ↔ cs.BruhatLE u w ∧ u ≠ w := Iff.rfl

/-- `cs.BruhatLT` agrees with the strict order `<` of `cs.bruhatPartialOrder`. -/
theorem bruhatLT_iff_bruhatPartialOrder_lt {u w : W} :
    cs.BruhatLT u w ↔ cs.bruhatPartialOrder.lt u w :=
  cs.bruhatPartialOrder_lt.symm

section BruhatLTDot

variable {cs}

/-- Strict strong Bruhat order implies non-strict strong Bruhat order. -/
theorem BruhatLT.bruhatLE {u w : W} (h : cs.BruhatLT u w) : cs.BruhatLE u w := h.1

/-- Strict Bruhat order implies inequality. -/
theorem BruhatLT.ne {u w : W} (h : cs.BruhatLT u w) : u ≠ w := h.2

/-- Coxeter length is strictly monotone along `cs.BruhatLT`. -/
theorem BruhatLT.length_lt {u w : W} (h : cs.BruhatLT u w) : cs.length u < cs.length w :=
  h.1.length_lt_of_ne h.2

/-- Group inversion preserves `cs.BruhatLT`. -/
theorem BruhatLT.inv {u w : W} (h : cs.BruhatLT u w) : cs.BruhatLT u⁻¹ w⁻¹ :=
  ⟨h.1.inv, inv_inj.ne.mpr h.2⟩

/-- Transitivity of `cs.BruhatLT`. -/
theorem BruhatLT.trans {u v w : W} (h₁ : cs.BruhatLT u v) (h₂ : cs.BruhatLT v w) :
    cs.BruhatLT u w :=
  ⟨h₁.1.trans h₂.1, fun h ↦ by
    have hlt := h₁.length_lt.trans h₂.length_lt
    rw [h] at hlt; exact lt_irrefl _ hlt⟩

/-- Mixed transitivity: `u < v` and `v ≤ w` imply `u < w` in Bruhat order. -/
theorem BruhatLT.trans_bruhatLE {u v w : W} (h₁ : cs.BruhatLT u v) (h₂ : cs.BruhatLE v w) :
    cs.BruhatLT u w :=
  ⟨h₁.1.trans h₂, fun h ↦ by
    have hlt := lt_of_lt_of_le h₁.length_lt h₂.length_le
    rw [h] at hlt; exact lt_irrefl _ hlt⟩

/-- Mixed transitivity: `u ≤ v` and `v < w` imply `u < w` in Bruhat order. -/
theorem BruhatLE.trans_bruhatLT {u v w : W} (h₁ : cs.BruhatLE u v) (h₂ : cs.BruhatLT v w) :
    cs.BruhatLT u w :=
  ⟨h₁.trans h₂.1, fun h ↦ by
    have hlt := lt_of_le_of_lt h₁.length_le h₂.length_lt
    rw [h] at hlt; exact lt_irrefl _ hlt⟩

end BruhatLTDot

/-- Group inversion is an automorphism of `cs.BruhatLT`. -/
@[simp, grind =]
theorem bruhatLT_inv_iff {u w : W} : cs.BruhatLT u⁻¹ w⁻¹ ↔ cs.BruhatLT u w :=
  ⟨fun h ↦ by simpa using h.inv, BruhatLT.inv⟩

/-- `cs.BruhatLT` is irreflexive. -/
@[simp] theorem not_bruhatLT_self (w : W) : ¬ cs.BruhatLT w w := fun h ↦ h.2 rfl

/-- No element lies strictly below `1` in the Bruhat order. -/
@[simp] theorem not_bruhatLT_one (w : W) : ¬ cs.BruhatLT w 1 :=
  fun h ↦ h.2 (cs.bruhatLE_one_iff.mp h.1)

/-- Every principal lower ideal `{u : W | cs.BruhatLE u w}` in the Bruhat order is finite. -/
theorem finite_bruhatInterval_lower (w : W) : {u : W | cs.BruhatLE u w}.Finite := by
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  refine ((ω.sublists.map cs.wordProd).finite_toSet).subset fun u hu ↦ ?_
  obtain ⟨σ, hσ, rfl⟩ := hu.exists_sublist_wordProd_eq ω rfl
  exact List.mem_map.mpr ⟨σ, List.mem_sublists.mpr hσ, rfl⟩

/-- The closed Bruhat interval `[u, v] = {x : W | cs.BruhatLE u x ∧ cs.BruhatLE x v}`. -/
def bruhatInterval (u v : W) : Set W := {x : W | cs.BruhatLE u x ∧ cs.BruhatLE x v}

/-- Definitional expansion of `CoxeterSystem.bruhatInterval`. -/
theorem bruhatInterval_def (u v : W) :
    cs.bruhatInterval u v = {x : W | cs.BruhatLE u x ∧ cs.BruhatLE x v} := (rfl)

/-- Membership characterization for `cs.bruhatInterval u v`. -/
@[simp, grind =]
theorem mem_bruhatInterval {u v x : W} :
    x ∈ cs.bruhatInterval u v ↔ cs.BruhatLE u x ∧ cs.BruhatLE x v := Iff.rfl

/-- The lower endpoint `u` lies in `cs.bruhatInterval u v` whenever `cs.BruhatLE u v`. -/
theorem mem_bruhatInterval_left {u v : W} (h : cs.BruhatLE u v) : u ∈ cs.bruhatInterval u v :=
  ⟨cs.bruhatLE_refl u, h⟩

/-- The upper endpoint `v` lies in `cs.bruhatInterval u v` whenever `cs.BruhatLE u v`. -/
theorem mem_bruhatInterval_right {u v : W} (h : cs.BruhatLE u v) : v ∈ cs.bruhatInterval u v :=
  ⟨h, cs.bruhatLE_refl v⟩

/-- A Bruhat interval `cs.bruhatInterval u v` is empty when `¬ cs.BruhatLE u v`. -/
theorem bruhatInterval_eq_empty_of_not_bruhatLE {u v : W} (h : ¬ cs.BruhatLE u v) :
    cs.bruhatInterval u v = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ h (hx.1.trans hx.2)

/-- `m` is the Bruhat minimum of a subset `X ⊆ W` when `m ∈ X` and `cs.BruhatLE m x` for all
`x ∈ X`. -/
def IsBruhatMinimum (X : Set W) (m : W) : Prop := m ∈ X ∧ ∀ x ∈ X, cs.BruhatLE m x

/-- Definitional expansion of `CoxeterSystem.IsBruhatMinimum`. -/
theorem isBruhatMinimum_def (X : Set W) (m : W) :
    cs.IsBruhatMinimum X m = (m ∈ X ∧ ∀ x ∈ X, cs.BruhatLE m x) := (rfl)

/-- Characterization of `cs.IsBruhatMinimum X m`. -/
@[simp, grind =]
theorem isBruhatMinimum_iff {X : Set W} {m : W} :
    cs.IsBruhatMinimum X m ↔ m ∈ X ∧ ∀ x ∈ X, cs.BruhatLE m x := Iff.rfl

section IsBruhatMinimumDot

variable {cs}

/-- A Bruhat minimum of `X` belongs to `X`. -/
theorem IsBruhatMinimum.mem {X : Set W} {m : W} (h : cs.IsBruhatMinimum X m) : m ∈ X := h.1

/-- A Bruhat minimum of `X` precedes every element of `X` in Bruhat order. -/
theorem IsBruhatMinimum.bruhatLE {X : Set W} {m x : W} (h : cs.IsBruhatMinimum X m) (hx : x ∈ X) :
    cs.BruhatLE m x := h.2 x hx

/-- Uniqueness of the Bruhat minimum of a subset `X ⊆ W`. -/
theorem IsBruhatMinimum.unique {X : Set W} {m₁ m₂ : W} (h₁ : cs.IsBruhatMinimum X m₁)
    (h₂ : cs.IsBruhatMinimum X m₂) : m₁ = m₂ :=
  (h₁.2 m₂ h₂.1).antisymm (h₂.2 m₁ h₁.1)

/-- A Bruhat minimum of `X` has length at most that of every element of `X`. -/
theorem IsBruhatMinimum.length_le {X : Set W} {m x : W} (h : cs.IsBruhatMinimum X m)
    (hx : x ∈ X) : cs.length m ≤ cs.length x := (h.2 x hx).length_le

/-- Every element of `X` distinct from its Bruhat minimum `m` has strictly greater length. -/
theorem IsBruhatMinimum.length_lt_of_ne {X : Set W} {m x : W} (h : cs.IsBruhatMinimum X m)
    (hx : x ∈ X) (hne : x ≠ m) : cs.length m < cs.length x :=
  (h.2 x hx).length_lt_of_ne hne.symm

/-- An element of `X` whose length is at most that of the Bruhat minimum `m` must equal `m`. -/
theorem IsBruhatMinimum.eq_of_length_le {X : Set W} {m x : W} (h : cs.IsBruhatMinimum X m)
    (hx : x ∈ X) (hlen : cs.length x ≤ cs.length m) : x = m := by
  by_contra hne; exact (h.length_lt_of_ne hx hne).not_ge hlen

end IsBruhatMinimumDot

/-- `M` is the Bruhat maximum of a subset `X ⊆ W` when `M ∈ X` and `cs.BruhatLE x M` for all
`x ∈ X`. -/
def IsBruhatMaximum (X : Set W) (M : W) : Prop := M ∈ X ∧ ∀ x ∈ X, cs.BruhatLE x M

/-- Definitional expansion of `CoxeterSystem.IsBruhatMaximum`. -/
theorem isBruhatMaximum_def (X : Set W) (M : W) :
    cs.IsBruhatMaximum X M = (M ∈ X ∧ ∀ x ∈ X, cs.BruhatLE x M) := (rfl)

/-- Characterization of `cs.IsBruhatMaximum X M`. -/
@[simp, grind =]
theorem isBruhatMaximum_iff {X : Set W} {M : W} :
    cs.IsBruhatMaximum X M ↔ M ∈ X ∧ ∀ x ∈ X, cs.BruhatLE x M := Iff.rfl

section IsBruhatMaximumDot

variable {cs}

/-- A Bruhat maximum of `X` belongs to `X`. -/
theorem IsBruhatMaximum.mem {X : Set W} {M : W} (h : cs.IsBruhatMaximum X M) : M ∈ X := h.1

/-- Every element of `X` precedes its Bruhat maximum `M` in Bruhat order. -/
theorem IsBruhatMaximum.bruhatLE {X : Set W} {M x : W} (h : cs.IsBruhatMaximum X M) (hx : x ∈ X) :
    cs.BruhatLE x M := h.2 x hx

/-- Uniqueness of the Bruhat maximum of a subset `X ⊆ W`. -/
theorem IsBruhatMaximum.unique {X : Set W} {M₁ M₂ : W} (h₁ : cs.IsBruhatMaximum X M₁)
    (h₂ : cs.IsBruhatMaximum X M₂) : M₁ = M₂ :=
  (h₂.2 M₁ h₁.1).antisymm (h₁.2 M₂ h₂.1)

/-- Every element of `X` has length at most that of its Bruhat maximum `M`. -/
theorem IsBruhatMaximum.length_le {X : Set W} {M x : W} (h : cs.IsBruhatMaximum X M)
    (hx : x ∈ X) : cs.length x ≤ cs.length M := (h.2 x hx).length_le

/-- Every element of `X` distinct from its Bruhat maximum `M` has strictly smaller length. -/
theorem IsBruhatMaximum.length_lt_of_ne {X : Set W} {M x : W} (h : cs.IsBruhatMaximum X M)
    (hx : x ∈ X) (hne : x ≠ M) : cs.length x < cs.length M := (h.2 x hx).length_lt_of_ne hne

/-- An element of `X` whose length is at least that of the Bruhat maximum `M` must equal `M`. -/
theorem IsBruhatMaximum.eq_of_length_ge {X : Set W} {M x : W} (h : cs.IsBruhatMaximum X M)
    (hx : x ∈ X) (hlen : cs.length M ≤ cs.length x) : x = M := by
  by_contra hne; exact (h.length_lt_of_ne hx hne).not_ge hlen

end IsBruhatMaximumDot

/-- No infinite subset of `W` admits a Bruhat maximum, because every principal Bruhat lower ideal
is finite. -/
theorem not_exists_isBruhatMaximum_of_infinite {X : Set W} (hX : X.Infinite) :
    ¬ ∃ M : W, cs.IsBruhatMaximum X M := by
  rintro ⟨M, hM⟩
  exact hX ((cs.finite_bruhatInterval_lower M).subset fun x hx ↦ hM.2 x hx)

/-- A subset `X ⊆ W` is a (nonempty) Bruhat interval when `X = cs.bruhatInterval u v` for some
`u, v : W` with `cs.BruhatLE u v`. -/
def IsBruhatInterval (X : Set W) : Prop :=
  ∃ u v : W, cs.BruhatLE u v ∧ X = cs.bruhatInterval u v

/-- Definitional expansion of `CoxeterSystem.IsBruhatInterval`. -/
theorem isBruhatInterval_def (X : Set W) :
    cs.IsBruhatInterval X = (∃ u v : W, cs.BruhatLE u v ∧ X = cs.bruhatInterval u v) := (rfl)

/-- Characterization of `cs.IsBruhatInterval X`. -/
@[simp, grind =]
theorem isBruhatInterval_iff {X : Set W} :
    cs.IsBruhatInterval X ↔ ∃ u v : W, cs.BruhatLE u v ∧ X = cs.bruhatInterval u v := Iff.rfl

/-- Every interval `cs.bruhatInterval u v` with `cs.BruhatLE u v` satisfies
`cs.IsBruhatInterval`. -/
theorem isBruhatInterval_bruhatInterval {u v : W} (h : cs.BruhatLE u v) :
    cs.IsBruhatInterval (cs.bruhatInterval u v) := ⟨u, v, h, rfl⟩

/-- The lower endpoint `u` is the Bruhat minimum of `cs.bruhatInterval u v` when
`cs.BruhatLE u v`. -/
theorem isBruhatMinimum_bruhatInterval {u v : W} (h : cs.BruhatLE u v) :
    cs.IsBruhatMinimum (cs.bruhatInterval u v) u :=
  ⟨cs.mem_bruhatInterval_left h, fun _ hx ↦ hx.1⟩

/-- The upper endpoint `v` is the Bruhat maximum of `cs.bruhatInterval u v` when
`cs.BruhatLE u v`. -/
theorem isBruhatMaximum_bruhatInterval {u v : W} (h : cs.BruhatLE u v) :
    cs.IsBruhatMaximum (cs.bruhatInterval u v) v :=
  ⟨cs.mem_bruhatInterval_right h, fun _ hx ↦ hx.2⟩

section IsBruhatIntervalDot

variable {cs}

/-- Every Bruhat interval is nonempty. -/
theorem IsBruhatInterval.nonempty {X : Set W} (h : cs.IsBruhatInterval X) : X.Nonempty := by
  obtain ⟨u, v, huv, rfl⟩ := h; exact ⟨u, cs.mem_bruhatInterval_left huv⟩

/-- Every Bruhat interval admits a Bruhat minimum. -/
theorem IsBruhatInterval.exists_isBruhatMinimum {X : Set W} (h : cs.IsBruhatInterval X) :
    ∃ m : W, cs.IsBruhatMinimum X m := by
  obtain ⟨u, v, huv, rfl⟩ := h; exact ⟨u, cs.isBruhatMinimum_bruhatInterval huv⟩

/-- Every Bruhat interval admits a Bruhat maximum. -/
theorem IsBruhatInterval.exists_isBruhatMaximum {X : Set W} (h : cs.IsBruhatInterval X) :
    ∃ M : W, cs.IsBruhatMaximum X M := by
  obtain ⟨u, v, huv, rfl⟩ := h; exact ⟨v, cs.isBruhatMaximum_bruhatInterval huv⟩

end IsBruhatIntervalDot

end BruhatInterval

/-! ### Reflection steps and Björner–Brenti's product lemma -/

section ReflectionStepAndBjornerBrenti

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Left multiplication by a reflection increases an element strictly in Bruhat order whenever it
increases its Coxeter length. -/
theorem bruhatLT_mul_left_of_length_lt {t w : W} (ht : cs.IsReflection t)
    (h : cs.length w < cs.length (t * w)) : cs.BruhatLT w (t * w) :=
  ⟨(cs.bruhatStep_mul_left ht h).bruhatLE,
    fun heq ↦ by rw [← heq] at h; exact lt_irrefl _ h⟩

/-- Right multiplication by a reflection increases an element strictly in Bruhat order whenever it
increases its Coxeter length. -/
theorem bruhatLT_mul_right_of_length_lt {t w : W} (ht : cs.IsReflection t)
    (h : cs.length w < cs.length (w * t)) : cs.BruhatLT w (w * t) := by
  have hinv : cs.length w⁻¹ < cs.length (t * w⁻¹) := by
    rw [cs.length_inv, ← ht.inv, ← mul_inv_rev, cs.length_inv]; exact h
  simpa only [mul_inv_rev, ht.inv, inv_inv] using (cs.bruhatLT_mul_left_of_length_lt ht hinv).inv

/-- Right multiplication by a simple reflection moves strictly down or strictly up in the Bruhat
order. -/
theorem bruhatLT_mul_simple_or_mul_simple_bruhatLT (w : W) (i : B) :
    cs.BruhatLT (w * cs.simple i) w ∨ cs.BruhatLT w (w * cs.simple i) := by
  rcases cs.length_mul_simple w i with h | h
  · exact Or.inr (cs.bruhatLT_mul_right_of_length_lt (cs.isReflection_simple i) (by omega))
  · have hlt : cs.BruhatLT (w * cs.simple i) (w * cs.simple i * cs.simple i) :=
      cs.bruhatLT_mul_right_of_length_lt (cs.isReflection_simple i)
        (by rw [cs.simple_mul_simple_cancel_right]; omega)
    rw [cs.simple_mul_simple_cancel_right] at hlt
    exact Or.inl hlt

/-- Left multiplication by a simple reflection moves strictly down or strictly up in the Bruhat
order. -/
theorem bruhatLT_simple_mul_or_simple_mul_bruhatLT (w : W) (i : B) :
    cs.BruhatLT (cs.simple i * w) w ∨ cs.BruhatLT w (cs.simple i * w) := by
  rcases cs.length_simple_mul w i with h | h
  · exact Or.inr (cs.bruhatLT_mul_left_of_length_lt (cs.isReflection_simple i) (by omega))
  · have hlt : cs.BruhatLT (cs.simple i * w) (cs.simple i * (cs.simple i * w)) :=
      cs.bruhatLT_mul_left_of_length_lt (cs.isReflection_simple i)
        (by rw [cs.simple_mul_simple_cancel_left]; omega)
    rw [cs.simple_mul_simple_cancel_left] at hlt
    exact Or.inl hlt

/-- **Björner–Brenti product lemma**: if `t` is a reflection satisfying `cs.BruhatLT x (x * t)`
and `cs.BruhatLT y (t * y)`, then `cs.BruhatLT (x * y) (x * t * y)`. -/
theorem bruhatLT_mul_mul_of_bruhatLT {x y t : W} (ht : cs.IsReflection t)
    (hx : cs.BruhatLT x (x * t)) (hy : cs.BruhatLT y (t * y)) :
    cs.BruhatLT (x * y) (x * t * y) := by
  set t' : W := x * t * x⁻¹
  have ht' : cs.IsReflection t' := ht.conj x
  have hmul : t' * (x * y) = x * t * y := by dsimp [t']; group
  rw [← hmul]
  refine cs.bruhatLT_mul_left_of_length_lt ht' ?_
  rcases lt_or_gt_of_ne (Ne.symm (ht'.length_mul_right_ne (x * y))) with hlt | hgt
  · exact hlt
  · exfalso
    obtain ⟨ωx, hωx, hx_prod⟩ := cs.exists_isReduced x
    obtain ⟨ωy, hωy, hy_prod⟩ := cs.exists_isReduced y
    have hinv : cs.IsLeftInversion (cs.wordProd (ωx ++ ωy)) t' := by
      rw [cs.wordProd_append, ← hx_prod, ← hy_prod]; exact ⟨ht', hgt⟩
    obtain ⟨j, hj, hje⟩ := cs.strongExchange hinv
    rw [List.length_append] at hj
    rw [cs.wordProd_append, ← hx_prod, ← hy_prod, hmul] at hje
    rcases lt_or_ge j ωx.length with hjx | hjx
    · rw [List.eraseIdx_append_of_lt_length hjx, cs.wordProd_append, ← hy_prod] at hje
      have hxt : x * t = cs.wordProd (ωx.eraseIdx j) := mul_right_cancel hje
      have hle := cs.length_wordProd_le (ωx.eraseIdx j)
      rw [← hxt, List.length_eraseIdx_of_lt hjx, ← hωx.eq, ← hx_prod] at hle
      have hxlen := hx.length_lt; omega
    · rw [List.eraseIdx_append_of_length_le hjx, cs.wordProd_append, ← hx_prod, mul_assoc] at hje
      have hty : t * y = cs.wordProd (ωy.eraseIdx (j - ωx.length)) := mul_left_cancel hje
      have hle := cs.length_wordProd_le (ωy.eraseIdx (j - ωx.length))
      rw [← hty, List.length_eraseIdx_of_lt (by omega), ← hωy.eq, ← hy_prod] at hle
      have hylen := hy.length_lt; omega

end ReflectionStepAndBjornerBrenti

/-! ### Parabolic Bruhat closure, double-coset minimality, and non-reduced reduction -/

section DoubleCosetReduction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Standard parabolic subgroups are downward-closed in the strong Bruhat order. -/
theorem mem_parabolic_of_bruhatLE {I : Set B} {u v : W} (hv : v ∈ cs.parabolic I)
    (huv : cs.BruhatLE u v) : u ∈ cs.parabolic I := by
  obtain ⟨ω, hωI, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hv
  obtain ⟨σ, hσ, rfl⟩ := huv.exists_sublist_wordProd_eq ω rfl
  exact cs.wordProd_mem_parabolic fun i hi ↦ hωI i (hσ.subset hi)

/-- `cs.minimalDoubleCosetRep I J w` is the Bruhat minimum of the parabolic double coset
`DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)`. -/
theorem isBruhatMinimum_doubleCoset_minimalDoubleCosetRep (I J : Set B) (w : W) :
    cs.IsBruhatMinimum (DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J))
      (cs.minimalDoubleCosetRep I J w) := by
  have hmem := cs.minimalDoubleCosetRep_mem_doubleCoset I J w
  refine ⟨hmem, fun x hx ↦ ?_⟩
  rw [← DoubleCoset.doubleCoset_eq_of_mem hmem] at hx
  exact (cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w).bruhatLE_of_mem_doubleCoset hx

/-- An element `m` is the Bruhat minimum of `DoubleCoset.doubleCoset w (cs.parabolic I)
(cs.parabolic J)` if and only if `m = cs.minimalDoubleCosetRep I J w`. -/
theorem isBruhatMinimum_doubleCoset_iff {I J : Set B} {w m : W} :
    cs.IsBruhatMinimum (DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)) m ↔
      m = cs.minimalDoubleCosetRep I J w :=
  ⟨fun h ↦ h.unique (cs.isBruhatMinimum_doubleCoset_minimalDoubleCosetRep I J w),
   fun h ↦ h ▸ cs.isBruhatMinimum_doubleCoset_minimalDoubleCosetRep I J w⟩

/-- Every parabolic double coset `DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)` has
a unique element of minimum Coxeter length. -/
theorem existsUnique_minLength_doubleCoset (I J : Set B) (w : W) :
    ∃! m, m ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) ∧
      ∀ u ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J),
        cs.length m ≤ cs.length u := by
  have hmin := cs.isBruhatMinimum_doubleCoset_minimalDoubleCosetRep I J w
  exact ⟨cs.minimalDoubleCosetRep I J w, ⟨hmin.mem, fun u hu ↦ hmin.length_le hu⟩,
    fun m' ⟨hm'_mem, hm'_len⟩ ↦ hmin.eq_of_length_le hm'_mem (hm'_len _ hmin.mem)⟩

private lemma wordProd_eraseIdx_eraseIdx_ne_of_isReduced {ω : List B} (hω : cs.IsReduced ω)
    {a b : ℕ} (hab : a < b) (hb : b < ω.length) :
    cs.wordProd ((ω.eraseIdx b).eraseIdx a) ≠ cs.wordProd ω := fun h ↦ by
  have hab' : a < (ω.eraseIdx b).length := by rw [List.length_eraseIdx_of_lt hb]; omega
  have hle := cs.length_wordProd_le ((ω.eraseIdx b).eraseIdx a)
  rw [h, List.length_eraseIdx_of_lt hab', List.length_eraseIdx_of_lt hb, hω.eq] at hle
  omega

private lemma bruhatLT_wordProd_eraseIdx {ω : List B} (hω : cs.IsReduced ω) {k : ℕ}
    (hk : k < ω.length) : cs.BruhatLT (cs.wordProd (ω.eraseIdx k)) (cs.wordProd ω) := by
  refine ⟨cs.bruhatLE_wordProd_eraseIdx hω hk, fun h ↦ ?_⟩
  have hle := cs.length_wordProd_le (ω.eraseIdx k)
  rw [h, List.length_eraseIdx_of_lt hk, hω.eq] at hle
  omega

/-- **Non-reduced double-coset reduction**: if `m` is an `(I, J)`-minimal double-coset
representative, `x ∈ cs.parabolic I`, `y ∈ cs.parabolic J`, and
`cs.length (x * m * y) ≠ cs.length x + cs.length m + cs.length y`, then there exist
`x' ∈ cs.parabolic I` and `y' ∈ cs.parabolic J` with `cs.BruhatLT x' x`, `cs.BruhatLT y' y`, and
`x * m * y = x' * m * y'`. -/
theorem exists_bruhatLT_mul_bruhatLT_of_length_ne {I J : Set B} {m x y : W}
    (hm : cs.IsMinimalDoubleCosetRep I J m) (hx : x ∈ cs.parabolic I) (hy : y ∈ cs.parabolic J)
    (hlen : cs.length (x * m * y) ≠ cs.length x + cs.length m + cs.length y) :
    ∃ x' ∈ cs.parabolic I, ∃ y' ∈ cs.parabolic J,
      cs.BruhatLT x' x ∧ cs.BruhatLT y' y ∧ x * m * y = x' * m * y' := by
  obtain ⟨ωx, hωx_red, hωxI, hx_prod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hx
  obtain ⟨ωm, hωm_red, hm_prod⟩ := cs.exists_isReduced m
  have hm_prod' : cs.wordProd ωm = m := hm_prod.symm
  obtain ⟨ωy, hωy_red, hωyJ, hy_prod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hy
  set ω : List B := (ωx ++ ωm) ++ ωy
  have hω_prod : cs.wordProd ω = x * m * y := by
    simp only [ω, cs.wordProd_append, hx_prod, hm_prod', hy_prod]
  have hω_not_red : ¬ cs.IsReduced ω := fun hred ↦ hlen <| by
    have h := hred.eq
    rw [hω_prod] at h
    simp only [ω, List.length_append] at h
    rw [← hωx_red.eq, ← hωm_red.eq, ← hωy_red.eq, hx_prod, hm_prod', hy_prod] at h
    exact h
  obtain ⟨a, b, hab, hb, hdel⟩ := cs.deletionCondition hω_not_red
  simp only [ω, List.length_append] at hb
  rw [hω_prod] at hdel
  have hnot_both_x : ¬ b < ωx.length := fun hbx ↦ by
    have hbxm : b < (ωx ++ ωm).length := by rw [List.length_append]; omega
    have haxm : a < (ωx.eraseIdx b ++ ωm).length := by
      rw [List.length_append, List.length_eraseIdx_of_lt hbx]; omega
    have haxb : a < (ωx.eraseIdx b).length := by rw [List.length_eraseIdx_of_lt hbx]; omega
    rw [List.eraseIdx_append_of_lt_length hbxm, List.eraseIdx_append_of_lt_length hbx,
      List.eraseIdx_append_of_lt_length haxm, List.eraseIdx_append_of_lt_length haxb,
      cs.wordProd_append, cs.wordProd_append, hm_prod', hy_prod] at hdel
    exact wordProd_eraseIdx_eraseIdx_ne_of_isReduced cs hωx_red hab hbx
      ((mul_right_cancel (mul_right_cancel hdel)).symm.trans hx_prod.symm)
  have hnot_both_y : ¬ ωx.length + ωm.length ≤ a := fun hay ↦ by
    have hby' : (ωx ++ ωm).length ≤ b := by rw [List.length_append]; omega
    have hay' : (ωx ++ ωm).length ≤ a := by rw [List.length_append]; exact hay
    rw [List.eraseIdx_append_of_length_le hby', List.eraseIdx_append_of_length_le hay',
      List.length_append, cs.wordProd_append, cs.wordProd_append,
      hx_prod, hm_prod', mul_assoc, mul_assoc] at hdel
    exact wordProd_eraseIdx_eraseIdx_ne_of_isReduced cs hωy_red (by omega) (by omega)
      ((mul_left_cancel (mul_left_cancel hdel)).symm.trans hy_prod.symm)
  have hnot_both_m :
      ¬ (ωx.length ≤ a ∧ b < ωx.length + ωm.length) := fun ⟨ham, hbm⟩ ↦ by
    have hbm' : b - ωx.length < ωm.length := by omega
    have hbxm : b < (ωx ++ ωm).length := by rw [List.length_append]; exact hbm
    have hbx_ge : ωx.length ≤ b := ham.trans hab.le
    have haxm : a < (ωx ++ ωm.eraseIdx (b - ωx.length)).length := by
      rw [List.length_append, List.length_eraseIdx_of_lt hbm']; omega
    rw [List.eraseIdx_append_of_lt_length hbxm, List.eraseIdx_append_of_length_le hbx_ge,
      List.eraseIdx_append_of_lt_length haxm, List.eraseIdx_append_of_length_le ham,
      cs.wordProd_append, cs.wordProd_append, hx_prod, hy_prod] at hdel
    exact wordProd_eraseIdx_eraseIdx_ne_of_isReduced cs hωm_red (by omega) hbm'
      ((mul_left_cancel (mul_right_cancel hdel)).symm.trans hm_prod'.symm)
  have hnot_xm : ¬ (a < ωx.length ∧ ωx.length ≤ b ∧ b < ωx.length + ωm.length) :=
    fun ⟨hax, hbm₁, hbm₂⟩ ↦ by
      have hbm' : b - ωx.length < ωm.length := by omega
      have hbxm : b < (ωx ++ ωm).length := by rw [List.length_append]; exact hbm₂
      have haxm : a < (ωx ++ ωm.eraseIdx (b - ωx.length)).length := by
        rw [List.length_append, List.length_eraseIdx_of_lt hbm']; omega
      rw [List.eraseIdx_append_of_lt_length hbxm, List.eraseIdx_append_of_length_le hbm₁,
        List.eraseIdx_append_of_lt_length haxm, List.eraseIdx_append_of_lt_length hax,
        cs.wordProd_append, cs.wordProd_append, hy_prod] at hdel
      set x' := cs.wordProd (ωx.eraseIdx a)
      set m' := cs.wordProd (ωm.eraseIdx (b - ωx.length))
      have hx'I : x' ∈ cs.parabolic I :=
        cs.wordProd_mem_parabolic fun i hi ↦ hωxI i (List.mem_of_mem_eraseIdx hi)
      have hm'_mem : m' ∈ DoubleCoset.doubleCoset m (cs.parabolic I) (cs.parabolic J) := by
        refine DoubleCoset.mem_doubleCoset.mpr
          ⟨x'⁻¹ * x, mul_mem (inv_mem hx'I) hx, 1, one_mem _, ?_⟩
        have h1 : x * m = x' * m' := mul_right_cancel hdel
        rw [mul_one, mul_assoc, h1, inv_mul_cancel_left]
      have hmin := hm.length_le_of_mem_doubleCoset hm'_mem
      have hlt : cs.length m' < cs.length m :=
        hm_prod' ▸ (bruhatLT_wordProd_eraseIdx cs hωm_red hbm').length_lt
      omega
  have hnot_my :
      ¬ (ωx.length ≤ a ∧ a < ωx.length + ωm.length ∧ ωx.length + ωm.length ≤ b) :=
    fun ⟨ham₁, ham₂, hby⟩ ↦ by
      have ham' : a - ωx.length < ωm.length := by omega
      have hby' : (ωx ++ ωm).length ≤ b := by rw [List.length_append]; exact hby
      have haxm : a < (ωx ++ ωm).length := by rw [List.length_append]; exact ham₂
      rw [List.eraseIdx_append_of_length_le hby', List.eraseIdx_append_of_lt_length haxm,
        List.eraseIdx_append_of_length_le ham₁, List.length_append,
        cs.wordProd_append, cs.wordProd_append, hx_prod] at hdel
      set m' := cs.wordProd (ωm.eraseIdx (a - ωx.length))
      set y' := cs.wordProd (ωy.eraseIdx (b - (ωx.length + ωm.length)))
      have hy'J : y' ∈ cs.parabolic J :=
        cs.wordProd_mem_parabolic fun i hi ↦ hωyJ i (List.mem_of_mem_eraseIdx hi)
      have hm'_mem : m' ∈ DoubleCoset.doubleCoset m (cs.parabolic I) (cs.parabolic J) := by
        refine DoubleCoset.mem_doubleCoset.mpr
          ⟨1, one_mem _, y * y'⁻¹, mul_mem hy (inv_mem hy'J), ?_⟩
        have h1 : m * y = m' * y' := mul_left_cancel (by simpa only [mul_assoc] using hdel)
        rw [one_mul, ← mul_assoc, h1, mul_inv_cancel_right]
      have hmin := hm.length_le_of_mem_doubleCoset hm'_mem
      have hlt : cs.length m' < cs.length m :=
        hm_prod' ▸ (bruhatLT_wordProd_eraseIdx cs hωm_red ham').length_lt
      omega
  have hax : a < ωx.length := by omega
  have hby : ωx.length + ωm.length ≤ b := by omega
  have hb' : b - (ωx.length + ωm.length) < ωy.length := by omega
  have hby' : (ωx ++ ωm).length ≤ b := by rw [List.length_append]; exact hby
  have haxm : a < (ωx ++ ωm).length := by rw [List.length_append]; omega
  rw [List.eraseIdx_append_of_length_le hby', List.eraseIdx_append_of_lt_length haxm,
    List.eraseIdx_append_of_lt_length hax, List.length_append,
    cs.wordProd_append, cs.wordProd_append, hm_prod'] at hdel
  exact ⟨cs.wordProd (ωx.eraseIdx a),
    cs.wordProd_mem_parabolic fun i hi ↦ hωxI i (List.mem_of_mem_eraseIdx hi),
    cs.wordProd (ωy.eraseIdx (b - (ωx.length + ωm.length))),
    cs.wordProd_mem_parabolic fun i hi ↦ hωyJ i (List.mem_of_mem_eraseIdx hi),
    hx_prod ▸ bruhatLT_wordProd_eraseIdx cs hωx_red hax,
    hy_prod ▸ bruhatLT_wordProd_eraseIdx cs hωy_red hb', hdel⟩

/-- An element of minimum length in the left coset `w · cs.parabolic I` is a minimal left coset
representative for `I`. -/
theorem isMinimalCosetRep_of_minLength_leftCoset {I : Set B} {w a : W}
    (ha_mem : w⁻¹ * a ∈ cs.parabolic I)
    (ha_min : ∀ y ∈ cs.parabolic I, cs.length a ≤ cs.length (w * y)) :
    cs.IsMinimalCosetRep I a := by
  refine cs.isMinimalCosetRep_iff.mpr fun i hi hdesc ↦ ?_
  have hle := ha_min (w⁻¹ * a * cs.simple i) (mul_mem ha_mem (cs.simple_mem_parabolic hi))
  rw [← mul_assoc, mul_inv_cancel_left] at hle
  exact hle.not_gt hdesc

/-- Length additivity across an element of minimum length in a left coset `w · cs.parabolic I`. -/
theorem length_mul_of_minLength_leftCoset {I : Set B} {w a : W}
    (ha_mem : w⁻¹ * a ∈ cs.parabolic I)
    (ha_min : ∀ y ∈ cs.parabolic I, cs.length a ≤ cs.length (w * y))
    {y : W} (hy : y ∈ cs.parabolic I) :
    cs.length (a * y) = cs.length a + cs.length y :=
  cs.length_mul_of_isMinimalCosetRep
    (cs.isMinimalCosetRep_of_minLength_leftCoset ha_mem ha_min) hy

/-- An element of minimum length in the right coset `cs.parabolic I · w` has no left descent
in `I`. -/
theorem forall_not_isLeftDescent_of_minLength_rightCoset {I : Set B} {w b : W}
    (hb_mem : b * w⁻¹ ∈ cs.parabolic I)
    (hb_min : ∀ x ∈ cs.parabolic I, cs.length b ≤ cs.length (x * w)) :
    ∀ i ∈ I, ¬ cs.IsLeftDescent b i := by
  intro i hi hdesc
  have hle := hb_min (cs.simple i * (b * w⁻¹)) (mul_mem (cs.simple_mem_parabolic hi) hb_mem)
  rw [mul_assoc, inv_mul_cancel_right] at hle
  exact hle.not_gt hdesc

/-- Length additivity across an element of minimum length in a right coset `cs.parabolic I · w`. -/
theorem length_mul_of_minLength_rightCoset {I : Set B} {w b : W}
    (hb_mem : b * w⁻¹ ∈ cs.parabolic I)
    (hb_min : ∀ x ∈ cs.parabolic I, cs.length b ≤ cs.length (x * w))
    {x : W} (hx : x ∈ cs.parabolic I) :
    cs.length (x * b) = cs.length x + cs.length b :=
  cs.length_mul_of_forall_not_isLeftDescent hx
    (cs.forall_not_isLeftDescent_of_minLength_rightCoset hb_mem hb_min)

end DoubleCosetReduction

/-! ### Chain extension to the parabolic longest element and the sandwich maximum lemma -/

section LongestChainAndSandwich

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every element `y` of a finite standard parabolic subgroup `cs.parabolic I` can be joined to the
parabolic longest element `((cs.parabolicSystem I).longestElement : W)` by a sequence of right
multiplications by simple reflections in `I`, each increasing the Coxeter length by `1`. -/
theorem exists_chain_longestElement_of_mem_parabolic {I : Set B} [Finite (cs.parabolic I)]
    {y : W} (hy : y ∈ cs.parabolic I) :
    ∃ (r : ℕ) (ys : Fin (r + 1) → W) (is : Fin r → B),
      (∀ k, ys k ∈ cs.parabolic I) ∧
      (∀ j, is j ∈ I) ∧
      ys 0 = y ∧
      ys (Fin.last r) = ((cs.parabolicSystem I).longestElement : W) ∧
      ∀ j : Fin r,
        ys j.succ = ys j.castSucc * cs.simple (is j) ∧
        cs.length (ys j.succ) = cs.length (ys j.castSucc) + 1 := by
  set wI : cs.parabolic I := (cs.parabolicSystem I).longestElement
  set ySub : cs.parabolic I := ⟨y, hy⟩
  have hcomp : (cs.parabolicSystem I).length (ySub⁻¹ * wI) + (cs.parabolicSystem I).length ySub =
      (cs.parabolicSystem I).length wI := by
    have h := (cs.parabolicSystem I).isLongest_longestElement.length_mul_add_length ySub⁻¹
    rwa [(cs.parabolicSystem I).length_inv] at h
  rw [cs.parabolicSystem_length, cs.parabolicSystem_length, cs.parabolicSystem_length] at hcomp
  have hmem : y⁻¹ * (wI : W) ∈ cs.parabolic I := mul_mem (inv_mem hy) wI.property
  obtain ⟨ω, hω_red, hωI, hω_prod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hmem
  set r : ℕ := ω.length
  let ys : Fin (r + 1) → W := fun k ↦ y * cs.wordProd (ω.take k.val)
  let is : Fin r → B := fun j ↦ ω[j.val]
  have hys_step : ∀ j : Fin r, ys j.succ = ys j.castSucc * cs.simple (is j) := fun j ↦ by
    dsimp [ys, is]
    rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some,
      cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
  have hys_last : ys (Fin.last r) = (wI : W) := by
    dsimp [ys]; rw [List.take_length, hω_prod, mul_inv_cancel_left]
  have hlen_prefix :
      ∀ k : ℕ, k ≤ r → cs.length (y * cs.wordProd (ω.take k)) ≤ cs.length y + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < ω.length := hk
      have hstep : y * cs.wordProd (ω.take (k + 1)) =
          (y * cs.wordProd (ω.take k)) * cs.simple ω[k] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
          cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
      rw [hstep]
      have h1 := ih (Nat.le_of_succ_le hk)
      rcases cs.length_mul_simple (y * cs.wordProd (ω.take k)) ω[k] with h | h <;> omega
  have hlen_eq :
      ∀ k : ℕ, k ≤ r → cs.length (y * cs.wordProd (ω.take k)) = cs.length y + k := by
    intro k hk
    have hupper := hlen_prefix k hk
    have htail : cs.length (wI : W) ≤ cs.length (y * cs.wordProd (ω.take k)) + (r - k) := by
      have hsplit : (wI : W) = (y * cs.wordProd (ω.take k)) * cs.wordProd (ω.drop k) := by
        rw [mul_assoc, ← cs.wordProd_append, List.take_append_drop, hω_prod, mul_inv_cancel_left]
      calc cs.length (wI : W)
          ≤ cs.length (y * cs.wordProd (ω.take k)) + cs.length (cs.wordProd (ω.drop k)) := by
            rw [hsplit]; exact cs.length_mul_le _ _
        _ ≤ cs.length (y * cs.wordProd (ω.take k)) + (ω.drop k).length :=
            Nat.add_le_add_left (cs.length_wordProd_le _) _
        _ = cs.length (y * cs.wordProd (ω.take k)) + (r - k) := by rw [List.length_drop]
    have hr : r = cs.length (y⁻¹ * (wI : W)) := by rw [← hω_prod, hω_red.eq]
    have hcoe : ((ySub⁻¹ * wI : cs.parabolic I) : W) = y⁻¹ * (wI : W) := rfl
    have hcoe_y : (ySub : W) = y := rfl
    rw [hcoe, hcoe_y] at hcomp
    omega
  refine ⟨r, ys, is,
    fun k ↦ mul_mem hy (cs.wordProd_mem_parabolic fun i hi ↦ hωI i (List.mem_of_mem_take hi)),
    fun j ↦ hωI _ (List.getElem_mem j.isLt), by simp [ys], hys_last,
    fun j ↦ ⟨hys_step j, ?_⟩⟩
  dsimp [ys]
  rw [hlen_eq (j.val + 1) j.isLt, hlen_eq j.val (Nat.le_of_lt j.isLt), add_assoc]

/-- **Sandwich maximum lemma**: if `cs.parabolic I` is finite, `a₀` is the minimal representative
of `a · cs.parabolic I`, and `b₀` is the minimal representative of `cs.parabolic I · b`, then
`a₀ * w_I * b₀` is the Bruhat maximum of `{p : W | ∃ y ∈ cs.parabolic I, p = a * y * b}`. -/
theorem isBruhatMaximum_mul_parabolic_mul {I : Set B} [Finite (cs.parabolic I)]
    {a b a₀ b₀ : W} (ha₀_mem : a⁻¹ * a₀ ∈ cs.parabolic I)
    (ha₀_min : cs.IsMinimalCosetRep I a₀)
    (hb₀_mem : b₀ * b⁻¹ ∈ cs.parabolic I)
    (hb₀_min : ∀ i ∈ I, ¬ cs.IsLeftDescent b₀ i) :
    cs.IsBruhatMaximum {p : W | ∃ y ∈ cs.parabolic I, p = a * y * b}
      (a₀ * ((cs.parabolicSystem I).longestElement : W) * b₀) := by
  set wI : W := ((cs.parabolicSystem I).longestElement : W)
  have hwI_mem : wI ∈ cs.parabolic I := (cs.parabolicSystem I).longestElement.property
  have hset_eq : {p : W | ∃ y ∈ cs.parabolic I, p = a * y * b} =
      {p : W | ∃ y ∈ cs.parabolic I, p = a₀ * y * b₀} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(a⁻¹ * a₀)⁻¹ * y * (b₀ * b⁻¹)⁻¹,
        mul_mem (mul_mem (inv_mem ha₀_mem) hy) (inv_mem hb₀_mem), ?_⟩
      group
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(a⁻¹ * a₀) * y * (b₀ * b⁻¹),
        mul_mem (mul_mem ha₀_mem hy) hb₀_mem, ?_⟩
      group
  rw [hset_eq]
  refine ⟨⟨wI, hwI_mem, rfl⟩, ?_⟩
  rintro p ⟨y, hy, rfl⟩
  obtain ⟨r, ys, is, hys_mem, his_mem, hys_zero, hys_last, hys_step⟩ :=
    cs.exists_chain_longestElement_of_mem_parabolic hy
  have hchain :
      ∀ k : Fin (r + 1), cs.BruhatLE (a₀ * ys 0 * b₀) (a₀ * ys k * b₀) := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact cs.bruhatLE_refl _
    | succ j ih =>
      obtain ⟨hstep_eq, hstep_len⟩ := hys_step j
      have ha_lt :
          cs.BruhatLT (a₀ * ys j.castSucc) (a₀ * ys j.castSucc * cs.simple (is j)) := by
        refine cs.bruhatLT_mul_right_of_length_lt (cs.isReflection_simple (is j)) ?_
        have h1 := cs.length_mul_of_isMinimalCosetRep ha₀_min (hys_mem j.castSucc)
        have h2 := cs.length_mul_of_isMinimalCosetRep ha₀_min (hys_mem j.succ)
        rw [hstep_eq, ← mul_assoc] at h2
        rw [hstep_eq] at hstep_len
        omega
      have hb_lt : cs.BruhatLT b₀ (cs.simple (is j) * b₀) :=
        cs.bruhatLT_mul_left_of_length_lt (cs.isReflection_simple (is j)) <| by
          have := cs.not_isLeftDescent_iff.mp (hb₀_min (is j) (his_mem j)); omega
      have hprod_lt := cs.bruhatLT_mul_mul_of_bruhatLT (cs.isReflection_simple (is j)) ha_lt hb_lt
      rw [mul_assoc a₀ (ys j.castSucc) (cs.simple (is j)), ← hstep_eq] at hprod_lt
      exact ih.trans hprod_lt.bruhatLE
  simpa only [hys_zero, hys_last] using hchain (Fin.last r)

/-- For any finite standard parabolic subgroup `cs.parabolic I` and any `a, b : W`, the sandwich
set `{p : W | ∃ y ∈ cs.parabolic I, p = a * y * b}` admits a Bruhat maximum. -/
theorem exists_isBruhatMaximum_mul_parabolic_mul {I : Set B} [Finite (cs.parabolic I)]
    (a b : W) :
    ∃ M : W, cs.IsBruhatMaximum {p : W | ∃ y ∈ cs.parabolic I, p = a * y * b} M := by
  obtain ⟨⟨x, b₀⟩, ⟨hxI, hb₀_min, hb_eq⟩, -⟩ :=
    cs.existsUnique_mem_parabolic_mul I b
  have hb₀_mem : b₀ * b⁻¹ ∈ cs.parabolic I := by
    have : b₀ * b⁻¹ = x⁻¹ := by
      rw [hb_eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact this ▸ inv_mem hxI
  exact ⟨cs.minimalCosetRep I a * ((cs.parabolicSystem I).longestElement : W) * b₀,
    cs.isBruhatMaximum_mul_parabolic_mul (cs.inv_mul_minimalCosetRep_mem I a)
      (cs.isMinimalCosetRep_minimalCosetRep I a) hb₀_mem hb₀_min⟩

end LongestChainAndSandwich

/-! ### Bruhat thickening for one-sided and double cosets -/

section BruhatThickening

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- If `cs.BruhatLE v w` and `cs.BruhatLT (cs.simple i * w) w`, then
`cs.BruhatLE (cs.simple i * v) w`. -/
theorem simple_mul_bruhatLE_of_bruhatLT_simple_mul {v w : W} {i : B}
    (hvw : cs.BruhatLE v w) (hw : cs.BruhatLT (cs.simple i * w) w) :
    cs.BruhatLE (cs.simple i * v) w :=
  hvw.simple_mul_of_isLeftDescent i hw.length_lt

/-- If `cs.BruhatLE v w` and `cs.BruhatLT (w * cs.simple i) w`, then
`cs.BruhatLE (v * cs.simple i) w`. -/
theorem mul_simple_bruhatLE_of_bruhatLT_mul_simple {v w : W} {i : B}
    (hvw : cs.BruhatLE v w) (hw : cs.BruhatLT (w * cs.simple i) w) :
    cs.BruhatLE (v * cs.simple i) w :=
  hvw.mul_simple_of_isRightDescent i hw.length_lt

/-- Every left coset `{p : W | ∃ x ∈ cs.parabolic I, p = w * x}` of a finite standard parabolic
subgroup admits a Bruhat maximum. -/
theorem exists_isBruhatMaximum_leftCoset {I : Set B} [Finite (cs.parabolic I)] (w : W) :
    ∃ N : W, cs.IsBruhatMaximum {p : W | ∃ x ∈ cs.parabolic I, p = w * x} N := by
  simpa only [mul_one] using cs.exists_isBruhatMaximum_mul_parabolic_mul (I := I) w 1

/-- Every right coset `{p : W | ∃ x ∈ cs.parabolic I, p = x * w}` of a finite standard parabolic
subgroup admits a Bruhat maximum. -/
theorem exists_isBruhatMaximum_rightCoset {I : Set B} [Finite (cs.parabolic I)] (w : W) :
    ∃ M : W, cs.IsBruhatMaximum {p : W | ∃ x ∈ cs.parabolic I, p = x * w} M := by
  simpa only [one_mul] using cs.exists_isBruhatMaximum_mul_parabolic_mul (I := I) 1 w

/-- **Left-side Bruhat thickening**: if `cs.BruhatLE v w` and `M` is the Bruhat maximum of the
right coset `cs.parabolic I · w`, then `cs.BruhatLE (x * v) M` for every `x ∈ cs.parabolic I`. -/
theorem bruhatLE_of_isBruhatMaximum_rightCoset {I : Set B} {v w M : W}
    (hvw : cs.BruhatLE v w)
    (hM : cs.IsBruhatMaximum {p : W | ∃ x ∈ cs.parabolic I, p = x * w} M)
    {x : W} (hx : x ∈ cs.parabolic I) : cs.BruhatLE (x * v) M := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length x = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    rw [cs.length_eq_zero_iff.mp hn, one_mul]
    exact hvw.trans (hM.bruhatLE ⟨1, one_mem _, (one_mul w).symm⟩)
  | succ n ih =>
    have hx_ne : x ≠ 1 := fun h ↦ by simp [h] at hn
    obtain ⟨i, hiI, hdesc⟩ : ∃ i ∈ I, cs.IsLeftDescent x i := by
      obtain ⟨i, hiI, hdesc⟩ :=
        cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one (inv_mem hx) (inv_ne_one.mpr hx_ne)
      exact ⟨i, hiI, cs.isRightDescent_inv_iff.mp hdesc⟩
    have hx'I : cs.simple i * x ∈ cs.parabolic I := mul_mem (cs.simple_mem_parabolic hiI) hx
    have hlen' : cs.length (cs.simple i * x) = n := by
      have := cs.isLeftDescent_iff.mp hdesc; omega
    have hih : cs.BruhatLE ((cs.simple i * x) * v) M := ih hx'I hlen'
    obtain ⟨xM, hxM, rfl⟩ := hM.mem
    have hsM_mem : cs.simple i * (xM * w) ∈ {p : W | ∃ y ∈ cs.parabolic I, p = y * w} :=
      ⟨cs.simple i * xM, mul_mem (cs.simple_mem_parabolic hiI) hxM, (mul_assoc _ _ _).symm⟩
    have hsM_lt : cs.BruhatLT (cs.simple i * (xM * w)) (xM * w) :=
      ⟨hM.bruhatLE hsM_mem, fun heq ↦
        cs.simple_ne_one i (mul_right_cancel (heq.trans (one_mul _).symm))⟩
    have hres := cs.simple_mul_bruhatLE_of_bruhatLT_simple_mul hih hsM_lt
    rwa [← mul_assoc, cs.simple_mul_simple_cancel_left] at hres

/-- **Right-side Bruhat thickening**: if `cs.BruhatLE v w` and `N` is the Bruhat maximum of the
left coset `w · cs.parabolic I`, then `cs.BruhatLE (v * x) N` for every `x ∈ cs.parabolic I`. -/
theorem bruhatLE_of_isBruhatMaximum_leftCoset {I : Set B} {v w N : W}
    (hvw : cs.BruhatLE v w)
    (hN : cs.IsBruhatMaximum {p : W | ∃ x ∈ cs.parabolic I, p = w * x} N)
    {x : W} (hx : x ∈ cs.parabolic I) : cs.BruhatLE (v * x) N := by
  have hN_inv : cs.IsBruhatMaximum {p : W | ∃ y ∈ cs.parabolic I, p = y * w⁻¹} N⁻¹ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hN.mem
      exact ⟨y⁻¹, inv_mem hy, mul_inv_rev w y⟩
    · rintro p ⟨y, hy, rfl⟩
      simpa only [mul_inv_rev, inv_inv] using (hN.bruhatLE ⟨y⁻¹, inv_mem hy, rfl⟩).inv
  simpa only [mul_inv_rev, inv_inv] using
    (cs.bruhatLE_of_isBruhatMaximum_rightCoset hvw.inv hN_inv (inv_mem hx)).inv

/-- Every parabolic double coset `DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)`
with finite `cs.parabolic I` and `cs.parabolic J` admits a Bruhat maximum. -/
theorem exists_isBruhatMaximum_doubleCoset {I J : Set B} [Finite (cs.parabolic I)]
    [Finite (cs.parabolic J)] (w : W) :
    ∃ M : W, cs.IsBruhatMaximum
      (DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)) M := by
  obtain ⟨N, hN⟩ := cs.exists_isBruhatMaximum_leftCoset (I := J) w
  obtain ⟨M, hM⟩ := cs.exists_isBruhatMaximum_rightCoset (I := I) N
  obtain ⟨zN, hzN, rfl⟩ := hN.mem
  obtain ⟨xM, hxM, rfl⟩ := hM.mem
  refine ⟨xM * (w * zN),
    DoubleCoset.mem_doubleCoset.mpr ⟨xM, hxM, zN, hzN, (mul_assoc _ _ _).symm⟩,
    fun u hu ↦ ?_⟩
  obtain ⟨x, hx, z, hz, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hu
  rw [mul_assoc]
  exact cs.bruhatLE_of_isBruhatMaximum_rightCoset (hN.bruhatLE ⟨z, hz, rfl⟩) hM hx

/-- **Double-coset Bruhat thickening**: if `cs.BruhatLE r s` and `M` is the Bruhat maximum of
`DoubleCoset.doubleCoset s (cs.parabolic I) (cs.parabolic J)`, then `cs.BruhatLE (x * r * z) M`
for all `x ∈ cs.parabolic I` and `z ∈ cs.parabolic J`. -/
theorem bruhatLE_of_isBruhatMaximum_doubleCoset {I J : Set B} [Finite (cs.parabolic I)]
    [Finite (cs.parabolic J)] {r s M : W} (hrs : cs.BruhatLE r s)
    (hM : cs.IsBruhatMaximum (DoubleCoset.doubleCoset s (cs.parabolic I) (cs.parabolic J)) M)
    {x z : W} (hx : x ∈ cs.parabolic I) (hz : z ∈ cs.parabolic J) :
    cs.BruhatLE (x * r * z) M := by
  obtain ⟨N, hN⟩ := cs.exists_isBruhatMaximum_leftCoset (I := J) s
  obtain ⟨M', hM'⟩ := cs.exists_isBruhatMaximum_rightCoset (I := I) N
  have hM'_max :
      cs.IsBruhatMaximum (DoubleCoset.doubleCoset s (cs.parabolic I) (cs.parabolic J)) M' := by
    obtain ⟨zN, hzN, rfl⟩ := hN.mem
    obtain ⟨xM, hxM, rfl⟩ := hM'.mem
    refine ⟨DoubleCoset.mem_doubleCoset.mpr ⟨xM, hxM, zN, hzN, (mul_assoc _ _ _).symm⟩,
      fun u hu ↦ ?_⟩
    obtain ⟨x', hx', z', hz', rfl⟩ := DoubleCoset.mem_doubleCoset.mp hu
    rw [mul_assoc]
    exact cs.bruhatLE_of_isBruhatMaximum_rightCoset (hN.bruhatLE ⟨z', hz', rfl⟩) hM' hx'
  rw [hM.unique hM'_max, mul_assoc]
  exact cs.bruhatLE_of_isBruhatMaximum_rightCoset
    (cs.bruhatLE_of_isBruhatMaximum_leftCoset hrs hN hz) hM' hx

end BruhatThickening

/-! ### Bruhat disassembly and the double-coset interval theorem -/

section DisassemblyAndInterval

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Bruhat disassembly**: if `cs.BruhatLE w (p * m * q)`, then there exist `p', m', q' : W`
with `cs.BruhatLE p' p`, `cs.BruhatLE m' m`, `cs.BruhatLE q' q`, and `w = p' * m' * q'`. -/
theorem exists_mul_mul_eq_of_bruhatLE_mul_mul {p m q w : W} (h : cs.BruhatLE w (p * m * q)) :
    ∃ p' m' q' : W,
      cs.BruhatLE p' p ∧ cs.BruhatLE m' m ∧ cs.BruhatLE q' q ∧ w = p' * m' * q' := by
  obtain ⟨ωp, hωp_red, hp_prod⟩ := cs.exists_isReduced p
  obtain ⟨ωm, hωm_red, hm_prod⟩ := cs.exists_isReduced m
  obtain ⟨ωq, hωq_red, hq_prod⟩ := cs.exists_isReduced q
  have hpmq : cs.wordProd ((ωp ++ ωm) ++ ωq) = p * m * q := by
    rw [cs.wordProd_append, cs.wordProd_append, ← hp_prod, ← hm_prod, ← hq_prod]
  obtain ⟨σ, hσ_sub, hσ_prod⟩ := h.exists_sublist_wordProd_eq ((ωp ++ ωm) ++ ωq) hpmq
  obtain ⟨σ₁₂, σq, rfl, hσ₁₂_sub, hσq_sub⟩ := List.sublist_append_iff.mp hσ_sub
  obtain ⟨σp, σm, rfl, hσp_sub, hσm_sub⟩ := List.sublist_append_iff.mp hσ₁₂_sub
  refine ⟨cs.wordProd σp, cs.wordProd σm, cs.wordProd σq,
    hp_prod.symm ▸ cs.bruhatLE_wordProd_of_sublist hωp_red hσp_sub,
    hm_prod.symm ▸ cs.bruhatLE_wordProd_of_sublist hωm_red hσm_sub,
    hq_prod.symm ▸ cs.bruhatLE_wordProd_of_sublist hωq_red hσq_sub, ?_⟩
  rw [← hσ_prod, cs.wordProd_append, cs.wordProd_append]

/-- Whenever a parabolic double coset admits both a Bruhat minimum `m` and a Bruhat maximum `M`,
it equals the Bruhat interval `cs.bruhatInterval m M`. -/
theorem doubleCoset_eq_bruhatInterval_of_isBruhatMinimum_of_isBruhatMaximum
    {I J : Set B} {w m M : W}
    (hm : cs.IsBruhatMinimum (DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)) m)
    (hM : cs.IsBruhatMaximum (DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)) M) :
    DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) = cs.bruhatInterval m M := by
  ext u
  rw [cs.mem_bruhatInterval]
  refine ⟨fun hu ↦ ⟨hm.bruhatLE hu, hM.bruhatLE hu⟩, fun ⟨hmu, huM⟩ ↦ ?_⟩
  have hM_in_m : M ∈ DoubleCoset.doubleCoset m (cs.parabolic I) (cs.parabolic J) := by
    rw [DoubleCoset.doubleCoset_eq_of_mem hm.mem]; exact hM.mem
  obtain ⟨p, hpI, q, hqJ, hM_eq⟩ := DoubleCoset.mem_doubleCoset.mp hM_in_m
  rw [hM_eq] at huM
  obtain ⟨p', m', q', hp'p, hm'm, hq'q, rfl⟩ := cs.exists_mul_mul_eq_of_bruhatLE_mul_mul huM
  have hp'I : p' ∈ cs.parabolic I := cs.mem_parabolic_of_bruhatLE hpI hp'p
  have hq'J : q' ∈ cs.parabolic J := cs.mem_parabolic_of_bruhatLE hqJ hq'q
  obtain ⟨p'', m'', q'', hp''p', hm''m', hq''q', hm_eq⟩ :=
    cs.exists_mul_mul_eq_of_bruhatLE_mul_mul hmu
  have hp''I : p'' ∈ cs.parabolic I := cs.mem_parabolic_of_bruhatLE hp'I hp''p'
  have hq''J : q'' ∈ cs.parabolic J := cs.mem_parabolic_of_bruhatLE hq'J hq''q'
  have hm''_mem : m'' ∈ DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J) := by
    rw [← DoubleCoset.doubleCoset_eq_of_mem hm.mem]
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨p''⁻¹, inv_mem hp''I, q''⁻¹, inv_mem hq''J, ?_⟩
    rw [hm_eq]; group
  have hm'_eq : m' = m := hm'm.antisymm ((hm.bruhatLE hm''_mem).trans hm''m')
  rw [hm'_eq, ← DoubleCoset.doubleCoset_eq_of_mem hm.mem]
  exact DoubleCoset.mem_doubleCoset.mpr ⟨p', hp'I, q', hq'J, rfl⟩

/-- **Double-coset interval theorem**: every parabolic double coset
`DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)` with finite `cs.parabolic I` and
`cs.parabolic J` is a Bruhat interval. -/
theorem isBruhatInterval_doubleCoset {I J : Set B} [Finite (cs.parabolic I)]
    [Finite (cs.parabolic J)] (w : W) :
    cs.IsBruhatInterval (DoubleCoset.doubleCoset w (cs.parabolic I) (cs.parabolic J)) := by
  have hm := cs.isBruhatMinimum_doubleCoset_minimalDoubleCosetRep I J w
  obtain ⟨M, hM⟩ := cs.exists_isBruhatMaximum_doubleCoset (I := I) (J := J) w
  exact ⟨cs.minimalDoubleCosetRep I J w, M, hm.bruhatLE hM.mem,
    cs.doubleCoset_eq_bruhatInterval_of_isBruhatMinimum_of_isBruhatMaximum hm hM⟩

end DisassemblyAndInterval

/-! ### Non-vacuity and separation witnesses on `Equiv.Perm (Fin 3)` -/

section NonVacuity

private lemma permThree_simple_apply_ne (i : Fin 2) (k : Fin 3)
    (h1 : (k : ℕ) ≠ (TauCeti.BraidGroup.strand (n := 3) i : ℕ))
    (h2 : (k : ℕ) ≠ (TauCeti.BraidGroup.strandSucc (n := 3) i : ℕ)) :
    (TauCeti.permCoxeterSystem 3).simple i k = k := by
  simp only [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
    (fun h ↦ h2 (congrArg Fin.val h))

/-- Concrete `[Nontrivial]` positive and negative witness on `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3` (type `A₂` on `Fin 2`):
* `Equiv.Perm (Fin 3)` is nontrivial;
* the parabolic double coset `W_{0} · 1 · W_{1}` is a nontrivial Bruhat interval `[1, M]` with
  `cs.BruhatLT 1 M` and `1 ≠ M`;
* `x = s₀`, `y = s₀`, `t = s₁` satisfy `cs.BruhatLT x (x * t)`, `cs.BruhatLT y (t * y)`, and
  `cs.BruhatLT (x * y) (x * t * y)`;
* the two-element set `{1, s₀ * s₁ * s₀}` admits Bruhat minimum `1` and Bruhat maximum
  `s₀ * s₁ * s₀` yet fails `cs.IsBruhatInterval`. -/
theorem exists_cosetInterval_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    let I : Set (Fin 2) := {0}
    let J : Set (Fin 2) := {1}
    let w₀ : Equiv.Perm (Fin 3) := cs.simple 0 * cs.simple 1 * cs.simple 0
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    (∃ m M : Equiv.Perm (Fin 3),
      cs.IsBruhatInterval (DoubleCoset.doubleCoset 1 (cs.parabolic I) (cs.parabolic J)) ∧
      DoubleCoset.doubleCoset 1 (cs.parabolic I) (cs.parabolic J) = cs.bruhatInterval m M ∧
      cs.BruhatLT m M ∧ m ≠ M) ∧
    (cs.IsReflection (cs.simple 1) ∧
      cs.BruhatLT (cs.simple 0) (cs.simple 0 * cs.simple 1) ∧
      cs.BruhatLT (cs.simple 0) (cs.simple 1 * cs.simple 0) ∧
      cs.BruhatLT (cs.simple 0 * cs.simple 0) (cs.simple 0 * cs.simple 1 * cs.simple 0)) ∧
    (cs.IsBruhatMinimum ({1, w₀} : Set (Equiv.Perm (Fin 3))) 1 ∧
      cs.IsBruhatMaximum ({1, w₀} : Set (Equiv.Perm (Fin 3))) w₀ ∧
      ¬ cs.IsBruhatInterval ({1, w₀} : Set (Equiv.Perm (Fin 3)))) := by
  let cs := TauCeti.permCoxeterSystem 3
  let I : Set (Fin 2) := {0}
  let J : Set (Fin 2) := {1}
  let s₀ : Equiv.Perm (Fin 3) := cs.simple 0
  let s₁ : Equiv.Perm (Fin 3) := cs.simple 1
  let w₀ : Equiv.Perm (Fin 3) := s₀ * s₁ * s₀
  have hstr0 : (TauCeti.BraidGroup.strand (n := 3) 0 : ℕ) = 0 := by
    rw [TauCeti.BraidGroup.val_strand]; rfl
  have hstr1 : (TauCeti.BraidGroup.strand (n := 3) 1 : ℕ) = 1 := by
    rw [TauCeti.BraidGroup.val_strand]; rfl
  have hsucc0 : (TauCeti.BraidGroup.strandSucc (n := 3) 0 : ℕ) = 1 := by
    rw [TauCeti.BraidGroup.val_strandSucc]; rfl
  have hsucc1 : (TauCeti.BraidGroup.strandSucc (n := 3) 1 : ℕ) = 2 := by
    rw [TauCeti.BraidGroup.val_strandSucc]; rfl
  have hs0_apply0 : s₀ (TauCeti.BraidGroup.strand (n := 3) 0) =
      TauCeti.BraidGroup.strandSucc (n := 3) 0 := by
    simp only [s₀, cs, TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_left]
  have hs1_apply0 : s₁ (TauCeti.BraidGroup.strand (n := 3) 0) =
      TauCeti.BraidGroup.strand (n := 3) 0 :=
    permThree_simple_apply_ne 1 _ (by omega) (by omega)
  have hs0_ne_s1 : s₀ ≠ s₁ := fun h ↦ by
    have h0 := congrArg
      (fun σ : Equiv.Perm (Fin 3) ↦ σ (TauCeti.BraidGroup.strand (n := 3) 0)) h
    rw [hs0_apply0, hs1_apply0] at h0
    have hval := congrArg Fin.val h0; omega
  have hlen01 : cs.length (s₀ * s₁) = 2 := by
    have hnot : ¬ cs.IsRightDescent s₀ 1 := fun hd ↦ by
      have hlen : cs.length (s₀ * s₁) + 1 = cs.length s₀ := cs.isRightDescent_iff.mp hd
      have hs0_len : cs.length s₀ = 1 := cs.length_simple 0
      have h1 : s₀ * s₁ = 1 := cs.length_eq_zero_iff.mp (by omega)
      exact hs0_ne_s1 ((mul_eq_one_iff_eq_inv.mp h1).trans (cs.inv_simple 1))
    rw [cs.not_isRightDescent_iff.mp hnot, cs.length_simple]
  have hlen10 : cs.length (s₁ * s₀) = 2 := by
    rw [← cs.length_inv (s₁ * s₀), mul_inv_rev, cs.inv_simple, cs.inv_simple, hlen01]
  have hlt01 : cs.BruhatLT s₀ (s₀ * s₁) :=
    cs.bruhatLT_mul_right_of_length_lt (cs.isReflection_simple 1) (by rw [cs.length_simple]; omega)
  have hlt10 : cs.BruhatLT s₀ (s₁ * s₀) :=
    cs.bruhatLT_mul_left_of_length_lt (cs.isReflection_simple 1) (by rw [cs.length_simple]; omega)
  have hlt_prod : cs.BruhatLT (s₀ * s₀) (s₀ * s₁ * s₀) :=
    cs.bruhatLT_mul_mul_of_bruhatLT (cs.isReflection_simple 1) hlt01 hlt10
  have hint : cs.IsBruhatInterval (DoubleCoset.doubleCoset 1 (cs.parabolic I) (cs.parabolic J)) :=
    cs.isBruhatInterval_doubleCoset (I := I) (J := J) 1
  have hmin_dc :
      cs.IsBruhatMinimum (DoubleCoset.doubleCoset 1 (cs.parabolic I) (cs.parabolic J)) 1 := by
    simpa only [cs.minimalDoubleCosetRep_one] using
      cs.isBruhatMinimum_doubleCoset_minimalDoubleCosetRep I J 1
  obtain ⟨M, hM_dc⟩ := cs.exists_isBruhatMaximum_doubleCoset (I := I) (J := J) 1
  have hdc_eq :
      DoubleCoset.doubleCoset 1 (cs.parabolic I) (cs.parabolic J) = cs.bruhatInterval 1 M :=
    cs.doubleCoset_eq_bruhatInterval_of_isBruhatMinimum_of_isBruhatMaximum hmin_dc hM_dc
  have hs0_mem_dc : s₀ ∈ DoubleCoset.doubleCoset 1 (cs.parabolic I) (cs.parabolic J) :=
    DoubleCoset.mem_doubleCoset.mpr
      ⟨s₀, cs.simple_mem_parabolic (Set.mem_singleton 0), 1, one_mem _, by group⟩
  have h1_ne_M : (1 : Equiv.Perm (Fin 3)) ≠ M := fun h ↦
    cs.simple_ne_one 0 (cs.bruhatLE_one_iff.mp (h ▸ hM_dc.bruhatLE hs0_mem_dc))
  have hmin_pair : cs.IsBruhatMinimum ({1, w₀} : Set (Equiv.Perm (Fin 3))) 1 :=
    ⟨Set.mem_insert 1 _, fun x _ ↦ cs.one_bruhatLE x⟩
  have hmax_pair : cs.IsBruhatMaximum ({1, w₀} : Set (Equiv.Perm (Fin 3))) w₀ := by
    refine ⟨Set.mem_insert_of_mem 1 (Set.mem_singleton w₀), ?_⟩
    rintro x (rfl | rfl)
    · exact cs.one_bruhatLE w₀
    · exact cs.bruhatLE_refl w₀
  have hlen_w0 : cs.length w₀ = 3 := by
    have hnot : ¬ cs.IsRightDescent (s₀ * s₁) 0 := by
      rw [TauCeti.isRightDescent_permCoxeterSystem_iff]
      have hst : TauCeti.BraidGroup.strandSucc (n := 3) 0 =
          TauCeti.BraidGroup.strand (n := 3) 1 := Fin.ext (by omega)
      have hv1 : (s₀ * s₁) (TauCeti.BraidGroup.strandSucc (n := 3) 0) =
          TauCeti.BraidGroup.strandSucc (n := 3) 1 := by
        rw [Equiv.Perm.mul_apply, hst]
        have hs1 : s₁ (TauCeti.BraidGroup.strand (n := 3) 1) =
            TauCeti.BraidGroup.strandSucc (n := 3) 1 := by
          simp only [s₁, cs, TauCeti.permCoxeterSystem_simple,
            TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_left]
        rw [hs1]; exact permThree_simple_apply_ne 0 _ (by omega) (by omega)
      have hv0 : (s₀ * s₁) (TauCeti.BraidGroup.strand (n := 3) 0) =
          TauCeti.BraidGroup.strandSucc (n := 3) 0 := by
        rw [Equiv.Perm.mul_apply, hs1_apply0, hs0_apply0]
      rw [hv1, hv0, Fin.lt_def]; omega
    rw [show w₀ = (s₀ * s₁) * cs.simple 0 from rfl,
      cs.not_isRightDescent_iff.mp hnot, hlen01]
  have hnot_int : ¬ cs.IsBruhatInterval ({1, w₀} : Set (Equiv.Perm (Fin 3))) := by
    rintro ⟨u, v, huv, heq⟩
    have hu : u = 1 := (heq ▸ cs.isBruhatMinimum_bruhatInterval huv).unique hmin_pair
    have hv : v = w₀ := (heq ▸ cs.isBruhatMaximum_bruhatInterval huv).unique hmax_pair
    subst hu hv
    have hs0_le_w0 : cs.BruhatLE s₀ w₀ :=
      hlt01.bruhatLE.trans (cs.bruhatLT_mul_right_of_length_lt (cs.isReflection_simple 0)
        (by rw [hlen01]; exact show 2 < cs.length w₀ by omega)).bruhatLE
    have hs0_mem : s₀ ∈ ({1, w₀} : Set (Equiv.Perm (Fin 3))) := by
      rw [heq, cs.mem_bruhatInterval]; exact ⟨cs.one_bruhatLE s₀, hs0_le_w0⟩
    rcases hs0_mem with h1 | h2
    · exact cs.simple_ne_one 0 h1
    · have hlen_s0 : cs.length s₀ = 1 := cs.length_simple 0
      rw [h2] at hlen_s0; omega
  exact ⟨inferInstance,
    ⟨1, M, hint, hdc_eq, ⟨hmin_dc.bruhatLE hM_dc.mem, h1_ne_M⟩, h1_ne_M⟩,
    ⟨cs.isReflection_simple 1, hlt01, hlt10, hlt_prod⟩, ⟨hmin_pair, hmax_pair, hnot_int⟩⟩

end NonVacuity

end CoxeterSystem
