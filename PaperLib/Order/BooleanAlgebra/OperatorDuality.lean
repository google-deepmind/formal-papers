module

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Order.Filter.Ultrafilter.Basic

import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Operator Duality for Boolean Algebras with Possibility and Sufficiency Operators

This module develops Jónsson–Tarski Stone representation and morphism duality for Boolean algebras
equipped with $n$-ary possibility operators, together with the complement-dual representation for
$n$-ary sufficiency (window / co-possibility) operators, atomic and principal ultrafilter
characterizations on finite and infinite Boolean algebras, power-set ultrafilter equivalence and
principal frame embeddings, and bounded-morphism / generated-subframe duality along bounded
lattice homomorphisms under standard Lean axioms.

## Main declarations

- `BooleanAlgebra.IsPossibilityOp`, `BooleanAlgebra.IsSufficiencyOp`,
  `BooleanAlgebra.isSufficiencyOp_compl_iff`, `BooleanAlgebra.isPossibilityOp_compl_iff`:
  possibility and sufficiency operators and their Boolean complement duality.
- `BooleanAlgebra.possComplexOp`, `BooleanAlgebra.suffComplexOp`,
  `BooleanAlgebra.isPossibilityOp_possComplexOp`, `BooleanAlgebra.isSufficiencyOp_suffComplexOp`,
  `BooleanAlgebra.suffComplexOp_subset_possComplexOp`: relational complex operators on power sets.
- `StoneSpectrum.possCanonicalRel`, `StoneSpectrum.suffCanonicalRel`,
  `StoneSpectrum.basicSet_apply_of_isPossibilityOp`,
  `StoneSpectrum.setEmbedding_apply_of_isPossibilityOp`,
  `StoneSpectrum.basicSet_apply_of_isSufficiencyOp`,
  `StoneSpectrum.setEmbedding_apply_of_isSufficiencyOp`: canonical relations and Stone
  representation theorems for possibility and sufficiency operators.
- `StoneSpectrum.ofAtom`, `StoneSpectrum.exists_eq_ofAtom_of_finite`,
  `StoneSpectrum.exists_not_isAtom_mem_of_infinite`, `StoneSpectrum.principalPoint`,
  `StoneSpectrum.equivUltrafilter`,
  `StoneSpectrum.possCanonicalRel_possComplexOp_principalPoint_iff`,
  `StoneSpectrum.suffCanonicalRel_suffComplexOp_principalPoint_iff`: atomic/principal points,
  ultrafilter equivalence, and relational frame embeddings.
- `StoneSpectrum.possCanonicalRel_comap_forth`, `StoneSpectrum.possCanonicalRel_comap_back`,
  `StoneSpectrum.possCanonicalRel_comap_iff_of_surjective`,
  `StoneSpectrum.exists_comap_eq_of_possCanonicalRel_of_surjective`: bounded morphism and
  generated subframe duality for operator homomorphisms.

## References

* Ivo Düntsch, Rafał Gruszczyński, Paula Menchón, *Betweenness algebras*, arXiv:2309.00159
  (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Possibility operators, sufficiency operators, and relational complex operators -/

namespace BooleanAlgebra

section AlgebraicOperators

variable {A : Type*} [BooleanAlgebra A] {n : ℕ}

/-- An `n`-ary operator `f : (Fin n → A) → A` on a Boolean algebra `A` is a **possibility
operator** (normal additive operator in the sense of Jónsson–Tarski) if `f x = ⊥` whenever some
coordinate satisfies `x i = ⊥`, and `f` preserves binary joins in each coordinate separately. -/
def IsPossibilityOp (f : (Fin n → A) → A) : Prop :=
  (∀ (x : Fin n → A) (i : Fin n), x i = ⊥ → f x = ⊥) ∧
    (∀ (x : Fin n → A) (i : Fin n) (a b : A),
      f (Function.update x i (a ⊔ b)) = f (Function.update x i a) ⊔ f (Function.update x i b))

lemma isPossibilityOp_def (f : (Fin n → A) → A) :
    IsPossibilityOp f =
      ((∀ (x : Fin n → A) (i : Fin n), x i = ⊥ → f x = ⊥) ∧
        (∀ (x : Fin n → A) (i : Fin n) (a b : A),
          f (Function.update x i (a ⊔ b)) =
            f (Function.update x i a) ⊔ f (Function.update x i b))) := Eq.refl _

/-- Definitional characterization of `BooleanAlgebra.IsPossibilityOp`. -/
@[grind =] theorem isPossibilityOp_iff {f : (Fin n → A) → A} :
    IsPossibilityOp f ↔
      (∀ (x : Fin n → A) (i : Fin n), x i = ⊥ → f x = ⊥) ∧
        (∀ (x : Fin n → A) (i : Fin n) (a b : A),
          f (Function.update x i (a ⊔ b)) =
            f (Function.update x i a) ⊔ f (Function.update x i b)) := Iff.rfl

/-- A possibility operator vanishes whenever one of its coordinates equals `⊥`. -/
theorem IsPossibilityOp.map_bot_at {f : (Fin n → A) → A} (hf : IsPossibilityOp f)
    (x : Fin n → A) (i : Fin n) (hx : x i = ⊥) : f x = ⊥ := hf.1 x i hx

/-- Updating any single coordinate of a possibility operator to `⊥` yields `⊥`. -/
theorem IsPossibilityOp.map_update_bot {f : (Fin n → A) → A} (hf : IsPossibilityOp f)
    (x : Fin n → A) (i : Fin n) : f (Function.update x i ⊥) = ⊥ :=
  hf.map_bot_at (Function.update x i ⊥) i (Function.update_self i ⊥ x)

/-- A possibility operator distributes over binary joins in each coordinate. -/
theorem IsPossibilityOp.map_update_sup {f : (Fin n → A) → A} (hf : IsPossibilityOp f)
    (x : Fin n → A) (i : Fin n) (a b : A) :
    f (Function.update x i (a ⊔ b)) =
      f (Function.update x i a) ⊔ f (Function.update x i b) := hf.2 x i a b

/-- Every possibility operator is monotone in each individual coordinate. -/
theorem IsPossibilityOp.mono_coord {f : (Fin n → A) → A} (hf : IsPossibilityOp f)
    (x : Fin n → A) (i : Fin n) {a b : A} (hab : a ≤ b) :
    f (Function.update x i a) ≤ f (Function.update x i b) := by
  have h := hf.map_update_sup x i a b
  rw [sup_eq_right.mpr hab] at h
  exact h ▸ le_sup_left

/-- Every possibility operator is jointly monotone with respect to the coordinatewise order. -/
theorem IsPossibilityOp.mono {f : (Fin n → A) → A} (hf : IsPossibilityOp f)
    {x y : Fin n → A} (hxy : ∀ i, x i ≤ y i) : f x ≤ f y := by
  let z : ℕ → Fin n → A := fun k j ↦ if j.val < k then y j else x j
  suffices hstep : ∀ k : ℕ, k ≤ n → f x ≤ f (z k) by
    have hzn : z n = y := funext fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
    exact hzn ▸ hstep n le_rfl
  intro k hk
  induction k with
  | zero =>
    have hz0 : z 0 = x :=
      funext fun j ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero j.val)
    exact hz0 ▸ le_rfl
  | succ k ih =>
    let ik : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    have hzk_eq : Function.update (z k) ik (x ik) = z k := by
      ext j; by_cases hj : j = ik <;> simp [hj, z, ik]
    have hzk_succ : Function.update (z k) ik (y ik) = z (k + 1) := by
      ext j
      by_cases hj : j = ik
      · subst hj; simp [z, ik]
      · have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        have hlt_iff : j.val < k + 1 ↔ j.val < k := by omega
        simp [hj, z, hlt_iff]
    calc
      f x ≤ f (z k) := ih (Nat.le_of_succ_le hk)
      _ = f (Function.update (z k) ik (x ik)) := by rw [hzk_eq]
      _ ≤ f (Function.update (z k) ik (y ik)) := hf.mono_coord (z k) ik (hxy ik)
      _ = f (z (k + 1)) := by rw [hzk_succ]

/-- A possibility operator preserves arbitrary finite suprema `Finset.sup` in each coordinate
(including the empty supremum `⊥`, since `i : Fin n` witnesses a coordinate equal to `⊥`). -/
theorem IsPossibilityOp.finset_sup_update {ι : Type*} {f : (Fin n → A) → A}
    (hf : IsPossibilityOp f) (x : Fin n → A) (i : Fin n) (s : Finset ι) (g : ι → A) :
    f (Function.update x i (s.sup g)) = s.sup (fun j ↦ f (Function.update x i (g j))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.map_update_bot]
  | insert a s _ ih => simp [hf.map_update_sup, ih]

/-- An `n`-ary operator `g : (Fin n → A) → A` on a Boolean algebra `A` is a **sufficiency
operator** (window / co-possibility operator) if `g x = ⊤` whenever some coordinate satisfies
`x i = ⊥`, and `g` converts binary joins in each coordinate into binary meets. -/
def IsSufficiencyOp (g : (Fin n → A) → A) : Prop :=
  (∀ (x : Fin n → A) (i : Fin n), x i = ⊥ → g x = ⊤) ∧
    (∀ (x : Fin n → A) (i : Fin n) (a b : A),
      g (Function.update x i (a ⊔ b)) = g (Function.update x i a) ⊓ g (Function.update x i b))

lemma isSufficiencyOp_def (g : (Fin n → A) → A) :
    IsSufficiencyOp g =
      ((∀ (x : Fin n → A) (i : Fin n), x i = ⊥ → g x = ⊤) ∧
        (∀ (x : Fin n → A) (i : Fin n) (a b : A),
          g (Function.update x i (a ⊔ b)) =
            g (Function.update x i a) ⊓ g (Function.update x i b))) := Eq.refl _

/-- Definitional characterization of `BooleanAlgebra.IsSufficiencyOp`. -/
@[grind =] theorem isSufficiencyOp_iff {g : (Fin n → A) → A} :
    IsSufficiencyOp g ↔
      (∀ (x : Fin n → A) (i : Fin n), x i = ⊥ → g x = ⊤) ∧
        (∀ (x : Fin n → A) (i : Fin n) (a b : A),
          g (Function.update x i (a ⊔ b)) =
            g (Function.update x i a) ⊓ g (Function.update x i b)) := Iff.rfl

/-- A sufficiency operator evaluates to `⊤` whenever one of its coordinates equals `⊥`. -/
theorem IsSufficiencyOp.map_bot_at {g : (Fin n → A) → A} (hg : IsSufficiencyOp g)
    (x : Fin n → A) (i : Fin n) (hx : x i = ⊥) : g x = ⊤ := hg.1 x i hx

/-- Updating any single coordinate of a sufficiency operator to `⊥` yields `⊤`. -/
theorem IsSufficiencyOp.map_update_bot {g : (Fin n → A) → A} (hg : IsSufficiencyOp g)
    (x : Fin n → A) (i : Fin n) : g (Function.update x i ⊥) = ⊤ :=
  hg.map_bot_at (Function.update x i ⊥) i (Function.update_self i ⊥ x)

/-- A sufficiency operator converts binary joins in each coordinate into binary meets. -/
theorem IsSufficiencyOp.map_update_sup {g : (Fin n → A) → A} (hg : IsSufficiencyOp g)
    (x : Fin n → A) (i : Fin n) (a b : A) :
    g (Function.update x i (a ⊔ b)) =
      g (Function.update x i a) ⊓ g (Function.update x i b) := hg.2 x i a b

/-- Outputwise Boolean complementation `x ↦ (f x)ᶜ` is a sufficiency operator if and only if `f`
is a possibility operator. -/
@[simp] theorem isSufficiencyOp_compl_iff {f : (Fin n → A) → A} :
    IsSufficiencyOp (fun x ↦ (f x)ᶜ) ↔ IsPossibilityOp f := by
  rw [isSufficiencyOp_iff, isPossibilityOp_iff]
  refine and_congr
    (forall_congr' fun x ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ compl_eq_top)
    (forall_congr' fun x ↦ forall_congr' fun i ↦ forall_congr' fun a ↦ forall_congr' fun b ↦ ?_)
  rw [← compl_sup, compl_inj_iff]

/-- Outputwise Boolean complementation `x ↦ (g x)ᶜ` is a possibility operator if and only if `g`
is a sufficiency operator. -/
@[simp] theorem isPossibilityOp_compl_iff {g : (Fin n → A) → A} :
    IsPossibilityOp (fun x ↦ (g x)ᶜ) ↔ IsSufficiencyOp g := by
  rw [← isSufficiencyOp_compl_iff]; simp only [compl_compl]

/-- Every sufficiency operator is antitone in each individual coordinate. -/
theorem IsSufficiencyOp.anti_coord {g : (Fin n → A) → A} (hg : IsSufficiencyOp g)
    (x : Fin n → A) (i : Fin n) {a b : A} (hab : a ≤ b) :
    g (Function.update x i b) ≤ g (Function.update x i a) :=
  compl_le_compl_iff_le.mp ((isPossibilityOp_compl_iff.mpr hg).mono_coord x i hab)

/-- Every sufficiency operator is jointly antitone with respect to the coordinatewise order. -/
theorem IsSufficiencyOp.anti {g : (Fin n → A) → A} (hg : IsSufficiencyOp g)
    {x y : Fin n → A} (hxy : ∀ i, x i ≤ y i) : g y ≤ g x :=
  compl_le_compl_iff_le.mp ((isPossibilityOp_compl_iff.mpr hg).mono hxy)

/-- A sufficiency operator converts arbitrary finite suprema `Finset.sup` in each coordinate into
finite infima `Finset.inf`. -/
theorem IsSufficiencyOp.finset_sup_update {ι : Type*} {g : (Fin n → A) → A}
    (hg : IsSufficiencyOp g) (x : Fin n → A) (i : Fin n) (s : Finset ι) (h : ι → A) :
    g (Function.update x i (s.sup h)) = s.inf (fun j ↦ g (Function.update x i (h j))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg.map_update_bot]
  | insert a s _ ih => simp [hg.map_update_sup, ih]

end AlgebraicOperators

section ComplexOperators

variable {W : Type*} {n : ℕ}

/-- The `n`-ary **possibility complex operator** $\langle R \rangle : \mathcal{P}(W)^n \to
\mathcal{P}(W)$ induced by an `(n + 1)`-ary relation `R : (Fin n → W) → W → Prop`, mapping a tuple
`X` of subsets of `W` to `{w | ∃ x, (∀ i, x i ∈ X i) ∧ R x w}`. -/
def possComplexOp (R : (Fin n → W) → W → Prop) (X : Fin n → Set W) : Set W :=
  {w : W | ∃ x : Fin n → W, (∀ i, x i ∈ X i) ∧ R x w}

lemma possComplexOp_def (R : (Fin n → W) → W → Prop) (X : Fin n → Set W) :
    possComplexOp R X = {w : W | ∃ x : Fin n → W, (∀ i, x i ∈ X i) ∧ R x w} := Eq.refl _

@[simp, grind =] theorem mem_possComplexOp_iff {R : (Fin n → W) → W → Prop}
    {X : Fin n → Set W} {w : W} :
    w ∈ possComplexOp R X ↔ ∃ x : Fin n → W, (∀ i, x i ∈ X i) ∧ R x w := Iff.rfl

/-- `BooleanAlgebra.possComplexOp R` is completely additive (commutes with arbitrary indexed
unions `⋃`) in each coordinate separately. -/
theorem possComplexOp_update_iUnion {ι : Type*} (R : (Fin n → W) → W → Prop)
    (X : Fin n → Set W) (i : Fin n) (S : ι → Set W) :
    possComplexOp R (Function.update X i (⋃ k, S k)) =
      ⋃ k, possComplexOp R (Function.update X i (S k)) := by
  ext w
  simp only [mem_possComplexOp_iff, Set.mem_iUnion]
  refine ⟨fun ⟨x, hx, hr⟩ ↦ ?_, fun ⟨k, x, hx, hr⟩ ↦ ⟨x, fun j ↦ ?_, hr⟩⟩
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (by simpa using hx i : x i ∈ ⋃ k, S k)
    refine ⟨k, x, fun j ↦ ?_, hr⟩
    by_cases hj : j = i
    · subst hj; simpa using hxk
    · simpa [hj] using hx j
  · by_cases hj : j = i
    · subst hj; simpa using Set.mem_iUnion.mpr ⟨k, by simpa using hx j⟩
    · simpa [hj] using hx j

/-- For every `(n + 1)`-ary relation `R`, `BooleanAlgebra.possComplexOp R` is a possibility
operator on the power-set Boolean algebra `Set W`. -/
theorem isPossibilityOp_possComplexOp (R : (Fin n → W) → W → Prop) :
    IsPossibilityOp (possComplexOp R) := by
  rw [isPossibilityOp_iff]
  refine ⟨fun X i hXi ↦ ?_, fun X i A B ↦ ?_⟩
  · ext w
    simp only [mem_possComplexOp_iff, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro x hx _
    have hxi : x i ∈ X i := hx i
    rw [hXi] at hxi
    exact hxi
  · have hunion : A ∪ B = ⋃ b : Bool, cond b A B := by
      ext w; simp [Bool.exists_bool, Or.comm]
    change possComplexOp R (Function.update X i (A ∪ B)) =
      possComplexOp R (Function.update X i A) ∪ possComplexOp R (Function.update X i B)
    rw [hunion, possComplexOp_update_iUnion]
    ext w; simp [Bool.exists_bool, Or.comm]

/-- The `n`-ary **sufficiency complex operator** $[[R]] : \mathcal{P}(W)^n \to \mathcal{P}(W)$
induced by an `(n + 1)`-ary relation `R : (Fin n → W) → W → Prop`, mapping a tuple `X` of subsets
of `W` to `{w | ∀ x, (∀ i, x i ∈ X i) → R x w}`. -/
def suffComplexOp (R : (Fin n → W) → W → Prop) (X : Fin n → Set W) : Set W :=
  {w : W | ∀ x : Fin n → W, (∀ i, x i ∈ X i) → R x w}

lemma suffComplexOp_def (R : (Fin n → W) → W → Prop) (X : Fin n → Set W) :
    suffComplexOp R X = {w : W | ∀ x : Fin n → W, (∀ i, x i ∈ X i) → R x w} := Eq.refl _

@[simp, grind =] theorem mem_suffComplexOp_iff {R : (Fin n → W) → W → Prop}
    {X : Fin n → Set W} {w : W} :
    w ∈ suffComplexOp R X ↔ ∀ x : Fin n → W, (∀ i, x i ∈ X i) → R x w := Iff.rfl

/-- Relational De Morgan duality expressing `suffComplexOp R` as the set complement of
`possComplexOp` for the negated relation `fun x w ↦ ¬ R x w`. -/
theorem suffComplexOp_eq_compl_possComplexOp_not (R : (Fin n → W) → W → Prop)
    (X : Fin n → Set W) :
    suffComplexOp R X = (possComplexOp (fun x w ↦ ¬ R x w) X)ᶜ := by
  ext w; simp [not_exists, not_and]

/-- Relational De Morgan duality expressing `possComplexOp R` as the set complement of
`suffComplexOp` for the negated relation `fun x w ↦ ¬ R x w`. -/
theorem possComplexOp_eq_compl_suffComplexOp_not (R : (Fin n → W) → W → Prop)
    (X : Fin n → Set W) :
    possComplexOp R X = (suffComplexOp (fun x w ↦ ¬ R x w) X)ᶜ := by
  ext w; simp

/-- For every `(n + 1)`-ary relation `R`, `BooleanAlgebra.suffComplexOp R` is a sufficiency
operator on the power-set Boolean algebra `Set W`. -/
theorem isSufficiencyOp_suffComplexOp (R : (Fin n → W) → W → Prop) :
    IsSufficiencyOp (suffComplexOp R) := by
  have heq : suffComplexOp R = fun X ↦ (possComplexOp (fun x w ↦ ¬ R x w) X)ᶜ :=
    funext (suffComplexOp_eq_compl_possComplexOp_not R)
  rw [heq, isSufficiencyOp_compl_iff]
  exact isPossibilityOp_possComplexOp (fun x w ↦ ¬ R x w)

/-- `BooleanAlgebra.suffComplexOp R` converts arbitrary indexed unions `⋃` in each coordinate into
indexed intersections `⋂`. -/
theorem suffComplexOp_update_iInter {ι : Type*} (R : (Fin n → W) → W → Prop)
    (X : Fin n → Set W) (i : Fin n) (S : ι → Set W) :
    suffComplexOp R (Function.update X i (⋃ k, S k)) =
      ⋂ k, suffComplexOp R (Function.update X i (S k)) := by
  rw [suffComplexOp_eq_compl_possComplexOp_not, possComplexOp_update_iUnion, Set.compl_iUnion]
  simp_rw [suffComplexOp_eq_compl_possComplexOp_not]

/-- Whenever every coordinate set `X i` is nonempty, the sufficiency complex set
`suffComplexOp R X` is contained in the possibility complex set `possComplexOp R X`. -/
theorem suffComplexOp_subset_possComplexOp {R : (Fin n → W) → W → Prop}
    {X : Fin n → Set W} (hX : ∀ i, (X i).Nonempty) :
    suffComplexOp R X ⊆ possComplexOp R X := by
  choose x₀ hx₀ using hX
  exact fun _ hw ↦ ⟨x₀, hx₀, hw x₀ hx₀⟩

end ComplexOperators

end BooleanAlgebra

/-! ### Canonical relations and Jónsson–Tarski / sufficiency representation -/

namespace StoneSpectrum

section CanonicalRepresentation

variable {A : Type*} [BooleanAlgebra A] {n : ℕ}

/-- The canonical `(n + 1)`-ary Jónsson–Tarski relation on `StoneSpectrum A` attached to an
`n`-ary operator `f : (Fin n → A) → A`, defined by
`possCanonicalRel f U V ↔ ∀ x, (∀ i, x i ∈ U i) → f x ∈ V`. -/
def possCanonicalRel (f : (Fin n → A) → A) (U : Fin n → StoneSpectrum A)
    (V : StoneSpectrum A) : Prop :=
  ∀ x : Fin n → A, (∀ i, x i ∈ U i) → f x ∈ V

lemma possCanonicalRel_def (f : (Fin n → A) → A) (U : Fin n → StoneSpectrum A)
    (V : StoneSpectrum A) :
    possCanonicalRel f U V = (∀ x : Fin n → A, (∀ i, x i ∈ U i) → f x ∈ V) := Eq.refl _

/-- Definitional characterization of `StoneSpectrum.possCanonicalRel`. -/
@[grind =] theorem possCanonicalRel_iff {f : (Fin n → A) → A}
    {U : Fin n → StoneSpectrum A} {V : StoneSpectrum A} :
    possCanonicalRel f U V ↔ ∀ x : Fin n → A, (∀ i, x i ∈ U i) → f x ∈ V := Iff.rfl

/-- The canonical `(n + 1)`-ary sufficiency relation on `StoneSpectrum A` attached to an `n`-ary
operator `g : (Fin n → A) → A`, defined by
`suffCanonicalRel g U V ↔ ∃ x, (∀ i, x i ∈ U i) ∧ g x ∈ V`. -/
def suffCanonicalRel (g : (Fin n → A) → A) (U : Fin n → StoneSpectrum A)
    (V : StoneSpectrum A) : Prop :=
  ∃ x : Fin n → A, (∀ i, x i ∈ U i) ∧ g x ∈ V

lemma suffCanonicalRel_def (g : (Fin n → A) → A) (U : Fin n → StoneSpectrum A)
    (V : StoneSpectrum A) :
    suffCanonicalRel g U V = (∃ x : Fin n → A, (∀ i, x i ∈ U i) ∧ g x ∈ V) := Eq.refl _

/-- Definitional characterization of `StoneSpectrum.suffCanonicalRel`. -/
@[grind =] theorem suffCanonicalRel_iff {g : (Fin n → A) → A}
    {U : Fin n → StoneSpectrum A} {V : StoneSpectrum A} :
    suffCanonicalRel g U V ↔ ∃ x : Fin n → A, (∀ i, x i ∈ U i) ∧ g x ∈ V := Iff.rfl

/-- The canonical sufficiency relation of `g` is the negation of the canonical possibility
relation of its outputwise complement `fun x ↦ (g x)ᶜ`. -/
theorem suffCanonicalRel_iff_not_possCanonicalRel_compl {g : (Fin n → A) → A}
    {U : Fin n → StoneSpectrum A} {V : StoneSpectrum A} :
    suffCanonicalRel g U V ↔ ¬ possCanonicalRel (fun x ↦ (g x)ᶜ) U V := by
  simp only [suffCanonicalRel_iff, possCanonicalRel_iff, compl_mem_iff]; push Not; rfl

/-- The canonical possibility relation of `f` is the negation of the canonical sufficiency
relation of its outputwise complement `fun x ↦ (f x)ᶜ`. -/
theorem possCanonicalRel_iff_not_suffCanonicalRel_compl {f : (Fin n → A) → A}
    {U : Fin n → StoneSpectrum A} {V : StoneSpectrum A} :
    possCanonicalRel f U V ↔ ¬ suffCanonicalRel (fun x ↦ (f x)ᶜ) U V := by
  simp only [possCanonicalRel_iff, suffCanonicalRel_iff, compl_mem_iff]; push Not; rfl

/-- Simultaneous ultrafilter extension lemma for possibility operators: if `F : Fin m →
Order.PFilter B` is a tuple of order filters such that `f y ∈ W` whenever `∀ i, y i ∈ F i`, then
each `F i` extends to an ultrafilter `U i : StoneSpectrum B` with `possCanonicalRel f U W`. -/
private theorem exists_stoneSpectrum_possCanonicalRel_of_pfilter
    {B : Type*} [BooleanAlgebra B] {m : ℕ} {f : (Fin m → B) → B}
    (hf : BooleanAlgebra.IsPossibilityOp f) (F : Fin m → Order.PFilter B) (W : StoneSpectrum B)
    (hFW : ∀ y : Fin m → B, (∀ i, y i ∈ F i) → f y ∈ W) :
    ∃ U : Fin m → StoneSpectrum B,
      (∀ i, F i ≤ (U i).toPFilter) ∧ possCanonicalRel f U W := by
  suffices hstep : ∀ k : ℕ, k ≤ m →
      ∃ U : (i : Fin m) → i.val < k → StoneSpectrum B,
        (∀ (i : Fin m) (hi : i.val < k), F i ≤ (U i hi).toPFilter) ∧
        (∀ y : Fin m → B,
          (∀ (i : Fin m) (hi : i.val < k), y i ∈ U i hi) →
          (∀ (i : Fin m), k ≤ i.val → y i ∈ F i) → f y ∈ W) by
    obtain ⟨U, hFU, hUW⟩ := hstep m le_rfl
    exact ⟨fun i ↦ U i i.isLt, fun i ↦ hFU i i.isLt,
      fun y hy ↦ hUW y (fun i _ ↦ hy i) (fun i hi ↦ absurd i.isLt (not_lt.mpr hi))⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i.val),
      fun i hi ↦ absurd hi (Nat.not_lt_zero i.val),
      fun y _ hyF ↦ hFW y (fun i ↦ hyF i (Nat.zero_le i.val))⟩
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    obtain ⟨U, hFU, hUW⟩ := ih (Nat.le_of_succ_le hk)
    let ik : Fin m := ⟨k, hk_lt⟩
    let Valid : (Fin m → B) → Prop := fun z ↦
      (∀ (i : Fin m) (hi : i.val < k), z i ∈ U i hi) ∧
      (∀ (i : Fin m), k + 1 ≤ i.val → z i ∈ F i)
    let I : Order.Ideal B :=
      { carrier := {b : B | ∃ z : Fin m → B, Valid z ∧ f (Function.update z ik b) ∉ W}
        lower' := fun {b₁ b₂} hb ⟨z, hz, hfz⟩ ↦
          ⟨z, hz, fun hmem ↦ hfz (W.mem_of_le (hf.mono_coord z ik hb) hmem)⟩
        nonempty' := ⟨⊥, fun _ ↦ ⊤,
          ⟨fun i hi ↦ (U i hi).top_mem, fun i _ ↦ (F i).top_mem⟩,
          by rw [hf.map_bot_at _ ik (Function.update_self ik ⊥ _)]; exact W.bot_notMem⟩
        directed' := fun b₁ ⟨z₁, hz₁, hfz₁⟩ b₂ ⟨z₂, hz₂, hfz₂⟩ ↦ by
          refine ⟨b₁ ⊔ b₂, ⟨z₁ ⊓ z₂,
            ⟨fun i hi ↦ (U i hi).inf_mem_iff.mpr ⟨hz₁.1 i hi, hz₂.1 i hi⟩,
              fun i hi ↦ (F i).inf_mem (hz₁.2 i hi) (hz₂.2 i hi)⟩, ?_⟩,
            le_sup_left, le_sup_right⟩
          rw [hf.map_update_sup, W.sup_mem_iff, not_or]
          refine ⟨fun h₁ ↦ hfz₁ (W.mem_of_le (hf.mono ?_) h₁),
            fun h₂ ↦ hfz₂ (W.mem_of_le (hf.mono ?_) h₂)⟩
          · intro j; by_cases hj : j = ik <;> simp [hj, inf_le_left]
          · intro j; by_cases hj : j = ik <;> simp [hj, inf_le_right] }
    have hdisj : Disjoint (F ik : Set B) (I : Set B) := by
      rw [Set.disjoint_left]
      rintro b hbF ⟨z, hz, hfz⟩
      apply hfz
      apply hUW (Function.update z ik b)
      · intro i hi
        have hne : i ≠ ik := fun h ↦ by subst h; exact Nat.lt_irrefl k hi
        simpa [hne] using hz.1 i hi
      · intro i hi
        by_cases hik : i = ik
        · subst hik; simpa using hbF
        · have hi' : k + 1 ≤ i.val := by
            have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            omega
          simpa [hik] using hz.2 i hi'
    obtain ⟨Pk, hPk, hFPk, hPkI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    let Uk : StoneSpectrum B := ⟨Pk, hPk⟩
    let U' : (i : Fin m) → i.val < k + 1 → StoneSpectrum B := fun i _ ↦
      if h : i.val < k then U i h else Uk
    refine ⟨U', fun i hi ↦ ?_, fun y hyU' hyF ↦ ?_⟩
    · dsimp only [U']
      split_ifs with h
      · exact hFU i h
      · have hik : i = ik := Fin.ext (show i.val = k by omega)
        subst hik; exact hFPk
    · have hyValid : Valid y :=
        ⟨fun i hi ↦ by simpa [U', hi] using hyU' i (Nat.lt_succ_of_lt hi), hyF⟩
      have hyik : y ik ∈ Uk := by
        simpa [U', ik, Nat.lt_irrefl k] using hyU' ik (Nat.lt_succ_self k)
      by_contra hfy
      exact Set.disjoint_left.mp hPkI hyik
        ⟨y, hyValid, by simpa [Function.update_eq_self] using hfy⟩

/-- **Jónsson–Tarski pointwise representation**: for an `n`-ary possibility operator `f` on a
Boolean algebra `A`, an ultrafilter `V : StoneSpectrum A` belongs to
`possComplexOp (possCanonicalRel f) (fun i ↦ basicSet (x i))` if and only if `f x ∈ V`. -/
theorem mem_possComplexOp_possCanonicalRel_iff {f : (Fin n → A) → A}
    (hf : BooleanAlgebra.IsPossibilityOp f) (x : Fin n → A) (V : StoneSpectrum A) :
    V ∈ BooleanAlgebra.possComplexOp (possCanonicalRel f) (fun i ↦ basicSet (x i)) ↔ f x ∈ V := by
  rw [BooleanAlgebra.mem_possComplexOp_iff]
  refine ⟨fun ⟨U, hU, hrel⟩ ↦ hrel x hU, fun hfx ↦ ?_⟩
  obtain ⟨U, hle, hrel⟩ := exists_stoneSpectrum_possCanonicalRel_of_pfilter hf
    (fun i ↦ Order.PFilter.principal (x i)) V
    (fun y hy ↦ V.mem_of_le (hf.mono fun i ↦ Order.PFilter.mem_principal.mp (hy i)) hfx)
  exact ⟨U, fun i ↦ hle i (Order.PFilter.mem_principal.mpr le_rfl), hrel⟩

/-- **Jónsson–Tarski representation theorem**: `basicSet` intertwines every `n`-ary possibility
operator `f` on `A` with `BooleanAlgebra.possComplexOp (possCanonicalRel f)`. -/
theorem basicSet_apply_of_isPossibilityOp {f : (Fin n → A) → A}
    (hf : BooleanAlgebra.IsPossibilityOp f) (x : Fin n → A) :
    basicSet (f x) =
      BooleanAlgebra.possComplexOp (possCanonicalRel f) (fun i ↦ basicSet (x i)) :=
  Set.ext fun V ↦ (mem_possComplexOp_possCanonicalRel_iff hf x V).symm

/-- **Jónsson–Tarski power-set embedding theorem**: `StoneSpectrum.setEmbedding A` intertwines
every `n`-ary possibility operator `f` with
`BooleanAlgebra.possComplexOp (possCanonicalRel f)`. -/
theorem setEmbedding_apply_of_isPossibilityOp {f : (Fin n → A) → A}
    (hf : BooleanAlgebra.IsPossibilityOp f) (x : Fin n → A) :
    setEmbedding A (f x) =
      BooleanAlgebra.possComplexOp (possCanonicalRel f) (setEmbedding A ∘ x) :=
  basicSet_apply_of_isPossibilityOp hf x

/-- **Pointwise Stone representation for sufficiency operators**: for an `n`-ary sufficiency
operator `g` on `A`, an ultrafilter `V : StoneSpectrum A` belongs to
`suffComplexOp (suffCanonicalRel g) (fun i ↦ basicSet (x i))` if and only if `g x ∈ V`. -/
theorem mem_suffComplexOp_suffCanonicalRel_iff {g : (Fin n → A) → A}
    (hg : BooleanAlgebra.IsSufficiencyOp g) (x : Fin n → A) (V : StoneSpectrum A) :
    V ∈ BooleanAlgebra.suffComplexOp (suffCanonicalRel g) (fun i ↦ basicSet (x i)) ↔ g x ∈ V := by
  rw [BooleanAlgebra.suffComplexOp_eq_compl_possComplexOp_not, Set.mem_compl_iff]
  have hrel : (fun U W ↦ ¬ suffCanonicalRel g U W) = possCanonicalRel (fun y ↦ (g y)ᶜ) := by
    ext U W; simp [suffCanonicalRel_iff_not_possCanonicalRel_compl]
  have hf : BooleanAlgebra.IsPossibilityOp (fun y ↦ (g y)ᶜ) :=
    BooleanAlgebra.isPossibilityOp_compl_iff.mpr hg
  rw [hrel, mem_possComplexOp_possCanonicalRel_iff hf, compl_mem_iff, not_not]

/-- **Stone representation theorem for sufficiency operators**: `basicSet` intertwines every
`n`-ary sufficiency operator `g` on `A` with
`BooleanAlgebra.suffComplexOp (suffCanonicalRel g)`. -/
theorem basicSet_apply_of_isSufficiencyOp {g : (Fin n → A) → A}
    (hg : BooleanAlgebra.IsSufficiencyOp g) (x : Fin n → A) :
    basicSet (g x) =
      BooleanAlgebra.suffComplexOp (suffCanonicalRel g) (fun i ↦ basicSet (x i)) :=
  Set.ext fun V ↦ (mem_suffComplexOp_suffCanonicalRel_iff hg x V).symm

/-- **Power-set embedding theorem for sufficiency operators**: `StoneSpectrum.setEmbedding A`
intertwines every `n`-ary sufficiency operator `g` with
`BooleanAlgebra.suffComplexOp (suffCanonicalRel g)`. -/
theorem setEmbedding_apply_of_isSufficiencyOp {g : (Fin n → A) → A}
    (hg : BooleanAlgebra.IsSufficiencyOp g) (x : Fin n → A) :
    setEmbedding A (g x) =
      BooleanAlgebra.suffComplexOp (suffCanonicalRel g) (setEmbedding A ∘ x) :=
  basicSet_apply_of_isSufficiencyOp hg x

end CanonicalRepresentation

/-! ### Atomic, principal, and non-atomic ultrafilters and frame embeddings -/

section AtomicAndPrincipal

/-- The principal ultrafilter `Order.PFilter.principal a` in `StoneSpectrum B` generated by an
atom `a` of a Boolean algebra `B`. -/
def ofAtom {B : Type*} [BooleanAlgebra B] (a : B) (ha : IsAtom a) : StoneSpectrum B :=
  ⟨Order.PFilter.principal a, BooleanAlgebra.isAtom_iff_isPrime_principal.mp ha⟩

lemma toPFilter_ofAtom {B : Type*} [BooleanAlgebra B] (a : B) (ha : IsAtom a) :
    (ofAtom a ha).toPFilter = Order.PFilter.principal a := Eq.refl _

@[simp, grind =] theorem mem_ofAtom_iff {B : Type*} [BooleanAlgebra B] {a x : B}
    {ha : IsAtom a} : x ∈ ofAtom a ha ↔ a ≤ x := Order.PFilter.mem_principal

/-- `StoneSpectrum.ofAtom` is injective in its underlying atom argument. -/
theorem ofAtom_injective {B : Type*} [BooleanAlgebra B] {a₁ a₂ : B}
    {ha₁ : IsAtom a₁} {ha₂ : IsAtom a₂} (h : ofAtom a₁ ha₁ = ofAtom a₂ ha₂) : a₁ = a₂ :=
  le_antisymm
    (by rw [← mem_ofAtom_iff (ha := ha₁), h, mem_ofAtom_iff])
    (by rw [← mem_ofAtom_iff (ha := ha₂), ← h, mem_ofAtom_iff])

@[simp, grind =] theorem ofAtom_eq_iff {B : Type*} [BooleanAlgebra B] {a₁ a₂ : B}
    {ha₁ : IsAtom a₁} {ha₂ : IsAtom a₂} :
    ofAtom a₁ ha₁ = ofAtom a₂ ha₂ ↔ a₁ = a₂ :=
  ⟨ofAtom_injective, fun h ↦ by subst h; rfl⟩

/-- Every ultrafilter on a finite Boolean algebra `B` is the principal ultrafilter `ofAtom a ha`
of a unique atom `a : B`. -/
theorem exists_eq_ofAtom_of_finite {B : Type*} [BooleanAlgebra B] [Finite B]
    (U : StoneSpectrum B) : ∃ (a : B) (ha : IsAtom a), U = ofAtom a ha := by
  have htop : (BooleanAlgebra.atomsBelow (⊤ : B)).sup Subtype.val ∈ U := by
    rw [BooleanAlgebra.sup_atomsBelow]; exact U.top_mem
  obtain ⟨a, _, haU⟩ := finsetSup_mem_iff.mp htop
  refine ⟨a.val, a.property, StoneSpectrum.ext ?_⟩
  exact (Order.PFilter.eq_of_le_of_isPrime (ofAtom a.val a.property).isPrime U.isPrime.isProper
    fun x hx ↦ U.mem_of_le (mem_ofAtom_iff.mp hx) haU).symm

/-- Every infinite Boolean algebra `B` admits a non-atomic ultrafilter `U : StoneSpectrum B`
containing no atom of `B`. -/
theorem exists_not_isAtom_mem_of_infinite {B : Type*} [BooleanAlgebra B] [Infinite B] :
    ∃ U : StoneSpectrum B, ∀ a : B, IsAtom a → a ∉ U := by
  classical
  let I : Order.Ideal B :=
    { carrier := {x : B | ∃ s : Finset {a : B // IsAtom a}, x ≤ s.sup Subtype.val}
      lower' := fun {x y} hxy ⟨s, hs⟩ ↦ ⟨s, hxy.trans hs⟩
      nonempty' := ⟨⊥, ∅, le_rfl⟩
      directed' := fun x₁ ⟨s₁, hs₁⟩ x₂ ⟨s₂, hs₂⟩ ↦
        ⟨x₁ ⊔ x₂, ⟨s₁ ∪ s₂, (sup_le_sup hs₁ hs₂).trans Finset.sup_union.symm.le⟩,
          le_sup_left, le_sup_right⟩ }
  have htop_notMem : (⊤ : B) ∉ I := by
    rintro ⟨s, htop⟩
    have hsup : s.sup Subtype.val = ⊤ := top_le_iff.mp htop
    let g : B → (s → Bool) := fun x a ↦ decide (a.val.val ≤ x)
    have hginj : Function.Injective g := fun x y hxy ↦ by
      have hterm : ∀ a ∈ s, x ⊓ a.val = y ⊓ a.val := fun a has ↦ by
        have hiff : a.val ≤ x ↔ a.val ≤ y := by simpa [g] using congrFun hxy ⟨a, has⟩
        by_cases hax : a.val ≤ x
        · rw [inf_eq_right.mpr hax, inf_eq_right.mpr (hiff.mp hax)]
        · have hdx := ((BooleanAlgebra.isAtom_iff_le_or_disjoint.mp a.property).2 x).resolve_left
            hax
          have hdy :=
            ((BooleanAlgebra.isAtom_iff_le_or_disjoint.mp a.property).2 y).resolve_left
                (mt hiff.mpr hax)
          rw [hdx.symm.eq_bot, hdy.symm.eq_bot]
      calc
        x = x ⊓ s.sup Subtype.val := by rw [hsup, inf_top_eq]
        _ = s.sup (fun a ↦ x ⊓ a.val) := Finset.sup_inf_distrib_left ..
        _ = s.sup (fun a ↦ y ⊓ a.val) := Finset.sup_congr rfl hterm
        _ = y ⊓ s.sup Subtype.val := (Finset.sup_inf_distrib_left ..).symm
        _ = y := by rw [hsup, inf_top_eq]
    have _ : Finite B := Finite.of_injective g hginj
    exact not_finite B
  have hdisj : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (I : Set B) :=
    Set.disjoint_left.mpr fun _ hx hxI ↦
      htop_notMem (top_le_iff.mp (Order.PFilter.mem_principal.mp hx) ▸ hxI)
  obtain ⟨P, hP, -, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨⟨P, hP⟩, fun a ha haP ↦ Set.disjoint_left.mp hPI haP ⟨{⟨a, ha⟩}, by simp⟩⟩

/-- The principal ultrafilter `{s : Set W | w ∈ s}` in `StoneSpectrum (Set W)` concentrated at a
point `w : W`. -/
def principalPoint {W : Type*} (w : W) : StoneSpectrum (Set W) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {s : Set W | w ∈ s}) ⟨Set.univ, trivial⟩
      (fun s hs t ht ↦ ⟨s ∩ t, ⟨hs, ht⟩, Set.inter_subset_left, Set.inter_subset_right⟩)
      (fun hst hs ↦ hst hs)
  isPrime := ⟨⟨fun _ _ hst ht hs ↦ ht (hst hs), ⟨∅, id⟩,
    fun s hs t ht ↦ ⟨s ∪ t, fun hst ↦ hst.elim hs ht,
      Set.subset_union_left, Set.subset_union_right⟩⟩⟩

lemma principalPoint_def {W : Type*} (w : W) :
    ((principalPoint w : StoneSpectrum (Set W)) : Set (Set W)) = {s | w ∈ s} := Eq.refl _

@[simp, grind =] theorem mem_principalPoint_iff {W : Type*} {w : W} {s : Set W} :
    s ∈ principalPoint w ↔ w ∈ s := Iff.rfl

/-- `StoneSpectrum.principalPoint` is injective on every type `W`. -/
theorem principalPoint_injective (W : Type*) : Function.Injective (principalPoint (W := W)) :=
  fun w₁ w₂ h ↦ by
    have hmem : w₁ ∈ ({w₂} : Set W) := by
      rw [← mem_principalPoint_iff, h, mem_principalPoint_iff]; rfl
    exact hmem

@[simp, grind =] theorem principalPoint_eq_iff {W : Type*} {w₁ w₂ : W} :
    principalPoint w₁ = principalPoint w₂ ↔ w₁ = w₂ :=
  ⟨fun h ↦ principalPoint_injective W h, fun h ↦ h ▸ rfl⟩

/-- On a finite set `W`, every point of `StoneSpectrum (Set W)` is a principal ultrafilter
`principalPoint w`. -/
theorem exists_eq_principalPoint_of_finite {W : Type*} [Finite W] (U : StoneSpectrum (Set W)) :
    ∃ w : W, U = principalPoint w := by
  obtain ⟨s, hs, rfl⟩ := exists_eq_ofAtom_of_finite U
  obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp hs.ne_bot
  have hsing : ({w} : Set W) = s :=
    (hs.le_iff.mp (Set.singleton_subset_iff.mpr hw)).resolve_left
      (Set.singleton_nonempty w).ne_empty
  refine ⟨w, SetLike.ext fun t ↦ ?_⟩
  rw [mem_ofAtom_iff, ← hsing, Set.singleton_subset_iff, mem_principalPoint_iff]

/-- Explicit equivalence between `StoneSpectrum (Set W)` and `Ultrafilter W` preserving set
membership in both directions. -/
noncomputable def equivUltrafilter (W : Type*) : StoneSpectrum (Set W) ≃ Ultrafilter W where
  toFun U := Ultrafilter.ofComplNotMemIff
    { sets := (U : Set (Set W))
      univ_sets := U.top_mem
      sets_of_superset := fun hs hst ↦ U.mem_of_le hst hs
      inter_sets := fun hs ht ↦ U.inf_mem_iff.mpr ⟨hs, ht⟩ }
    (fun s ↦ by change sᶜ ∉ U ↔ s ∈ U; rw [compl_mem_iff, not_not])
  invFun F :=
    { toPFilter := Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := (F : Filter W).sets) ⟨Set.univ, Filter.univ_mem⟩
          (fun s hs t ht ↦
            ⟨s ∩ t, Filter.inter_mem hs ht, Set.inter_subset_left, Set.inter_subset_right⟩)
          (fun hst hs ↦ Filter.mem_of_superset hs hst)
      isPrime := Order.PFilter.IsUltrafilter.isPrime
        ⟨Order.PFilter.isProper_iff_bot_notMem.mpr (F : Filter W).empty_notMem,
          fun s ↦ F.mem_or_compl_mem s⟩ }
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := Ultrafilter.ext fun _ ↦ Iff.rfl

@[simp, grind =] theorem mem_equivUltrafilter_iff {W : Type*} {U : StoneSpectrum (Set W)}
    {s : Set W} : s ∈ equivUltrafilter W U ↔ s ∈ U := Iff.rfl

@[simp, grind =] theorem mem_equivUltrafilter_symm_iff {W : Type*} {F : Ultrafilter W}
    {s : Set W} : s ∈ (equivUltrafilter W).symm F ↔ s ∈ F := Iff.rfl

@[simp, grind =] theorem equivUltrafilter_principalPoint {W : Type*} (w : W) :
    equivUltrafilter W (principalPoint w) = pure w := Ultrafilter.ext fun _ ↦ Iff.rfl

@[simp, grind =] theorem equivUltrafilter_symm_pure {W : Type*} (w : W) :
    (equivUltrafilter W).symm (pure w) = principalPoint w := SetLike.ext fun _ ↦ Iff.rfl

/-- **Principal frame embedding for possibility complex operators**: `principalPoint` embeds any
relational frame `(W, R)` faithfully into the canonical frame of `Set W` equipped with
`BooleanAlgebra.possComplexOp R`. -/
@[simp] theorem possCanonicalRel_possComplexOp_principalPoint_iff {W : Type*} {n : ℕ}
    (R : (Fin n → W) → W → Prop) (x : Fin n → W) (w : W) :
    possCanonicalRel (BooleanAlgebra.possComplexOp R)
        (fun i ↦ principalPoint (x i)) (principalPoint w) ↔ R x w := by
  rw [possCanonicalRel_iff]
  refine ⟨fun h ↦ ?_, fun hr X hX ↦ ⟨x, hX, hr⟩⟩
  obtain ⟨y, hy, hry⟩ := h (fun i ↦ ({x i} : Set W)) (fun _ ↦ rfl)
  exact (funext fun i ↦ hy i) ▸ hry

/-- **Principal frame embedding for sufficiency complex operators**: `principalPoint` embeds any
relational frame `(W, R)` faithfully into the canonical sufficiency frame of `Set W` equipped with
`BooleanAlgebra.suffComplexOp R`. -/
@[simp] theorem suffCanonicalRel_suffComplexOp_principalPoint_iff {W : Type*} {n : ℕ}
    (R : (Fin n → W) → W → Prop) (x : Fin n → W) (w : W) :
    suffCanonicalRel (BooleanAlgebra.suffComplexOp R)
        (fun i ↦ principalPoint (x i)) (principalPoint w) ↔ R x w := by
  rw [suffCanonicalRel_iff]
  refine ⟨fun ⟨X, hX, hw⟩ ↦ hw x hX, fun hr ↦ ⟨fun i ↦ ({x i} : Set W), fun _ ↦ rfl, ?_⟩⟩
  intro y hy
  exact (funext fun i ↦ hy i) ▸ hr

end AtomicAndPrincipal

/-! ### Bounded morphism and generated subframe duality for operator homomorphisms -/

section HomomorphismDuality

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B] {n : ℕ}

/-- Pushforward order filter on `B` generated by `φ '' P` for `P : Order.PFilter A`. -/
private def pushPFilter (φ : BoundedLatticeHom A B) (P : Order.PFilter A) : Order.PFilter B :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {b : B | ∃ a ∈ P, φ a ≤ b})
      ⟨⊤, ⊤, P.top_mem, le_top⟩
      (fun b₁ ⟨a₁, ha₁, hb₁⟩ b₂ ⟨a₂, ha₂, hb₂⟩ ↦
        ⟨b₁ ⊓ b₂, ⟨a₁ ⊓ a₂, P.inf_mem ha₁ ha₂,
          (map_inf φ a₁ a₂).le.trans (inf_le_inf hb₁ hb₂)⟩, inf_le_left, inf_le_right⟩)
      (fun h ⟨a, ha, hb₁⟩ ↦ ⟨a, ha, hb₁.trans h⟩)

/-- **Bounded morphism forth condition**: for any bounded lattice homomorphism `φ : A → B`
intertwining `n`-ary operators `fA` and `fB`, `StoneSpectrum.comap φ` preserves
`possCanonicalRel`. -/
theorem possCanonicalRel_comap_forth {fA : (Fin n → A) → A} {fB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (fA x) = fB (φ ∘ x))
    {U : Fin n → StoneSpectrum B} {V : StoneSpectrum B}
    (h : possCanonicalRel fB U V) :
    possCanonicalRel fA (fun i ↦ comap φ (U i)) (comap φ V) := by
  intro x hx; rw [mem_comap, hcomm]; exact h (φ ∘ x) hx

/-- **Bounded morphism back condition**: for any bounded lattice homomorphism `φ : A → B`
intertwining an `n`-ary operator `fA` on `A` with a possibility operator `fB` on `B`, whenever
`possCanonicalRel fA U₀ (comap φ W)` holds in `StoneSpectrum A`, there exists a tuple
`U : Fin n → StoneSpectrum B` lifting `U₀` along `comap φ` such that `possCanonicalRel fB U W`. -/
theorem possCanonicalRel_comap_back {fA : (Fin n → A) → A} {fB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (fA x) = fB (φ ∘ x))
    (hfB : BooleanAlgebra.IsPossibilityOp fB)
    {U₀ : Fin n → StoneSpectrum A} {W : StoneSpectrum B}
    (h : possCanonicalRel fA U₀ (comap φ W)) :
    ∃ U : Fin n → StoneSpectrum B,
      (∀ i, comap φ (U i) = U₀ i) ∧ possCanonicalRel fB U W := by
  obtain ⟨U, hle, hrel⟩ := exists_stoneSpectrum_possCanonicalRel_of_pfilter hfB
    (fun i ↦ pushPFilter φ (U₀ i).toPFilter) W <| fun y hy ↦ by
      choose a haU₀ hay using hy
      exact W.mem_of_le (hfB.mono hay) (hcomm a ▸ mem_comap.mp (h a haU₀))
  refine ⟨U, fun i ↦ StoneSpectrum.ext ?_, hrel⟩
  exact (Order.PFilter.eq_of_le_of_isPrime (U₀ i).isPrime (comap φ (U i)).isPrime.isProper
    fun a ha ↦ mem_comap.mpr (hle i ⟨a, ha, le_rfl⟩)).symm

/-- **Surjective bounded morphism duality for injective operator homomorphisms**: an injective
bounded lattice homomorphism `φ : A → B` intertwining `fA` with a possibility operator `fB`
induces a surjective spectral map `comap φ` satisfying both bounded-morphism laws. -/
theorem surjective_comap_and_possCanonicalRel_of_injective
    {fA : (Fin n → A) → A} {fB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (fA x) = fB (φ ∘ x))
    (hfB : BooleanAlgebra.IsPossibilityOp fB) (hinj : Function.Injective φ) :
    Function.Surjective (comap φ) ∧
      (∀ {U : Fin n → StoneSpectrum B} {V : StoneSpectrum B},
        possCanonicalRel fB U V →
          possCanonicalRel fA (fun i ↦ comap φ (U i)) (comap φ V)) ∧
      (∀ {U₀ : Fin n → StoneSpectrum A} {W : StoneSpectrum B},
        possCanonicalRel fA U₀ (comap φ W) →
          ∃ U : Fin n → StoneSpectrum B,
            (∀ i, comap φ (U i) = U₀ i) ∧ possCanonicalRel fB U W) :=
  ⟨(surjective_comap_iff_injective φ).mpr hinj,
    fun h ↦ possCanonicalRel_comap_forth φ hcomm h,
    fun h ↦ possCanonicalRel_comap_back φ hcomm hfB h⟩

/-- **Generated subframe relation reflection**: if `φ : A → B` is a surjective bounded lattice
homomorphism intertwining `fA` and `fB`, then `comap φ` both preserves and reflects
`possCanonicalRel`. -/
theorem possCanonicalRel_comap_iff_of_surjective {fA : (Fin n → A) → A} {fB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (fA x) = fB (φ ∘ x))
    (hsurj : Function.Surjective φ)
    {U : Fin n → StoneSpectrum B} {V : StoneSpectrum B} :
    possCanonicalRel fA (fun i ↦ comap φ (U i)) (comap φ V) ↔ possCanonicalRel fB U V := by
  refine ⟨fun h y hy ↦ ?_, possCanonicalRel_comap_forth φ hcomm⟩
  choose x hx using fun i ↦ hsurj (y i)
  have hcomp : φ ∘ x = y := funext hx
  have hfx : φ (fA x) ∈ V := h x (fun i ↦ by rw [mem_comap, hx]; exact hy i)
  rwa [hcomm, hcomp] at hfx

/-- Coordinate preimage lifting for `possCanonicalRel`: if `possCanonicalRel fA U (comap φ V)`
holds for a possibility operator `fB`, every coordinate `U i` lies in the range of `comap φ`. -/
theorem exists_comap_eq_of_possCanonicalRel {fA : (Fin n → A) → A} {fB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (fA x) = fB (φ ∘ x))
    (hfB : BooleanAlgebra.IsPossibilityOp fB)
    {U : Fin n → StoneSpectrum A} {V : StoneSpectrum B}
    (h : possCanonicalRel fA U (comap φ V)) (i : Fin n) :
    ∃ U' : StoneSpectrum B, comap φ U' = U i := by
  obtain ⟨U', hU', -⟩ := possCanonicalRel_comap_back φ hcomm hfB h
  exact ⟨U' i, hU' i⟩

/-- **Generated subframe coordinate closure**: for a surjective bounded lattice homomorphism
`φ : A → B` intertwining `fA` with a possibility operator `fB`, whenever
`possCanonicalRel fA U (comap φ V)` holds, each coordinate `U i` is the pullback `comap φ U'` of
the constructive image ultrafilter `φ '' (U i)`. -/
theorem exists_comap_eq_of_possCanonicalRel_of_surjective
    {fA : (Fin n → A) → A} {fB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (fA x) = fB (φ ∘ x))
    (hfB : BooleanAlgebra.IsPossibilityOp fB) (hsurj : Function.Surjective φ)
    {U : Fin n → StoneSpectrum A} {V : StoneSpectrum B}
    (h : possCanonicalRel fA U (comap φ V)) (i : Fin n) :
    ∃ U' : StoneSpectrum B, comap φ U' = U i := by
  have hne_bot : ∀ a ∈ U i, φ a ≠ ⊥ := fun a ha hbot ↦ by
    let x : Fin n → A := Function.update (fun _ ↦ ⊤) i a
    have hxU : ∀ j, x j ∈ U j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [x] using ha
      · simp [x, hj]
    have hfx : fB (φ ∘ x) ∈ V := hcomm x ▸ mem_comap.mp (h x hxU)
    exact V.bot_notMem (hfB.map_bot_at (φ ∘ x) i (by simp [x, hbot]) ▸ hfx)
  let F : Order.PFilter B := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := φ '' (U i : Set A))
      ⟨⊤, ⊤, (U i).top_mem, map_top φ⟩
      (fun _ ⟨a₁, ha₁, hb₁⟩ _ ⟨a₂, ha₂, hb₂⟩ ↦
        ⟨φ (a₁ ⊓ a₂), ⟨a₁ ⊓ a₂, (U i).inf_mem_iff.mpr ⟨ha₁, ha₂⟩, rfl⟩,
          hb₁ ▸ OrderHomClass.mono φ inf_le_left, hb₂ ▸ OrderHomClass.mono φ inf_le_right⟩)
      (fun {b₁ b₂} hle ⟨a₁, ha₁, hb₁⟩ ↦ by
        obtain ⟨c, rfl⟩ := hsurj b₂
        exact ⟨a₁ ⊔ c, (U i).mem_of_le le_sup_left ha₁,
          by rw [map_sup, hb₁, sup_eq_right.mpr hle]⟩)
  have hFprime : F.IsPrime := by
    refine Order.PFilter.IsUltrafilter.isPrime
      ⟨Order.PFilter.isProper_iff_bot_notMem.mpr fun ⟨a, ha, hbot⟩ ↦ hne_bot a ha hbot,
        fun b ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hsurj b
    exact ((U i).mem_or_compl_mem c).imp (fun hc ↦ ⟨c, hc, rfl⟩)
      (fun hcc ↦ ⟨cᶜ, hcc, map_compl φ c⟩)
  let U' : StoneSpectrum B := ⟨F, hFprime⟩
  exact ⟨U', StoneSpectrum.ext ((Order.PFilter.eq_of_le_of_isPrime (U i).isPrime
    (comap φ U').isPrime.isProper fun a ha ↦ mem_comap.mpr ⟨a, ha, rfl⟩).symm)⟩

/-- **Unique generated subframe coordinate lifting**: when `φ : A → B` is surjective and
intertwines `fA` with a possibility operator `fB`, each coordinate `U i` in
`possCanonicalRel fA U (comap φ V)` has a unique preimage under `comap φ`. -/
theorem existsUnique_comap_eq_of_possCanonicalRel_of_surjective
    {fA : (Fin n → A) → A} {fB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (fA x) = fB (φ ∘ x))
    (hfB : BooleanAlgebra.IsPossibilityOp fB) (hsurj : Function.Surjective φ)
    {U : Fin n → StoneSpectrum A} {V : StoneSpectrum B}
    (h : possCanonicalRel fA U (comap φ V)) (i : Fin n) :
    ∃! U' : StoneSpectrum B, comap φ U' = U i := by
  obtain ⟨U', hU'⟩ := exists_comap_eq_of_possCanonicalRel_of_surjective φ hcomm hfB hsurj h i
  exact ⟨U', hU', fun W hW ↦ (injective_comap_iff_surjective φ).mpr hsurj (hW.trans hU'.symm)⟩

/-- **Co-bounded forth condition for sufficiency operators**: any bounded lattice homomorphism
`φ : A → B` intertwining `gA` and `gB` reflects `suffCanonicalRel` along `comap φ`. -/
theorem suffCanonicalRel_comap_forth {gA : (Fin n → A) → A} {gB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (gA x) = gB (φ ∘ x))
    {U : Fin n → StoneSpectrum B} {V : StoneSpectrum B}
    (h : suffCanonicalRel gA (fun i ↦ comap φ (U i)) (comap φ V)) :
    suffCanonicalRel gB U V := by
  obtain ⟨x, hx, hgx⟩ := h
  exact ⟨φ ∘ x, hx, hcomm x ▸ mem_comap.mp hgx⟩

/-- **Generated subframe relation preservation and reflection for sufficiency operators**: if
`φ : A → B` is a surjective bounded lattice homomorphism intertwining `gA` and `gB`, then
`comap φ` preserves and reflects `suffCanonicalRel`. -/
theorem suffCanonicalRel_comap_iff_of_surjective {gA : (Fin n → A) → A} {gB : (Fin n → B) → B}
    (φ : BoundedLatticeHom A B) (hcomm : ∀ x, φ (gA x) = gB (φ ∘ x))
    (hsurj : Function.Surjective φ)
    {U : Fin n → StoneSpectrum B} {V : StoneSpectrum B} :
    suffCanonicalRel gA (fun i ↦ comap φ (U i)) (comap φ V) ↔ suffCanonicalRel gB U V := by
  refine ⟨suffCanonicalRel_comap_forth φ hcomm, fun ⟨y, hy, hgy⟩ ↦ ?_⟩
  choose x hx using fun i ↦ hsurj (y i)
  have hcomp : φ ∘ x = y := funext hx
  exact ⟨x, fun i ↦ by rw [mem_comap, hx]; exact hy i,
    by rw [mem_comap, hcomm, hcomp]; exact hgy⟩

end HomomorphismDuality

end StoneSpectrum

/-! ### Non-vacuity and sharpness witnesses -/

namespace BooleanAlgebra

/-- Concrete binary relational witness on `Set (Fin 2)` demonstrating that `possComplexOp R` is a
nontrivial possibility operator that is not a sufficiency operator, and that the coordinate
nonemptiness hypothesis in `suffComplexOp_subset_possComplexOp` cannot be omitted. -/
theorem exists_binary_possComplexOp_not_isSufficiencyOp_fin_two :
    ∃ R : (Fin 2 → Fin 2) → Fin 2 → Prop,
      IsPossibilityOp (possComplexOp R) ∧
      ¬ IsSufficiencyOp (possComplexOp R) ∧
      (∃ X : Fin 2 → Set (Fin 2),
        (possComplexOp R X).Nonempty ∧ possComplexOp R X ≠ Set.univ) ∧
      (∃ X : Fin 2 → Set (Fin 2), ¬ (suffComplexOp R X ⊆ possComplexOp R X)) := by
  let R : (Fin 2 → Fin 2) → Fin 2 → Prop := fun x w ↦ x 0 = w ∧ x 1 ≠ w
  refine ⟨R, isPossibilityOp_possComplexOp R, ?_, ?_, ?_⟩
  · intro hsuff
    have htop := hsuff.map_bot_at (fun _ ↦ (∅ : Set (Fin 2))) 0 rfl
    have hbot := (isPossibilityOp_possComplexOp R).map_bot_at (fun _ ↦ (∅ : Set (Fin 2))) 0 rfl
    have heq : (∅ : Set (Fin 2)) = Set.univ := hbot.symm.trans htop
    have hmem : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := heq.symm ▸ trivial
    exact hmem
  · let X : Fin 2 → Set (Fin 2) := ![{0}, {1}]
    refine ⟨X, ⟨0, ![0, 1], fun i ↦ by fin_cases i <;> simp [X], rfl, by decide⟩, fun huniv ↦ ?_⟩
    obtain ⟨x, hx, hx0, -⟩ := (huniv ▸ trivial : (1 : Fin 2) ∈ possComplexOp R X)
    exact absurd ((hx 0 : x 0 = 0).symm.trans hx0) (by decide)
  · refine ⟨fun _ ↦ ∅, fun hsub ↦ ?_⟩
    obtain ⟨x, hx, -⟩ := hsub (fun x hx ↦ (hx 0).elim : (0 : Fin 2) ∈ suffComplexOp R (fun _ ↦ ∅))
    exact hx 0

end BooleanAlgebra

namespace StoneSpectrum

/-- Concrete finite-versus-infinite principal-ultrafilter dichotomy: every point of
`StoneSpectrum (Set (Fin 2))` is a distinct principal ultrafilter `principalPoint w`, whereas
`StoneSpectrum (Set ℕ)` admits a free ultrafilter distinct from `principalPoint n` for all
`n : ℕ`. -/
theorem principalPoint_dichotomy_fin_two_vs_nat :
    ((∀ U : StoneSpectrum (Set (Fin 2)), ∃ w : Fin 2, U = principalPoint w) ∧
      principalPoint (0 : Fin 2) ≠ principalPoint (1 : Fin 2)) ∧
    (∃ U : StoneSpectrum (Set ℕ), ∀ n : ℕ, U ≠ principalPoint n) := by
  refine ⟨⟨exists_eq_principalPoint_of_finite, by simp⟩, ?_⟩
  have _ : Infinite (Set ℕ) :=
    Infinite.of_injective (fun n : ℕ ↦ ({n} : Set ℕ)) Set.singleton_injective
  obtain ⟨U, hU⟩ := exists_not_isAtom_mem_of_infinite (B := Set ℕ)
  refine ⟨U, fun n hn ↦ ?_⟩
  exact hU {n} (Set.isAtom_singleton n) (hn ▸ mem_principalPoint_iff.mpr rfl)

end StoneSpectrum
