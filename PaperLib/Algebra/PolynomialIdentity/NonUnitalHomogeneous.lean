module

public import PaperLib.Algebra.NonAssoc.SpecialUniversalEnvelope
public import PaperLib.Algebra.PolynomialIdentity.NonUnital

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Multihomogeneous Decomposition and Non-Unital $T$-Ideal Reciprocity

This module develops variable degrees, multihomogeneous decompositions, finite-dimensionality of
multihomogeneous components, infinite-field multihomogeneity of non-unital polynomial identities
(Giambruno–Zaicev Theorem 1.3.2), and non-unital quotient reciprocity for `NonUnitalFreeAlgebra`:

1. **Free-semigroup variable degrees and multidegrees (`FreeSemigroup.varDegree`,
   `FreeSemigroup.wordMultidegree`)**: letter-occurrence counts, additivity under word
   concatenation, and finiteness of `{w : FreeSemigroup X // w.wordMultidegree = d}`.
2. **Homogeneous and multihomogeneous parts (`NonUnitalFreeAlgebra.varDegreePart`,
   `NonUnitalFreeAlgebra.multidegreePart`, `NonUnitalFreeAlgebra.multidegreeSubmodule`)**:
   linear projection onto fixed variable degree or multidegree, finite support decomposition
   `sum_multidegreePart_support`, and `[Module.Finite R]` for `multidegreeSubmodule R X d`.
3. **Non-unital $T$-ideal reciprocity and infinite-field multihomogeneity**:
   `NonUnitalFreeAlgebra.IsTIdeal`, `NonUnitalAlgebra.ordinaryTwoSidedIdeal`,
   `NonUnitalAlgebra.ordinaryTIdeal_quotient_eq`, `NonUnitalAlgebra.isPI_iff_ordinaryTIdeal_ne_bot`,
   `NonUnitalAlgebra.SatisfiesPoly.multidegreePart_of_infinite`, and a `ZMod 2` finite-field
   counterexample (`NonUnitalAlgebra.not_satisfiesPoly_multidegreePart_zmod_two`).

## Main declarations

- `FreeSemigroup.varDegree`, `FreeSemigroup.wordMultidegree`,
  `FreeSemigroup.finite_wordMultidegree_eq`.
- `NonUnitalFreeAlgebra.varDegreePart`, `NonUnitalFreeAlgebra.multidegreePart`,
  `NonUnitalFreeAlgebra.sum_multidegreePart_support`,
  `NonUnitalFreeAlgebra.multidegreeSubmodule`,
  `NonUnitalFreeAlgebra.instModuleFiniteMultidegreeSubmodule`.
- `NonUnitalFreeAlgebra.IsTIdeal`, `NonUnitalAlgebra.ordinaryTwoSidedIdeal`,
  `NonUnitalAlgebra.ordinaryTIdeal_quotient_eq`,
  `NonUnitalAlgebra.isPI_iff_ordinaryTIdeal_ne_bot`,
  `NonUnitalAlgebra.SatisfiesPoly.varDegreePart_of_infinite`,
  `NonUnitalAlgebra.SatisfiesPoly.multidegreePart_of_infinite`,
  `NonUnitalAlgebra.ordinaryTIdeal_multidegreePart_mem`,
  `NonUnitalAlgebra.not_satisfiesPoly_multidegreePart_zmod_two`.

## References

* Leandro Cioletti, José Antônio Freitas, Dimas José Gonçalves, *Multihomogeneous Normed
  Algebras and Polynomial Identities*, arXiv:1304.2451 (2013) (source licensed under CC BY 3.0).
-/

public section

/-! ### 1. Variable degree and multidegree in `FreeSemigroup` -/

namespace FreeSemigroup

section WordMultidegree

variable {X : Type*}

/-- Number of occurrences `varDegree x w` of variable `x : X` in a nonempty word
`w : FreeSemigroup X`. -/
noncomputable def varDegree (x : X) (w : FreeSemigroup X) : ℕ := by
  classical exact (toFreeMonoid w).toList.count x

/-- Definitional formula for `FreeSemigroup.varDegree` when `[DecidableEq X]` is available. -/
theorem varDegree_def [DecidableEq X] (x : X) (w : FreeSemigroup X) :
    varDegree x w = (toFreeMonoid w).toList.count x := by
  classical unfold varDegree; congr!

@[simp, grind =]
theorem varDegree_of [DecidableEq X] (x y : X) :
    varDegree x (of y) = if y = x then 1 else 0 := by
  rw [varDegree_def, toFreeMonoid_of, FreeMonoid.toList_of, List.count_singleton]
  by_cases h : y = x <;> simp [h]

@[simp, grind =]
theorem varDegree_mul (x : X) (u v : FreeSemigroup X) :
    varDegree x (u * v) = varDegree x u + varDegree x v := by
  classical
  simp only [varDegree_def, map_mul, FreeMonoid.toList_mul, List.count_append]

/-- `varDegree x w = 0` iff `x ∉ (toFreeMonoid w).toList`. -/
theorem varDegree_eq_zero_iff {x : X} {w : FreeSemigroup X} :
    varDegree x w = 0 ↔ x ∉ (toFreeMonoid w).toList := by
  classical rw [varDegree_def, List.count_eq_zero]

/-- Sum of `varDegree x w` over any finset `s` covering `(toFreeMonoid w).toList` equals the word
length `(toFreeMonoid w).toList.length`. -/
theorem sum_varDegree_eq_length {s : Finset X} {w : FreeSemigroup X}
    (hs : ∀ x ∈ (toFreeMonoid w).toList, x ∈ s) :
    ∑ x ∈ s, varDegree x w = (toFreeMonoid w).toList.length := by
  classical
  have hrec : ∀ l : List X, (∀ x ∈ l, x ∈ s) → ∑ x ∈ s, l.count x = l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha : a ∈ s := hl a List.mem_cons_self
      have has : ∀ x ∈ as, x ∈ s := fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
      have hcnt : ∀ x ∈ s, (a :: as).count x = as.count x + if x = a then 1 else 0 :=
        fun x _ ↦ by
          rw [List.count_cons]
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [hxa, Ne.symm hxa]
      rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib, ih has]
      simp [ha]
  simp_rw [varDegree_def]
  exact hrec (toFreeMonoid w).toList hs

/-- The multidegree `wordMultidegree w : X →₀ ℕ` recording `varDegree x w` for every `x : X`. -/
noncomputable def wordMultidegree (w : FreeSemigroup X) : X →₀ ℕ := by
  classical exact
    { support := (toFreeMonoid w).toList.toFinset
      toFun := fun x ↦ varDegree x w
      mem_support_toFun := fun _ ↦ by
        rw [List.mem_toFinset, ne_eq, varDegree_eq_zero_iff, not_not] }

@[simp, grind =]
theorem wordMultidegree_apply (w : FreeSemigroup X) (x : X) :
    wordMultidegree w x = varDegree x w := by
  classical unfold wordMultidegree; rfl

@[simp, grind =]
theorem wordMultidegree_of (x : X) :
    wordMultidegree (of x) = Finsupp.single x 1 := by
  classical
  ext y
  rw [wordMultidegree_apply, varDegree_of, Finsupp.single_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp, grind =]
theorem wordMultidegree_mul (u v : FreeSemigroup X) :
    wordMultidegree (u * v) = wordMultidegree u + wordMultidegree v := by
  ext x; simp

/-- Every nonempty word in `FreeSemigroup X` has nonzero multidegree. -/
theorem wordMultidegree_ne_zero (w : FreeSemigroup X) : wordMultidegree w ≠ 0 := by
  rcases w with ⟨a, l⟩
  intro h
  have hhead := congrArg (fun d : X →₀ ℕ ↦ d a) h
  rw [wordMultidegree_apply, FunLike.coe_zero, Pi.zero_apply, varDegree_eq_zero_iff,
    toFreeMonoid_mk_eq_cons] at hhead
  exact hhead (by simp)

/-- Only finitely many words in `FreeSemigroup X` have a given multidegree `d : X →₀ ℕ`. -/
theorem finite_wordMultidegree_eq (d : X →₀ ℕ) :
    Finite {w : FreeSemigroup X // wordMultidegree w = d} := by
  let L := ∑ x ∈ d.support, d x
  let f : {w : FreeSemigroup X // wordMultidegree w = d} → (Fin L → d.support) := fun w i ↦
    have hmem : ∀ z ∈ (toFreeMonoid w.val).toList, z ∈ d.support := fun z hz ↦ by
      rw [Finsupp.mem_support_iff, ← w.property, wordMultidegree_apply, ne_eq,
          varDegree_eq_zero_iff,
        not_not]
      exact hz
    have hlen : (toFreeMonoid w.val).toList.length = L := by
      rw [← sum_varDegree_eq_length hmem]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← wordMultidegree_apply, w.property]
    ⟨(toFreeMonoid w.val).toList[i.val], hmem _ (List.getElem_mem (by omega))⟩
  refine Finite.of_injective f fun u v huv ↦ Subtype.ext <| toFreeMonoid_injective ?_
  have hmem_u : ∀ z ∈ (toFreeMonoid u.val).toList, z ∈ d.support := fun z hz ↦ by
    rw [Finsupp.mem_support_iff, ← u.property, wordMultidegree_apply, ne_eq, varDegree_eq_zero_iff,
      not_not]
    exact hz
  have hmem_v : ∀ z ∈ (toFreeMonoid v.val).toList, z ∈ d.support := fun z hz ↦ by
    rw [Finsupp.mem_support_iff, ← v.property, wordMultidegree_apply, ne_eq, varDegree_eq_zero_iff,
      not_not]
    exact hz
  have hlen_u : (toFreeMonoid u.val).toList.length = L := by
    rw [← sum_varDegree_eq_length hmem_u]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← wordMultidegree_apply, u.property]
  have hlen_v : (toFreeMonoid v.val).toList.length = L := by
    rw [← sum_varDegree_eq_length hmem_v]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← wordMultidegree_apply, v.property]
  have hlist : (toFreeMonoid u.val).toList = (toFreeMonoid v.val).toList := by
    refine List.ext_getElem (hlen_u.trans hlen_v.symm) fun i hi₁ hi₂ ↦ ?_
    exact congrArg Subtype.val (congrFun huv ⟨i, by omega⟩)
  simpa using congrArg FreeMonoid.ofList hlist

end WordMultidegree

end FreeSemigroup

/-! ### 2. Homogeneous and multihomogeneous components in `NonUnitalFreeAlgebra` -/

namespace NonUnitalFreeAlgebra

section Components

variable {R X : Type*} [CommSemiring R]

/-- The homogeneous component of `f : NonUnitalFreeAlgebra R X` of degree `k` in variable `x`. -/
noncomputable def varDegreePart (x : X) (k : ℕ) (f : NonUnitalFreeAlgebra R X) :
    NonUnitalFreeAlgebra R X := by
  classical exact MonoidAlgebra.ofCoeff (f.coeff.filter fun w ↦ FreeSemigroup.varDegree x w = k)

theorem varDegreePart_def (x : X) (k : ℕ) (f : NonUnitalFreeAlgebra R X) :
    varDegreePart x k f =
      (by classical exact
        MonoidAlgebra.ofCoeff (f.coeff.filter fun w ↦ FreeSemigroup.varDegree x w = k)) := by
  classical unfold varDegreePart; congr!

@[simp, grind =]
theorem coeff_varDegreePart (x : X) (k : ℕ) (f : NonUnitalFreeAlgebra R X) (w : FreeSemigroup X) :
    (varDegreePart x k f).coeff w = if FreeSemigroup.varDegree x w = k then f.coeff w else 0 := by
  classical
  change (f.coeff.filter fun u ↦ FreeSemigroup.varDegree x u = k) w = _
  rw [Finsupp.filter_apply]

@[simp]
theorem varDegreePart_zero (x : X) (k : ℕ) :
    varDegreePart x k (0 : NonUnitalFreeAlgebra R X) = 0 := by
  ext w; simp

theorem varDegreePart_add (x : X) (k : ℕ) (f g : NonUnitalFreeAlgebra R X) :
    varDegreePart x k (f + g) = varDegreePart x k f + varDegreePart x k g := by
  ext w; simp only [coeff_varDegreePart, MonoidAlgebra.coeff_add, add_apply]
  split_ifs <;> simp

theorem varDegreePart_smul (x : X) (k : ℕ) (r : R) (f : NonUnitalFreeAlgebra R X) :
    varDegreePart x k (r • f) = r • varDegreePart x k f := by
  ext w; simp only [coeff_varDegreePart, MonoidAlgebra.coeff_smul, smul_apply]
  split_ifs <;> simp

/-- The multihomogeneous component of `f : NonUnitalFreeAlgebra R X` of multidegree
`d : X →₀ ℕ`. -/
noncomputable def multidegreePart (f : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ) :
    NonUnitalFreeAlgebra R X := by
  classical exact MonoidAlgebra.ofCoeff (f.coeff.filter fun w ↦ w.wordMultidegree = d)

theorem multidegreePart_def (f : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart f d =
      (by classical exact
        MonoidAlgebra.ofCoeff (f.coeff.filter fun w ↦ w.wordMultidegree = d)) := by
  classical unfold multidegreePart; congr!

theorem coeff_multidegreePart_of_eq (f : NonUnitalFreeAlgebra R X) {d : X →₀ ℕ}
    {w : FreeSemigroup X} (hw : w.wordMultidegree = d) :
    (multidegreePart f d).coeff w = f.coeff w := by
  classical
  change (f.coeff.filter fun u ↦ u.wordMultidegree = d) w = _
  rw [Finsupp.filter_apply, ite_eq_left hw]

theorem coeff_multidegreePart_of_ne (f : NonUnitalFreeAlgebra R X) {d : X →₀ ℕ}
    {w : FreeSemigroup X} (hw : w.wordMultidegree ≠ d) :
    (multidegreePart f d).coeff w = 0 := by
  classical
  change (f.coeff.filter fun u ↦ u.wordMultidegree = d) w = _
  rw [Finsupp.filter_apply, ite_eq_right hw]

@[simp, grind =]
theorem coeff_multidegreePart [DecidableEq X] (f : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ)
    (w : FreeSemigroup X) :
    (multidegreePart f d).coeff w = if w.wordMultidegree = d then f.coeff w else 0 := by
  by_cases hw : w.wordMultidegree = d
  · rw [ite_eq_left hw, coeff_multidegreePart_of_eq f hw]
  · rw [ite_eq_right hw, coeff_multidegreePart_of_ne f hw]

@[simp]
theorem multidegreePart_zero (d : X →₀ ℕ) :
    multidegreePart (0 : NonUnitalFreeAlgebra R X) d = 0 := by
  classical ext w; simp

@[simp]
theorem multidegreePart_add (f g : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart (f + g) d = multidegreePart f d + multidegreePart g d := by
  classical
  ext w; simp only [coeff_multidegreePart, MonoidAlgebra.coeff_add, add_apply]
  split_ifs <;> simp

@[simp]
theorem multidegreePart_smul (r : R) (f : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart (r • f) d = r • multidegreePart f d := by
  classical
  ext w; simp only [coeff_multidegreePart, MonoidAlgebra.coeff_smul, smul_apply]
  split_ifs <;> simp

theorem multidegreePart_single [DecidableEq X] (w : FreeSemigroup X) (r : R) (d : X →₀ ℕ) :
    multidegreePart (MonoidAlgebra.single w r) d =
      if w.wordMultidegree = d then MonoidAlgebra.single w r else 0 := by
  by_cases hw : w.wordMultidegree = d
  · rw [ite_eq_left hw]
    ext u
    rw [coeff_multidegreePart, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hwu : u = w
    · subst hwu; rw [ite_eq_left hw, ite_eq_left rfl]
    · rw [ite_eq_right hwu]
      split_ifs <;> rfl
  · rw [ite_eq_right hw]
    ext u
    rw [coeff_multidegreePart, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      MonoidAlgebra.coeff_zero, zero_apply]
    by_cases hwu : u = w
    · subst hwu; rw [ite_eq_right hw]
    · rw [ite_eq_right hwu]
      split_ifs <;> rfl

/-- Multidegree decomposition: every polynomial `f : NonUnitalFreeAlgebra R X` equals the finite
sum of `multidegreePart f d` over the multidegrees occurring in `f.coeff.support`. -/
theorem sum_multidegreePart_support (f : NonUnitalFreeAlgebra R X) :
    (by classical exact
      ∑ d ∈ f.coeff.support.image FreeSemigroup.wordMultidegree, multidegreePart f d) = f := by
  classical
  ext w
  rw [MonoidAlgebra.coeff_sum, sum_apply]
  by_cases hfw : f.coeff w = 0
  · rw [hfw]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [coeff_multidegreePart, hfw]
    split_ifs <;> rfl
  · rw [Finset.sum_eq_single w.wordMultidegree]
    · simp
    · intro d _ hdw
      rw [coeff_multidegreePart, ite_eq_right hdw.symm]
    · intro hnot
      exact absurd (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hfw)) hnot

end Components

section MultidegreeSubmodule

/-- The `R`-submodule of `NonUnitalFreeAlgebra R X` consisting of multihomogeneous polynomials of
multidegree `d : X →₀ ℕ`. -/
def multidegreeSubmodule (R X : Type*) [CommSemiring R] (d : X →₀ ℕ) :
    Submodule R (NonUnitalFreeAlgebra R X) where
  carrier := {f : NonUnitalFreeAlgebra R X | ∀ w : FreeSemigroup X, f.coeff w ≠ 0 →
    w.wordMultidegree = d}
  zero_mem' w hw := absurd (by simp) hw
  add_mem' {a b} ha hb w hw := by
    rw [MonoidAlgebra.coeff_add, add_apply] at hw
    by_cases hwa : a.coeff w = 0
    · exact hb w fun hwb ↦ hw (by rw [hwa, hwb, add_zero])
    · exact ha w hwa
  smul_mem' r {a} ha w hw := by
    rw [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hw
    exact ha w fun hwa ↦ hw (by rw [hwa, mul_zero])

theorem multidegreeSubmodule_def (R X : Type*) [CommSemiring R] (d : X →₀ ℕ) :
    (multidegreeSubmodule R X d : Set (NonUnitalFreeAlgebra R X)) =
      {f : NonUnitalFreeAlgebra R X | ∀ w : FreeSemigroup X, f.coeff w ≠ 0 →
        w.wordMultidegree = d} := by
  unfold multidegreeSubmodule; rfl

@[simp, grind =]
theorem mem_multidegreeSubmodule_iff {R X : Type*} [CommSemiring R] {d : X →₀ ℕ}
    {f : NonUnitalFreeAlgebra R X} :
    f ∈ multidegreeSubmodule R X d ↔
      ∀ w : FreeSemigroup X, f.coeff w ≠ 0 → w.wordMultidegree = d := by
  rw [← SetLike.mem_coe, multidegreeSubmodule_def]; rfl

theorem multidegreePart_mem_multidegreeSubmodule {R X : Type*} [CommSemiring R]
    (f : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart f d ∈ multidegreeSubmodule R X d := by
  classical
  intro w hw
  rw [coeff_multidegreePart] at hw
  by_contra hne
  exact hw (ite_eq_right hne)

theorem multidegreePart_eq_self_of_mem {R X : Type*} [CommSemiring R]
    {f : NonUnitalFreeAlgebra R X} {d : X →₀ ℕ} (hf : f ∈ multidegreeSubmodule R X d) :
    multidegreePart f d = f := by
  classical
  ext w
  rw [coeff_multidegreePart]
  split_ifs with hwd
  · rfl
  · by_contra hne
    exact hwd (hf w (Ne.symm hne))

theorem multidegreePart_eq_zero_of_ne {R X : Type*} [CommSemiring R]
    {f : NonUnitalFreeAlgebra R X} {d d' : X →₀ ℕ} (hf : f ∈ multidegreeSubmodule R X d)
    (hne : d ≠ d') :
    multidegreePart f d' = 0 := by
  classical
  ext w
  rw [coeff_multidegreePart, MonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hwd
  · by_contra hfw
    exact hne ((hf w hfw).symm.trans hwd)
  · rfl

instance instModuleFiniteMultidegreeSubmodule (F X : Type*) [Field F] (d : X →₀ ℕ) :
    Module.Finite F (multidegreeSubmodule F X d) := by
  classical
  have : Finite {w : FreeSemigroup X // w.wordMultidegree = d} :=
    FreeSemigroup.finite_wordMultidegree_eq d
  let toCoord : multidegreeSubmodule F X d →ₗ[F]
      ({w : FreeSemigroup X // w.wordMultidegree = d} → F) :=
    { toFun := fun f w ↦ f.val.coeff w.val
      map_add' := fun f g ↦ funext fun w ↦ by simp
      map_smul' := fun r f ↦ funext fun w ↦ by simp }
  refine Module.Finite.of_injective toCoord fun f g hfg ↦ Subtype.ext <| ?_
  ext w
  by_cases hwd : w.wordMultidegree = d
  · exact congrFun hfg ⟨w, hwd⟩
  · have hfw : f.val.coeff w = 0 := by
      by_contra hne
      exact hwd (f.property w hne)
    have hgw : g.val.coeff w = 0 := by
      by_contra hne
      exact hwd (g.property w hne)
    exact hfw.trans hgw.symm

end MultidegreeSubmodule

section ComponentsRing

variable {R X : Type*} [CommRing R]

@[simp]
theorem varDegreePart_neg (x : X) (k : ℕ) (f : NonUnitalFreeAlgebra R X) :
    varDegreePart x k (-f) = -varDegreePart x k f := by
  ext w; simp only [coeff_varDegreePart, MonoidAlgebra.coeff_neg, neg_apply]
  split_ifs <;> simp

@[simp]
theorem varDegreePart_sub (x : X) (k : ℕ) (f g : NonUnitalFreeAlgebra R X) :
    varDegreePart x k (f - g) = varDegreePart x k f - varDegreePart x k g := by
  ext w; simp only [coeff_varDegreePart, MonoidAlgebra.coeff_sub, sub_apply]
  split_ifs <;> simp

@[simp]
theorem multidegreePart_neg (f : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart (-f) d = -multidegreePart f d := by
  classical
  ext w; simp only [coeff_multidegreePart, MonoidAlgebra.coeff_neg, neg_apply]
  split_ifs <;> simp

@[simp]
theorem multidegreePart_sub (f g : NonUnitalFreeAlgebra R X) (d : X →₀ ℕ) :
    multidegreePart (f - g) d = multidegreePart f d - multidegreePart g d := by
  classical
  ext w; simp only [coeff_multidegreePart, MonoidAlgebra.coeff_sub, sub_apply]
  split_ifs <;> simp

end ComponentsRing

/-! ### 3. Non-unital $T$-ideals, quotient reciprocity, and infinite-field multihomogeneity -/

section TIdeal

variable {R X : Type*} [CommRing R]

/-- A two-sided ideal `I` of `NonUnitalFreeAlgebra R X` is a **non-unital $T$-ideal** if it is
invariant under every non-unital `R`-algebra endomorphism of `NonUnitalFreeAlgebra R X`. -/
def IsTIdeal (I : TwoSidedIdeal (NonUnitalFreeAlgebra R X)) : Prop :=
  ∀ φ : NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R X, ∀ f ∈ I, φ f ∈ I

theorem isTIdeal_def (I : TwoSidedIdeal (NonUnitalFreeAlgebra R X)) :
    IsTIdeal I =
      ∀ φ : NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R X, ∀ f ∈ I, φ f ∈ I := by
  unfold IsTIdeal; rfl

@[grind =]
theorem isTIdeal_iff {I : TwoSidedIdeal (NonUnitalFreeAlgebra R X)} :
    IsTIdeal I ↔
      ∀ φ : NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R X, ∀ f ∈ I, φ f ∈ I := by
  rw [isTIdeal_def]

end TIdeal

end NonUnitalFreeAlgebra

namespace NonUnitalAlgebra

section QuotientReciprocity

variable (R A X : Type*) [CommRing R]
  [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- The **ordinary $T$-ideal** `ordinaryTwoSidedIdeal R A X` realized as a `TwoSidedIdeal` of
`NonUnitalFreeAlgebra R X`. -/
noncomputable def ordinaryTwoSidedIdeal : TwoSidedIdeal (NonUnitalFreeAlgebra R X) :=
  TwoSidedIdeal.mk'
    {f : NonUnitalFreeAlgebra R X | SatisfiesPoly R A f}
    satisfiesPoly_zero
    (fun hf hg ↦ hf.add hg)
    (fun hf ↦ hf.neg)
    (fun hf ↦ hf.mul_left _)
    (fun hf ↦ hf.mul_right _)

variable {R A X}

@[simp, grind =]
theorem mem_ordinaryTwoSidedIdeal_iff {f : NonUnitalFreeAlgebra R X} :
    f ∈ ordinaryTwoSidedIdeal R A X ↔ SatisfiesPoly R A f := by
  simp [ordinaryTwoSidedIdeal]

instance instIsSMulInvariantOrdinaryTwoSidedIdeal :
    (ordinaryTwoSidedIdeal R A X).IsSMulInvariant R :=
  ⟨fun r {_} hf ↦ by
    rw [mem_ordinaryTwoSidedIdeal_iff] at hf ⊢
    exact hf.smul r⟩

@[simp]
theorem toSubmodule_ordinaryTwoSidedIdeal :
    (ordinaryTwoSidedIdeal R A X).toSMulSubmodule R = ordinaryTIdeal R A X := by
  ext f; simp

theorem isTIdeal_ordinaryTwoSidedIdeal :
    NonUnitalFreeAlgebra.IsTIdeal (ordinaryTwoSidedIdeal R A X) := fun φ f hf ↦ by
  rw [mem_ordinaryTwoSidedIdeal_iff] at hf ⊢
  exact hf.comp_nonUnitalAlgHom φ

/-- **Quotient reciprocity for non-unital $T$-ideals**: for any `R`-scalar-invariant $T$-ideal
`I` of `NonUnitalFreeAlgebra R X`, the verbal $T$-ideal of the quotient algebra
`NonUnitalFreeAlgebra R X ⧸ I` equals `I`. -/
theorem ordinaryTIdeal_quotient_eq_of_isTIdeal (I : TwoSidedIdeal (NonUnitalFreeAlgebra R X))
    [I.IsSMulInvariant R] (hT : NonUnitalFreeAlgebra.IsTIdeal I) :
    ordinaryTwoSidedIdeal R (NonUnitalFreeAlgebra R X ⧸ I) X = I := by
  ext f
  rw [mem_ordinaryTwoSidedIdeal_iff]
  refine ⟨fun hsat ↦ ?_, fun hf v ↦ ?_⟩
  · have hv := hsat (fun x ↦ TwoSidedIdeal.Quotient.mk I (NonUnitalFreeAlgebra.of x))
    have hcomp : NonUnitalFreeAlgebra.eval
        (fun x ↦ TwoSidedIdeal.Quotient.mk I (NonUnitalFreeAlgebra.of (R := R) x)) =
        TwoSidedIdeal.Quotient.mkNonUnitalAlgHom R I := by
      ext x; simp
    rw [hcomp, TwoSidedIdeal.Quotient.mkNonUnitalAlgHom_apply,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hv
    exact hv
  · choose u hu using fun x ↦ TwoSidedIdeal.Quotient.mk_surjective I (v x)
    have hcomp : (TwoSidedIdeal.Quotient.mkNonUnitalAlgHom R I).comp
        (NonUnitalFreeAlgebra.eval (R := R) u) = NonUnitalFreeAlgebra.eval (R := R) v := by
      ext x; simp [hu x]
    rw [← hcomp, NonUnitalAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkNonUnitalAlgHom_apply,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact hT (NonUnitalFreeAlgebra.eval (R := R) u) f hf

/-- **Quotient reciprocity for `Id(A)`**: `Id(F⟨X⟩ / Id(A)) = Id(A)` as submodules of
`NonUnitalFreeAlgebra R X`. -/
theorem ordinaryTIdeal_quotient_eq :
    ordinaryTIdeal R (NonUnitalFreeAlgebra R X ⧸ ordinaryTwoSidedIdeal R A X) X =
      ordinaryTIdeal R A X := by
  ext f
  simp only [← toSubmodule_ordinaryTwoSidedIdeal, TwoSidedIdeal.mem_toSMulSubmodule,
    ordinaryTIdeal_quotient_eq_of_isTIdeal (ordinaryTwoSidedIdeal R A X)
      isTIdeal_ordinaryTwoSidedIdeal]

end QuotientReciprocity

section IsPIAndInfiniteField

/-- Over a field `F`, `A` is a non-unital `PI`-algebra iff `ordinaryTIdeal F A ℕ ≠ ⊥`. -/
theorem isPI_iff_ordinaryTIdeal_ne_bot (F A : Type*) [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    IsPI F A ↔ ordinaryTIdeal F A ℕ ≠ ⊥ := by
  classical
  refine ⟨fun hPI ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨d, f, ⟨w₀, hw₀⟩, hsat⟩ := hPI
    intro hbot
    have hmem : NonUnitalFreeAlgebra.rename (Fin.val : Fin d → ℕ) f ∈ ordinaryTIdeal F A ℕ :=
      hsat.rename (Fin.val : Fin d → ℕ)
    rw [hbot, Submodule.mem_bot] at hmem
    have hc := NonUnitalFreeAlgebra.coeff_rename_of_injective Fin.val_injective f w₀
    rw [hmem, MonoidAlgebra.coeff_zero, zero_apply] at hc
    exact hw₀.ne_zero hc.symm
  · obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hfin : ∃ N : ℕ, ∀ w ∈ g.coeff.support, ∀ x ∈ (FreeSemigroup.toFreeMonoid w).toList,
        x < N := by
      let S : Finset ℕ :=
        g.coeff.support.biUnion fun w ↦ (FreeSemigroup.toFreeMonoid w).toList.toFinset
      refine ⟨S.sup id + 1, fun w hw x hx ↦ ?_⟩
      have hxs : x ∈ S := Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hx⟩
      have hle := Finset.le_sup (f := id) hxs
      dsimp only [id_eq] at hle
      omega
    obtain ⟨N, hN⟩ := hfin
    let trunc : ℕ → Fin N := fun x ↦ if hx : x < N then ⟨x, hx⟩ else ⟨0, by
      obtain ⟨w₀, hw₀⟩ := Finsupp.ne_iff.mp (show g.coeff ≠ 0 by simpa using hg_ne)
      rcases w₀ with ⟨a, l⟩
      have ha_lt := hN ⟨a, l⟩ (Finsupp.mem_support_iff.mpr hw₀) a (by
        rw [FreeSemigroup.toFreeMonoid_mk_eq_cons]; simp)
      exact Nat.zero_lt_of_lt ha_lt⟩
    let f : NonUnitalFreeAlgebra F (Fin N) := NonUnitalFreeAlgebra.rename trunc g
    have hf_sat : SatisfiesPoly F A f := hg_mem.rename trunc
    have hf_ne : f ≠ 0 := by
      intro hf0
      have hren := congrArg (NonUnitalFreeAlgebra.rename (Fin.val : Fin N → ℕ)) hf0
      rw [map_zero, NonUnitalFreeAlgebra.rename_rename] at hren
      have hmap_w : ∀ w ∈ g.coeff.support, FreeSemigroup.map (Fin.val ∘ trunc) w = w :=
        fun w hw ↦ by
        have hrec : ∀ u : FreeSemigroup ℕ,
            (∀ x ∈ (FreeSemigroup.toFreeMonoid u).toList, x < N) →
              FreeSemigroup.map (Fin.val ∘ trunc) u = u := fun u hu ↦ by
          induction u using FreeSemigroup.recOnMul with
          | ih1 x =>
            have hx : x < N := hu x (by simp)
            simp [trunc, hx]
          | ih2 x v _ ih =>
            have hx : x < N := hu x (by
              rw [FreeSemigroup.toFreeMonoid_mk_eq_cons]; simp)
            have hv : ∀ z ∈ (FreeSemigroup.toFreeMonoid v).toList, z < N := fun z hz ↦ hu z (by
              rw [map_mul, FreeMonoid.toList_mul, FreeSemigroup.toFreeMonoid_of,
                FreeMonoid.toList_of]
              exact List.mem_append_right _ hz)
            rw [map_mul, ih hv, FreeSemigroup.map_of]
            simp [trunc, hx]
        exact hrec w (hN w hw)
      have hdecomp : g = ∑ w ∈ g.coeff.support, MonoidAlgebra.single w (g.coeff w) := by
        ext u
        rw [MonoidAlgebra.coeff_sum, sum_apply]
        by_cases hu : u ∈ g.coeff.support
        · rw [Finset.sum_eq_single u]
          · simp
          · intro w _ hwu; simp [MonoidAlgebra.coeff_single, hwu]
          · exact fun hnot ↦ absurd hu hnot
        · rw [Finsupp.notMem_support_iff.mp hu]
          exact (Finset.sum_eq_zero fun w hw ↦ by
            simp [MonoidAlgebra.coeff_single, show w ≠ u from fun h ↦ hu (h ▸ hw)]).symm
      have heq : NonUnitalFreeAlgebra.rename (Fin.val ∘ trunc) g = g := by
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        conv_rhs => rw [hdecomp]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [NonUnitalFreeAlgebra.rename_single, hmap_w w hw]
      rw [heq] at hren
      exact hg_ne hren
    exact ⟨N, f, hasUnitWordCoeff_iff_ne_zero.mpr hf_ne, hf_sat⟩

private lemma lift_var_smul {F A X : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [DecidableEq X] (v : X → A) (x : X) (c : F)
    (w : FreeSemigroup X) :
    FreeSemigroup.lift (fun y ↦ if y = x then c • v y else v y) w =
      (c ^ FreeSemigroup.varDegree x w) • FreeSemigroup.lift v w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 y =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  | ih2 y u _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      FreeSemigroup.varDegree_mul, pow_add, mul_smul]
    by_cases hy : y = x
    · subst hy
      simp only [ite_true, FreeSemigroup.varDegree_of, pow_one, smul_mul_assoc]
      rw [ih, mul_smul_comm, smul_smul]
    · simp only [hy, ite_false, FreeSemigroup.varDegree_of, pow_zero, one_smul]
      rw [ih, mul_smul_comm]

private lemma eq_zero_of_vandermonde_sum_eq_zero {F R : Type*} [Field F] [AddCommGroup R]
    [Module F R] {n : ℕ} {t : Fin n → F} (ht : Function.Injective t) (c : Fin n → R)
    (hsum : ∀ i : Fin n, ∑ j : Fin n, (t i ^ (j : ℕ)) • c j = 0) :
    ∀ j : Fin n, c j = 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) F := Matrix.vandermonde t
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  intro k
  have h0 : ∑ i : Fin n, M⁻¹ k i • (∑ j : Fin n, M i j • c j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : (∑ j : Fin n, M i j • c j) = 0 := by
        simpa [M, Matrix.vandermonde_apply] using hsum i
      rw [hi, smul_zero]
  calc
    c k = ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) F) k j • c j := by
      simp [Matrix.one_apply]
    _ = ∑ j : Fin n, (M⁻¹ * M) k j • c j := by rw [hinv]
    _ = ∑ j : Fin n, (∑ i : Fin n, M⁻¹ k i * M i j) • c j := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
    _ = ∑ i : Fin n, M⁻¹ k i • (∑ j : Fin n, M i j • c j) := by
      simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
      exact Finset.sum_comm
    _ = 0 := h0

/-- Over an infinite field `F`, every single-variable homogeneous component `varDegreePart x k f`
of a polynomial identity `f` of `A` is again a polynomial identity of `A`. -/
theorem SatisfiesPoly.varDegreePart_of_infinite {F A X : Type*} [Field F] [Infinite F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {f : NonUnitalFreeAlgebra F X} (hf : SatisfiesPoly F A f) (x : X) (k : ℕ) :
    SatisfiesPoly F A (NonUnitalFreeAlgebra.varDegreePart x k f) := by
  classical
  intro v
  let N := max k (f.coeff.support.sup fun w ↦ FreeSemigroup.varDegree x w)
  have hdeg_le : ∀ w ∈ f.coeff.support, FreeSemigroup.varDegree x w ≤ N := fun w hw ↦
    le_trans (Finset.le_sup hw) (le_max_right _ _)
  have hk_le : k ≤ N := le_max_left _ _
  have hdecomp : f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) := by
    ext u
    rw [MonoidAlgebra.coeff_sum, sum_apply]
    by_cases hu : u ∈ f.coeff.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [MonoidAlgebra.coeff_single, hwu]
      · exact fun hnot ↦ absurd hu hnot
    · rw [Finsupp.notMem_support_iff.mp hu]
      exact (Finset.sum_eq_zero fun w hw ↦ by
        simp [MonoidAlgebra.coeff_single, show w ≠ u from fun h ↦ hu (h ▸ hw)]).symm
  have hvar_eval : ∀ j : ℕ,
      NonUnitalFreeAlgebra.eval v (NonUnitalFreeAlgebra.varDegreePart x j f) =
        ∑ w ∈ f.coeff.support with FreeSemigroup.varDegree x w = j,
          f.coeff w • FreeSemigroup.lift v w := fun j ↦ by
    have hvdecomp : NonUnitalFreeAlgebra.varDegreePart x j f =
        ∑ w ∈ f.coeff.support with FreeSemigroup.varDegree x w = j,
          MonoidAlgebra.single w (f.coeff w) := by
      ext u
      rw [NonUnitalFreeAlgebra.coeff_varDegreePart, MonoidAlgebra.coeff_sum,
        sum_apply]
      by_cases hu : u ∈ f.coeff.support ∧ FreeSemigroup.varDegree x u = j
      · rw [ite_eq_left hu.2, Finset.sum_eq_single u]
        · simp
        · intro w _ hwu; simp [MonoidAlgebra.coeff_single, hwu]
        · exact fun hnot ↦ absurd (Finset.mem_filter.mpr hu) hnot
      · have hzero : (∑ w ∈ f.coeff.support with FreeSemigroup.varDegree x w = j,
            (MonoidAlgebra.single w (f.coeff w)).coeff u) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hw' := Finset.mem_filter.mp hw
            have hwu : w ≠ u := fun h ↦ hu (h ▸ hw')
            simp [MonoidAlgebra.coeff_single, hwu]
        rw [hzero]
        by_cases hdeg : FreeSemigroup.varDegree x u = j
        · rw [ite_eq_left hdeg]
          exact Finsupp.notMem_support_iff.mp fun hmem ↦ hu ⟨hmem, hdeg⟩
        · rw [ite_eq_right hdeg]
    rw [hvdecomp, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [NonUnitalFreeAlgebra.eval_single]
  have hpoly : ∀ c : F,
      ∑ j : Fin (N + 1), (c ^ (j : ℕ)) •
        NonUnitalFreeAlgebra.eval v (NonUnitalFreeAlgebra.varDegreePart x j f) = 0 := by
    intro c
    let v' : X → A := fun y ↦ if y = x then c • v y else v y
    have hev : NonUnitalFreeAlgebra.eval v' f = 0 := hf v'
    have heval_sum : NonUnitalFreeAlgebra.eval v' f =
        ∑ w ∈ f.coeff.support, f.coeff w • ((c ^ FreeSemigroup.varDegree x w) •
          FreeSemigroup.lift v w) := by
      conv_lhs => rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [NonUnitalFreeAlgebra.eval_single, lift_var_smul]
    have hswap : (∑ j : Fin (N + 1), (c ^ (j : ℕ)) •
        NonUnitalFreeAlgebra.eval v (NonUnitalFreeAlgebra.varDegreePart x j f)) =
        NonUnitalFreeAlgebra.eval v' f := by
      rw [heval_sum]
      simp_rw [hvar_eval, Finset.smul_sum]
      have hpart : (∑ j : Fin (N + 1),
          ∑ w ∈ f.coeff.support with FreeSemigroup.varDegree x w = j,
            c ^ (j : ℕ) • f.coeff w • FreeSemigroup.lift v w) =
          ∑ j ∈ Finset.range (N + 1),
            ∑ w ∈ f.coeff.support with FreeSemigroup.varDegree x w = j,
              f.coeff w • ((c ^ FreeSemigroup.varDegree x w) • FreeSemigroup.lift v w) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w hw ↦ ?_
        rw [(Finset.mem_filter.mp hw).2, smul_comm]
      rw [hpart, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hw, _⟩ ↦ hw, fun hw ↦ ⟨_, Nat.lt_succ_of_le (hdeg_le w hw), hw, rfl⟩⟩
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hwi hwj
        exact hij ((Finset.mem_filter.mp hwi).2.symm.trans (Finset.mem_filter.mp hwj).2)
    rw [hswap, hev]
  let t : Fin (N + 1) → F := fun i ↦ Infinite.natEmbedding F i
  have ht : Function.Injective t := fun i j hij ↦ Fin.ext ((Infinite.natEmbedding F).injective hij)
  exact eq_zero_of_vandermonde_sum_eq_zero ht
    (fun j ↦ NonUnitalFreeAlgebra.eval v (NonUnitalFreeAlgebra.varDegreePart x j f))
    (fun i ↦ hpoly (t i)) ⟨k, Nat.lt_succ_of_le hk_le⟩

/-- **Multihomogeneous invariance of non-unital polynomial identities** (Giambruno–Zaicev
Theorem 1.3.2): over an infinite field `F`, every multihomogeneous component `multidegreePart f d`
of a polynomial identity `f` of `A` is again a polynomial identity of `A`. -/
theorem SatisfiesPoly.multidegreePart_of_infinite {F A X : Type*} [Field F] [Infinite F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {f : NonUnitalFreeAlgebra F X} (hf : SatisfiesPoly F A f) (d : X →₀ ℕ) :
    SatisfiesPoly F A (NonUnitalFreeAlgebra.multidegreePart f d) := by
  classical
  let S : Finset X := d.support ∪
    f.coeff.support.biUnion fun w ↦ (FreeSemigroup.toFreeMonoid w).toList.toFinset
  have hrec : ∀ (L : List X) (g : NonUnitalFreeAlgebra F X), SatisfiesPoly F A g →
      ∃ h : NonUnitalFreeAlgebra F X, SatisfiesPoly F A h ∧
        ∀ w : FreeSemigroup X, h.coeff w =
          if (∀ x ∈ L, FreeSemigroup.varDegree x w = d x) then g.coeff w else 0 := fun L ↦ by
    induction L with
    | nil => exact fun g hg ↦ ⟨g, hg, fun _ ↦ by simp⟩
    | cons x xs ih =>
      intro g hg
      obtain ⟨h, hh_sat, hh_coeff⟩ := ih (NonUnitalFreeAlgebra.varDegreePart x (d x) g)
        (hg.varDegreePart_of_infinite x (d x))
      refine ⟨h, hh_sat, fun w ↦ ?_⟩
      rw [hh_coeff w, NonUnitalFreeAlgebra.coeff_varDegreePart]
      by_cases hx : FreeSemigroup.varDegree x w = d x <;>
        by_cases hxs : ∀ z ∈ xs, FreeSemigroup.varDegree z w = d z <;> simp [hx, hxs]
  obtain ⟨h, hh_sat, hh_coeff⟩ := hrec S.toList f hf
  suffices h = NonUnitalFreeAlgebra.multidegreePart f d from this ▸ hh_sat
  ext w
  rw [hh_coeff w, NonUnitalFreeAlgebra.coeff_multidegreePart]
  by_cases hfw : f.coeff w = 0
  · simp [hfw]
  · have hw_supp : ∀ z ∈ (FreeSemigroup.toFreeMonoid w).toList, z ∈ S := fun z hz ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w, Finsupp.mem_support_iff.mpr hfw, List.mem_toFinset.mpr hz⟩)
    have hiff : (∀ x ∈ S.toList, FreeSemigroup.varDegree x w = d x) ↔
        w.wordMultidegree = d := by
      refine ⟨fun hall ↦ ?_, fun hwd x _ ↦ by simpa using congrArg (fun p : X →₀ ℕ ↦ p x) hwd⟩
      ext z
      rw [FreeSemigroup.wordMultidegree_apply]
      by_cases hzS : z ∈ S
      · exact hall z (Finset.mem_toList.mpr hzS)
      · rw [FreeSemigroup.varDegree_eq_zero_iff.mpr fun hm ↦ hzS (hw_supp z hm),
          Finsupp.notMem_support_iff.mp fun hm ↦ hzS (Finset.mem_union_left _ hm)]
    by_cases hwd : w.wordMultidegree = d
    · rw [ite_eq_left (hiff.mpr hwd), ite_eq_left hwd]
    · rw [ite_eq_right (mt hiff.mp hwd), ite_eq_right hwd]

/-- Over an infinite field `F`, `ordinaryTIdeal F A X` is closed under `multidegreePart`. -/
theorem ordinaryTIdeal_multidegreePart_mem {F A X : Type*} [Field F] [Infinite F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {f : NonUnitalFreeAlgebra F X} (hf : f ∈ ordinaryTIdeal F A X) (d : X →₀ ℕ) :
    NonUnitalFreeAlgebra.multidegreePart f d ∈ ordinaryTIdeal F A X :=
  hf.multidegreePart_of_infinite d

/-- **Finite-field sharpness witness**: over `ZMod 2`, `x₀^2 - x₀` is a polynomial identity of
`ZMod 2`, yet its degree-`2` multihomogeneous component `x₀^2` is not. -/
theorem not_satisfiesPoly_multidegreePart_zmod_two :
    let f : NonUnitalFreeAlgebra (ZMod 2) ℕ :=
      NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.of 0 - NonUnitalFreeAlgebra.of 0
    SatisfiesPoly (ZMod 2) (ZMod 2) f ∧
      ¬ SatisfiesPoly (ZMod 2) (ZMod 2)
        (NonUnitalFreeAlgebra.multidegreePart f (Finsupp.single 0 2)) := by
  intro f
  refine ⟨fun v ↦ ?_, fun hsat ↦ ?_⟩
  · simp only [f, map_sub, map_mul, NonUnitalFreeAlgebra.eval_of, sub_eq_zero]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v 0) with h | h <;> simp [h]
  · have hdeg : (FreeSemigroup.of 0 * FreeSemigroup.of (0 : ℕ)).wordMultidegree =
        Finsupp.single 0 2 := by
      rw [FreeSemigroup.wordMultidegree_mul, FreeSemigroup.wordMultidegree_of,
        ← Finsupp.single_add]
    have hdeg1 : (FreeSemigroup.of (0 : ℕ)).wordMultidegree ≠ Finsupp.single 0 2 := by
      intro h
      have h0 := congrArg (fun d : ℕ →₀ ℕ ↦ d 0) h
      simp at h0
    have hmul_single : NonUnitalFreeAlgebra.of (R := ZMod 2) 0 * NonUnitalFreeAlgebra.of 0 =
        MonoidAlgebra.single (FreeSemigroup.of 0 * FreeSemigroup.of 0) 1 := by
      simp [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single]
    have hpart : NonUnitalFreeAlgebra.multidegreePart f (Finsupp.single 0 2) =
        NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.of 0 := by
      rw [show f = NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.of 0 -
          NonUnitalFreeAlgebra.of 0 from rfl,
        NonUnitalFreeAlgebra.multidegreePart_sub, hmul_single,
        NonUnitalFreeAlgebra.of_def 0, NonUnitalFreeAlgebra.multidegreePart_single,
        NonUnitalFreeAlgebra.multidegreePart_single, ite_eq_left hdeg, ite_eq_right hdeg1,
        sub_zero, ← hmul_single]
    have hev := hsat (fun _ ↦ 1)
    rw [hpart, map_mul, NonUnitalFreeAlgebra.eval_of, mul_one] at hev
    exact one_ne_zero hev

end IsPIAndInfiniteField

end NonUnitalAlgebra
