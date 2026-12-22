module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Algebra.Order.Group.End

/-!
# Automorphisms of Binary Hypercube Graphs

This module classifies the graph automorphism groups of the binary hypercube graphs
`SimpleGraph.indexedHypercubeGraph ι` and `SimpleGraph.hypercubeGraph n` ($Q_n$), establishing
Harary's characterization (2000) and the canonical group isomorphism with the hyperoctahedral group
`SignedPerm n` ($B_n \cong C_2 \wr S_n$):

1. **Coordinate permutations and bitwise flips**: `SimpleGraph.hypercubePermFlip` on
   `SimpleGraph.indexedHypercubeGraph ι`, its finite specialization
   `SimpleGraph.hypercubeGraphPermFlip`, and the hyperoctahedral realization
   `SimpleGraph.hypercubeAutOfSignedPerm` sending `g : SignedPerm n` to the automorphism
   `x i ↦ xor (x (g.perm⁻¹ i)) (g.sign (g.perm⁻¹ i))`, satisfying
   `hypercubeAutOfSignedPerm (g * h) =`
   `(hypercubeAutOfSignedPerm h).trans (hypercubeAutOfSignedPerm g)`.
2. **Harary's characterization**: for every finite index type `ι`, every automorphism of
   `SimpleGraph.indexedHypercubeGraph ι` is uniquely represented by a pair
   `(σ, a) : Equiv.Perm ι × (ι → Bool)`
   (`SimpleGraph.indexedHypercubeGraph_iso_iff_exists_perm_xor`,
   `SimpleGraph.existsUnique_perm_xor_of_indexedHypercubeGraph_iso`). Specializing to `Fin n` yields
   the group isomorphism `SimpleGraph.hypercubeAutMulEquivSignedPerm`, equivalence
   `SimpleGraph.hypercubeAutEquivSignedPerm`, and exact cardinality `2 ^ n * n.factorial`
   (`SimpleGraph.card_hypercubeGraph_iso`).
3. **Domain-authentic witnesses**: uniqueness for `n = 0`, two-element abelian group for `n = 1`,
   explicit non-identity automorphisms and non-abelianness via `SignedPerm 2` for `n = 2`,
   non-automorphism vertex permutations (`Equiv.swap` on `Fin 2 → Bool` and antipodal swap on
   `Fin 3 → Bool`), and the diagonal reflection on `n = 2`.

## Main declarations

* Coordinate permutations & flips: `SimpleGraph.hypercubePermFlip`,
  `SimpleGraph.hypercubePermFlip_def`, `SimpleGraph.hypercubePermFlip_apply`,
  `SimpleGraph.hypercubePermFlip_symm_apply`, `SimpleGraph.hypercubePermFlip_trans`,
  `SimpleGraph.hypercubePermFlip_injective`, `SimpleGraph.hypercubeGraphPermFlip`,
  `SimpleGraph.hypercubeAutOfSignedPerm`, `SimpleGraph.hypercubeAutOfSignedPerm_trans`,
  `SimpleGraph.hypercubeAutOfSignedPerm_mul`.
* Harary's characterization: `SimpleGraph.exists_perm_of_indexedHypercubeGraph_iso_fix_false`,
  `SimpleGraph.exists_perm_xor_of_indexedHypercubeGraph_iso`,
  `SimpleGraph.existsUnique_perm_xor_of_indexedHypercubeGraph_iso`,
  `SimpleGraph.indexedHypercubeGraph_iso_iff_exists_perm_xor`,
  `SimpleGraph.indexedHypercubePermFlipPair`, `SimpleGraph.indexedHypercubeAutEquivProd`,
  `SimpleGraph.card_indexedHypercubeGraph_iso`, `SimpleGraph.exists_perm_xor_of_hypercubeGraph_iso`,
  `SimpleGraph.existsUnique_perm_xor_of_hypercubeGraph_iso`,
  `SimpleGraph.hypercubeAutEquivSignedPerm`, `SimpleGraph.hypercubeAutMulEquivSignedPerm`,
  `SimpleGraph.card_hypercubeGraph_iso`.
* Witnesses: `SimpleGraph.instUniqueHypercubeGraphIsoZero`,
  `SimpleGraph.card_hypercubeGraph_iso_zero`,
  `SimpleGraph.nontrivial_hypercubeGraph_iso_one`, `SimpleGraph.card_hypercubeGraph_iso_one`,
  `SimpleGraph.hypercubeGraph_iso_one_comm`, `SimpleGraph.card_hypercubeGraph_iso_two`,
  `SimpleGraph.hypercubeGraph_two_swap_ne_one`, `SimpleGraph.hypercubeGraph_two_flip_ne_one`,
  `SimpleGraph.exists_hypercubeGraph_iso_noncomm_fin_two`,
  `SimpleGraph.exists_signedPerm_two_aut_noncomm`,
  `SimpleGraph.not_exists_iso_toEquiv_swap_zero_unit_fin_two`,
  `SimpleGraph.not_exists_iso_toEquiv_antipodal_swap_fin_three`,
  `SimpleGraph.antipodal_swap_fin_two_eq_hypercubeGraphPermFlip`.

## References

* Florian Bridoux, Aymeric Picard Marchetto, Adrien Richard, *Asynchronous dynamics of
  isomorphic Boolean networks*, arXiv:2402.03092 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Cube Automorphisms from Coordinate Permutations and Bit Flips -/

section PermFlip

private lemma bool_xor_xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private lemma bool_xor_ne_xor_iff (a b c : Bool) : xor a c ≠ xor b c ↔ a ≠ b := by
  cases a <;> cases b <;> cases c <;> decide

private lemma bool_xor_eq_xor_iff (a b c : Bool) : xor a c = xor b c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

/-- Graph automorphism of `SimpleGraph.indexedHypercubeGraph ι` induced by permuting coordinates via
`σ : Equiv.Perm ι` and flipping output coordinates via `a : ι → Bool`, sending
`x ↦ fun i ↦ xor (x (σ i)) (a i)`. -/
def hypercubePermFlip {ι : Type*} (σ : Equiv.Perm ι) (a : ι → Bool) :
    indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι where
  toFun x i := xor (x (σ i)) (a i)
  invFun y j := xor (y (σ⁻¹ j)) (a (σ⁻¹ j))
  left_inv x := funext fun j ↦ by simp
  right_inv y := funext fun i ↦ by simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, indexedHypercubeGraph_adj]
    refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨σ i, (bool_xor_ne_xor_iff _ _ _).mp hne, fun j hj ↦ ?_⟩,
      fun ⟨i, hne, heq⟩ ↦ ⟨σ⁻¹ i, ?_, fun j hj ↦ ?_⟩⟩
    · have hji : σ⁻¹ j ≠ i := fun h ↦ hj (by simp [← h])
      have hcoord := heq (σ⁻¹ j) hji
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hcoord
      exact (bool_xor_eq_xor_iff _ _ _).mp hcoord
    · simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      exact (bool_xor_ne_xor_iff _ _ _).mpr hne
    · have hji : σ j ≠ i := fun h ↦ hj (by simp [← h])
      rw [heq (σ j) hji]

/-- Definitional expansion of `SimpleGraph.hypercubePermFlip` on bitstrings. -/
theorem hypercubePermFlip_def {ι : Type*} (σ : Equiv.Perm ι) (a : ι → Bool) :
    (hypercubePermFlip σ a : (ι → Bool) → (ι → Bool)) = fun x i ↦ xor (x (σ i)) (a i) := rfl

/-- Pointwise evaluation of `SimpleGraph.hypercubePermFlip`. -/
@[simp, grind =]
theorem hypercubePermFlip_apply {ι : Type*} (σ : Equiv.Perm ι) (a : ι → Bool) (x : ι → Bool)
    (i : ι) :
    hypercubePermFlip σ a x i = xor (x (σ i)) (a i) := rfl

/-- Pointwise evaluation of the inverse of `SimpleGraph.hypercubePermFlip`. -/
@[simp, grind =]
theorem hypercubePermFlip_symm_apply {ι : Type*} (σ : Equiv.Perm ι) (a : ι → Bool) (y : ι → Bool)
    (i : ι) :
    (hypercubePermFlip σ a).symm y i = xor (y (σ⁻¹ i)) (a (σ⁻¹ i)) := rfl

/-- Trivial coordinate permutation and zero flip vector give the identity automorphism. -/
@[simp]
theorem hypercubePermFlip_one_false (ι : Type*) :
    hypercubePermFlip (1 : Equiv.Perm ι) (fun _ ↦ false) = Iso.refl := by
  ext x i
  simp

/-- Composition of two coordinate-permutation and bit-flip automorphisms of
`SimpleGraph.indexedHypercubeGraph ι`. -/
@[simp]
theorem hypercubePermFlip_trans {ι : Type*} (σ₁ σ₂ : Equiv.Perm ι) (a₁ a₂ : ι → Bool) :
    (hypercubePermFlip σ₁ a₁).trans (hypercubePermFlip σ₂ a₂) =
      hypercubePermFlip (σ₁ * σ₂) (fun i ↦ xor (a₁ (σ₂ i)) (a₂ i)) := by
  ext x i
  simp only [RelIso.trans_apply, hypercubePermFlip_apply, Equiv.Perm.mul_apply]
  cases x (σ₁ (σ₂ i)) <;> cases a₁ (σ₂ i) <;> cases a₂ i <;> rfl

/-- Inverse of `SimpleGraph.hypercubePermFlip σ a` expressed in the same normal form. -/
theorem hypercubePermFlip_symm {ι : Type*} (σ : Equiv.Perm ι) (a : ι → Bool) :
    (hypercubePermFlip σ a).symm = hypercubePermFlip σ⁻¹ (fun i ↦ a (σ⁻¹ i)) := by
  ext y i
  simp

/-- Injectivity of `(σ, a) ↦ SimpleGraph.hypercubePermFlip σ a` on arbitrary index types. -/
theorem hypercubePermFlip_injective (ι : Type*) :
    Function.Injective (fun p : Equiv.Perm ι × (ι → Bool) ↦ hypercubePermFlip p.1 p.2) := by
  classical
  rintro ⟨σ₁, a₁⟩ ⟨σ₂, a₂⟩ h
  have ha : a₁ = a₂ := funext fun i ↦ by
    have h0 := congrArg (fun f : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι ↦
      f (fun _ ↦ false) i) h
    simpa only [hypercubePermFlip_apply, Bool.false_xor] using h0
  subst ha
  have hσ : σ₁ = σ₂ := Equiv.Perm.ext fun i ↦ by
    by_contra hne
    have h1 := congrArg (fun f : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι ↦
      f (fun j ↦ decide (j = σ₁ i)) i) h
    simp only [hypercubePermFlip_apply, decide_true, decide_eq_false_iff_not.mpr (Ne.symm hne)]
      at h1
    have htr := (bool_xor_eq_xor_iff true false (a₁ i)).mp h1
    exact Bool.false_ne_true htr.symm
  exact Prod.ext hσ rfl

/-- Uniqueness criterion for `SimpleGraph.hypercubePermFlip`. -/
theorem hypercubePermFlip_eq_iff {ι : Type*} {σ₁ σ₂ : Equiv.Perm ι} {a₁ a₂ : ι → Bool} :
    hypercubePermFlip σ₁ a₁ = hypercubePermFlip σ₂ a₂ ↔ σ₁ = σ₂ ∧ a₁ = a₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (@hypercubePermFlip_injective ι (σ₁, a₁) (σ₂, a₂) h),
    fun ⟨hσ, ha⟩ ↦ hσ ▸ ha ▸ rfl⟩

/-- Graph automorphism of `SimpleGraph.hypercubeGraph n` induced by `σ : Equiv.Perm (Fin n)` and
`a : Fin n → Bool`. -/
def hypercubeGraphPermFlip {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool) :
    hypercubeGraph n ≃g hypercubeGraph n :=
  hypercubePermFlip σ a

/-- Definitional expansion of `SimpleGraph.hypercubeGraphPermFlip` on bitstrings. -/
theorem hypercubeGraphPermFlip_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool) :
    (hypercubeGraphPermFlip σ a : (Fin n → Bool) → (Fin n → Bool)) =
      fun x i ↦ xor (x (σ i)) (a i) := rfl

/-- Pointwise evaluation of `SimpleGraph.hypercubeGraphPermFlip`. -/
@[simp, grind =]
theorem hypercubeGraphPermFlip_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool)
    (x : Fin n → Bool) (i : Fin n) :
    hypercubeGraphPermFlip σ a x i = xor (x (σ i)) (a i) := rfl

/-- Pointwise evaluation of the inverse of `SimpleGraph.hypercubeGraphPermFlip`. -/
@[simp, grind =]
theorem hypercubeGraphPermFlip_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool)
    (y : Fin n → Bool) (i : Fin n) :
    (hypercubeGraphPermFlip σ a).symm y i = xor (y (σ⁻¹ i)) (a (σ⁻¹ i)) := rfl

/-- Trivial permutation and zero flip vector give the identity automorphism of `Q_n`. -/
@[simp]
theorem hypercubeGraphPermFlip_one_false (n : ℕ) :
    hypercubeGraphPermFlip (1 : Equiv.Perm (Fin n)) (fun _ ↦ false) = Iso.refl :=
  hypercubePermFlip_one_false (Fin n)

/-- Composition of two coordinate-permutation and bit-flip automorphisms of `hypercubeGraph n`. -/
@[simp]
theorem hypercubeGraphPermFlip_trans {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (a₁ a₂ : Fin n → Bool) :
    (hypercubeGraphPermFlip σ₁ a₁).trans (hypercubeGraphPermFlip σ₂ a₂) =
      hypercubeGraphPermFlip (σ₁ * σ₂) (fun i ↦ xor (a₁ (σ₂ i)) (a₂ i)) :=
  hypercubePermFlip_trans σ₁ σ₂ a₁ a₂

/-- Inverse of `SimpleGraph.hypercubeGraphPermFlip σ a` expressed in the same normal form. -/
theorem hypercubeGraphPermFlip_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool) :
    (hypercubeGraphPermFlip σ a).symm = hypercubeGraphPermFlip σ⁻¹ (fun i ↦ a (σ⁻¹ i)) :=
  hypercubePermFlip_symm σ a

/-- Injectivity of `(σ, a) ↦ SimpleGraph.hypercubeGraphPermFlip σ a`. -/
theorem hypercubeGraphPermFlip_injective (n : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) ↦
      hypercubeGraphPermFlip p.1 p.2) :=
  hypercubePermFlip_injective (Fin n)

/-- Graph automorphism of `SimpleGraph.hypercubeGraph n` induced by a signed permutation
`g : SignedPerm n`, sending `x ↦ fun i ↦ xor (x (g.perm⁻¹ i)) (g.sign (g.perm⁻¹ i))`. -/
def hypercubeAutOfSignedPerm {n : ℕ} (g : SignedPerm n) :
    hypercubeGraph n ≃g hypercubeGraph n :=
  hypercubeGraphPermFlip g.perm⁻¹ (fun i ↦ g.sign (g.perm⁻¹ i))

/-- Definitional expansion of `SimpleGraph.hypercubeAutOfSignedPerm`. -/
theorem hypercubeAutOfSignedPerm_def {n : ℕ} (g : SignedPerm n) :
    hypercubeAutOfSignedPerm g =
      hypercubeGraphPermFlip g.perm⁻¹ (fun i ↦ g.sign (g.perm⁻¹ i)) := rfl

/-- Pointwise evaluation of `SimpleGraph.hypercubeAutOfSignedPerm`. -/
@[simp, grind =]
theorem hypercubeAutOfSignedPerm_apply {n : ℕ} (g : SignedPerm n) (x : Fin n → Bool)
    (i : Fin n) :
    hypercubeAutOfSignedPerm g x i = xor (x (g.perm⁻¹ i)) (g.sign (g.perm⁻¹ i)) := rfl

/-- Pointwise evaluation of the inverse of `SimpleGraph.hypercubeAutOfSignedPerm`. -/
@[simp, grind =]
theorem hypercubeAutOfSignedPerm_symm_apply {n : ℕ} (g : SignedPerm n) (y : Fin n → Bool)
    (i : Fin n) :
    (hypercubeAutOfSignedPerm g).symm y i = xor (y (g.perm i)) (g.sign i) := by
  change (hypercubeGraphPermFlip g.perm⁻¹ (fun j ↦ g.sign (g.perm⁻¹ j))).symm y i = _
  simp

/-- The identity signed permutation `1 : SignedPerm n` induces the identity automorphism. -/
@[simp]
theorem hypercubeAutOfSignedPerm_one (n : ℕ) :
    hypercubeAutOfSignedPerm (1 : SignedPerm n) = 1 := by
  ext x i
  simp

/-- `SimpleGraph.hypercubeAutOfSignedPerm` turns group multiplication in `SignedPerm n` into
reversed `RelIso.trans` composition of automorphisms of `SimpleGraph.hypercubeGraph n`. -/
theorem hypercubeAutOfSignedPerm_trans {n : ℕ} (g h : SignedPerm n) :
    hypercubeAutOfSignedPerm (g * h) =
      (hypercubeAutOfSignedPerm h).trans (hypercubeAutOfSignedPerm g) := by
  ext x i
  simp only [hypercubeAutOfSignedPerm_apply, SignedPerm.mul_perm, mul_inv_rev,
    Equiv.Perm.mul_apply, SignedPerm.mul_sign, Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
    RelIso.trans_apply]
  cases x (h.perm.symm (g.perm.symm i)) <;> cases h.sign (h.perm.symm (g.perm.symm i)) <;>
    cases g.sign (g.perm.symm i) <;> rfl

/-- `SimpleGraph.hypercubeAutOfSignedPerm` is a group homomorphism from `SignedPerm n` into
`hypercubeGraph n ≃g hypercubeGraph n`. -/
@[simp]
theorem hypercubeAutOfSignedPerm_mul {n : ℕ} (g h : SignedPerm n) :
    hypercubeAutOfSignedPerm (g * h) =
      hypercubeAutOfSignedPerm g * hypercubeAutOfSignedPerm h :=
  hypercubeAutOfSignedPerm_trans g h

/-- Inverse compatibility of `SimpleGraph.hypercubeAutOfSignedPerm`. -/
theorem hypercubeAutOfSignedPerm_symm {n : ℕ} (g : SignedPerm n) :
    (hypercubeAutOfSignedPerm g).symm = hypercubeAutOfSignedPerm g⁻¹ := by
  ext y i
  simp

/-- Injectivity of `SimpleGraph.hypercubeAutOfSignedPerm`. -/
theorem hypercubeAutOfSignedPerm_injective (n : ℕ) :
    Function.Injective (@hypercubeAutOfSignedPerm n) := by
  intro g h hgh
  have hpf := @hypercubeGraphPermFlip_injective n
    (g.perm⁻¹, fun i ↦ g.sign (g.perm⁻¹ i)) (h.perm⁻¹, fun i ↦ h.sign (h.perm⁻¹ i))
    (by simpa only [hypercubeAutOfSignedPerm_def] using hgh)
  have hperm : g.perm = h.perm := inv_injective (congrArg Prod.fst hpf)
  refine SignedPerm.ext hperm (funext fun k ↦ ?_)
  have hsign := congrFun (congrArg Prod.snd hpf) (g.perm k)
  simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply, hperm] using hsign

end PermFlip

/-! ### 2. Harary's Characterization of Hypercube Automorphisms -/

section HararyCharacterization

private lemma adj_false_iff_exists_basis {ι : Type*} [DecidableEq ι] {y : ι → Bool} :
    (indexedHypercubeGraph ι).Adj (fun _ ↦ false) y ↔ ∃ i : ι, y = fun j ↦ decide (j = i) := by
  rw [indexedHypercubeGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, funext fun j ↦ ?_⟩,
    fun ⟨i, hy⟩ ↦ ⟨i, by simp [hy], fun j hj ↦ by simp [hy, hj]⟩⟩
  by_cases hj : j = i
  · subst hj
    cases hyi : y j <;> simp_all
  · simp [hj, (heq j hj).symm]

private lemma basis_injective {ι : Type*} [DecidableEq ι] {i₁ i₂ : ι}
    (h : (fun j : ι ↦ decide (j = i₁)) = fun j ↦ decide (j = i₂)) : i₁ = i₂ := by
  have hi := congrFun h i₁
  simp only [decide_true] at hi
  exact decide_eq_true_eq.mp hi.symm

private lemma card_trueFilter_eq_hammingDist {ι : Type*} [Fintype ι] (x : ι → Bool) :
    #(Finset.univ.filter fun i ↦ x i = true) = hammingDist x (fun _ ↦ false) := by
  rw [hammingDist]
  congr 1
  ext i
  cases x i <;> simp

private lemma trueFilter_update_false {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool)
    (i : ι) :
    (Finset.univ.filter fun j ↦ Function.update x i false j = true) =
      (Finset.univ.filter fun j ↦ x j = true).erase i := by
  ext j
  by_cases hj : j = i <;> simp [hj]

private lemma trueFilter_subset_of_adj_of_card_le {ι : Type*} [Fintype ι]
    {u v : ι → Bool} (hadj : (indexedHypercubeGraph ι).Adj u v)
    (hle : #(Finset.univ.filter fun i ↦ v i = true) ≤
      #(Finset.univ.filter fun i ↦ u i = true)) :
    (Finset.univ.filter fun i ↦ v i = true) ⊆ Finset.univ.filter fun i ↦ u i = true := by
  classical
  rw [indexedHypercubeGraph_adj] at hadj
  obtain ⟨c, hne, heq⟩ := hadj
  cases huc : u c
  · have hvc : v c = true := by cases hvc' : v c <;> simp_all
    have hins : (Finset.univ.filter fun i ↦ v i = true) =
        insert c (Finset.univ.filter fun i ↦ u i = true) := by
      ext j
      by_cases hj : j = c
      · subst hj; simp [huc, hvc]
      · simp [hj, heq j hj]
    have hnot : c ∉ Finset.univ.filter fun i ↦ u i = true := by simp [huc]
    rw [hins, Finset.card_insert_of_notMem hnot] at hle
    omega
  · have hvc : v c = false := by cases hvc' : v c <;> simp_all
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hjc : j ≠ c := fun h ↦ by rw [h, hvc] at hj; exact Bool.false_ne_true hj
    rw [← heq j hjc] at hj
    exact hj

private lemma iso_card_trueFilter_eq {ι : Type*} [Fintype ι]
    (τ : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι)
    (h0 : τ (fun _ ↦ false) = fun _ ↦ false) (x : ι → Bool) :
    #(Finset.univ.filter fun i ↦ τ x i = true) = #(Finset.univ.filter fun i ↦ x i = true) := by
  have hdist := τ.dist_eq x (fun _ ↦ false)
  have h1 : (indexedHypercubeGraph ι).dist (τ x) (τ (fun _ ↦ false)) =
      hammingDist (τ x) (τ (fun _ ↦ false)) := dist_hammingGraph _ _
  have h2 : (indexedHypercubeGraph ι).dist x (fun _ ↦ false) =
      hammingDist x (fun _ ↦ false) := dist_hammingGraph _ _
  rw [h1, h2, h0, ← card_trueFilter_eq_hammingDist, ← card_trueFilter_eq_hammingDist] at hdist
  exact hdist

private lemma weight_step_erase_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι)
    (h0 : τ (fun _ ↦ false) = fun _ ↦ false) (ρ : Equiv.Perm ι)
    {x : ι → Bool} {m : ℕ} (hw : #(Finset.univ.filter fun i ↦ x i = true) = m + 2)
    (ih : ∀ w < m + 2, ∀ y : ι → Bool, #(Finset.univ.filter fun i ↦ y i = true) = w →
      (Finset.univ.filter fun i ↦ τ y i = true) =
        (Finset.univ.filter fun i ↦ y i = true).image ρ)
    {k : ι} (hk : k ∈ Finset.univ.filter fun i ↦ x i = true) :
    ((Finset.univ.filter fun i ↦ x i = true).erase k).image ρ ⊆
      Finset.univ.filter fun i ↦ τ x i = true := by
  let y : ι → Bool := Function.update x k false
  have hy_filter : (Finset.univ.filter fun i ↦ y i = true) =
      (Finset.univ.filter fun i ↦ x i = true).erase k := trueFilter_update_false x k
  have hy_card : #(Finset.univ.filter fun i ↦ y i = true) = m + 1 := by
    have hce := Finset.card_erase_add_one hk
    rw [hy_filter]
    omega
  have hx_k : x k = true := (Finset.mem_filter.mp hk).2
  have hadj : (indexedHypercubeGraph ι).Adj x y := by
    rw [indexedHypercubeGraph_adj]
    exact ⟨k, by simp [y, hx_k], fun j hj ↦ by simp [y, hj]⟩
  have hsub := trueFilter_subset_of_adj_of_card_le (τ.map_adj_iff.mpr hadj) (by
    rw [iso_card_trueFilter_eq τ h0 y, iso_card_trueFilter_eq τ h0 x, hy_card, hw]
    omega)
  rwa [ih (m + 1) (by omega) y hy_card, hy_filter] at hsub

/-- Every graph automorphism of `SimpleGraph.indexedHypercubeGraph ι` (for `[Finite ι]`) fixing
`fun _ ↦ false` is a coordinate permutation `x ↦ fun i ↦ x (σ i)`. -/
theorem exists_perm_of_indexedHypercubeGraph_iso_fix_false {ι : Type*} [Finite ι]
    (τ : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι)
    (h0 : τ (fun _ ↦ false) = fun _ ↦ false) :
    ∃ σ : Equiv.Perm ι, ∀ x i, τ x i = x (σ i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hbasis : ∀ i : ι, ∃ k : ι, τ (fun j ↦ decide (j = i)) = fun j ↦ decide (j = k) := by
    intro i
    have hadj : (indexedHypercubeGraph ι).Adj (fun _ ↦ false) (fun j ↦ decide (j = i)) :=
      adj_false_iff_exists_basis.mpr ⟨i, rfl⟩
    have hadj' : (indexedHypercubeGraph ι).Adj (fun _ ↦ false) (τ (fun j ↦ decide (j = i))) :=
      h0 ▸ τ.map_adj_iff.mpr hadj
    exact adj_false_iff_exists_basis.mp hadj'
  let ρ₀ : ι → ι := fun i ↦ Classical.choose (hbasis i)
  have hρ₀ : ∀ i : ι, τ (fun j ↦ decide (j = i)) = fun j ↦ decide (j = ρ₀ i) :=
    fun i ↦ Classical.choose_spec (hbasis i)
  have hρ_inj : Function.Injective ρ₀ := fun i₁ i₂ h ↦ by
    have hτ : τ (fun j ↦ decide (j = i₁)) = τ (fun j ↦ decide (j = i₂)) := by
      rw [hρ₀ i₁, hρ₀ i₂, h]
    exact basis_injective (τ.injective hτ)
  have hρ_surj : Function.Surjective ρ₀ := fun k ↦ by
    have h0_symm : τ.symm (fun _ ↦ false) = fun _ ↦ false := τ.symm_apply_eq.mpr h0.symm
    have hadj : (indexedHypercubeGraph ι).Adj (fun _ ↦ false) (fun j ↦ decide (j = k)) :=
      adj_false_iff_exists_basis.mpr ⟨k, rfl⟩
    have hadj' : (indexedHypercubeGraph ι).Adj (fun _ ↦ false)
        (τ.symm (fun j ↦ decide (j = k))) :=
      h0_symm ▸ τ.symm.map_adj_iff.mpr hadj
    obtain ⟨i, hi⟩ := adj_false_iff_exists_basis.mp hadj'
    have hEq : (fun j ↦ decide (j = ρ₀ i)) = fun j ↦ decide (j = k) := by
      rw [← hρ₀ i, ← hi, τ.apply_symm_apply]
    exact ⟨i, basis_injective hEq⟩
  let ρ : Equiv.Perm ι := Equiv.ofBijective ρ₀ ⟨hρ_inj, hρ_surj⟩
  have hρ : ∀ i : ι, τ (fun j ↦ decide (j = i)) = fun j ↦ decide (j = ρ i) := hρ₀
  have hsupp : ∀ (w : ℕ) (x : ι → Bool),
      #(Finset.univ.filter fun i ↦ x i = true) = w →
        (Finset.univ.filter fun i ↦ τ x i = true) =
          (Finset.univ.filter fun i ↦ x i = true).image ρ := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro x hw
      rcases w with _ | _ | m
      · have hemp : (Finset.univ.filter fun i ↦ x i = true) = ∅ := Finset.card_eq_zero.mp hw
        have hx0 : x = fun _ ↦ false := funext fun i ↦ by
          by_contra hne
          have hmem : i ∈ Finset.univ.filter fun j ↦ x j = true := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases hxi : x i <;> simp_all
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        rw [hx0, h0]
        simp
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
        have hx_basis : x = fun j ↦ decide (j = i) := funext fun j ↦ by
          have hj : (x j = true) = (j = i) := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              using congrArg (j ∈ ·) hi
          cases hxj : x j <;> by_cases hji : j = i <;> simp_all
        rw [hx_basis, hρ i]
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          decide_eq_true_eq]
        exact ⟨fun hji ↦ ⟨i, rfl, hji.symm⟩, fun ⟨k, hki, hkj⟩ ↦ by subst hki; exact hkj.symm⟩
      · have hgt : 1 < #(Finset.univ.filter fun i ↦ x i = true) := by omega
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt
        have hsub₁ := weight_step_erase_subset τ h0 ρ hw ih hi₁
        have hsub₂ := weight_step_erase_subset τ h0 ρ hw ih hi₂
        have hunion : (Finset.univ.filter fun i ↦ x i = true).erase i₁ ∪
            (Finset.univ.filter fun i ↦ x i = true).erase i₂ =
            Finset.univ.filter fun i ↦ x i = true := by
          ext k
          simp only [Finset.mem_union, Finset.mem_erase]
          refine ⟨fun h ↦ h.elim And.right And.right, fun hk ↦ ?_⟩
          by_cases hk₁ : k = i₁
          · subst hk₁; exact Or.inr ⟨hne, hk⟩
          · exact Or.inl ⟨hk₁, hk⟩
        have himg_sub : (Finset.univ.filter fun i ↦ x i = true).image ρ ⊆
            Finset.univ.filter fun i ↦ τ x i = true := by
          rw [← hunion, Finset.image_union]
          exact Finset.union_subset hsub₁ hsub₂
        refine (Finset.eq_of_subset_of_card_le himg_sub ?_).symm
        rw [Finset.card_image_of_injective _ ρ.injective, iso_card_trueFilter_eq τ h0 x]
  refine ⟨ρ⁻¹, fun x i ↦ ?_⟩
  have hmem : i ∈ Finset.univ.filter (fun j ↦ τ x j = true) ↔
      i ∈ (Finset.univ.filter fun j ↦ x j = true).image ρ := by
    rw [hsupp _ x rfl]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hmem
  have heqv : τ x i = true ↔ x (ρ⁻¹ i) = true := by
    refine hmem.trans ⟨fun ⟨j, hj, hji⟩ ↦ ?_, fun hx ↦ ⟨ρ⁻¹ i, hx, by simp⟩⟩
    have hj' : j = ρ⁻¹ i := by rw [← hji]; simp
    rwa [← hj']
  cases hτ : τ x i <;> cases hx : x (ρ⁻¹ i) <;> simp_all

/-- **Harary's characterization (existence)**: over a finite index type `ι`, every graph
automorphism of `SimpleGraph.indexedHypercubeGraph ι` acts by a coordinate permutation followed by a
bitwise XOR flip. -/
theorem exists_perm_xor_of_indexedHypercubeGraph_iso {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) :
    ∃ (σ : Equiv.Perm ι) (a : ι → Bool), ∀ x i, π x i = xor (x (σ i)) (a i) := by
  let a : ι → Bool := π (fun _ ↦ false)
  let τ : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι :=
    π.trans (hypercubePermFlip 1 a)
  have h0 : τ (fun _ ↦ false) = fun _ ↦ false := funext fun i ↦ by
    simp only [τ, RelIso.trans_apply, hypercubePermFlip_apply, Equiv.Perm.one_apply, a,
      Bool.xor_self]
  obtain ⟨σ, hσ⟩ := exists_perm_of_indexedHypercubeGraph_iso_fix_false τ h0
  refine ⟨σ, a, fun x i ↦ ?_⟩
  have hτ : τ x i = xor (π x i) (a i) := rfl
  rw [← bool_xor_xor_cancel (π x i) (a i), ← hτ, hσ x i]

/-- **Harary's characterization (existence and uniqueness)**: over a finite index type `ι`, every
graph automorphism of `SimpleGraph.indexedHypercubeGraph ι` is uniquely represented by a pair
`(σ, a) : Equiv.Perm ι × (ι → Bool)`. -/
theorem existsUnique_perm_xor_of_indexedHypercubeGraph_iso {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) :
    ∃! p : Equiv.Perm ι × (ι → Bool), ∀ x i, π x i = xor (x (p.1 i)) (p.2 i) := by
  obtain ⟨σ, a, h⟩ := exists_perm_xor_of_indexedHypercubeGraph_iso π
  refine ⟨(σ, a), h, fun ⟨σ', a'⟩ h' ↦ ?_⟩
  have hEq : hypercubePermFlip σ' a' = hypercubePermFlip σ a := RelIso.ext fun x ↦ funext fun i ↦
    (h' x i).symm.trans (h x i)
  exact hypercubePermFlip_injective ι hEq

/-- **Harary's characterization (`iff` form)**: over a finite index type `ι`, a permutation
`f : Equiv.Perm (ι → Bool)` of hypercube vertices preserves adjacency in
`SimpleGraph.indexedHypercubeGraph ι` if and only if it is induced by a coordinate permutation and
bitwise XOR flip. -/
theorem indexedHypercubeGraph_iso_iff_exists_perm_xor {ι : Type*} [Finite ι]
    (f : Equiv.Perm (ι → Bool)) :
    (∀ x y, (indexedHypercubeGraph ι).Adj (f x) (f y) ↔ (indexedHypercubeGraph ι).Adj x y) ↔
      ∃ (σ : Equiv.Perm ι) (a : ι → Bool), ∀ x i, f x i = xor (x (σ i)) (a i) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, a, h⟩ x y ↦ ?_⟩
  · let π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι := ⟨f, h _ _⟩
    exact exists_perm_xor_of_indexedHypercubeGraph_iso π
  · have hfun : f = (hypercubePermFlip σ a : (ι → Bool) → (ι → Bool)) :=
      funext fun x ↦ funext fun i ↦ h x i
    rw [hfun]
    exact (hypercubePermFlip σ a).map_adj_iff

/-- Every automorphism of `SimpleGraph.indexedHypercubeGraph ι` over `[Finite ι]` equals
`SimpleGraph.hypercubePermFlip σ a` for some `σ` and `a`. -/
theorem indexedHypercubeGraph_iso_eq_hypercubePermFlip {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) :
    ∃ (σ : Equiv.Perm ι) (a : ι → Bool), π = hypercubePermFlip σ a := by
  obtain ⟨σ, a, h⟩ := exists_perm_xor_of_indexedHypercubeGraph_iso π
  exact ⟨σ, a, RelIso.ext fun x ↦ funext fun i ↦ h x i⟩

/-- Canonical coordinate-permutation and bit-flip pair `(σ, a)` representing an automorphism
`π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι`. -/
noncomputable def indexedHypercubePermFlipPair {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) : Equiv.Perm ι × (ι → Bool) :=
  Classical.choose (existsUnique_perm_xor_of_indexedHypercubeGraph_iso π).exists

/-- Definitional expansion of `SimpleGraph.indexedHypercubePermFlipPair`. -/
theorem indexedHypercubePermFlipPair_def {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) :
    indexedHypercubePermFlipPair π =
      Classical.choose (existsUnique_perm_xor_of_indexedHypercubeGraph_iso π).exists := rfl

/-- Pointwise representation property of `SimpleGraph.indexedHypercubePermFlipPair`. -/
theorem indexedHypercubePermFlipPair_spec {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) (x : ι → Bool) (i : ι) :
    π x i =
      xor (x ((indexedHypercubePermFlipPair π).1 i)) ((indexedHypercubePermFlipPair π).2 i) :=
  Classical.choose_spec (existsUnique_perm_xor_of_indexedHypercubeGraph_iso π).exists x i

/-- Uniqueness property of `SimpleGraph.indexedHypercubePermFlipPair`. -/
theorem indexedHypercubePermFlipPair_eq {ι : Type*} [Finite ι]
    {π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι}
    {σ : Equiv.Perm ι} {a : ι → Bool} (h : ∀ x i, π x i = xor (x (σ i)) (a i)) :
    indexedHypercubePermFlipPair π = (σ, a) :=
  (existsUnique_perm_xor_of_indexedHypercubeGraph_iso π).unique
    (indexedHypercubePermFlipPair_spec π) h

/-- The flip vector component of `SimpleGraph.indexedHypercubePermFlipPair π` equals
`π (fun _ ↦ false)`. -/
theorem indexedHypercubePermFlipPair_snd {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) :
    (indexedHypercubePermFlipPair π).2 = π (fun _ ↦ false) := funext fun i ↦ by
  simpa only [Bool.false_xor] using (indexedHypercubePermFlipPair_spec π (fun _ ↦ false) i).symm

/-- Reconstructing `π` from `SimpleGraph.indexedHypercubePermFlipPair π`. -/
@[simp]
theorem hypercubePermFlip_indexedHypercubePermFlipPair {ι : Type*} [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) :
    hypercubePermFlip (indexedHypercubePermFlipPair π).1 (indexedHypercubePermFlipPair π).2 =
      π :=
  RelIso.ext fun x ↦ funext fun i ↦ (indexedHypercubePermFlipPair_spec π x i).symm

/-- Equivalence between `indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι` and
`Equiv.Perm ι × (ι → Bool)` over any `[Finite ι]`. -/
noncomputable def indexedHypercubeAutEquivProd (ι : Type*) [Finite ι] :
    (indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) ≃ Equiv.Perm ι × (ι → Bool) where
  toFun := indexedHypercubePermFlipPair
  invFun p := hypercubePermFlip p.1 p.2
  left_inv := hypercubePermFlip_indexedHypercubePermFlipPair
  right_inv _ := indexedHypercubePermFlipPair_eq fun _ _ ↦ rfl

/-- Evaluation of `SimpleGraph.indexedHypercubeAutEquivProd`. -/
theorem indexedHypercubeAutEquivProd_apply (ι : Type*) [Finite ι]
    (π : indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) :
    indexedHypercubeAutEquivProd ι π = indexedHypercubePermFlipPair π := rfl

/-- Inverse evaluation of `SimpleGraph.indexedHypercubeAutEquivProd`. -/
@[simp, grind =]
theorem indexedHypercubeAutEquivProd_symm_apply (ι : Type*) [Finite ι]
    (p : Equiv.Perm ι × (ι → Bool)) :
    (indexedHypercubeAutEquivProd ι).symm p = hypercubePermFlip p.1 p.2 := rfl

/-- Exact automorphism count of `SimpleGraph.indexedHypercubeGraph ι` for any finite index type. -/
theorem card_indexedHypercubeGraph_iso (ι : Type*) [Fintype ι]
    [Fintype (indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι)] :
    Fintype.card (indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) =
      2 ^ Fintype.card ι * (Fintype.card ι).factorial := by
  classical
  rw [Fintype.card_congr (indexedHypercubeAutEquivProd ι), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_bool, mul_comm]

/-- `Nat.card` automorphism count of `SimpleGraph.indexedHypercubeGraph ι`. -/
theorem natCard_indexedHypercubeGraph_iso (ι : Type*) [Fintype ι] :
    Nat.card (indexedHypercubeGraph ι ≃g indexedHypercubeGraph ι) =
      2 ^ Fintype.card ι * (Fintype.card ι).factorial := by
  classical
  rw [Nat.card_congr (indexedHypercubeAutEquivProd ι), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool, mul_comm]

/-- **Harary's characterization for $Q_n$ (existence)**: every automorphism of
`SimpleGraph.hypercubeGraph n` acts by a coordinate permutation and bitwise XOR flip. -/
theorem exists_perm_xor_of_hypercubeGraph_iso {n : ℕ} (π : hypercubeGraph n ≃g hypercubeGraph n) :
    ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool), ∀ x i, π x i = xor (x (σ i)) (a i) :=
  exists_perm_xor_of_indexedHypercubeGraph_iso π

/-- **Harary's characterization for $Q_n$ (existence and uniqueness)**: every automorphism of
`SimpleGraph.hypercubeGraph n` is uniquely represented by
`(σ, a) : Equiv.Perm (Fin n) × (Fin n → Bool)`. -/
theorem existsUnique_perm_xor_of_hypercubeGraph_iso {n : ℕ}
    (π : hypercubeGraph n ≃g hypercubeGraph n) :
    ∃! p : Equiv.Perm (Fin n) × (Fin n → Bool), ∀ x i, π x i = xor (x (p.1 i)) (p.2 i) :=
  existsUnique_perm_xor_of_indexedHypercubeGraph_iso π

/-- **Harary's characterization for $Q_n$ (`iff` form)**: a permutation of `Fin n → Bool`
preserves adjacency in `SimpleGraph.hypercubeGraph n` if and only if it is induced by a coordinate
permutation and bitwise XOR flip. -/
theorem hypercubeGraph_iso_iff_exists_perm_xor {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) :
    (∀ x y, (hypercubeGraph n).Adj (f x) (f y) ↔ (hypercubeGraph n).Adj x y) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool), ∀ x i, f x i = xor (x (σ i)) (a i) :=
  indexedHypercubeGraph_iso_iff_exists_perm_xor f

/-- Equivalence between `hypercubeGraph n ≃g hypercubeGraph n` and the hyperoctahedral group
`SignedPerm n` ($B_n \cong C_2 \wr S_n$). -/
noncomputable def hypercubeAutEquivSignedPerm (n : ℕ) :
    (hypercubeGraph n ≃g hypercubeGraph n) ≃ SignedPerm n where
  toFun π :=
    ⟨(indexedHypercubePermFlipPair π).1⁻¹,
      fun k ↦ π (fun _ ↦ false) ((indexedHypercubePermFlipPair π).1⁻¹ k)⟩
  invFun g := hypercubeAutOfSignedPerm g
  left_inv π := by
    ext x i
    simp only [hypercubeAutOfSignedPerm_apply, inv_inv, Equiv.Perm.coe_inv,
      Equiv.symm_apply_apply]
    have hsnd : π (fun _ ↦ false) i = (indexedHypercubePermFlipPair
        (π : indexedHypercubeGraph (Fin n) ≃g indexedHypercubeGraph (Fin n))).2 i :=
      (congrFun (indexedHypercubePermFlipPair_snd
        (π : indexedHypercubeGraph (Fin n) ≃g indexedHypercubeGraph (Fin n))) i).symm
    have hspec := indexedHypercubePermFlipPair_spec
      (π : indexedHypercubeGraph (Fin n) ≃g indexedHypercubeGraph (Fin n)) x i
    exact (congrArg (xor (x ((indexedHypercubePermFlipPair
      (π : indexedHypercubeGraph (Fin n) ≃g indexedHypercubeGraph (Fin n))).1 i))) hsnd).trans
      hspec.symm
  right_inv g := by
    have hpair : indexedHypercubePermFlipPair (hypercubeAutOfSignedPerm g) =
        (g.perm⁻¹, fun i ↦ g.sign (g.perm⁻¹ i)) :=
      indexedHypercubePermFlipPair_eq fun _ _ ↦ rfl
    refine SignedPerm.ext ?_ (funext fun k ↦ ?_)
    · simp [hpair]
    · simp [hpair]

/-- Pointwise evaluation of `SimpleGraph.hypercubeAutEquivSignedPerm`. -/
theorem hypercubeAutEquivSignedPerm_apply (n : ℕ) (π : hypercubeGraph n ≃g hypercubeGraph n) :
    hypercubeAutEquivSignedPerm n π =
      ⟨(indexedHypercubePermFlipPair π).1⁻¹,
        fun k ↦ π (fun _ ↦ false) ((indexedHypercubePermFlipPair π).1⁻¹ k)⟩ := rfl

/-- Inverse evaluation of `SimpleGraph.hypercubeAutEquivSignedPerm`. -/
@[simp, grind =]
theorem hypercubeAutEquivSignedPerm_symm_apply (n : ℕ) (g : SignedPerm n) :
    (hypercubeAutEquivSignedPerm n).symm g = hypercubeAutOfSignedPerm g := rfl

/-- Cancellation `hypercubeAutEquivSignedPerm n (hypercubeAutOfSignedPerm g) = g`. -/
@[simp]
theorem hypercubeAutEquivSignedPerm_hypercubeAutOfSignedPerm {n : ℕ} (g : SignedPerm n) :
    hypercubeAutEquivSignedPerm n (hypercubeAutOfSignedPerm g) = g :=
  (hypercubeAutEquivSignedPerm n).right_inv g

/-- Cancellation `hypercubeAutOfSignedPerm (hypercubeAutEquivSignedPerm n π) = π`. -/
@[simp]
theorem hypercubeAutOfSignedPerm_hypercubeAutEquivSignedPerm {n : ℕ}
    (π : hypercubeGraph n ≃g hypercubeGraph n) :
    hypercubeAutOfSignedPerm (hypercubeAutEquivSignedPerm n π) = π :=
  (hypercubeAutEquivSignedPerm n).left_inv π

/-- `SimpleGraph.hypercubeAutEquivSignedPerm` converts `RelIso.trans` into reversed multiplication
in `SignedPerm n`. -/
@[simp]
theorem hypercubeAutEquivSignedPerm_map_trans (n : ℕ)
    (π₁ π₂ : hypercubeGraph n ≃g hypercubeGraph n) :
    hypercubeAutEquivSignedPerm n (π₁.trans π₂) =
      hypercubeAutEquivSignedPerm n π₂ * hypercubeAutEquivSignedPerm n π₁ := by
  apply hypercubeAutOfSignedPerm_injective n
  rw [hypercubeAutOfSignedPerm_trans, hypercubeAutOfSignedPerm_hypercubeAutEquivSignedPerm,
    hypercubeAutOfSignedPerm_hypercubeAutEquivSignedPerm,
    hypercubeAutOfSignedPerm_hypercubeAutEquivSignedPerm]

/-- `SimpleGraph.hypercubeAutEquivSignedPerm` preserves group multiplication. -/
@[simp]
theorem hypercubeAutEquivSignedPerm_map_mul (n : ℕ)
    (π₁ π₂ : hypercubeGraph n ≃g hypercubeGraph n) :
    hypercubeAutEquivSignedPerm n (π₁ * π₂) =
      hypercubeAutEquivSignedPerm n π₁ * hypercubeAutEquivSignedPerm n π₂ :=
  hypercubeAutEquivSignedPerm_map_trans n π₂ π₁

/-- `SimpleGraph.hypercubeAutEquivSignedPerm` sends the identity automorphism to `1`. -/
@[simp]
theorem hypercubeAutEquivSignedPerm_map_one (n : ℕ) :
    hypercubeAutEquivSignedPerm n 1 = 1 := by
  apply hypercubeAutOfSignedPerm_injective n
  simp

/-- `SimpleGraph.hypercubeAutEquivSignedPerm` sends `Iso.refl` to `1`. -/
@[simp]
theorem hypercubeAutEquivSignedPerm_map_refl (n : ℕ) :
    hypercubeAutEquivSignedPerm n Iso.refl = 1 :=
  hypercubeAutEquivSignedPerm_map_one n

/-- Group isomorphism `(hypercubeGraph n ≃g hypercubeGraph n) ≃* SignedPerm n` identifying the
automorphism group of the $n$-cube with the hyperoctahedral group $B_n$. -/
noncomputable def hypercubeAutMulEquivSignedPerm (n : ℕ) :
    (hypercubeGraph n ≃g hypercubeGraph n) ≃* SignedPerm n where
  toEquiv := hypercubeAutEquivSignedPerm n
  map_mul' := hypercubeAutEquivSignedPerm_map_mul n

/-- Pointwise evaluation of `SimpleGraph.hypercubeAutMulEquivSignedPerm`. -/
theorem hypercubeAutMulEquivSignedPerm_apply (n : ℕ)
    (π : hypercubeGraph n ≃g hypercubeGraph n) :
    hypercubeAutMulEquivSignedPerm n π = hypercubeAutEquivSignedPerm n π := rfl

/-- Inverse evaluation of `SimpleGraph.hypercubeAutMulEquivSignedPerm`. -/
@[simp, grind =]
theorem hypercubeAutMulEquivSignedPerm_symm_apply (n : ℕ) (g : SignedPerm n) :
    (hypercubeAutMulEquivSignedPerm n).symm g = hypercubeAutOfSignedPerm g := rfl

/-- Cancellation `hypercubeAutMulEquivSignedPerm n (hypercubeAutOfSignedPerm g) = g`. -/
@[simp]
theorem hypercubeAutMulEquivSignedPerm_hypercubeAutOfSignedPerm {n : ℕ} (g : SignedPerm n) :
    hypercubeAutMulEquivSignedPerm n (hypercubeAutOfSignedPerm g) = g :=
  hypercubeAutEquivSignedPerm_hypercubeAutOfSignedPerm g

/-- Finite type instance for `hypercubeGraph n ≃g hypercubeGraph n` induced via `SignedPerm n`. -/
noncomputable instance instFintypeHypercubeGraphIso (n : ℕ) :
    Fintype (hypercubeGraph n ≃g hypercubeGraph n) :=
  Fintype.ofEquiv (SignedPerm n) (hypercubeAutEquivSignedPerm n).symm

/-- Exact cardinality of the automorphism group of $Q_n$:
`Fintype.card (hypercubeGraph n ≃g hypercubeGraph n) = 2 ^ n * n.factorial`. -/
theorem card_hypercubeGraph_iso (n : ℕ) [Fintype (hypercubeGraph n ≃g hypercubeGraph n)] :
    Fintype.card (hypercubeGraph n ≃g hypercubeGraph n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (hypercubeAutEquivSignedPerm n), SignedPerm.card_eq]

/-- `Nat.card` version of `SimpleGraph.card_hypercubeGraph_iso`. -/
theorem natCard_hypercubeGraph_iso (n : ℕ) :
    Nat.card (hypercubeGraph n ≃g hypercubeGraph n) = 2 ^ n * n.factorial := by
  rw [Nat.card_eq_fintype_card, card_hypercubeGraph_iso]

end HararyCharacterization

/-! ### 3. Domain-Authentic Witnesses (`n = 0, 1, 2, 3`) -/

section Witnesses

/-- Boundary witness (`n = 0`): `hypercubeGraph 0` has a unique automorphism (`Iso.refl`). -/
noncomputable instance instUniqueHypercubeGraphIsoZero :
    Unique (hypercubeGraph 0 ≃g hypercubeGraph 0) where
  default := 1
  uniq π := by
    apply (hypercubeAutEquivSignedPerm 0).injective
    exact SignedPerm.ext (Subsingleton.elim _ _) (funext fun i ↦ Fin.elim0 i)

/-- Boundary witness (`n = 0`): `Fintype.card (hypercubeGraph 0 ≃g hypercubeGraph 0) = 1`. -/
theorem card_hypercubeGraph_iso_zero :
    Fintype.card (hypercubeGraph 0 ≃g hypercubeGraph 0) = 1 := by
  rw [card_hypercubeGraph_iso 0]
  decide

/-- Boundary witness (`n = 1`): `hypercubeGraph 1` has a nontrivial automorphism (bit flip). -/
theorem nontrivial_hypercubeGraph_iso_one :
    Nontrivial (hypercubeGraph 1 ≃g hypercubeGraph 1) := by
  refine ⟨⟨1, hypercubeGraphPermFlip 1 (fun _ ↦ true), fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun φ : hypercubeGraph 1 ≃g hypercubeGraph 1 ↦ φ (fun _ ↦ false) 0) h
  simp at h0

/-- Boundary witness (`n = 1`): `Fintype.card (hypercubeGraph 1 ≃g hypercubeGraph 1) = 2`. -/
theorem card_hypercubeGraph_iso_one :
    Fintype.card (hypercubeGraph 1 ≃g hypercubeGraph 1) = 2 := by
  rw [card_hypercubeGraph_iso 1]
  decide

/-- Boundary witness (`n = 1`): the automorphism group of `hypercubeGraph 1` is abelian. -/
theorem hypercubeGraph_iso_one_comm (π₁ π₂ : hypercubeGraph 1 ≃g hypercubeGraph 1) :
    π₁ * π₂ = π₂ * π₁ := by
  apply (hypercubeAutEquivSignedPerm 1).injective
  simp only [hypercubeAutEquivSignedPerm_map_mul]
  have h1 : (hypercubeAutEquivSignedPerm 1 π₁).perm = 1 := Subsingleton.elim _ _
  have h2 : (hypercubeAutEquivSignedPerm 1 π₂).perm = 1 := Subsingleton.elim _ _
  refine SignedPerm.ext (Subsingleton.elim _ _) (funext fun i ↦ ?_)
  fin_cases i
  simp only [SignedPerm.mul_sign, h1, h2, Equiv.Perm.one_apply, Bool.xor_comm]

/-- Non-degenerate witness (`n = 2`): `Fintype.card (hypercubeGraph 2 ≃g hypercubeGraph 2) = 8`. -/
theorem card_hypercubeGraph_iso_two :
    Fintype.card (hypercubeGraph 2 ≃g hypercubeGraph 2) = 8 := by
  rw [card_hypercubeGraph_iso 2]
  decide

/-- Positive witness on `n = 2`: swapping coordinates gives a non-identity automorphism of
`hypercubeGraph 2`. -/
theorem hypercubeGraph_two_swap_ne_one :
    hypercubeGraphPermFlip (Equiv.swap (0 : Fin 2) 1) (fun _ ↦ false) ≠ 1 := by
  intro h
  have h0 := congrArg (fun φ : hypercubeGraph 2 ≃g hypercubeGraph 2 ↦
    φ (fun i ↦ decide (i = 0)) 0) h
  simp at h0

/-- Positive witness on `n = 2`: flipping coordinate `0` gives a non-identity automorphism of
`hypercubeGraph 2`. -/
theorem hypercubeGraph_two_flip_ne_one :
    hypercubeGraphPermFlip (1 : Equiv.Perm (Fin 2)) (fun i ↦ i == 0) ≠ 1 := by
  intro h
  have h0 := congrArg (fun φ : hypercubeGraph 2 ≃g hypercubeGraph 2 ↦ φ (fun _ ↦ false) 0) h
  simp at h0

/-- Non-abelianness witness via `SignedPerm 2`: flipping coordinate `0` and swapping the two
coordinates do not commute in `SignedPerm 2` or under `SimpleGraph.hypercubeAutOfSignedPerm`. -/
theorem exists_signedPerm_two_aut_noncomm :
    ∃ g h : SignedPerm 2,
      hypercubeAutOfSignedPerm g * hypercubeAutOfSignedPerm h ≠
        hypercubeAutOfSignedPerm h * hypercubeAutOfSignedPerm g := by
  let g : SignedPerm 2 := ⟨1, fun i ↦ i == 0⟩
  let h : SignedPerm 2 := ⟨Equiv.swap 0 1, fun _ ↦ false⟩
  refine ⟨g, h, fun heq ↦ ?_⟩
  have h0 := congrArg (fun φ : hypercubeGraph 2 ≃g hypercubeGraph 2 ↦
    φ (fun _ ↦ false) 0) heq
  simp [g, h] at h0

/-- Non-abelianness of the automorphism group of `hypercubeGraph 2`. -/
theorem exists_hypercubeGraph_iso_noncomm_fin_two :
    ∃ π₁ π₂ : hypercubeGraph 2 ≃g hypercubeGraph 2, π₁ * π₂ ≠ π₂ * π₁ := by
  obtain ⟨g, h, hne⟩ := exists_signedPerm_two_aut_noncomm
  exact ⟨hypercubeAutOfSignedPerm g, hypercubeAutOfSignedPerm h, hne⟩

/-- Negative witness on `n = 2`: swapping `(false, false)` with `(true, false)` is a vertex
permutation of `Fin 2 → Bool` not realized by any graph automorphism of `hypercubeGraph 2`. -/
theorem not_exists_iso_toEquiv_swap_zero_unit_fin_two :
    ¬ ∃ φ : hypercubeGraph 2 ≃g hypercubeGraph 2,
      φ.toEquiv = Equiv.swap (fun _ : Fin 2 ↦ false) (fun i : Fin 2 ↦ decide (i = 0)) := by
  rintro ⟨φ, hφ⟩
  let x₀ : Fin 2 → Bool := fun _ ↦ false
  let e₀ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let e₁ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  have hadj : (hypercubeGraph 2).Adj e₁ x₀ := by
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
    decide
  have hadj' : (hypercubeGraph 2).Adj (φ e₁) (φ x₀) := φ.map_adj_iff.mpr hadj
  have he1 : φ e₁ = e₁ := by
    have h1 : φ e₁ = Equiv.swap x₀ e₀ e₁ := congrArg (fun f : Equiv.Perm (Fin 2 → Bool) ↦ f e₁) hφ
    have hne0 : e₁ ≠ x₀ := by decide
    have hne1 : e₁ ≠ e₀ := by decide
    simpa [Equiv.swap_apply_of_ne_of_ne hne0 hne1] using h1
  have hx0 : φ x₀ = e₀ := by
    have h0 : φ x₀ = Equiv.swap x₀ e₀ x₀ := congrArg (fun f : Equiv.Perm (Fin 2 → Bool) ↦ f x₀) hφ
    simpa [Equiv.swap_apply_left] using h0
  rw [he1, hx0, hypercubeGraph_adj_iff_hammingDist_eq_one] at hadj'
  revert hadj'
  decide

/-- Positive diagonal-reflection witness on `n = 2`: swapping `(false, false)` and `(true, true)`
*is* a graph automorphism of `hypercubeGraph 2`, realized by
`hypercubeGraphPermFlip (Equiv.swap 0 1) (fun _ ↦ true)`. -/
theorem antipodal_swap_fin_two_eq_hypercubeGraphPermFlip :
    (hypercubeGraphPermFlip (Equiv.swap (0 : Fin 2) 1) (fun _ ↦ true)).toEquiv =
      Equiv.swap (fun _ : Fin 2 ↦ false) (fun _ ↦ true) := by
  ext x i
  have hx : x = fun j ↦ if j = 0 then x 0 else x 1 := funext fun j ↦ by fin_cases j <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  cases a <;> cases b <;> fin_cases i <;> decide

/-- Negative witness on `n = 3`: swapping `fun _ ↦ false` and `fun _ ↦ true` in `Fin 3 → Bool`
is not realized by any graph automorphism of `hypercubeGraph 3`. -/
theorem not_exists_iso_toEquiv_antipodal_swap_fin_three :
    ¬ ∃ φ : hypercubeGraph 3 ≃g hypercubeGraph 3,
      φ.toEquiv = Equiv.swap (fun _ : Fin 3 ↦ false) (fun _ ↦ true) := by
  rintro ⟨φ, hφ⟩
  let x₀ : Fin 3 → Bool := fun _ ↦ false
  let x₁ : Fin 3 → Bool := fun _ ↦ true
  let e₀ : Fin 3 → Bool := fun i ↦ decide (i = 0)
  have hadj : (hypercubeGraph 3).Adj e₀ x₀ := by
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
    decide
  have hadj' : (hypercubeGraph 3).Adj (φ e₀) (φ x₀) := φ.map_adj_iff.mpr hadj
  have he0 : φ e₀ = e₀ := by
    have h1 : φ e₀ = Equiv.swap x₀ x₁ e₀ := congrArg (fun f : Equiv.Perm (Fin 3 → Bool) ↦ f e₀) hφ
    have hne0 : e₀ ≠ x₀ := by decide
    have hne1 : e₀ ≠ x₁ := by decide
    simpa [Equiv.swap_apply_of_ne_of_ne hne0 hne1] using h1
  have hx0 : φ x₀ = x₁ := by
    have h0 : φ x₀ = Equiv.swap x₀ x₁ x₀ := congrArg (fun f : Equiv.Perm (Fin 3 → Bool) ↦ f x₀) hφ
    simpa [Equiv.swap_apply_left] using h0
  rw [he0, hx0, hypercubeGraph_adj_iff_hammingDist_eq_one] at hadj'
  revert hadj'
  decide

/-- Existence of a vertex permutation `Fin 2 → Bool ≃ Fin 2 → Bool` not realized by any graph
automorphism of `SimpleGraph.hypercubeGraph 2`. -/
theorem exists_perm_fin_two_bool_not_realized_by_iso :
    ∃ π : Equiv.Perm (Fin 2 → Bool), ¬ ∃ φ : hypercubeGraph 2 ≃g hypercubeGraph 2, φ.toEquiv = π :=
  ⟨Equiv.swap (fun _ : Fin 2 ↦ false) (fun i : Fin 2 ↦ decide (i = 0)),
    not_exists_iso_toEquiv_swap_zero_unit_fin_two⟩

end Witnesses

end SimpleGraph
