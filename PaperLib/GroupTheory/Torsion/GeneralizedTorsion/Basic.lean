module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Solvable

/-!
# Generalized Torsion, Positive Generalized Identities, and Infinite-Order Generation

This module develops right-conjugate group words `PaperLib.Group.evalConjWord`, generalized torsion
elements (`PaperLib.Group.IsGeneralizedTorsion`), the generalized torsion subset
(`PaperLib.Group.generalizedTorsion`), generalized torsion groups
(`PaperLib.Group.IsGeneralizedTorsionGroup`), generalized element order
(`PaperLib.Group.generalizedOrder`), positive generalized identities on groups and subsets
(`PaperLib.Group.HasPosGenIdentityOfDeg`, `PaperLib.Group.HasPosGenIdentity`,
`PaperLib.Group.minPosGenIdentityDeg`, `PaperLib.Group.HasSubsetPosGenIdentityOfDeg`,
`PaperLib.Group.HasSubsetPosGenIdentity`), the canonical open squarefree positive generalized
identity conjecture (`PaperLib.Group.SquarefreePosGenIdentityConjecture`), Sherman's 1974
infinite-order generation theorem
(`PaperLib.Group.closure_not_isOfFinOrder_eq_top_of_forall_torsion_conj_prod_ne_one`), and concrete
benchmark witnesses on `Multiplicative ℤ` and `Equiv.Perm (Fin 3)`.

## Main declarations

* `PaperLib.Group.evalConjWord`, `PaperLib.Group.compConjWord`, `PaperLib.Group.powConjWord`:
  right-conjugate word evaluation $w_c(x) = \prod_{i=0}^{k-1} c_i^{-1} x c_i$, composition of
  conjugate words, and power-word composition preserving subgroup membership.
* `PaperLib.Group.IsGeneralizedTorsion`, `PaperLib.Group.generalizedTorsion`,
  `PaperLib.Group.IsGeneralizedTorsionGroup`: generalized torsion elements, subsets, and groups,
  with root closure, characteristicity
  (`PaperLib.Subgroup.characteristic_of_coe_eq_generalizedTorsion`),
  coincidence with `IsOfFinOrder` in abelian groups
  (`PaperLib.CommGroup.isGeneralizedTorsion_iff_isOfFinOrder`), and triviality in bi-ordered groups
  (`PaperLib.Group.not_isGeneralizedTorsion_of_ne_one`,
  `PaperLib.Group.generalizedTorsion_eq_singleton_one`).
* `PaperLib.Group.generalizedOrder`: minimal positive degree of a trivializing right-conjugate word
  (with `0` outside generalized torsion), including `PaperLib.Group.generalizedOrder_one`,
  `PaperLib.Group.two_le_generalizedOrder_of_ne_one`, and
  `PaperLib.Group.generalizedOrder_eq_two_iff`.
* `PaperLib.Group.HasPosGenIdentityOfDeg`, `PaperLib.Group.HasPosGenIdentity`,
  `PaperLib.Group.minPosGenIdentityDeg`, `PaperLib.Group.HasSubsetPosGenIdentityOfDeg`,
  `PaperLib.Group.HasSubsetPosGenIdentity`: uniform positive generalized identities on groups and
  subsets, closure under positive multiples and surjective homomorphisms, center-exponent
  divisibility (`PaperLib.Group.exponent_center_dvd_of_hasPosGenIdentityOfDeg`), bounded-exponent
  sufficiency, and exact degree-1 and degree-2 characterizations
  (`PaperLib.Group.hasPosGenIdentityOfDeg_one_iff_subsingleton`,
  `PaperLib.Group.hasPosGenIdentityOfDeg_two_iff`).
* `PaperLib.Group.SquarefreePosGenIdentityConjecture`,
  `PaperLib.Group.finite_of_hasPosGenIdentityOfDeg_one`,
  `PaperLib.Group.SquarefreePosGenIdentityConjecture.finite_of_fg_of_isSolvable`: canonical open
  conjecture on finiteness of finitely generated solvable groups satisfying a squarefree-degree
  positive generalized identity, unconditional $n = 1$ theorem, and universe-polymorphic
  elimination.
* `PaperLib.Group.mul_pow_eq_pow_mul_evalConjWord`,
  `PaperLib.Group.closure_not_isOfFinOrder_eq_top_of_forall_torsion_conj_prod_ne_one`,
  `PaperLib.Group.closure_not_isOfFinOrder_eq_top_of_not_isGeneralizedTorsion`: Sherman's theorem
  generating a group by its elements of infinite order.
* Concrete witnesses on `Multiplicative ℤ` and `Equiv.Perm (Fin 3)`.

## References

* A. Clay and D. Rolfsen, *Ordered Groups and Topology*, Graduate Studies in Mathematics 176,
  American Mathematical Society, Providence, RI, 2016, doi:10.1090/gsm/176.
* L. Fuchs, *Partially Ordered Algebraic Systems*, Dover Publications, Mineola, NY, 2011,
  ISBN 0-486-48387-8.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  80, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4419-8594-1.
* G. J. Sherman, *When do the Periodic Elements of a Group Form a Subgroup?*, Mathematics Magazine
  47 (1974), no. 5, 279–281, doi:10.1080/0025570x.1974.11976422.
* G. Endimioni, *On Certain Classes of Generalized Periodic Groups*, in *Ischia Group Theory 2006*,
  World Scientific Publishing, 2007, pp. 93–102, doi:10.1142/9789812708670_0010.
* A. Abdollahi, B. Daoud, M. Farrokhi D. G., and Y. Guerboussa, *Groups of prime generalized
  exponent*, International Journal of Algebra and Computation 27 (2017), no. 7, 849–862,
  doi:10.1142/s0218196717500400.
* R. Bastos and L. Mendonça, *Generalized torsion elements in infinite groups*, Proceedings of the
  American Mathematical Society 153 (2025), no. 12, 5171–5181, doi:10.1090/proc/17454.
* Júlia Kato, Douglas Silva, *Generalized torsion in triangular matrix groups*, arXiv:2606.10168
  (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib

namespace Group

section ConjWord

/-- Evaluate the right-conjugate word with coefficient tuple `c : Fin k → G` at `x : G`, given by
the ordered product $\prod_{i=0}^{k-1} c_i^{-1} x c_i$. -/
def evalConjWord {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (x : G) : G :=
  (List.ofFn fun i ↦ (c i)⁻¹ * x * c i).prod

/-- Definitional unfolding of `PaperLib.Group.evalConjWord`. -/
theorem evalConjWord_def {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (x : G) :
    evalConjWord c x = (List.ofFn fun i ↦ (c i)⁻¹ * x * c i).prod := by
  rfl

/-- Evaluating the empty right-conjugate word (`k = 0`) yields `1`. -/
@[simp, grind =]
theorem evalConjWord_zero {G : Type*} [Group G] (c : Fin 0 → G) (x : G) :
    evalConjWord c x = 1 := by
  simp [evalConjWord_def]

/-- Evaluating any right-conjugate word at `1` yields `1`. -/
@[simp, grind =]
theorem evalConjWord_one_right {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) :
    evalConjWord c (1 : G) = 1 := by
  simp [evalConjWord_def]

/-- Evaluating a degree-`1` right-conjugate word reduces to single right conjugation
`(c 0)⁻¹ * x * c 0`. -/
theorem evalConjWord_fin_one {G : Type*} [Group G] (c : Fin 1 → G) (x : G) :
    evalConjWord c x = (c 0)⁻¹ * x * c 0 := by
  simp [evalConjWord_def]

/-- Head-tail decomposition of `PaperLib.Group.evalConjWord` on `Fin (k + 1)`. -/
theorem evalConjWord_succ {G : Type*} [Group G] {k : ℕ} (c : Fin (k + 1) → G) (x : G) :
    evalConjWord c x = (c 0)⁻¹ * x * c 0 * evalConjWord (fun i : Fin k ↦ c i.succ) x := by
  rw [evalConjWord_def, List.ofFn_succ, List.prod_cons, ← evalConjWord_def]

/-- Last-element decomposition of `PaperLib.Group.evalConjWord` on `Fin (k + 1)`. -/
theorem evalConjWord_snoc {G : Type*} [Group G] {k : ℕ} (c : Fin (k + 1) → G) (x : G) :
    evalConjWord c x =
      evalConjWord (fun i : Fin k ↦ c i.castSucc) x *
        ((c (Fin.last k))⁻¹ * x * c (Fin.last k)) := by
  rw [evalConjWord_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, ← evalConjWord_def]

/-- Reindexing `PaperLib.Group.evalConjWord` along an equality of tuple lengths `m = n`. -/
@[simp, grind =]
theorem evalConjWord_comp_cast {G : Type*} [Group G] {m n : ℕ} (h : m = n) (c : Fin n → G)
    (x : G) : evalConjWord (c ∘ Fin.cast h) x = evalConjWord c x := by
  subst h
  rfl

/-- Concatenation law for `PaperLib.Group.evalConjWord` along `Fin.addCases`. -/
theorem evalConjWord_addCases {G : Type*} [Group G] {k m : ℕ} (c₁ : Fin k → G) (c₂ : Fin m → G)
    (x : G) :
    evalConjWord (Fin.addCases c₁ c₂) x = evalConjWord c₁ x * evalConjWord c₂ x := by
  have hleft : ∀ i : Fin k, Fin.addCases c₁ c₂ (Fin.castLE (Nat.le_add_right k m) i) = c₁ i :=
    Fin.addCases_left
  rw [evalConjWord_def, List.ofFn_add, List.prod_append]
  simp only [hleft, Fin.addCases_right, evalConjWord_def]

/-- Group homomorphisms commute with `PaperLib.Group.evalConjWord`. -/
theorem map_evalConjWord {G H : Type*} [Group G] [Group H] (f : G →* H) {k : ℕ}
    (c : Fin k → G) (x : G) :
    f (evalConjWord c x) = evalConjWord (fun i ↦ f (c i)) (f x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [evalConjWord_succ, map_mul, map_mul, map_mul, map_inv, ih, evalConjWord_succ]

/-- Right conjugation of `evalConjWord c x` by `g` multiplies every coefficient on the right by
`g`. -/
theorem evalConjWord_conj {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (x g : G) :
    g⁻¹ * evalConjWord c x * g = evalConjWord (fun i ↦ c i * g) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [evalConjWord_succ, evalConjWord_succ, ← ih]
    group

/-- Evaluating the constant-`1` right-conjugate word of length `k` at `x` yields `x ^ k`. -/
@[simp, grind =]
theorem evalConjWord_const_one {G : Type*} [Group G] (k : ℕ) (x : G) :
    evalConjWord (fun _ : Fin k ↦ (1 : G)) x = x ^ k := by
  simp [evalConjWord_def]

/-- If `x` commutes with every coefficient `c i`, then `evalConjWord c x = x ^ k`. -/
theorem evalConjWord_of_commute {G : Type*} [Group G] {k : ℕ} {c : Fin k → G} {x : G}
    (hc : ∀ i, Commute x (c i)) : evalConjWord c x = x ^ k := by
  have hterm : (fun i : Fin k ↦ (c i)⁻¹ * x * c i) = fun _ ↦ x := by
    funext i
    rw [mul_assoc, (hc i).eq, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [evalConjWord_def, hterm, List.ofFn_const, List.prod_replicate]

/-- On any central element `x ∈ Subgroup.center G`, `evalConjWord c x = x ^ k`. -/
theorem evalConjWord_of_mem_center {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) {x : G}
    (hx : x ∈ Subgroup.center G) : evalConjWord c x = x ^ k :=
  evalConjWord_of_commute fun i ↦ (Subgroup.mem_center_iff.mp hx (c i)).symm

/-- Coefficient tuple of degree `k * m` representing the composition of the right-conjugate word
`c₁` of degree `k` with `c₂` of degree `m`. -/
def compConjWord {G : Type*} [Group G] {k m : ℕ} (c₁ : Fin k → G) (c₂ : Fin m → G) :
    Fin (k * m) → G :=
  fun l ↦ c₂ l.modNat * c₁ l.divNat

/-- Definitional unfolding of `PaperLib.Group.compConjWord`. -/
theorem compConjWord_def {G : Type*} [Group G] {k m : ℕ} (c₁ : Fin k → G) (c₂ : Fin m → G) :
    compConjWord c₁ c₂ = fun l ↦ c₂ l.modNat * c₁ l.divNat := by
  rfl

/-- Pointwise evaluation of `PaperLib.Group.compConjWord`. -/
@[simp, grind =]
theorem compConjWord_apply {G : Type*} [Group G] {k m : ℕ} (c₁ : Fin k → G) (c₂ : Fin m → G)
    (l : Fin (k * m)) : compConjWord c₁ c₂ l = c₂ l.modNat * c₁ l.divNat := by
  rfl

/-- Evaluating `compConjWord c₁ c₂` at `x` equals the nested evaluation
`evalConjWord c₁ (evalConjWord c₂ x)`. -/
@[simp, grind =]
theorem evalConjWord_compConjWord {G : Type*} [Group G] {k m : ℕ} (c₁ : Fin k → G)
    (c₂ : Fin m → G) (x : G) :
    evalConjWord (compConjWord c₁ c₂) x = evalConjWord c₁ (evalConjWord c₂ x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.mul_zero]
  · rw [evalConjWord_def, List.ofFn_mul, List.prod_flatten]
    have hij : ∀ (i : Fin k) (j : Fin m), i.val * m + j.val < k * m := fun i j ↦ by
      calc
        i.val * m + j.val < (i.val + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left j.isLt _
        _ ≤ k * m := Nat.mul_le_mul_right _ i.isLt
    have hinner :
        (fun i : Fin k ↦
          (List.ofFn fun j : Fin m ↦
            (compConjWord c₁ c₂ ⟨i.val * m + j.val, hij i j⟩)⁻¹ * x *
              compConjWord c₁ c₂ ⟨i.val * m + j.val, hij i j⟩).prod) =
          fun i : Fin k ↦ (c₁ i)⁻¹ * evalConjWord c₂ x * c₁ i := by
      funext i
      rw [evalConjWord_conj, evalConjWord_def]
      congr 1
      refine List.ofFn_inj.mpr (funext fun j ↦ ?_)
      have hmod : (⟨i.val * m + j.val, hij i j⟩ : Fin (k * m)).modNat = j := by
        ext
        simp [Fin.modNat, Nat.add_comm (i.val * m) j.val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt j.isLt]
      have hdiv : (⟨i.val * m + j.val, hij i j⟩ : Fin (k * m)).divNat = i := by
        ext
        simp [Fin.divNat, Nat.add_comm (i.val * m) j.val, Nat.add_mul_div_right _ _ hm,
          Nat.div_eq_of_lt j.isLt]
      simp [compConjWord_apply, hmod, hdiv]
    rw [← List.ofFn_comp', hinner, ← evalConjWord_def]

/-- `PaperLib.Group.compConjWord` preserves membership of all coefficients in any subgroup
`H : Subgroup G`. -/
theorem compConjWord_mem {G : Type*} [Group G] {H : Subgroup G} {k m : ℕ} {c₁ : Fin k → G}
    {c₂ : Fin m → G} (hc₁ : ∀ i, c₁ i ∈ H) (hc₂ : ∀ j, c₂ j ∈ H) (l : Fin (k * m)) :
    compConjWord c₁ c₂ l ∈ H :=
  H.mul_mem (hc₂ l.modNat) (hc₁ l.divNat)

/-- Coefficient tuple of degree `k * m` representing evaluation of `c : Fin k → G` at `x ^ m`. -/
def powConjWord {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (m : ℕ) : Fin (k * m) → G :=
  compConjWord c (fun _ : Fin m ↦ (1 : G))

/-- Definitional unfolding of `PaperLib.Group.powConjWord`. -/
theorem powConjWord_def {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (m : ℕ) :
    powConjWord c m = compConjWord c (fun _ : Fin m ↦ (1 : G)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Group.powConjWord`. -/
@[simp, grind =]
theorem powConjWord_apply {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (m : ℕ)
    (l : Fin (k * m)) : powConjWord c m l = c l.divNat :=
  one_mul (c l.divNat)

/-- Evaluating `powConjWord c m` at `x` equals `evalConjWord c (x ^ m)`. -/
@[simp, grind =]
theorem evalConjWord_powConjWord {G : Type*} [Group G] {k : ℕ} (c : Fin k → G) (m : ℕ) (x : G) :
    evalConjWord (powConjWord c m) x = evalConjWord c (x ^ m) := by
  rw [powConjWord_def, evalConjWord_compConjWord, evalConjWord_const_one]

/-- `PaperLib.Group.powConjWord` preserves membership of all coefficients in any subgroup
`H : Subgroup G`. -/
theorem powConjWord_mem {G : Type*} [Group G] {H : Subgroup G} {k m : ℕ} {c : Fin k → G}
    (hc : ∀ i, c i ∈ H) (l : Fin (k * m)) : powConjWord c m l ∈ H := by
  rw [powConjWord_apply]
  exact hc l.divNat

end ConjWord

section GeneralizedTorsion

/-- An element `g : G` is a generalized torsion element if some nonempty product of conjugates of
`g` in `G` equals `1`. -/
def IsGeneralizedTorsion {G : Type*} [Group G] (g : G) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1

/-- Definitional unfolding of `PaperLib.Group.IsGeneralizedTorsion`. -/
theorem isGeneralizedTorsion_def {G : Type*} [Group G] (g : G) :
    IsGeneralizedTorsion g ↔ ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1 :=
  Iff.rfl

/-- Characterization of `PaperLib.Group.IsGeneralizedTorsion` via existence of a positive-degree
trivializing right-conjugate word. -/
@[grind =]
theorem isGeneralizedTorsion_iff {G : Type*} [Group G] {g : G} :
    IsGeneralizedTorsion g ↔ ∃ k : ℕ, 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1 :=
  Iff.rfl

/-- The identity element of any group is a generalized torsion element. -/
@[simp, grind .]
theorem IsGeneralizedTorsion.one {G : Type*} [Group G] : IsGeneralizedTorsion (1 : G) :=
  ⟨1, Nat.one_pos, fun _ ↦ 1, evalConjWord_one_right _⟩

/-- Every element of finite order is a generalized torsion element. -/
theorem IsGeneralizedTorsion.of_isOfFinOrder {G : Type*} [Group G] {g : G}
    (hg : IsOfFinOrder g) : IsGeneralizedTorsion g := by
  obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  exact ⟨k, hk, fun _ ↦ 1, by rw [evalConjWord_const_one, hgk]⟩

/-- Generalized torsion is preserved under right conjugation `x⁻¹ * g * x`. -/
theorem IsGeneralizedTorsion.conj {G : Type*} [Group G] {g : G}
    (hg : IsGeneralizedTorsion g) (x : G) : IsGeneralizedTorsion (x⁻¹ * g * x) := by
  obtain ⟨k, hk, c, hc⟩ := hg
  refine ⟨k, hk, fun i ↦ x⁻¹ * c i, ?_⟩
  have hterm : (fun i : Fin k ↦ (x⁻¹ * c i)⁻¹ * (x⁻¹ * g * x) * (x⁻¹ * c i)) =
      fun i ↦ (c i)⁻¹ * g * c i := by
    funext i
    group
  rw [evalConjWord_def, hterm, ← evalConjWord_def, hc]

/-- Generalized torsion is invariant under right conjugation `x⁻¹ * g * x`. -/
@[simp, grind =]
theorem isGeneralizedTorsion_conj_iff {G : Type*} [Group G] (x g : G) :
    IsGeneralizedTorsion (x⁻¹ * g * x) ↔ IsGeneralizedTorsion g :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj x⁻¹, fun h ↦ h.conj x⟩

/-- Generalized torsion is preserved under inversion. -/
theorem IsGeneralizedTorsion.inv {G : Type*} [Group G] {g : G}
    (hg : IsGeneralizedTorsion g) : IsGeneralizedTorsion g⁻¹ := by
  obtain ⟨k, hk, c, hc⟩ := hg
  refine ⟨k, hk, fun i ↦ c i.rev, ?_⟩
  have hrev :
      (List.ofFn fun i : Fin k ↦ (c i.rev)⁻¹ * g⁻¹ * c i.rev) =
        ((List.ofFn fun i : Fin k ↦ (c i)⁻¹ * g * c i).map Inv.inv).reverse := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_ofFn] at hi₁
    have hfin : (⟨k - (i + 1), by omega⟩ : Fin k) = ⟨k - 1 - i, by omega⟩ := by
      ext
      dsimp
      omega
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_map, List.length_ofFn,
      List.getElem_map, Fin.rev]
    rw [hfin]
    group
  have hprod : ∀ l : List G, (l.map Inv.inv).reverse.prod = l.prod⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons a l ihl => simp [ihl, mul_inv_rev]
  rw [evalConjWord_def, hrev, hprod, ← evalConjWord_def, hc, inv_one]

/-- Generalized torsion is invariant under inversion. -/
@[simp, grind =]
theorem isGeneralizedTorsion_inv_iff {G : Type*} [Group G] {g : G} :
    IsGeneralizedTorsion g⁻¹ ↔ IsGeneralizedTorsion g :=
  ⟨fun h ↦ by simpa using h.inv, IsGeneralizedTorsion.inv⟩

/-- Generalized torsion is preserved along arbitrary group homomorphisms. -/
theorem IsGeneralizedTorsion.map {G H : Type*} [Group G] [Group H] {g : G}
    (hg : IsGeneralizedTorsion g) (f : G →* H) : IsGeneralizedTorsion (f g) := by
  obtain ⟨k, hk, c, hc⟩ := hg
  exact ⟨k, hk, fun i ↦ f (c i), by rw [← map_evalConjWord, hc, map_one]⟩

/-- Group isomorphisms preserve and reflect generalized torsion elements. -/
@[simp, grind =]
theorem isGeneralizedTorsion_mulEquiv_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {g : G} : IsGeneralizedTorsion (e g) ↔ IsGeneralizedTorsion g :=
  ⟨fun h ↦ by simpa using h.map e.symm.toMonoidHom, fun h ↦ h.map e.toMonoidHom⟩

/-- Generalized torsion is closed under extracting positive roots: if `0 < k` and `g ^ k` is a
generalized torsion element, then so is `g`. -/
theorem IsGeneralizedTorsion.of_pow {G : Type*} [Group G] {g : G} {k : ℕ} (hk : 0 < k)
    (hg : IsGeneralizedTorsion (g ^ k)) : IsGeneralizedTorsion g := by
  obtain ⟨m, hm, c, hc⟩ := hg
  exact ⟨m * k, Nat.mul_pos hm hk, powConjWord c k, by rw [evalConjWord_powConjWord, hc]⟩

private lemma conj_one_lt {G : Type*} [Group G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
    {g : G} (hg : 1 < g) (c : G) : 1 < c⁻¹ * g * c := by
  have hle : 1 ≤ c⁻¹ * g * c := by
    have h1 : c⁻¹ * 1 ≤ c⁻¹ * g := mul_le_mul_right hg.le c⁻¹
    have h2 : (c⁻¹ * 1) * c ≤ (c⁻¹ * g) * c := mul_le_mul_left h1 c
    simpa using h2
  refine lt_of_le_of_ne hle fun heq ↦ hg.ne ?_
  have h3 : c * 1 * c⁻¹ = c * (c⁻¹ * g * c) * c⁻¹ := by rw [← heq]
  simpa [mul_assoc] using h3

private lemma one_lt_evalConjWord_of_one_lt {G : Type*} [Group G] [PartialOrder G] [MulLeftMono G]
    [MulRightMono G] {g : G} (hg : 1 < g) :
    ∀ {k : ℕ}, 0 < k → ∀ c : Fin k → G, 1 < evalConjWord c g
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, c => by
    rw [evalConjWord_fin_one]
    exact conj_one_lt hg (c 0)
  | k + 2, _, c => by
    rw [evalConjWord_succ]
    have hhead : 1 < (c 0)⁻¹ * g * c 0 := conj_one_lt hg (c 0)
    have htail : 1 < evalConjWord (fun i : Fin (k + 1) ↦ c i.succ) g :=
      one_lt_evalConjWord_of_one_lt hg (Nat.succ_pos k) (fun i ↦ c i.succ)
    have hmul : (c 0)⁻¹ * g * c 0 * 1 ≤
        (c 0)⁻¹ * g * c 0 * evalConjWord (fun i : Fin (k + 1) ↦ c i.succ) g :=
      mul_le_mul_right htail.le ((c 0)⁻¹ * g * c 0)
    exact hhead.trans_le (by simpa using hmul)

/-- In a bi-ordered group (`[Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]`), no
nonidentity element is a generalized torsion element. -/
theorem not_isGeneralizedTorsion_of_ne_one {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] {g : G} (hg : g ≠ 1) : ¬ IsGeneralizedTorsion g := by
  rcases lt_or_gt_of_ne hg with hlt | hgt
  · rw [← isGeneralizedTorsion_inv_iff]
    rintro ⟨k, hk, c, hc⟩
    have hle : 1 ≤ g⁻¹ := by
      simpa using mul_le_mul_left hlt.le g⁻¹
    have hgt' : 1 < g⁻¹ := lt_of_le_of_ne hle (by simp [hg])
    exact (one_lt_evalConjWord_of_one_lt hgt' hk c).ne' hc
  · rintro ⟨k, hk, c, hc⟩
    exact (one_lt_evalConjWord_of_one_lt hgt hk c).ne' hc

/-- The subset $\mathsf{T}_\bullet(G)$ of all generalized torsion elements of a group `G`. -/
def generalizedTorsion (G : Type*) [Group G] : Set G :=
  {g : G | IsGeneralizedTorsion g}

/-- Definitional unfolding of `PaperLib.Group.generalizedTorsion`. -/
theorem generalizedTorsion_def (G : Type*) [Group G] :
    generalizedTorsion G = {g : G | IsGeneralizedTorsion g} := by
  rfl

/-- Membership in `PaperLib.Group.generalizedTorsion G` is equivalent to
`PaperLib.Group.IsGeneralizedTorsion`. -/
@[simp, grind =]
theorem mem_generalizedTorsion_iff {G : Type*} [Group G] {g : G} :
    g ∈ generalizedTorsion G ↔ IsGeneralizedTorsion g :=
  Iff.rfl

/-- In any bi-ordered group, the generalized torsion subset is `{1}`. -/
theorem generalizedTorsion_eq_singleton_one (G : Type*) [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] : generalizedTorsion G = {1} := by
  ext g
  simp only [mem_generalizedTorsion_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by_contra fun hne ↦ not_isGeneralizedTorsion_of_ne_one hne h,
    fun h ↦ h ▸ IsGeneralizedTorsion.one⟩

/-- A group `G` is a generalized torsion group if every element of `G` is a generalized torsion
element. -/
def IsGeneralizedTorsionGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsGeneralizedTorsion g

/-- Definitional unfolding of `PaperLib.Group.IsGeneralizedTorsionGroup`. -/
theorem isGeneralizedTorsionGroup_def (G : Type*) [Group G] :
    IsGeneralizedTorsionGroup G ↔ ∀ g : G, IsGeneralizedTorsion g :=
  Iff.rfl

/-- Characterization of `PaperLib.Group.IsGeneralizedTorsionGroup` via
`PaperLib.Group.generalizedTorsion G = univ`. -/
theorem isGeneralizedTorsionGroup_iff_generalizedTorsion_eq_univ (G : Type*) [Group G] :
    IsGeneralizedTorsionGroup G ↔ generalizedTorsion G = Set.univ := by
  simp [isGeneralizedTorsionGroup_def, Set.eq_univ_iff_forall]

/-- Generalized torsion groups are preserved across multiplicative group isomorphisms. -/
theorem IsGeneralizedTorsionGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsGeneralizedTorsionGroup G) (e : G ≃* H) : IsGeneralizedTorsionGroup H := by
  intro y
  simpa using (hG (e.symm y)).map e.toMonoidHom

/-- Isomorphic groups are simultaneously generalized torsion groups. -/
theorem IsGeneralizedTorsionGroup.iff_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsGeneralizedTorsionGroup G ↔ IsGeneralizedTorsionGroup H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end GeneralizedTorsion

end Group

namespace CommGroup

/-- In an abelian group, generalized torsion coincides with ordinary finite order `IsOfFinOrder`.
-/
theorem isGeneralizedTorsion_iff_isOfFinOrder {G : Type*} [CommGroup G] {g : G} :
    Group.IsGeneralizedTorsion g ↔ IsOfFinOrder g := by
  refine ⟨?_, Group.IsGeneralizedTorsion.of_isOfFinOrder⟩
  rintro ⟨k, hk, c, hc⟩
  rw [Group.evalConjWord_of_commute (fun i ↦ Commute.all g (c i))] at hc
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hc⟩

end CommGroup

namespace Subgroup

open _root_.Subgroup (characteristic_iff_comap_eq)

/-- Whenever the generalized torsion subset of `G` forms the carrier of a subgroup `H : Subgroup G`,
`H` is a characteristic subgroup of `G`. -/
theorem characteristic_of_coe_eq_generalizedTorsion {G : Type*} [Group G] (H : Subgroup G)
    (hH : (H : Set G) = Group.generalizedTorsion G) : H.Characteristic := by
  refine characteristic_iff_comap_eq.mpr fun ϕ ↦ ?_
  ext x
  have hx : ∀ y : G, y ∈ H ↔ Group.IsGeneralizedTorsion y := fun y ↦ by
    rw [← SetLike.mem_coe, hH, Group.mem_generalizedTorsion_iff]
  simp [hx]

end Subgroup

namespace Group

section GeneralizedOrder

/-- The generalized order of `g : G`: the smallest positive degree `k` for which some
right-conjugate word `c : Fin k → G` satisfies `evalConjWord c g = 1`, or `0` if `g` is not a
generalized torsion element. -/
noncomputable def generalizedOrder {G : Type*} [Group G] (g : G) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1}

/-- Definitional unfolding of `PaperLib.Group.generalizedOrder`. -/
theorem generalizedOrder_def {G : Type*} [Group G] (g : G) :
    generalizedOrder g = sInf {k : ℕ | 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1} := by
  rfl

/-- `generalizedOrder g` is positive if and only if `g` is a generalized torsion element. -/
@[simp, grind =]
theorem generalizedOrder_pos_iff {G : Type*} [Group G] {g : G} :
    0 < generalizedOrder g ↔ IsGeneralizedTorsion g := by
  constructor
  · intro hpos
    by_contra hnot
    have hemp : {k : ℕ | 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ hnot ⟨k, hk⟩
    rw [generalizedOrder_def, hemp, Nat.sInf_empty] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hg
    have hne : {k : ℕ | 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1}.Nonempty := hg
    exact (Nat.sInf_mem hne).1

/-- `generalizedOrder g = 0` if and only if `g` is not a generalized torsion element. -/
@[simp, grind =]
theorem generalizedOrder_eq_zero_iff {G : Type*} [Group G] {g : G} :
    generalizedOrder g = 0 ↔ ¬ IsGeneralizedTorsion g := by
  rw [← generalizedOrder_pos_iff]
  omega

/-- Any positive degree `k` witnessing `evalConjWord c g = 1` bounds `generalizedOrder g` from
above. -/
theorem generalizedOrder_le_of_evalConjWord_eq_one {G : Type*} [Group G] {g : G} {k : ℕ}
    (hk : 0 < k) {c : Fin k → G} (hc : evalConjWord c g = 1) : generalizedOrder g ≤ k :=
  Nat.sInf_le ⟨hk, c, hc⟩

/-- For any element of finite order, `generalizedOrder g ≤ orderOf g`. -/
theorem generalizedOrder_le_orderOf {G : Type*} [Group G] {g : G} (hg : IsOfFinOrder g) :
    generalizedOrder g ≤ orderOf g :=
  generalizedOrder_le_of_evalConjWord_eq_one hg.orderOf_pos
    (c := fun _ ↦ 1) (by rw [evalConjWord_const_one, pow_orderOf_eq_one])

/-- Every generalized torsion element `g` admits a trivializing right-conjugate word of degree
`generalizedOrder g`. -/
theorem exists_evalConjWord_eq_one_generalizedOrder {G : Type*} [Group G] {g : G}
    (hg : IsGeneralizedTorsion g) : ∃ c : Fin (generalizedOrder g) → G, evalConjWord c g = 1 := by
  have hne : {k : ℕ | 0 < k ∧ ∃ c : Fin k → G, evalConjWord c g = 1}.Nonempty := hg
  exact (Nat.sInf_mem hne).2

/-- The generalized order of the identity element `1` is `1`. -/
@[simp, grind =]
theorem generalizedOrder_one {G : Type*} [Group G] : generalizedOrder (1 : G) = 1 := by
  refine le_antisymm
    (generalizedOrder_le_of_evalConjWord_eq_one Nat.one_pos (c := fun _ ↦ 1)
      (evalConjWord_one_right _)) ?_
  exact generalizedOrder_pos_iff.mpr IsGeneralizedTorsion.one

/-- `generalizedOrder g = 1` if and only if `g = 1`. -/
@[simp, grind =]
theorem generalizedOrder_eq_one_iff {G : Type*} [Group G] {g : G} :
    generalizedOrder g = 1 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ generalizedOrder_one⟩
  have hg : IsGeneralizedTorsion g := generalizedOrder_pos_iff.mp (by omega)
  obtain ⟨c, hc⟩ := exists_evalConjWord_eq_one_generalizedOrder hg
  let u : G := c (Fin.cast h.symm 0)
  have hc1 : u⁻¹ * g * u = 1 := by
    have hcast : evalConjWord (c ∘ Fin.cast h.symm) g = 1 := by
      rwa [evalConjWord_comp_cast]
    rwa [evalConjWord_fin_one] at hcast
  calc
    g = u * (u⁻¹ * g * u) * u⁻¹ := by group
    _ = u * 1 * u⁻¹ := by rw [hc1]
    _ = 1 := by group

/-- Every nonidentity generalized torsion element has generalized order at least `2`. -/
theorem two_le_generalizedOrder_of_ne_one {G : Type*} [Group G] {g : G}
    (hg : IsGeneralizedTorsion g) (hne : g ≠ 1) : 2 ≤ generalizedOrder g := by
  have hpos : 0 < generalizedOrder g := generalizedOrder_pos_iff.mpr hg
  have hne1 : generalizedOrder g ≠ 1 := mt generalizedOrder_eq_one_iff.mp hne
  omega

/-- An element `g : G` has generalized order `2` if and only if `g ≠ 1` and `g` is conjugate to
`g⁻¹` via some `x : G` (`x⁻¹ * g * x = g⁻¹`). -/
theorem generalizedOrder_eq_two_iff {G : Type*} [Group G] {g : G} :
    generalizedOrder g = 2 ↔ g ≠ 1 ∧ ∃ x : G, x⁻¹ * g * x = g⁻¹ := by
  constructor
  · intro h
    have hne : g ≠ 1 := by
      rintro rfl
      simp at h
    have hg : IsGeneralizedTorsion g := generalizedOrder_pos_iff.mp (by omega)
    obtain ⟨c, hc⟩ := exists_evalConjWord_eq_one_generalizedOrder hg
    let d : Fin 2 → G := c ∘ Fin.cast h.symm
    have hd : (d 0)⁻¹ * g * d 0 * ((d 1)⁻¹ * g * d 1) = 1 := by
      have hd0 : evalConjWord d g = 1 := by
        dsimp [d]
        rwa [evalConjWord_comp_cast]
      rw [evalConjWord_succ, evalConjWord_fin_one] at hd0
      exact hd0
    refine ⟨hne, d 1 * (d 0)⁻¹, ?_⟩
    have hprod : g * ((d 1 * (d 0)⁻¹)⁻¹ * g * (d 1 * (d 0)⁻¹)) = 1 := by
      calc
        g * ((d 1 * (d 0)⁻¹)⁻¹ * g * (d 1 * (d 0)⁻¹))
            = d 0 * ((d 0)⁻¹ * g * d 0 * ((d 1)⁻¹ * g * d 1)) * (d 0)⁻¹ := by group
        _ = d 0 * 1 * (d 0)⁻¹ := by rw [hd]
        _ = 1 := by group
    exact eq_inv_of_mul_eq_one_right hprod
  · rintro ⟨hne, x, hx⟩
    let c : Fin 2 → G := ![1, x]
    have hc : evalConjWord c g = 1 := by
      rw [evalConjWord_succ, evalConjWord_fin_one]
      simp [c, hx]
    have hg : IsGeneralizedTorsion g := ⟨2, by decide, c, hc⟩
    exact le_antisymm (generalizedOrder_le_of_evalConjWord_eq_one (by decide) hc)
      (two_le_generalizedOrder_of_ne_one hg hne)

/-- Generalized order is invariant under right conjugation. -/
@[simp, grind =]
theorem generalizedOrder_conj {G : Type*} [Group G] (x g : G) :
    generalizedOrder (x⁻¹ * g * x) = generalizedOrder g := by
  by_cases hg : IsGeneralizedTorsion g
  · have hg' : IsGeneralizedTorsion (x⁻¹ * g * x) := hg.conj x
    refine le_antisymm ?_ ?_
    · obtain ⟨c, hc⟩ := exists_evalConjWord_eq_one_generalizedOrder hg
      refine generalizedOrder_le_of_evalConjWord_eq_one (generalizedOrder_pos_iff.mpr hg)
        (c := fun i ↦ x⁻¹ * c i) ?_
      have hterm : (fun i ↦ (x⁻¹ * c i)⁻¹ * (x⁻¹ * g * x) * (x⁻¹ * c i)) =
          fun i ↦ (c i)⁻¹ * g * c i := by
        funext i
        group
      rw [evalConjWord_def, hterm, ← evalConjWord_def, hc]
    · obtain ⟨c, hc⟩ := exists_evalConjWord_eq_one_generalizedOrder hg'
      refine generalizedOrder_le_of_evalConjWord_eq_one (generalizedOrder_pos_iff.mpr hg')
        (c := fun i ↦ x * c i) ?_
      have hterm : (fun i ↦ (x * c i)⁻¹ * g * (x * c i)) =
          fun i ↦ (c i)⁻¹ * (x⁻¹ * g * x) * c i := by
        funext i
        group
      rw [evalConjWord_def, hterm, ← evalConjWord_def, hc]
  · rw [generalizedOrder_eq_zero_iff.mpr hg,
      generalizedOrder_eq_zero_iff.mpr (by simpa using hg)]

/-- Generalized order is invariant under multiplicative group isomorphisms. -/
@[simp, grind =]
theorem generalizedOrder_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    generalizedOrder (e g) = generalizedOrder g := by
  by_cases hg : IsGeneralizedTorsion g
  · have hg' : IsGeneralizedTorsion (e g) := (isGeneralizedTorsion_mulEquiv_iff e).mpr hg
    refine le_antisymm ?_ ?_
    · obtain ⟨c, hc⟩ := exists_evalConjWord_eq_one_generalizedOrder hg
      refine generalizedOrder_le_of_evalConjWord_eq_one (generalizedOrder_pos_iff.mpr hg)
        (c := fun i ↦ e (c i)) ?_
      simpa [hc] using (map_evalConjWord e.toMonoidHom c g).symm
    · obtain ⟨c, hc⟩ := exists_evalConjWord_eq_one_generalizedOrder hg'
      refine generalizedOrder_le_of_evalConjWord_eq_one (generalizedOrder_pos_iff.mpr hg')
        (c := fun i ↦ e.symm (c i)) ?_
      simpa [hc] using (map_evalConjWord e.symm.toMonoidHom c (e g)).symm
  · rw [generalizedOrder_eq_zero_iff.mpr hg,
      generalizedOrder_eq_zero_iff.mpr (by simpa using hg)]

end GeneralizedOrder

section PosGenIdentities

/-- A group `G` satisfies a positive generalized identity of degree `k` (`G ∈ B̂_k`) if `0 < k`
and some tuple `c : Fin k → G` satisfies `evalConjWord c x = 1` for all `x : G`. -/
def HasPosGenIdentityOfDeg (G : Type*) [Group G] (k : ℕ) : Prop :=
  0 < k ∧ ∃ c : Fin k → G, ∀ x : G, evalConjWord c x = 1

/-- Definitional unfolding of `PaperLib.Group.HasPosGenIdentityOfDeg`. -/
theorem hasPosGenIdentityOfDeg_def (G : Type*) [Group G] (k : ℕ) :
    HasPosGenIdentityOfDeg G k ↔ 0 < k ∧ ∃ c : Fin k → G, ∀ x : G, evalConjWord c x = 1 :=
  Iff.rfl

/-- Characterization of `PaperLib.Group.HasPosGenIdentityOfDeg`. -/
@[grind =]
theorem hasPosGenIdentityOfDeg_iff {G : Type*} [Group G] {k : ℕ} :
    HasPosGenIdentityOfDeg G k ↔ 0 < k ∧ ∃ c : Fin k → G, ∀ x : G, evalConjWord c x = 1 :=
  Iff.rfl

/-- No group satisfies a positive generalized identity of degree `0`. -/
@[simp, grind .]
theorem not_hasPosGenIdentityOfDeg_zero (G : Type*) [Group G] :
    ¬ HasPosGenIdentityOfDeg G 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- A group `G` satisfies a positive generalized identity if it satisfies
`HasPosGenIdentityOfDeg G k` for some `k : ℕ`. -/
def HasPosGenIdentity (G : Type*) [Group G] : Prop :=
  ∃ k : ℕ, HasPosGenIdentityOfDeg G k

/-- Definitional unfolding of `PaperLib.Group.HasPosGenIdentity`. -/
theorem hasPosGenIdentity_def (G : Type*) [Group G] :
    HasPosGenIdentity G ↔ ∃ k : ℕ, HasPosGenIdentityOfDeg G k :=
  Iff.rfl

/-- Characterization of `PaperLib.Group.HasPosGenIdentity`. -/
@[grind =]
theorem hasPosGenIdentity_iff {G : Type*} [Group G] :
    HasPosGenIdentity G ↔ ∃ k : ℕ, HasPosGenIdentityOfDeg G k :=
  Iff.rfl

/-- The minimum degree `k` of a positive generalized identity satisfied by `G`, or `0` if `G`
satisfies no positive generalized identity. -/
noncomputable def minPosGenIdentityDeg (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | HasPosGenIdentityOfDeg G k}

/-- Definitional unfolding of `PaperLib.Group.minPosGenIdentityDeg`. -/
theorem minPosGenIdentityDeg_def (G : Type*) [Group G] :
    minPosGenIdentityDeg G = sInf {k : ℕ | HasPosGenIdentityOfDeg G k} := by
  rfl

/-- A subset `N : Set G` satisfies a subset positive generalized identity of degree `k` in `G` if
`0 < k` and some tuple `c : Fin k → G` satisfies `evalConjWord c x = 1` for every `x ∈ N`. -/
def HasSubsetPosGenIdentityOfDeg {G : Type*} [Group G] (N : Set G) (k : ℕ) : Prop :=
  0 < k ∧ ∃ c : Fin k → G, ∀ x ∈ N, evalConjWord c x = 1

/-- Definitional unfolding of `PaperLib.Group.HasSubsetPosGenIdentityOfDeg`. -/
theorem hasSubsetPosGenIdentityOfDeg_def {G : Type*} [Group G] (N : Set G) (k : ℕ) :
    HasSubsetPosGenIdentityOfDeg N k ↔ 0 < k ∧ ∃ c : Fin k → G, ∀ x ∈ N, evalConjWord c x = 1 :=
  Iff.rfl

/-- Characterization of `PaperLib.Group.HasSubsetPosGenIdentityOfDeg`. -/
@[grind =]
theorem hasSubsetPosGenIdentityOfDeg_iff {G : Type*} [Group G] {N : Set G} {k : ℕ} :
    HasSubsetPosGenIdentityOfDeg N k ↔ 0 < k ∧ ∃ c : Fin k → G, ∀ x ∈ N, evalConjWord c x = 1 :=
  Iff.rfl

/-- A subset `N : Set G` satisfies a subset positive generalized identity in `G` if it satisfies
`HasSubsetPosGenIdentityOfDeg N k` for some `k : ℕ`. -/
def HasSubsetPosGenIdentity {G : Type*} [Group G] (N : Set G) : Prop :=
  ∃ k : ℕ, HasSubsetPosGenIdentityOfDeg N k

/-- Definitional unfolding of `PaperLib.Group.HasSubsetPosGenIdentity`. -/
theorem hasSubsetPosGenIdentity_def {G : Type*} [Group G] (N : Set G) :
    HasSubsetPosGenIdentity N ↔ ∃ k : ℕ, HasSubsetPosGenIdentityOfDeg N k :=
  Iff.rfl

/-- Characterization of `PaperLib.Group.HasSubsetPosGenIdentity`. -/
@[grind =]
theorem hasSubsetPosGenIdentity_iff {G : Type*} [Group G] {N : Set G} :
    HasSubsetPosGenIdentity N ↔ ∃ k : ℕ, HasSubsetPosGenIdentityOfDeg N k :=
  Iff.rfl

/-- Subset positive generalized identities of degree `k` are downward-closed under subset
inclusion. -/
theorem HasSubsetPosGenIdentityOfDeg.mono {G : Type*} [Group G] {M N : Set G} {k : ℕ}
    (hN : HasSubsetPosGenIdentityOfDeg N k) (hMN : M ⊆ N) :
    HasSubsetPosGenIdentityOfDeg M k :=
  ⟨hN.1, let ⟨c, hc⟩ := hN.2; ⟨c, fun x hx ↦ hc x (hMN hx)⟩⟩

/-- Subset positive generalized identities are downward-closed under subset inclusion. -/
theorem HasSubsetPosGenIdentity.mono {G : Type*} [Group G] {M N : Set G}
    (hN : HasSubsetPosGenIdentity N) (hMN : M ⊆ N) : HasSubsetPosGenIdentity M :=
  let ⟨k, hk⟩ := hN; ⟨k, hk.mono hMN⟩

/-- `HasPosGenIdentityOfDeg G k` is equivalent to `HasSubsetPosGenIdentityOfDeg Set.univ k`. -/
theorem hasPosGenIdentityOfDeg_iff_hasSubsetPosGenIdentityOfDeg_univ {G : Type*} [Group G]
    {k : ℕ} : HasPosGenIdentityOfDeg G k ↔ HasSubsetPosGenIdentityOfDeg (Set.univ : Set G) k := by
  simp [hasPosGenIdentityOfDeg_def, hasSubsetPosGenIdentityOfDeg_def]

/-- Subset positive generalized identities propagate to positive multiples of the degree. -/
theorem HasSubsetPosGenIdentityOfDeg.of_dvd {G : Type*} [Group G] {N : Set G} {k m : ℕ}
    (hk : HasSubsetPosGenIdentityOfDeg N k) (hdvd : k ∣ m) (hm : 0 < m) :
    HasSubsetPosGenIdentityOfDeg N m := by
  obtain ⟨_, c, hc⟩ := hk
  obtain ⟨r, rfl⟩ := hdvd
  refine ⟨hm, compConjWord (fun _ : Fin r ↦ (1 : G)) c ∘ Fin.cast (Nat.mul_comm k r), ?_⟩
  intro x hx
  rw [evalConjWord_comp_cast, evalConjWord_compConjWord, evalConjWord_const_one, hc x hx, one_pow]

/-- Positive generalized identities on a group propagate to positive multiples of the degree. -/
theorem HasPosGenIdentityOfDeg.of_dvd {G : Type*} [Group G] {k m : ℕ}
    (hk : HasPosGenIdentityOfDeg G k) (hdvd : k ∣ m) (hm : 0 < m) :
    HasPosGenIdentityOfDeg G m := by
  rw [hasPosGenIdentityOfDeg_iff_hasSubsetPosGenIdentityOfDeg_univ] at hk ⊢
  exact hk.of_dvd hdvd hm

/-- Positive generalized identities of degree `k` descend along surjective group homomorphisms. -/
theorem HasPosGenIdentityOfDeg.of_surjective {G H : Type*} [Group G] [Group H] {k : ℕ}
    (hG : HasPosGenIdentityOfDeg G k) (f : G →* H) (hf : Function.Surjective f) :
    HasPosGenIdentityOfDeg H k := by
  obtain ⟨hk, c, hc⟩ := hG
  refine ⟨hk, fun i ↦ f (c i), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_evalConjWord, hc x, map_one]

/-- Existence of a positive generalized identity descends along surjective group homomorphisms. -/
theorem HasPosGenIdentity.of_surjective {G H : Type*} [Group G] [Group H]
    (hG : HasPosGenIdentity G) (f : G →* H) (hf : Function.Surjective f) :
    HasPosGenIdentity H :=
  let ⟨k, hk⟩ := hG; ⟨k, hk.of_surjective f hf⟩

/-- Multiplicatively isomorphic groups satisfy positive generalized identities of the same degrees.
-/
theorem HasPosGenIdentityOfDeg.iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {k : ℕ} : HasPosGenIdentityOfDeg G k ↔ HasPosGenIdentityOfDeg H k :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Multiplicatively isomorphic groups simultaneously satisfy positive generalized identities. -/
theorem HasPosGenIdentity.iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasPosGenIdentity G ↔ HasPosGenIdentity H :=
  exists_congr fun _ ↦ HasPosGenIdentityOfDeg.iff_of_mulEquiv e

/-- If `G` satisfies a positive generalized identity of degree `k`, every element of `G` is a
generalized torsion element. -/
theorem HasPosGenIdentityOfDeg.isGeneralizedTorsion {G : Type*} [Group G] {k : ℕ}
    (hG : HasPosGenIdentityOfDeg G k) (g : G) : IsGeneralizedTorsion g :=
  let ⟨hk, c, hc⟩ := hG; ⟨k, hk, c, hc g⟩

/-- If `G` satisfies a positive generalized identity of degree `k`, every element of `G` has
generalized order at most `k`. -/
theorem HasPosGenIdentityOfDeg.generalizedOrder_le {G : Type*} [Group G] {k : ℕ}
    (hG : HasPosGenIdentityOfDeg G k) (g : G) : generalizedOrder g ≤ k := by
  obtain ⟨hk, _, hc⟩ := hG
  exact generalizedOrder_le_of_evalConjWord_eq_one hk (hc g)

/-- Every group satisfying a positive generalized identity is a generalized torsion group. -/
theorem HasPosGenIdentity.isGeneralizedTorsionGroup {G : Type*} [Group G]
    (hG : HasPosGenIdentity G) : IsGeneralizedTorsionGroup G :=
  let ⟨_, hk⟩ := hG; fun g ↦ hk.isGeneralizedTorsion g

/-- If `G` satisfies a positive generalized identity of degree `k`, every central element
`z ∈ Subgroup.center G` satisfies `z ^ k = 1`. -/
theorem pow_eq_one_of_mem_center_of_hasPosGenIdentityOfDeg {G : Type*} [Group G] {k : ℕ}
    (hG : HasPosGenIdentityOfDeg G k) {z : G} (hz : z ∈ Subgroup.center G) : z ^ k = 1 := by
  obtain ⟨_, c, hc⟩ := hG
  rw [← evalConjWord_of_mem_center c hz, hc z]

/-- If `G` satisfies a positive generalized identity of degree `k`, the exponent of the center
`Subgroup.center G` divides `k`. -/
theorem exponent_center_dvd_of_hasPosGenIdentityOfDeg {G : Type*} [Group G] {k : ℕ}
    (hG : HasPosGenIdentityOfDeg G k) : Monoid.exponent (Subgroup.center G) ∣ k := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun z ↦ ?_
  ext
  simpa using pow_eq_one_of_mem_center_of_hasPosGenIdentityOfDeg hG z.property

/-- If `0 < k` and `x ^ k = 1` for all `x : G`, then `G` satisfies a positive generalized identity
of degree `k`. -/
theorem hasPosGenIdentityOfDeg_of_forall_pow_eq_one {G : Type*} [Group G] {k : ℕ} (hk : 0 < k)
    (hpow : ∀ x : G, x ^ k = 1) : HasPosGenIdentityOfDeg G k :=
  ⟨hk, fun _ ↦ 1, fun x ↦ by rw [evalConjWord_const_one, hpow x]⟩

/-- Every group of positive finite exponent `Monoid.exponent G = k` (`0 < k`) satisfies a positive
generalized identity of degree `k`. -/
theorem hasPosGenIdentityOfDeg_of_exponent_eq {G : Type*} [Group G] {k : ℕ} (hk : 0 < k)
    (hexp : Monoid.exponent G = k) : HasPosGenIdentityOfDeg G k :=
  hasPosGenIdentityOfDeg_of_forall_pow_eq_one hk fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x

/-- Every group of bounded exponent (`Monoid.ExponentExists G`) satisfies a positive generalized
identity. -/
theorem hasPosGenIdentity_of_exponentExists {G : Type*} [Group G] (h : Monoid.ExponentExists G) :
    HasPosGenIdentity G :=
  ⟨Monoid.exponent G, hasPosGenIdentityOfDeg_of_exponent_eq h.exponent_pos rfl⟩

/-- A group satisfies a positive generalized identity of degree `1` if and only if it is a
`Subsingleton`. -/
theorem hasPosGenIdentityOfDeg_one_iff_subsingleton (G : Type*) [Group G] :
    HasPosGenIdentityOfDeg G 1 ↔ Subsingleton G := by
  constructor
  · rintro ⟨_, c, hc⟩
    refine subsingleton_iff.mpr fun x y ↦ ?_
    have hx : x = 1 := by
      have h1 := hc x
      rw [evalConjWord_fin_one] at h1
      have h2 : c 0 * ((c 0)⁻¹ * x * c 0) * (c 0)⁻¹ = c 0 * 1 * (c 0)⁻¹ := by rw [h1]
      simpa [mul_assoc] using h2
    have hy : y = 1 := by
      have h1 := hc y
      rw [evalConjWord_fin_one] at h1
      have h2 : c 0 * ((c 0)⁻¹ * y * c 0) * (c 0)⁻¹ = c 0 * 1 * (c 0)⁻¹ := by rw [h1]
      simpa [mul_assoc] using h2
    rw [hx, hy]
  · intro _
    exact ⟨Nat.one_pos, fun _ ↦ 1, fun _ ↦ Subsingleton.elim _ 1⟩

/-- A group satisfies a positive generalized identity of degree `2` if and only if `x ^ 2 = 1` for
every `x : G`. -/
theorem hasPosGenIdentityOfDeg_two_iff (G : Type*) [Group G] :
    HasPosGenIdentityOfDeg G 2 ↔ ∀ x : G, x ^ 2 = 1 := by
  refine ⟨?_, hasPosGenIdentityOfDeg_of_forall_pow_eq_one (by decide)⟩
  rintro ⟨_, c, hc⟩
  let u : G := c 1 * (c 0)⁻¹
  have hu : ∀ y : G, u⁻¹ * y * u = y⁻¹ := by
    intro y
    have hy : (c 0)⁻¹ * y * c 0 * ((c 1)⁻¹ * y * c 1) = 1 := by
      have hy0 := hc y
      rw [evalConjWord_succ, evalConjWord_fin_one] at hy0
      exact hy0
    have hprod : y * (u⁻¹ * y * u) = 1 := by
      calc
        y * (u⁻¹ * y * u)
            = c 0 * ((c 0)⁻¹ * y * c 0 * ((c 1)⁻¹ * y * c 1)) * (c 0)⁻¹ := by
              dsimp [u]
              group
        _ = c 0 * 1 * (c 0)⁻¹ := by rw [hy]
        _ = 1 := by group
    exact eq_inv_of_mul_eq_one_right hprod
  have hu2 : u * u = 1 := by
    have hself := hu u
    have h1 : u = u⁻¹ := by simpa [mul_assoc] using hself
    calc
      u * u = u * u⁻¹ := by nth_rw 2 [h1]
      _ = 1 := mul_inv_cancel u
  intro x
  have hxu := hu (x * u)
  have hcancel : u⁻¹ * x = u⁻¹ * x⁻¹ := by
    calc
      u⁻¹ * x = u⁻¹ * x * (u * u) := by rw [hu2, mul_one]
      _ = u⁻¹ * (x * u) * u := by group
      _ = (x * u)⁻¹ := hxu
      _ = u⁻¹ * x⁻¹ := mul_inv_rev x u
  have hxinv : x = x⁻¹ := mul_left_cancel hcancel
  calc
    x ^ 2 = x * x := sq x
    _ = x * x⁻¹ := by nth_rw 2 [hxinv]
    _ = 1 := mul_inv_cancel x

/-- `minPosGenIdentityDeg G` is positive if and only if `G` satisfies a positive generalized
identity. -/
@[simp, grind =]
theorem minPosGenIdentityDeg_pos_iff {G : Type*} [Group G] :
    0 < minPosGenIdentityDeg G ↔ HasPosGenIdentity G := by
  constructor
  · intro hpos
    by_contra hnot
    have hemp : {k : ℕ | HasPosGenIdentityOfDeg G k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ hnot ⟨k, hk⟩
    rw [minPosGenIdentityDeg_def, hemp, Nat.sInf_empty] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro h
    have hne : {k : ℕ | HasPosGenIdentityOfDeg G k}.Nonempty := h
    exact (Nat.sInf_mem hne).1

/-- `minPosGenIdentityDeg G = 0` if and only if `G` satisfies no positive generalized identity. -/
@[simp, grind =]
theorem minPosGenIdentityDeg_eq_zero_iff {G : Type*} [Group G] :
    minPosGenIdentityDeg G = 0 ↔ ¬ HasPosGenIdentity G := by
  rw [← minPosGenIdentityDeg_pos_iff]
  omega

/-- Any degree `k` for which `HasPosGenIdentityOfDeg G k` holds is at least
`minPosGenIdentityDeg G`. -/
theorem minPosGenIdentityDeg_le {G : Type*} [Group G] {k : ℕ} (h : HasPosGenIdentityOfDeg G k) :
    minPosGenIdentityDeg G ≤ k :=
  Nat.sInf_le h

/-- Whenever `G` satisfies a positive generalized identity, `G` satisfies one of degree
`minPosGenIdentityDeg G`. -/
theorem hasPosGenIdentityOfDeg_minPosGenIdentityDeg {G : Type*} [Group G]
    (h : HasPosGenIdentity G) : HasPosGenIdentityOfDeg G (minPosGenIdentityDeg G) := by
  have hne : {k : ℕ | HasPosGenIdentityOfDeg G k}.Nonempty := h
  exact Nat.sInf_mem hne

end PosGenIdentities

section SquarefreeConjecture

open _root_.Group (FG fg_iff_exists_freeGroup_hom_surjective_finite
  isSolvable_of_isSolvable_injective)

/-- **Squarefree Positive Generalized Identity Conjecture**: for every squarefree integer `n`,
every finitely generated solvable group satisfying a positive generalized identity of degree `n` is
finite.

 Studied for prime and squarefree degrees in:
* G. Endimioni, *On certain classes of generalized periodic groups*, Ischia Group Theory 2006,
  pp. 93--102, World Sci. Publ., 2007;
* A. Abdollahi, B. Daoud, M. Farrokhi D. G., and Y. Guerboussa, *Groups of prime generalized
  exponent*, Internat. J. Algebra Comput. 27(7):849--862, 2017;
* R. Bastos and L. Mendonça, *Generalized torsion elements in infinite groups*, Proc. Amer. Math.
  Soc. 153(12):5171--5181, 2025. -/
def SquarefreePosGenIdentityConjecture : Prop :=
  ∀ n : ℕ, Squarefree n → ∀ (G : Type) [Group G] [FG G] [Group.IsSolvable G],
    HasPosGenIdentityOfDeg G n → Finite G

/-- Definitional unfolding of `PaperLib.Group.SquarefreePosGenIdentityConjecture`. -/
theorem squarefreePosGenIdentityConjecture_def :
    SquarefreePosGenIdentityConjecture ↔
      ∀ n : ℕ, Squarefree n → ∀ (G : Type) [Group G] [FG G] [Group.IsSolvable G],
        HasPosGenIdentityOfDeg G n → Finite G :=
  Iff.rfl

/-- Characterization of `PaperLib.Group.SquarefreePosGenIdentityConjecture`. -/
@[grind =]
theorem squarefreePosGenIdentityConjecture_iff :
    SquarefreePosGenIdentityConjecture ↔
      ∀ n : ℕ, Squarefree n → ∀ (G : Type) [Group G] [FG G] [Group.IsSolvable G],
        HasPosGenIdentityOfDeg G n → Finite G :=
  Iff.rfl

/-- Unconditional $n = 1$ base case: every group satisfying a positive generalized identity of
degree `1` is finite. -/
theorem finite_of_hasPosGenIdentityOfDeg_one {G : Type*} [Group G]
    (h : HasPosGenIdentityOfDeg G 1) : Finite G := by
  have : Subsingleton G := (hasPosGenIdentityOfDeg_one_iff_subsingleton G).mp h
  infer_instance

/-- Universe-polymorphic elimination of `PaperLib.Group.SquarefreePosGenIdentityConjecture`:
assuming the conjecture on small groups (`Type`), every finitely generated solvable group
`G : Type u` satisfying a positive generalized identity of squarefree degree `n` is finite. -/
theorem SquarefreePosGenIdentityConjecture.finite_of_fg_of_isSolvable
    {G : Type u} [Group G] [FG G] [Group.IsSolvable G] {n : ℕ}
    (hconj : SquarefreePosGenIdentityConjecture) (hsq : Squarefree n)
    (hid : HasPosGenIdentityOfDeg G n) : Finite G := by
  obtain ⟨α, hfin, φ, hφ⟩ := fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹FG G›
  let e : (FreeGroup α ⧸ φ.ker) ≃* G := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  have hFG : FG (FreeGroup α ⧸ φ.ker) := inferInstance
  have hSolv : Group.IsSolvable (FreeGroup α ⧸ φ.ker) :=
    isSolvable_of_isSolvable_injective e.injective
  have hidQ : HasPosGenIdentityOfDeg (FreeGroup α ⧸ φ.ker) n :=
    (HasPosGenIdentityOfDeg.iff_of_mulEquiv e).mpr hid
  have hfinQ : Finite (FreeGroup α ⧸ φ.ker) := hconj n hsq (FreeGroup α ⧸ φ.ker) hidQ
  exact Finite.of_equiv (FreeGroup α ⧸ φ.ker) e.toEquiv

end SquarefreeConjecture

section Sherman

/-- Power-of-product conjugate expansion: for all `y g : G` and `r : ℕ`,
`(y * g) ^ r = y ^ r * evalConjWord (fun i : Fin r ↦ y ^ (r - 1 - i.val)) g`. -/
theorem mul_pow_eq_pow_mul_evalConjWord {G : Type*} [Group G] (y g : G) (r : ℕ) :
    (y * g) ^ r = y ^ r * evalConjWord (fun i : Fin r ↦ y ^ (r - 1 - i.val)) g := by
  induction r with
  | zero => simp
  | succ r ih =>
    have htail :
        (fun i : Fin r ↦ y ^ ((r + 1) - 1 - i.succ.val)) =
          fun i : Fin r ↦ y ^ (r - 1 - i.val) := by
      funext i
      congr 1
      rw [Fin.val_succ]
      omega
    calc
      (y * g) ^ (r + 1)
          = (y * g) * (y * g) ^ r := pow_succ' (y * g) r
      _ = (y * g) * (y ^ r * evalConjWord (fun i : Fin r ↦ y ^ (r - 1 - i.val)) g) := by rw [ih]
      _ = y ^ (r + 1) *
            ((y ^ r)⁻¹ * g * y ^ r * evalConjWord (fun i : Fin r ↦ y ^ (r - 1 - i.val)) g) := by
          rw [pow_succ']
          group
      _ = y ^ (r + 1) * evalConjWord (fun i : Fin (r + 1) ↦ y ^ ((r + 1) - 1 - i.val)) g := by
          rw [evalConjWord_succ, Fin.val_zero, htail]
          simp

/-- **Sherman's Theorem** (G. J. Sherman, *Math. Mag.* 47(5):279--281, 1974): if `G` contains an
element `g` such that every positive-degree right-conjugate word in `g` with finite-order
coefficients is nonidentity, then `G` is generated by its elements of infinite order. -/
theorem closure_not_isOfFinOrder_eq_top_of_forall_torsion_conj_prod_ne_one {G : Type*} [Group G]
    {g : G}
    (hg : ∀ k : ℕ, 0 < k → ∀ x : Fin k → G, (∀ i, IsOfFinOrder (x i)) → evalConjWord x g ≠ 1) :
    Subgroup.closure {y : G | ¬ IsOfFinOrder y} = ⊤ := by
  let H : Subgroup G := Subgroup.closure {y : G | ¬ IsOfFinOrder y}
  have hg_inf : ¬ IsOfFinOrder g := by
    intro hfin
    exact hg (orderOf g) hfin.orderOf_pos (fun _ ↦ 1) (fun _ ↦ IsOfFinOrder.one)
      (by rw [evalConjWord_const_one, pow_orderOf_eq_one])
  have hg_mem : g ∈ H := Subgroup.subset_closure hg_inf
  refine eq_top_iff.mpr fun y _ ↦ ?_
  by_contra hy
  have hy_fin : IsOfFinOrder y := by
    by_contra hy_inf
    exact hy (Subgroup.subset_closure hy_inf)
  have hyg_not_mem : y * g ∉ H := fun hyg ↦
    hy (by simpa [mul_assoc] using H.mul_mem hyg (H.inv_mem hg_mem))
  have hyg_fin : IsOfFinOrder (y * g) := by
    by_contra hyg_inf
    exact hyg_not_mem (Subgroup.subset_closure hyg_inf)
  let r : ℕ := orderOf y * orderOf (y * g)
  have hr : 0 < r := Nat.mul_pos hy_fin.orderOf_pos hyg_fin.orderOf_pos
  have hyr : y ^ r = 1 := by
    dsimp [r]
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have hygr : (y * g) ^ r = 1 := by
    dsimp [r]
    rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hword : evalConjWord (fun i : Fin r ↦ y ^ (r - 1 - i.val)) g = 1 := by
    have hexp := mul_pow_eq_pow_mul_evalConjWord y g r
    rwa [hygr, hyr, one_mul, eq_comm] at hexp
  have hcoeff : ∀ i : Fin r, IsOfFinOrder (y ^ (r - 1 - i.val)) := fun i ↦
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨orderOf y, hy_fin.orderOf_pos, by rw [← pow_mul, Nat.mul_comm, pow_mul,
        pow_orderOf_eq_one, one_pow]⟩
  exact hg r hr (fun i : Fin r ↦ y ^ (r - 1 - i.val)) hcoeff hword

/-- Any group containing a non-generalized-torsion element is generated by its elements of
infinite order. -/
theorem closure_not_isOfFinOrder_eq_top_of_not_isGeneralizedTorsion {G : Type*} [Group G] {g : G}
    (hg : ¬ IsGeneralizedTorsion g) :
    Subgroup.closure {y : G | ¬ IsOfFinOrder y} = ⊤ :=
  closure_not_isOfFinOrder_eq_top_of_forall_torsion_conj_prod_ne_one
    fun k hk x _ h ↦ hg ⟨k, hk, x, h⟩

end Sherman

section Witnesses

/-- Positive bi-ordered benchmark: `Multiplicative ℤ` has trivial generalized torsion `{1}`. -/
theorem generalizedTorsion_multiplicative_int :
    generalizedTorsion (Multiplicative ℤ) = {1} :=
  generalizedTorsion_eq_singleton_one (Multiplicative ℤ)

/-- `Multiplicative ℤ` is a nontrivial group that is not a generalized torsion group. -/
theorem not_isGeneralizedTorsionGroup_multiplicative_int :
    ¬ IsGeneralizedTorsionGroup (Multiplicative ℤ) := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
  exact not_isGeneralizedTorsion_of_ne_one h1 (h (Multiplicative.ofAdd 1))

/-- `Multiplicative ℤ` satisfies no positive generalized identity. -/
theorem not_hasPosGenIdentity_multiplicative_int :
    ¬ HasPosGenIdentity (Multiplicative ℤ) :=
  mt HasPosGenIdentity.isGeneralizedTorsionGroup not_isGeneralizedTorsionGroup_multiplicative_int

/-- The generator `Multiplicative.ofAdd 1` of `Multiplicative ℤ` satisfies Sherman's
torsion-conjugate hypothesis. -/
theorem forall_torsion_conj_prod_ne_one_multiplicative_int :
    ∀ k : ℕ, 0 < k → ∀ x : Fin k → Multiplicative ℤ, (∀ i, IsOfFinOrder (x i)) →
      evalConjWord x (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by
  intro k hk x _ h
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
  exact not_isGeneralizedTorsion_of_ne_one hne ⟨k, hk, x, h⟩

/-- `Multiplicative ℤ` is generated by its elements of infinite order. -/
theorem closure_not_isOfFinOrder_multiplicative_int :
    Subgroup.closure {y : Multiplicative ℤ | ¬ IsOfFinOrder y} = ⊤ :=
  closure_not_isOfFinOrder_eq_top_of_forall_torsion_conj_prod_ne_one
    forall_torsion_conj_prod_ne_one_multiplicative_int

/-- Positive nonabelian benchmark: `Equiv.Perm (Fin 3)` satisfies a positive generalized identity
of degree `6`. -/
theorem hasPosGenIdentityOfDeg_perm_fin_three_six :
    HasPosGenIdentityOfDeg (Equiv.Perm (Fin 3)) 6 :=
  hasPosGenIdentityOfDeg_of_forall_pow_eq_one (by decide) (by decide)

/-- `Equiv.Perm (Fin 3)` is a generalized torsion group. -/
theorem isGeneralizedTorsionGroup_perm_fin_three :
    IsGeneralizedTorsionGroup (Equiv.Perm (Fin 3)) :=
  HasPosGenIdentity.isGeneralizedTorsionGroup ⟨6, hasPosGenIdentityOfDeg_perm_fin_three_six⟩

/-- The generalized torsion subset of `Equiv.Perm (Fin 3)` is `Set.univ`. -/
theorem generalizedTorsion_perm_fin_three :
    generalizedTorsion (Equiv.Perm (Fin 3)) = Set.univ :=
  (isGeneralizedTorsionGroup_iff_generalizedTorsion_eq_univ (Equiv.Perm (Fin 3))).mp
    isGeneralizedTorsionGroup_perm_fin_three

/-- Every nonidentity element of `Equiv.Perm (Fin 3)` has generalized order equal to `2`. -/
theorem generalizedOrder_eq_two_of_ne_one_perm_fin_three {g : Equiv.Perm (Fin 3)} (hg : g ≠ 1) :
    generalizedOrder g = 2 := by
  have hreal : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → ∃ x : Equiv.Perm (Fin 3), x⁻¹ * σ * x = σ⁻¹ := by
    decide
  exact generalizedOrder_eq_two_iff.mpr ⟨hg, hreal g hg⟩

/-- Every element of `Equiv.Perm (Fin 3)` has generalized order at most `3` (in fact at most `2`).
-/
theorem generalizedOrder_le_three_perm_fin_three (g : Equiv.Perm (Fin 3)) :
    generalizedOrder g ≤ 3 := by
  by_cases hg : g = 1
  · subst hg
    simp
  · rw [generalizedOrder_eq_two_of_ne_one_perm_fin_three hg]
    decide

/-- `Equiv.Perm (Fin 3)` does not satisfy a positive generalized identity of degree `2`, even
though every element of `Equiv.Perm (Fin 3)` has generalized order at most `2`. -/
theorem not_hasPosGenIdentityOfDeg_perm_fin_three_two :
    ¬ HasPosGenIdentityOfDeg (Equiv.Perm (Fin 3)) 2 := by
  rw [hasPosGenIdentityOfDeg_two_iff]
  push Not
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩
  decide

/-- Strict separation between generalized order and ordinary order on `Equiv.Perm (Fin 3)`: a
`3`-cycle has `generalizedOrder σ = 2 < 3 = orderOf σ`. -/
theorem exists_generalizedOrder_lt_orderOf_perm_fin_three :
    ∃ σ : Equiv.Perm (Fin 3), generalizedOrder σ = 2 ∧ orderOf σ = 3 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hne : σ ≠ 1 := by decide
  have hpow : σ ^ 3 = 1 := by decide
  refine ⟨σ, generalizedOrder_eq_two_of_ne_one_perm_fin_three hne, ?_⟩
  exact orderOf_eq_prime hpow hne

end Witnesses

end Group

end PaperLib
