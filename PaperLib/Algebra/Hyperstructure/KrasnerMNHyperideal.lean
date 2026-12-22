module

public import PaperLib.Algebra.Hyperstructure.KrasnerMN
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.CompleteLattice.Basic

import Mathlib.Order.Zorn

/-!
# Hyperideals, Prime Hyperideals, Radicals, and Primary Hyperideals

This module develops the ideal theory of commutative Krasner `(m, n)`-hyperrings
(`Hyperstructure.CommKrasnerMNHyperring m n R`), following Ameri--Norouzi (2013):
hyperideals and their equivalence with absorbing reproductive $m$-ary subhypergroups, the complete
lattice of hyperideals, prime hyperideals and their elementwise and binary characterizations,
radicals of hyperideals via prime intersections and powers, primary hyperideals and primality of
their radicals, and finite-product perturbation identities modulo hyperideals and zero.

## Main declarations

- `Hyperstructure.IsMArySubhypergroup`: reproductive $m$-ary subhypergroup predicate on a
  canonical $m$-ary hypergroup.
- `Hyperstructure.Hyperideal`: hyperideals of a commutative Krasner `(m, n)`-hyperring, with
  `SetLike` and `CompleteLattice` instances, `Hyperideal.spanSingleton`, `Hyperideal.supIdeal`,
  and `Hyperstructure.isHyperideal_iff_subhypergroup`.
- `Hyperstructure.Hyperideal.IsPrime`, `Hyperstructure.Hyperideal.isPrime_iff_hmul`,
  `Hyperstructure.Hyperideal.isPrime_iff_binMul`,
  `Hyperstructure.Hyperideal.IsPrime.mem_of_binPow_mem`: prime hyperideals and characterizations.
- `Hyperstructure.Hyperideal.radical`,
  `Hyperstructure.Hyperideal.mem_radical_iff_forall_prime`,
  `Hyperstructure.Hyperideal.mem_radical_iff_binPow`,
  `Hyperstructure.Hyperideal.mem_radical_iff_hmul_or_gIter`: radical of a hyperideal and
  power/iterated-product characterizations.
- `Hyperstructure.Hyperideal.IsPrimary`,
  `Hyperstructure.Hyperideal.IsPrimary.isPrime_radical`: primary hyperideals and primality of
  their radicals.
- `Hyperstructure.Hyperideal.finsetProd_mem_binAdd_of_perturb`,
  `Hyperstructure.Hyperideal.finsetProd_mem_of_perturb_mem`,
  `Hyperstructure.CommKrasnerMNHyperring.finsetProd_eq_of_perturb_zero`: finite-product
  perturbation identities.

## References

* Mahdi Anbarloei, *$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in
  a krasner $(m,n)$-hyperring*, arXiv:2305.00364 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Hyperstructure

/-! ### Section 1: $m$-Ary Subhypergroups and Hyperideals -/

/-- A subset `S` of a canonical $m$-ary hypergroup is an *$m$-ary subhypergroup* if it is
nonempty, closed under the $m$-ary hyperaddition `hadd`, and satisfies the reproduction axiom in
every coordinate. -/
def IsMArySubhypergroup {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (S : Set H) : Prop :=
  S.Nonempty ∧
    (∀ x : Fin m → H, (∀ i, x i ∈ S) → CanonicalMAryHypergroup.hadd x ⊆ S) ∧
    (∀ (a : H) (x : Fin m → H) (i : Fin m), a ∈ S → (∀ j, j ≠ i → x j ∈ S) →
      ∃ y ∈ S, a ∈ CanonicalMAryHypergroup.hadd (Function.update x i y))

lemma isMArySubhypergroup_def {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H] (S : Set H) :
    IsMArySubhypergroup (m := m) S ↔
      S.Nonempty ∧
        (∀ x : Fin m → H, (∀ i, x i ∈ S) → CanonicalMAryHypergroup.hadd x ⊆ S) ∧
        (∀ (a : H) (x : Fin m → H) (i : Fin m), a ∈ S → (∀ j, j ≠ i → x j ∈ S) →
          ∃ y ∈ S, a ∈ CanonicalMAryHypergroup.hadd (Function.update x i y)) := by
  rfl

/-- A hyperideal of a commutative Krasner `(m, n)`-hyperring: a subset containing `0`, closed
under negation and `m`-ary hyperaddition, and absorbing `n`-ary multiplication in every
coordinate. -/
structure Hyperideal (m n : ℕ) (R : Type*) [CommKrasnerMNHyperring m n R] where
  /-- The underlying set of elements of the hyperideal. -/
  carrier : Set R
  /-- Every hyperideal contains `0`. -/
  zero_mem' : (0 : R) ∈ carrier
  /-- Every hyperideal is closed under additive negation. -/
  neg_mem' : ∀ {a : R}, a ∈ carrier → -a ∈ carrier
  /-- Every hyperideal is closed under the $m$-ary hyperaddition. -/
  hadd_mem' : ∀ {a : Fin m → R}, (∀ i, a i ∈ carrier) → CanonicalMAryHypergroup.hadd a ⊆ carrier
  /-- Every hyperideal absorbs the $n$-ary multiplication in every coordinate. -/
  hmul_mem' : ∀ {a : Fin n → R} (i : Fin n), a i ∈ carrier → KrasnerMNHyperring.hmul m a ∈ carrier

private lemma neg_mem_binAdd_neg {m : ℕ} {H : Type*} [CanonicalMAryHypergroup m H]
    {a b z : H} (hz : z ∈ binAdd (m := m) a b) :
    -z ∈ binAdd (m := m) (-a) (-b) := by
  rw [binAdd_def] at hz ⊢
  have hmem : -z ∈ (fun w ↦ -w) '' CanonicalMAryHypergroup.hadd (pairPad (m := m) (0 : H) a b) :=
    ⟨z, hz, rfl⟩
  rw [CanonicalMAryHypergroup.image_neg_hadd] at hmem
  convert hmem using 2
  funext k; simp only [pairPad_apply]
  split_ifs
  · rfl
  · rfl
  · exact (CanonicalMAryHypergroup.neg_zero' (m := m)).symm

private lemma finsetProd_binMul {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]
    {ι : Type*} (s : Finset ι) (f g : ι → R) :
    CommKrasnerMNHyperring.finsetProd (m := m) (n := n) s
        (fun i ↦ binMul (m := m) (n := n) (f i) (g i)) =
      binMul (m := m) (n := n)
        (CommKrasnerMNHyperring.finsetProd (m := m) (n := n) s f)
        (CommKrasnerMNHyperring.finsetProd (m := m) (n := n) s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [CommKrasnerMNHyperring.finsetProd_insert ha, CommKrasnerMNHyperring.finsetProd_insert ha,
      CommKrasnerMNHyperring.finsetProd_insert ha, ih]
    rw [CommKrasnerMNHyperring.binMul_assoc,
      ← CommKrasnerMNHyperring.binMul_assoc (g a),
      CommKrasnerMNHyperring.binMul_comm (g a),
      CommKrasnerMNHyperring.binMul_assoc,
      ← CommKrasnerMNHyperring.binMul_assoc]

namespace Hyperideal

section Basic
open CanonicalMAryHypergroup CommKrasnerMNHyperring
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

instance instSetLike : SetLike (Hyperideal m n R) R where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

instance instPartialOrder : PartialOrder (Hyperideal m n R) :=
  PartialOrder.ofSetLike (Hyperideal m n R)

/-- Extensionality for hyperideals. -/
@[ext]
theorem ext {I J : Hyperideal m n R} (h : ∀ x : R, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Membership in `I.carrier` is equivalent to membership in `I`. -/
@[simp]
theorem mem_carrier {I : Hyperideal m n R} {x : R} : x ∈ I.carrier ↔ x ∈ I := by rfl

/-- The coercion of a constructed `Hyperideal` is its `carrier` field. -/
@[simp]
theorem coe_mk (s : Set R) (h0 hneg hadd hmul) :
    ((⟨s, h0, hneg, hadd, hmul⟩ : Hyperideal m n R) : Set R) = s := by rfl

/-- `0` belongs to every hyperideal. -/
@[simp]
theorem zero_mem (I : Hyperideal m n R) : (0 : R) ∈ I := I.zero_mem'

/-- Hyperideals are closed under negation. -/
theorem neg_mem (I : Hyperideal m n R) {a : R} (ha : a ∈ I) : -a ∈ I := I.neg_mem' ha

/-- Negation preserves membership in a hyperideal. -/
@[simp]
theorem neg_mem_iff (I : Hyperideal m n R) {a : R} : -a ∈ I ↔ a ∈ I :=
  ⟨fun h ↦ by simpa [neg_neg' (m := m)] using I.neg_mem h, I.neg_mem⟩

/-- Hyperideals are closed under the $m$-ary hyperaddition. -/
theorem hadd_mem (I : Hyperideal m n R) {a : Fin m → R} (ha : ∀ i, a i ∈ I) :
    CanonicalMAryHypergroup.hadd a ⊆ (I : Set R) := I.hadd_mem' ha

/-- Hyperideals absorb the $n$-ary multiplication in every coordinate. -/
theorem hmul_mem (I : Hyperideal m n R) {a : Fin n → R} (i : Fin n) (hi : a i ∈ I) :
    KrasnerMNHyperring.hmul m a ∈ I := I.hmul_mem' i hi

/-- The binary hyperaddition of two elements in a hyperideal stays inside the hyperideal. -/
theorem binAdd_subset (I : Hyperideal m n R) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    binAdd (m := m) a b ⊆ (I : Set R) := by
  rw [binAdd_def]
  refine I.hadd_mem fun k ↦ ?_
  simp only [pairPad_apply]
  split_ifs
  · exact ha
  · exact hb
  · exact I.zero_mem

/-- Elementwise closure of a hyperideal under the induced binary hyperaddition `binAdd`. -/
theorem binAdd_mem (I : Hyperideal m n R) {a b z : R} (ha : a ∈ I) (hb : b ∈ I)
    (hz : z ∈ binAdd (m := m) a b) : z ∈ I :=
  I.binAdd_subset ha hb hz

/-- Left absorption of a hyperideal under the induced binary multiplication `binMul`. -/
theorem binMul_mem_left (I : Hyperideal m n R) (r : R) {a : R} (ha : a ∈ I) :
    binMul (m := m) (n := n) r a ∈ I := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  rw [binMul_def]
  exact I.hmul_mem ⟨1, by omega⟩ (by simp [ha])

/-- Right absorption of a hyperideal under the induced binary multiplication `binMul`. -/
theorem binMul_mem_right (I : Hyperideal m n R) (r : R) {a : R} (ha : a ∈ I) :
    binMul (m := m) (n := n) a r ∈ I := by
  rw [binMul_comm]; exact I.binMul_mem_left r ha

/-- Positive binary powers of an element of a hyperideal remain in the hyperideal. -/
theorem binPow_mem_of_pos (I : Hyperideal m n R) {a : R} (ha : a ∈ I) {t : ℕ} (ht : 0 < t) :
    binPow (m := m) (n := n) a t ∈ I := by
  cases t with
  | zero => omega
  | succ k => rw [binPow_succ]; exact I.binMul_mem_left _ ha

/-- A finite product belongs to a hyperideal whenever one of its factors does. -/
theorem finsetProd_mem_of_mem (I : Hyperideal m n R) {ι : Type*} {s : Finset ι} {f : ι → R}
    {i : ι} (hi : i ∈ s) (hfi : f i ∈ I) :
    finsetProd (m := m) (n := n) s f ∈ I := by
  classical
  rw [← Finset.insert_erase hi, finsetProd_insert (Finset.notMem_erase i s)]
  exact I.binMul_mem_right _ hfi

/-- An iterated $n$-ary product belongs to a hyperideal whenever one of its entries does. -/
theorem gIter_mem_of_mem (I : Hyperideal m n R) {k : ℕ} {a : Fin (k * (n - 1) + 1) → R}
    (i : Fin (k * (n - 1) + 1)) (hi : a i ∈ I) :
    gIter (m := m) (n := n) k a ∈ I := by
  rw [gIter_eq_finsetProd]
  exact I.finsetProd_mem_of_mem (Finset.mem_univ i) hi

/-- Left cancellation of membership under `binAdd`: if `z ∈ binAdd a b` with `z ∈ I` and `b ∈ I`,
then `a ∈ I`. -/
theorem mem_of_binAdd_mem_left (I : Hyperideal m n R) {a b z : R}
    (hz : z ∈ binAdd (m := m) a b) (hzI : z ∈ I) (hbI : b ∈ I) : a ∈ I :=
  I.binAdd_mem hzI (I.neg_mem hbI) (binAdd_rev_left hz)

/-- Right cancellation of membership under `binAdd`: if `z ∈ binAdd a b` with `z ∈ I` and `a ∈ I`,
then `b ∈ I`. -/
theorem mem_of_binAdd_mem_right (I : Hyperideal m n R) {a b z : R}
    (hz : z ∈ binAdd (m := m) a b) (hzI : z ∈ I) (haI : a ∈ I) : b ∈ I :=
  I.binAdd_mem hzI (I.neg_mem haI) (binAdd_rev_right hz)

/-- The principal hyperideal generated by a single element `a`. -/
def spanSingleton (a : R) : Hyperideal m n R where
  carrier := {z | ∃ r : R, binMul (m := m) (n := n) r a = z}
  zero_mem' := ⟨0, zero_binMul a⟩
  neg_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨-r, neg_binMul r a⟩
  hadd_mem' := by
    intro x hx
    refine hadd_subset_of_binAdd_closed (S := {z | ∃ r : R, binMul (m := m) (n := n) r a = z})
      ⟨0, zero_binMul a⟩ ?_ hx
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ z hz
    rw [← image_binMul_right_binAdd] at hz
    rcases hz with ⟨w, _, rfl⟩
    exact ⟨w, rfl⟩
  hmul_mem' := by
    intro x i hi
    rcases hi with ⟨r, hr⟩
    rw [hmul_eq_finsetProd]
    classical
    rw [← Finset.insert_erase (Finset.mem_univ i),
      finsetProd_insert (Finset.notMem_erase i _), ← hr]
    refine ⟨binMul (m := m) (n := n) r (finsetProd (m := m) (n := n) (Finset.univ.erase i) x), ?_⟩
    rw [binMul_assoc, binMul_comm (finsetProd (m := m) (n := n) (Finset.univ.erase i) x) a,
      ← binMul_assoc]

/-- Membership criterion for the principal hyperideal `spanSingleton a`. -/
@[simp]
theorem mem_spanSingleton {a z : R} :
    z ∈ spanSingleton (m := m) (n := n) a ↔ ∃ r : R, binMul (m := m) (n := n) r a = z := by rfl

/-- Every element belongs to the principal hyperideal it generates. -/
theorem self_mem_spanSingleton (a : R) : a ∈ spanSingleton (m := m) (n := n) a :=
  ⟨1, one_binMul a⟩

/-- A principal hyperideal is contained in `I` if and only if its generator lies in `I`. -/
theorem spanSingleton_le_iff {a : R} {I : Hyperideal m n R} :
    spanSingleton (m := m) (n := n) a ≤ I ↔ a ∈ I :=
  ⟨fun h ↦ h (self_mem_spanSingleton a), by
    rintro ha _ ⟨r, rfl⟩; exact I.binMul_mem_left r ha⟩

/-- The sum `I + J` of two hyperideals, whose underlying set is `binAddSet I J`. -/
def supIdeal (I J : Hyperideal m n R) : Hyperideal m n R where
  carrier := binAddSet (m := m) (I : Set R) (J : Set R)
  zero_mem' := by rw [mem_binAddSet]; exact ⟨0, I.zero_mem, 0, J.zero_mem, by simp⟩
  neg_mem' := by
    intro z hz; rw [mem_binAddSet] at hz ⊢
    rcases hz with ⟨a, ha, b, hb, hab⟩
    exact ⟨-a, I.neg_mem ha, -b, J.neg_mem hb, neg_mem_binAdd_neg hab⟩
  hadd_mem' := by
    intro x hx
    refine hadd_subset_of_binAdd_closed
      (by rw [mem_binAddSet]; exact ⟨0, I.zero_mem, 0, J.zero_mem, by simp⟩) ?_ hx
    intro z₁ hz₁ z₂ hz₂ w hw
    rw [mem_binAddSet] at hz₁ hz₂ ⊢
    rcases hz₁ with ⟨a₁, ha₁, b₁, hb₁, hz₁⟩
    rcases hz₂ with ⟨a₂, ha₂, b₂, hb₂, hz₂⟩
    have h1 : w ∈ ⋃ y ∈ binAdd (m := m) a₁ b₁, binAdd (m := m) y z₂ := Set.mem_biUnion hz₁ hw
    rw [binAdd_assoc] at h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨u, hu, hwu⟩
    rw [binAdd_comm] at hu
    have h2 : u ∈ ⋃ y ∈ binAdd (m := m) a₂ b₂, binAdd (m := m) y b₁ := Set.mem_biUnion hz₂ hu
    rw [binAdd_assoc] at h2
    rcases Set.mem_iUnion₂.mp h2 with ⟨b, hb, hub⟩
    have h3 : w ∈ ⋃ y ∈ binAdd (m := m) a₂ b, binAdd (m := m) a₁ y := Set.mem_biUnion hub hwu
    rw [← binAdd_assoc] at h3
    rcases Set.mem_iUnion₂.mp h3 with ⟨a, ha, hwa⟩
    exact ⟨a, I.binAdd_mem ha₁ ha₂ ha, b, J.binAdd_mem hb₂ hb₁ hb, hwa⟩
  hmul_mem' := by
    intro x i hi; rw [mem_binAddSet] at hi ⊢
    rcases hi with ⟨a, ha, b, hb, hab⟩
    rw [hmul_eq_finsetProd]
    classical
    rw [← Finset.insert_erase (Finset.mem_univ i), finsetProd_insert (Finset.notMem_erase i _)]
    set p := finsetProd (m := m) (n := n) (Finset.univ.erase i) x
    have hmem : binMul (m := m) (n := n) (x i) p ∈
        (fun w ↦ binMul (m := m) (n := n) w p) '' binAdd (m := m) a b := ⟨x i, hab, rfl⟩
    rw [image_binMul_right_binAdd] at hmem
    exact ⟨binMul (m := m) (n := n) a p, I.binMul_mem_right p ha,
      binMul (m := m) (n := n) b p, J.binMul_mem_right p hb, hmem⟩

/-- Membership criterion for `supIdeal I J`. -/
@[simp]
theorem mem_supIdeal {I J : Hyperideal m n R} {z : R} :
    z ∈ supIdeal I J ↔ ∃ a ∈ I, ∃ b ∈ J, z ∈ binAdd (m := m) a b := by
  change z ∈ binAddSet (m := m) (I : Set R) (J : Set R) ↔ _
  simp [mem_binAddSet]

/-- `I` is contained in `supIdeal I J`. -/
theorem le_supIdeal_left (I J : Hyperideal m n R) : I ≤ supIdeal I J :=
  fun a ha ↦ mem_supIdeal.mpr ⟨a, ha, 0, J.zero_mem, by simp⟩

/-- `J` is contained in `supIdeal I J`. -/
theorem le_supIdeal_right (I J : Hyperideal m n R) : J ≤ supIdeal I J :=
  fun b hb ↦ mem_supIdeal.mpr ⟨0, I.zero_mem, b, hb, by simp⟩

/-- `supIdeal I J` is the least hyperideal containing both `I` and `J`. -/
theorem supIdeal_le_iff {I J K : Hyperideal m n R} : supIdeal I J ≤ K ↔ I ≤ K ∧ J ≤ K :=
  ⟨fun h ↦ ⟨(le_supIdeal_left I J).trans h, (le_supIdeal_right I J).trans h⟩, by
    rintro ⟨hI, hJ⟩ z hz
    rcases mem_supIdeal.mp hz with ⟨a, ha, b, hb, hab⟩
    exact K.binAdd_mem (hI ha) (hJ hb) hab⟩

/-! ### Section 2: Complete Lattice Structure on Hyperideals -/

instance instInfSet : InfSet (Hyperideal m n R) where
  sInf S :=
    { carrier := ⋂ I ∈ S, (I : Set R)
      zero_mem' := by simp
      neg_mem' := by
        intro a ha; simp only [Set.mem_iInter, SetLike.mem_coe] at ha ⊢
        intro I hI; exact I.neg_mem (ha I hI)
      hadd_mem' := by
        intro a ha z hz; simp only [Set.mem_iInter, SetLike.mem_coe] at ha ⊢
        intro I hI; exact I.hadd_mem (fun i ↦ ha i I hI) hz
      hmul_mem' := by
        intro a i hi; simp only [Set.mem_iInter, SetLike.mem_coe] at hi ⊢
        intro I hI; exact I.hmul_mem i (hi I hI) }

/-- Membership in the infimum `sInf S` of a family of hyperideals. -/
@[simp]
theorem mem_sInf {S : Set (Hyperideal m n R)} {x : R} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ ⋂ I ∈ S, (I : Set R) ↔ _; simp

instance instCompleteLattice : CompleteLattice (Hyperideal m n R) :=
  { completeLatticeOfInf (Hyperideal m n R) (fun _ ↦
      ⟨fun I hI _ hx ↦ mem_sInf.mp hx I hI,
        fun _ hK _ hx ↦ mem_sInf.mpr fun _ hI ↦ hK hI hx⟩) with
    top :=
      { carrier := Set.univ
        zero_mem' := trivial
        neg_mem' := fun _ ↦ trivial
        hadd_mem' := fun _ _ _ ↦ trivial
        hmul_mem' := fun _ _ ↦ trivial }
    le_top := fun _ _ _ ↦ trivial
    bot :=
      { carrier := {0}
        zero_mem' := rfl
        neg_mem' := by rintro a rfl; exact neg_zero' (m := m)
        hadd_mem' := by
          intro a ha z hz
          have hfun : a = singlePad (0 : R) 0 := by
            funext k
            have hk : a k = 0 := Set.mem_singleton_iff.mp (ha k)
            simp [singlePad_apply, hk]
          rw [hfun, hadd_zero] at hz
          exact hz
        hmul_mem' := fun i hi ↦ KrasnerMNHyperring.hmul_zero (m := m) _ i hi }
    bot_le := fun I _ hx ↦ by
      have h0 : _ = (0 : R) := hx
      rw [h0]; exact I.zero_mem
    inf := fun I J ↦
      { carrier := (I : Set R) ∩ (J : Set R)
        zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
        neg_mem' := fun h ↦ ⟨I.neg_mem h.1, J.neg_mem h.2⟩
        hadd_mem' := fun ha _ hz ↦
          ⟨I.hadd_mem (fun i ↦ (ha i).1) hz, J.hadd_mem (fun i ↦ (ha i).2) hz⟩
        hmul_mem' := fun i hi ↦ ⟨I.hmul_mem i hi.1, J.hmul_mem i hi.2⟩ }
    inf_le_left := fun _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ h ↦ h.2
    le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩
    sup := supIdeal
    le_sup_left := le_supIdeal_left
    le_sup_right := le_supIdeal_right
    sup_le := fun _ _ _ h1 h2 ↦ supIdeal_le_iff.mpr ⟨h1, h2⟩ }

/-- Every element belongs to the top hyperideal `⊤`. -/
@[simp]
theorem mem_top (x : R) : x ∈ (⊤ : Hyperideal m n R) := trivial

/-- The top hyperideal has underlying set `Set.univ`. -/
@[simp]
theorem coe_top : ((⊤ : Hyperideal m n R) : Set R) = Set.univ := by rfl

/-- An element belongs to the bottom hyperideal `⊥` if and only if it is `0`. -/
@[simp]
theorem mem_bot {x : R} : x ∈ (⊥ : Hyperideal m n R) ↔ x = 0 := by rfl

/-- The bottom hyperideal has underlying set `{0}`. -/
@[simp]
theorem coe_bot : ((⊥ : Hyperideal m n R) : Set R) = {0} := by rfl

/-- Membership in the intersection `I ⊓ J` of two hyperideals. -/
@[simp]
theorem mem_inf {I J : Hyperideal m n R} {x : R} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := by rfl

/-- The underlying set of `I ⊓ J` is the set intersection. -/
@[simp]
theorem coe_inf (I J : Hyperideal m n R) :
    ((I ⊓ J : Hyperideal m n R) : Set R) = (I : Set R) ∩ (J : Set R) := by rfl

/-- Membership in the join `I ⊔ J` of two hyperideals. -/
@[simp]
theorem mem_sup {I J : Hyperideal m n R} {z : R} :
    z ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, z ∈ binAdd (m := m) a b := mem_supIdeal

/-- The join `I ⊔ J` coincides with `supIdeal I J`. -/
theorem sup_eq_supIdeal (I J : Hyperideal m n R) : I ⊔ J = supIdeal I J := by rfl

/-- A hyperideal equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem {I : Hyperideal m n R} : I = ⊤ ↔ (1 : R) ∈ I := by
  refine ⟨fun h ↦ h ▸ mem_top 1, fun h1 ↦ ext fun x ↦ ?_⟩
  simp only [mem_top, iff_true]
  simpa [binMul_one] using I.binMul_mem_left x h1

/-- A hyperideal is proper (`I ≠ ⊤`) if and only if `1 ∉ I`. -/
theorem ne_top_iff_one_not_mem {I : Hyperideal m n R} : I ≠ ⊤ ↔ (1 : R) ∉ I :=
  not_congr eq_top_iff_one_mem

end Basic

end Hyperideal

/-- A subset of a commutative Krasner `(m, n)`-hyperring is the carrier of a hyperideal if and
only if it is an $m$-ary subhypergroup that absorbs the $n$-ary multiplication in every
coordinate. -/
theorem isHyperideal_iff_subhypergroup {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]
    {S : Set R} :
    (∃ I : Hyperideal m n R, (I : Set R) = S) ↔
      IsMArySubhypergroup (m := m) S ∧
        ∀ (a : Fin n → R) (i : Fin n), a i ∈ S → KrasnerMNHyperring.hmul m a ∈ S := by
  have hm := CanonicalMAryHypergroup.two_le (m := m) (H := R)
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  constructor
  · rintro ⟨I, rfl⟩
    refine ⟨⟨⟨0, I.zero_mem⟩, fun x hx ↦ I.hadd_mem hx, ?_⟩, fun a i hi ↦ I.hmul_mem i hi⟩
    intro a x i ha hx
    let z : Fin m → R := Function.update (fun j ↦ -(x j)) i a
    have hzI : ∀ j, z j ∈ I := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [z] using ha
      · simpa [z, hji] using I.neg_mem (hx j hji)
    rcases CanonicalMAryHypergroup.hadd_nonempty z with ⟨y, hy⟩
    refine ⟨y, I.hadd_mem hzI hy, ?_⟩
    have hrev := CanonicalMAryHypergroup.hadd_rev y z i hy
    rw [show z i = a by simp [z]] at hrev
    have hupd : Function.update (fun j ↦ -(z j)) i y = Function.update x i y := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [z, hji, CanonicalMAryHypergroup.neg_neg' (m := m)]
    rwa [hupd] at hrev
  · rintro ⟨⟨⟨a₀, ha₀⟩, hhadd, hrep⟩, hhmul⟩
    have h0 : (0 : R) ∈ S := by
      let t : Fin n → R := fun j ↦ if j.val = 0 then a₀ else 0
      have ht0 : t ⟨0, by omega⟩ ∈ S := by simpa [t] using ha₀
      have hmul0 : KrasnerMNHyperring.hmul m t = 0 :=
        KrasnerMNHyperring.hmul_zero (m := m) t ⟨1, by omega⟩ (by simp [t])
      rw [← hmul0]; exact hhmul t ⟨0, by omega⟩ ht0
    have hneg : ∀ {a : R}, a ∈ S → -a ∈ S := by
      intro a ha
      have hxj : ∀ j : Fin m, j ≠ ⟨1, by omega⟩ → singlePad (m := m) (0 : R) a j ∈ S := by
        intro j _; simp only [singlePad_apply]; split_ifs
        · exact ha
        · exact h0
      rcases hrep 0 (singlePad (m := m) (0 : R) a) ⟨1, by omega⟩ h0 hxj with ⟨y, hyS, hy0⟩
      have hpair : Function.update (singlePad (m := m) (0 : R) a) ⟨1, by omega⟩ y =
          pairPad (m := m) (0 : R) a y := by
        funext k
        by_cases hk1 : k = ⟨1, by omega⟩
        · subst hk1; simp
        · rw [Function.update_of_ne hk1]
          simp [singlePad_apply, pairPad_apply, show k.val ≠ 1 from fun h ↦ hk1 (Fin.ext h)]
      rw [hpair] at hy0
      rwa [CanonicalMAryHypergroup.neg_unique a y hy0] at hyS
    exact ⟨⟨S, h0, hneg, fun hx ↦ hhadd _ hx, fun i hi ↦ hhmul _ i hi⟩, rfl⟩

namespace Hyperideal

section PrimeRadicalPrimary
open CanonicalMAryHypergroup CommKrasnerMNHyperring
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-! ### Section 3: Prime Hyperideals -/

/-- A hyperideal `I` is *prime* if it is proper and whenever the setwise $n$-ary product of a
tuple of hyperideals is contained in `I`, at least one factor hyperideal is contained in `I`. -/
def IsPrime (I : Hyperideal m n R) : Prop :=
  I ≠ ⊤ ∧ ∀ J : Fin n → Hyperideal m n R,
    hmulSet (m := m) (fun i ↦ (J i : Set R)) ⊆ (I : Set R) → ∃ i, J i ≤ I

lemma isPrime_def (I : Hyperideal m n R) :
    I.IsPrime ↔
      I ≠ ⊤ ∧ ∀ J : Fin n → Hyperideal m n R,
        hmulSet (m := m) (fun i ↦ (J i : Set R)) ⊆ (I : Set R) → ∃ i, J i ≤ I := by rfl

/-- Elementwise $n$-ary characterization of prime hyperideals. -/
theorem isPrime_iff_hmul {I : Hyperideal m n R} :
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ a : Fin n → R, KrasnerMNHyperring.hmul m a ∈ I → ∃ i, a i ∈ I := by
  constructor
  · rintro ⟨hne, hJ⟩
    refine ⟨hne, fun a ha ↦ ?_⟩
    have hsub : hmulSet (m := m) (fun i ↦ (spanSingleton (m := m) (n := n) (a i) : Set R)) ⊆
        (I : Set R) := by
      intro z hz
      rw [mem_hmulSet] at hz
      rcases hz with ⟨b, hb, rfl⟩
      have hchoose : ∀ i, ∃ r : R, binMul (m := m) (n := n) r (a i) = b i :=
        fun i ↦ mem_spanSingleton.mp (hb i)
      choose r hr using hchoose
      have hb_eq : b = fun i ↦ binMul (m := m) (n := n) (r i) (a i) := funext fun i ↦ (hr i).symm
      rw [hb_eq, hmul_eq_finsetProd, finsetProd_binMul, ← hmul_eq_finsetProd a]
      exact I.binMul_mem_left _ ha
    rcases hJ (fun i ↦ spanSingleton (a i)) hsub with ⟨i, hi⟩
    exact ⟨i, spanSingleton_le_iff.mp hi⟩
  · rintro ⟨hne, ha⟩
    refine ⟨hne, fun J hJ ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hex : ∀ i, ∃ x : R, x ∈ J i ∧ x ∉ I := fun i ↦ Set.not_subset.mp (hnot i)
    choose x hxJ hxI using hex
    rcases ha x (hJ (mem_hmulSet.mpr ⟨x, hxJ, rfl⟩)) with ⟨i, hi⟩
    exact hxI i hi

/-- Binary characterization of prime hyperideals via `binMul`. -/
theorem isPrime_iff_binMul {I : Hyperideal m n R} :
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ a b : R, binMul (m := m) (n := n) a b ∈ I → a ∈ I ∨ b ∈ I := by
  rw [isPrime_iff_hmul]
  constructor
  · rintro ⟨hne, hhmul⟩
    refine ⟨hne, fun a b hab ↦ ?_⟩
    rw [binMul_def] at hab
    rcases hhmul (pairPad (1 : R) a b) hab with ⟨i, hi⟩
    simp only [pairPad_apply] at hi
    split_ifs at hi
    · exact Or.inl hi
    · exact Or.inr hi
    · exact absurd hi (ne_top_iff_one_not_mem.mp hne)
  · rintro ⟨hne, hbin⟩
    refine ⟨hne, fun a ha ↦ ?_⟩
    rw [hmul_eq_finsetProd] at ha
    have hfin : ∀ s : Finset (Fin n),
        finsetProd (m := m) (n := n) s a ∈ I → ∃ i ∈ s, a i ∈ I := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1; rw [finsetProd_empty] at h1
        exact absurd h1 (ne_top_iff_one_not_mem.mp hne)
      | @insert k s hk ih =>
        intro hks; rw [finsetProd_insert hk] at hks
        rcases hbin _ _ hks with hak | hs
        · exact ⟨k, Finset.mem_insert_self k s, hak⟩
        · rcases ih hs with ⟨i, hi, hai⟩
          exact ⟨i, Finset.mem_insert_of_mem hi, hai⟩
    rcases hfin Finset.univ ha with ⟨i, _, hi⟩
    exact ⟨i, hi⟩

/-- If a positive binary power of `a` lies in a prime hyperideal `I`, then `a ∈ I`. -/
theorem IsPrime.mem_of_binPow_mem {I : Hyperideal m n R} (hI : I.IsPrime) {a : R} {t : ℕ}
    (ht : 0 < t) (h : binPow (m := m) (n := n) a t ∈ I) : a ∈ I := by
  induction t, ht using Nat.le_induction with
  | base => simpa [binPow_one] using h
  | succ k hk ih =>
    rw [binPow_succ] at h
    rcases (isPrime_iff_binMul.mp hI).2 _ _ h with hkI | haI
    · exact ih hkI
    · exact haI

/-! ### Section 4: Radical of a Hyperideal -/

/-- The radical of a hyperideal `I`, defined as the intersection of all prime hyperideals
containing `I`. -/
def radical (I : Hyperideal m n R) : Hyperideal m n R where
  carrier := ⋂ (P : Hyperideal m n R) (_ : P.IsPrime ∧ I ≤ P), (P : Set R)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha; simp only [Set.mem_iInter, SetLike.mem_coe] at ha ⊢
    intro P hP; exact P.neg_mem (ha P hP)
  hadd_mem' := by
    intro a ha z hz; simp only [Set.mem_iInter, SetLike.mem_coe] at ha ⊢
    intro P hP; exact P.hadd_mem (fun i ↦ ha i P hP) hz
  hmul_mem' := by
    intro a i hi; simp only [Set.mem_iInter, SetLike.mem_coe] at hi ⊢
    intro P hP; exact P.hmul_mem i (hi P hP)

/-- Membership in `I.radical` as membership in every prime hyperideal containing `I`. -/
theorem mem_radical_iff_forall_prime {I : Hyperideal m n R} {a : R} :
    a ∈ I.radical ↔ ∀ P : Hyperideal m n R, P.IsPrime → I ≤ P → a ∈ P := by
  change a ∈ ⋂ (P : Hyperideal m n R) (_ : P.IsPrime ∧ I ≤ P), (P : Set R) ↔ _
  simp only [Set.mem_iInter, SetLike.mem_coe, and_imp]

/-- Every hyperideal is contained in its radical. -/
theorem le_radical (I : Hyperideal m n R) : I ≤ I.radical :=
  fun _ ha ↦ mem_radical_iff_forall_prime.mpr fun _ _ hIP ↦ hIP ha

/-- Taking radicals is monotone with respect to inclusion. -/
theorem radical_mono {I J : Hyperideal m n R} (h : I ≤ J) : I.radical ≤ J.radical :=
  fun _ ha ↦ mem_radical_iff_forall_prime.mpr fun P hP hJP ↦
    mem_radical_iff_forall_prime.mp ha P hP (h.trans hJP)

/-- Power characterization of the radical of a hyperideal via Zorn's Lemma. -/
theorem mem_radical_iff_binPow {I : Hyperideal m n R} {a : R} :
    a ∈ I.radical ↔ ∃ t : ℕ, 0 < t ∧ binPow (m := m) (n := n) a t ∈ I := by
  constructor
  · intro ha
    by_contra hnot; push Not at hnot
    have hnot_all : ∀ t : ℕ, binPow (m := m) (n := n) a t ∉ I := by
      intro t
      cases t with
      | zero =>
        intro h1; rw [binPow_zero] at h1
        exact hnot 1 Nat.one_pos (by simpa [binPow_one, binMul_one] using I.binMul_mem_left a h1)
      | succ k => exact hnot (k + 1) (Nat.succ_pos k)
    let F : Set (Hyperideal m n R) :=
      {J | I ≤ J ∧ ∀ t : ℕ, binPow (m := m) (n := n) a t ∉ J}
    have hIF : I ∈ F := ⟨le_rfl, hnot_all⟩
    have hchain : ∀ c ⊆ F, IsChain (· ≤ ·) c → ∀ J₀ ∈ c,
        ∃ ub ∈ F, ∀ J ∈ c, J ≤ ub := by
      intro c hcF hch J₀ hJ₀
      let U : Hyperideal m n R :=
        { carrier := ⋃ J ∈ c, (J : Set R)
          zero_mem' := Set.mem_biUnion hJ₀ J₀.zero_mem
          neg_mem' := by
            intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨J, hJc, hxJ⟩
            exact Set.mem_biUnion hJc (J.neg_mem hxJ)
          hadd_mem' := by
            intro x hx
            refine hadd_subset_of_binAdd_closed (Set.mem_biUnion hJ₀ J₀.zero_mem) ?_ hx
            intro u hu v hv z hz
            rcases Set.mem_iUnion₂.mp hu with ⟨J₁, hJ₁, huJ₁⟩
            rcases Set.mem_iUnion₂.mp hv with ⟨J₂, hJ₂, hvJ₂⟩
            rcases hch.total hJ₁ hJ₂ with h12 | h21
            · exact Set.mem_biUnion hJ₂ (J₂.binAdd_mem (h12 huJ₁) hvJ₂ hz)
            · exact Set.mem_biUnion hJ₁ (J₁.binAdd_mem huJ₁ (h21 hvJ₂) hz)
          hmul_mem' := by
            intro x i hi; rcases Set.mem_iUnion₂.mp hi with ⟨J, hJc, hxJ⟩
            exact Set.mem_biUnion hJc (J.hmul_mem i hxJ) }
      refine ⟨U, ⟨(hcF hJ₀).1.trans (fun _ hx ↦ Set.mem_biUnion hJ₀ hx), ?_⟩,
        fun J hJc _ hx ↦ Set.mem_biUnion hJc hx⟩
      intro t htU; rcases Set.mem_iUnion₂.mp htU with ⟨J, hJc, htJ⟩
      exact (hcF hJc).2 t htJ
    rcases zorn_le_nonempty₀ F hchain I hIF with ⟨P, hIP, hPmax⟩
    have hPF : P ∈ F := hPmax.prop
    have hPprime : P.IsPrime := by
      rw [isPrime_iff_binMul]
      refine ⟨ne_top_iff_one_not_mem.mpr (by simpa [binPow_zero] using hPF.2 0), ?_⟩
      intro x y hxy
      by_contra hnotxy; push Not at hnotxy
      rcases hnotxy with ⟨hxP, hyP⟩
      have hex_pow : ∀ w : R, w ∉ P →
          ∃ t : ℕ, binPow (m := m) (n := n) a t ∈ P ⊔ spanSingleton w := fun w hwP ↦ by
        by_contra hall; push Not at hall
        have hle : P ⊔ spanSingleton w ≤ P :=
          hPmax.le_of_ge ⟨hIP.trans le_sup_left, hall⟩ le_sup_left
        exact hwP (hle (le_sup_right (a := P) (b := spanSingleton w) (self_mem_spanSingleton w)))
      rcases hex_pow x hxP with ⟨t₁, ht₁⟩
      rcases hex_pow y hyP with ⟨t₂, ht₂⟩
      rcases mem_sup.mp ht₁ with ⟨p₁, hp₁, _, ⟨r₁, rfl⟩, hmem₁⟩
      rcases mem_sup.mp ht₂ with ⟨p₂, hp₂, _, ⟨r₂, rfl⟩, hmem₂⟩
      have hstep1 : binMul (m := m) (n := n)
          (binPow (m := m) (n := n) a t₁) (binPow (m := m) (n := n) a t₂) ∈
          binAdd (m := m)
            (binMul (m := m) (n := n) p₁ (binPow (m := m) (n := n) a t₂))
            (binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ x)
              (binPow (m := m) (n := n) a t₂)) := by
        rw [← image_binMul_right_binAdd]; exact ⟨_, hmem₁, rfl⟩
      have hstep2 : binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ x)
          (binPow (m := m) (n := n) a t₂) ∈
          binAdd (m := m)
            (binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ x) p₂)
            (binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ x)
              (binMul (m := m) (n := n) r₂ y)) := by
        rw [← image_binMul_left_binAdd]; exact ⟨_, hmem₂, rfl⟩
      have hterm2 : binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ x)
          (binMul (m := m) (n := n) r₂ y) ∈ P := by
        have heq : binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ x)
            (binMul (m := m) (n := n) r₂ y) =
            binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ r₂)
              (binMul (m := m) (n := n) x y) := by
          rw [binMul_assoc, ← binMul_assoc x r₂ y, binMul_comm x r₂,
            binMul_assoc r₂ x y, ← binMul_assoc]
        rw [heq]; exact P.binMul_mem_left _ hxy
      have hrightP : binMul (m := m) (n := n) (binMul (m := m) (n := n) r₁ x)
          (binPow (m := m) (n := n) a t₂) ∈ P :=
        P.binAdd_mem (P.binMul_mem_left _ hp₂) hterm2 hstep2
      have hprodP : binPow (m := m) (n := n) a (t₁ + t₂) ∈ P := by
        rw [binPow_add]; exact P.binAdd_mem (P.binMul_mem_right _ hp₁) hrightP hstep1
      exact hPF.2 (t₁ + t₂) hprodP
    have haP : a ∈ P := mem_radical_iff_forall_prime.mp ha P hPprime hIP
    exact hPF.2 1 (by simpa [binPow_one] using haP)
  · rintro ⟨t, ht, hpow⟩
    exact mem_radical_iff_forall_prime.mpr fun P hP hIP ↦ hP.mem_of_binPow_mem ht (hIP hpow)

private lemma hmul_prefix_const_eq_binPow (a : R) (s : ℕ) (hs : s ≤ n) :
    KrasnerMNHyperring.hmul m (fun i : Fin n ↦ if i.val < s then a else 1) =
      binPow (m := m) (n := n) a s := by
  induction s with
  | zero =>
    have hfun : (fun i : Fin n ↦ if i.val < 0 then a else (1 : R)) = singlePad (1 : R) 1 := by
      funext i; simp [singlePad_apply]
    rw [hfun, hmul_one, binPow_zero]
  | succ s ih =>
    rw [hmul_prefix_succ (fun _ ↦ a) s (by omega), ih (by omega), binPow_succ]

/-- Two-branch characterization of the radical of a hyperideal in terms of padded $n$-ary
products and iterated $n$-ary products `gIter`. -/
theorem mem_radical_iff_hmul_or_gIter {I : Hyperideal m n R} {a : R} :
    a ∈ I.radical ↔
      (∃ s : ℕ, 0 < s ∧ s ≤ n ∧
        KrasnerMNHyperring.hmul m (fun i : Fin n ↦ if i.val < s then a else 1) ∈ I) ∨
      (∃ l : ℕ, 0 < l ∧ gIter (m := m) (n := n) l (fun _ ↦ a) ∈ I) := by
  rw [mem_radical_iff_binPow]
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  constructor
  · rintro ⟨t, ht, hpow⟩
    by_cases htn : t ≤ n
    · exact Or.inl ⟨t, ht, htn, by rwa [hmul_prefix_const_eq_binPow a t htn]⟩
    · refine Or.inr ⟨t, ht, ?_⟩
      rw [gIter_const]
      have hle : t ≤ t * (n - 1) + 1 := by
        calc t = t * 1 := (Nat.mul_one t).symm
          _ ≤ t * (n - 1) := Nat.mul_le_mul_left t (by omega)
          _ ≤ t * (n - 1) + 1 := Nat.le_succ _
      rw [show t * (n - 1) + 1 = t + (t * (n - 1) + 1 - t) from (Nat.add_sub_of_le hle).symm,
        binPow_add]
      exact I.binMul_mem_right _ hpow
  · rintro (⟨s, hs, hsn, hmem⟩ | ⟨l, _, hmem⟩)
    · rw [hmul_prefix_const_eq_binPow a s hsn] at hmem; exact ⟨s, hs, hmem⟩
    · rw [gIter_const] at hmem; exact ⟨l * (n - 1) + 1, Nat.succ_pos _, hmem⟩

/-- The radical operator is idempotent. -/
@[simp]
theorem radical_radical (I : Hyperideal m n R) : I.radical.radical = I.radical := by
  refine le_antisymm (fun a ha ↦ ?_) (le_radical I.radical)
  rcases mem_radical_iff_binPow.mp ha with ⟨t₁, ht₁, hpow₁⟩
  rcases mem_radical_iff_binPow.mp hpow₁ with ⟨t₂, ht₂, hpow₂⟩
  rw [← binPow_mul] at hpow₂
  exact mem_radical_iff_binPow.mpr ⟨t₁ * t₂, Nat.mul_pos ht₁ ht₂, hpow₂⟩

/-- The radical of `I` is proper if and only if `I` is proper. -/
theorem radical_ne_top_iff {I : Hyperideal m n R} : I.radical ≠ ⊤ ↔ I ≠ ⊤ := by
  rw [ne_top_iff_one_not_mem, ne_top_iff_one_not_mem, mem_radical_iff_binPow]
  exact ⟨fun h h1 ↦ h ⟨1, Nat.one_pos, by simpa [binPow_one_base] using h1⟩,
    fun h ⟨t, _, ht⟩ ↦ h (by rwa [binPow_one_base] at ht)⟩

/-- The radical of the top hyperideal is `⊤`. -/
@[simp]
theorem radical_top : (⊤ : Hyperideal m n R).radical = ⊤ := top_unique (le_radical ⊤)

/-- Every prime hyperideal equals its own radical. -/
theorem IsPrime.radical_eq {I : Hyperideal m n R} (hI : I.IsPrime) : I.radical = I :=
  le_antisymm (fun _ ha ↦ mem_radical_iff_forall_prime.mp ha I hI le_rfl) (le_radical I)

/-! ### Section 5: Primary Hyperideals -/

/-- A hyperideal `I` is *primary* if it is proper and whenever an $n$-ary product `hmul a` lies
in `I` while `a i ∉ I`, replacing entry `i` by `1` yields an element of `I.radical`. -/
def IsPrimary (I : Hyperideal m n R) : Prop :=
  I ≠ ⊤ ∧ ∀ (a : Fin n → R) (i : Fin n),
    KrasnerMNHyperring.hmul m a ∈ I → a i ∉ I →
      KrasnerMNHyperring.hmul m (Function.update a i 1) ∈ I.radical

lemma isPrimary_def (I : Hyperideal m n R) :
    I.IsPrimary ↔
      I ≠ ⊤ ∧ ∀ (a : Fin n → R) (i : Fin n),
        KrasnerMNHyperring.hmul m a ∈ I → a i ∉ I →
          KrasnerMNHyperring.hmul m (Function.update a i 1) ∈ I.radical := by rfl

/-- The radical of a primary hyperideal is prime. -/
theorem IsPrimary.isPrime_radical {I : Hyperideal m n R} (hI : I.IsPrimary) :
    I.radical.IsPrime := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  rw [isPrime_iff_binMul]
  refine ⟨radical_ne_top_iff.mpr hI.1, fun x y hxy ↦ ?_⟩
  by_cases hx : x ∈ I.radical
  · exact Or.inl hx
  · right
    rcases mem_radical_iff_binPow.mp hxy with ⟨t, ht, hpow⟩
    rw [binMul_binPow, binMul_def] at hpow
    have hxt : binPow (m := m) (n := n) x t ∉ I :=
      fun h ↦ hx (mem_radical_iff_binPow.mpr ⟨t, ht, h⟩)
    have hrad := hI.2 (pairPad (1 : R) (binPow (m := m) (n := n) x t)
      (binPow (m := m) (n := n) y t)) ⟨0, by omega⟩ hpow (by simpa using hxt)
    have hupd : Function.update
        (pairPad (m := n) (1 : R) (binPow (m := m) (n := n) x t)
          (binPow (m := m) (n := n) y t)) ⟨0, by omega⟩ 1 =
        pairPad (m := n) (1 : R) 1 (binPow (m := m) (n := n) y t) := by
      funext k
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0; simp
      · rw [Function.update_of_ne hk0]
        simp [pairPad_apply, show k.val ≠ 0 from fun h ↦ hk0 (Fin.ext h)]
    rw [hupd, ← binMul_def, one_binMul] at hrad
    rcases mem_radical_iff_binPow.mp hrad with ⟨s, hs, hys⟩
    rw [← binPow_mul] at hys
    exact mem_radical_iff_binPow.mpr ⟨t * s, Nat.mul_pos ht hs, hys⟩

/-! ### Section 6: Finite-Product Perturbation Identities -/

/-- If every factor `u i` of a finite product belongs to `binAdd (r i) q` for some `q ∈ I`, then
the product `finsetProd s u` belongs to `binAdd (finsetProd s r) d` for some `d ∈ I`. -/
theorem finsetProd_mem_binAdd_of_perturb {ι : Type*} (I : Hyperideal m n R)
    (s : Finset ι) (r u : ι → R)
    (hu : ∀ i ∈ s, ∃ q ∈ I, u i ∈ binAdd (m := m) (r i) q) :
    ∃ d ∈ I, finsetProd (m := m) (n := n) s u ∈
      binAdd (m := m) (finsetProd (m := m) (n := n) s r) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, I.zero_mem, by simp⟩
  | @insert a s ha ih =>
    rcases hu a (Finset.mem_insert_self a s) with ⟨q, hqI, hua⟩
    rcases ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)) with ⟨d, hdI, hsu⟩
    rw [finsetProd_insert ha, finsetProd_insert ha]
    set pu := finsetProd (m := m) (n := n) s u
    set pr := finsetProd (m := m) (n := n) s r
    have h1 : binMul (m := m) (n := n) (u a) pu ∈
        binAdd (m := m) (binMul (m := m) (n := n) (r a) pu) (binMul (m := m) (n := n) q pu) := by
      rw [← image_binMul_right_binAdd]; exact ⟨u a, hua, rfl⟩
    have h2 : binMul (m := m) (n := n) (r a) pu ∈
        binAdd (m := m) (binMul (m := m) (n := n) (r a) pr)
          (binMul (m := m) (n := n) (r a) d) := by
      rw [← image_binMul_left_binAdd]; exact ⟨pu, hsu, rfl⟩
    have h3 : binMul (m := m) (n := n) (u a) pu ∈
        ⋃ y ∈ binAdd (m := m) (binMul (m := m) (n := n) (r a) pr)
          (binMul (m := m) (n := n) (r a) d), binAdd (m := m) y (binMul (m := m) (n := n) q pu) :=
      Set.mem_biUnion h2 h1
    rw [binAdd_assoc] at h3
    rcases Set.mem_iUnion₂.mp h3 with ⟨d', hd', hmem⟩
    exact ⟨d', I.binAdd_mem (I.binMul_mem_left (r a) hdI) (I.binMul_mem_right pu hqI) hd', hmem⟩

/-- If every factor `u i` of a finite product differs from `r i` by an element of `I` via `binAdd`
and `finsetProd s u ∈ I`, then `finsetProd s r ∈ I`. -/
theorem finsetProd_mem_of_perturb_mem {ι : Type*} (I : Hyperideal m n R)
    (s : Finset ι) (r u : ι → R)
    (hu : ∀ i ∈ s, ∃ q ∈ I, u i ∈ binAdd (m := m) (r i) q)
    (hprod : finsetProd (m := m) (n := n) s u ∈ I) :
    finsetProd (m := m) (n := n) s r ∈ I := by
  rcases I.finsetProd_mem_binAdd_of_perturb s r u hu with ⟨d, hdI, hmem⟩
  exact I.mem_of_binAdd_mem_left hmem hprod hdI

end PrimeRadicalPrimary

end Hyperideal

namespace CommKrasnerMNHyperring

section Perturb
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

private lemma binMul_finsetProd_eq_of_perturb_zero {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (r q u : ι → R) (c : R)
    (huA : ∀ i ∈ A, u i ∈ binAdd (m := m) (r i) (q i))
    (hzero : ∀ B ⊂ A,
      binMul (m := m) (n := n) c
        (finsetProd (m := m) (n := n) A (fun i ↦ if i ∈ B then q i else r i)) = 0) :
    binMul (m := m) (n := n) c (finsetProd (m := m) (n := n) A u) =
      binMul (m := m) (n := n) c (finsetProd (m := m) (n := n) A q) := by
  induction A using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a A' ha ih =>
    have huA' : ∀ i ∈ A', u i ∈ binAdd (m := m) (r i) (q i) :=
      fun i hi ↦ huA i (Finset.mem_insert_of_mem hi)
    have hsub_zero : ∀ B ⊆ A',
        binMul (m := m) (n := n) (binMul (m := m) (n := n) c (r a))
          (finsetProd (m := m) (n := n) A' (fun i ↦ if i ∈ B then q i else r i)) = 0 := by
      intro B hB
      have hssub : B ⊂ insert a A' := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨hB.trans (Finset.subset_insert a A'),
          fun heq ↦ ha (hB (heq ▸ Finset.mem_insert_self a A'))⟩
      have haB : a ∉ B := fun h ↦ ha (hB h)
      have hprod : finsetProd (m := m) (n := n) (insert a A')
          (fun i ↦ if i ∈ B then q i else r i) =
          binMul (m := m) (n := n) (r a)
            (finsetProd (m := m) (n := n) A' (fun i ↦ if i ∈ B then q i else r i)) := by
        rw [finsetProd_insert ha, ite_eq_right_iff.mpr fun h ↦ absurd h haB]
      rw [binMul_assoc, ← hprod]
      exact hzero B hssub
    have hterm1 : binMul (m := m) (n := n) (binMul (m := m) (n := n) c (r a))
        (finsetProd (m := m) (n := n) A' u) = 0 := by
      rw [ih (binMul (m := m) (n := n) c (r a)) huA' (fun B hB ↦ hsub_zero B hB.subset)]
      have hcongr : finsetProd (m := m) (n := n) A' q =
          finsetProd (m := m) (n := n) A' (fun i ↦ if i ∈ A' then q i else r i) :=
        finsetProd_congr rfl fun i hi ↦ by simp [hi]
      rw [hcongr]; exact hsub_zero A' Finset.Subset.rfl
    have hterm2 : binMul (m := m) (n := n) (binMul (m := m) (n := n) c (q a))
        (finsetProd (m := m) (n := n) A' u) =
        binMul (m := m) (n := n) (binMul (m := m) (n := n) c (q a))
          (finsetProd (m := m) (n := n) A' q) := by
      refine ih (binMul (m := m) (n := n) c (q a)) huA' fun B hB ↦ ?_
      have hssub : insert a B ⊂ insert a A' := by
        rcases (Finset.ssubset_iff_of_subset hB.subset).mp hB with ⟨x, hxA', hxB⟩
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.insert_subset_insert a hB.subset, fun heq ↦ ?_⟩
        rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem hxA') with rfl | hxB'
        · exact ha hxA'
        · exact hxB hxB'
      have hprod : finsetProd (m := m) (n := n) (insert a A')
          (fun i ↦ if i ∈ insert a B then q i else r i) =
          binMul (m := m) (n := n) (q a)
            (finsetProd (m := m) (n := n) A' (fun i ↦ if i ∈ B then q i else r i)) := by
        rw [finsetProd_insert ha,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_insert_self a B) h]
        congr 1
        refine finsetProd_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [hia]
      rw [binMul_assoc, ← hprod]
      exact hzero (insert a B) hssub
    have hcu : binMul (m := m) (n := n) c (u a) ∈
        binAdd (m := m) (binMul (m := m) (n := n) c (r a))
          (binMul (m := m) (n := n) c (q a)) := by
      rw [← image_binMul_left_binAdd]; exact ⟨u a, huA a (Finset.mem_insert_self a A'), rfl⟩
    have hmem : binMul (m := m) (n := n) (binMul (m := m) (n := n) c (u a))
        (finsetProd (m := m) (n := n) A' u) ∈
        binAdd (m := m)
          (binMul (m := m) (n := n) (binMul (m := m) (n := n) c (r a))
            (finsetProd (m := m) (n := n) A' u))
          (binMul (m := m) (n := n) (binMul (m := m) (n := n) c (q a))
            (finsetProd (m := m) (n := n) A' u)) := by
      rw [← image_binMul_right_binAdd]; exact ⟨_, hcu, rfl⟩
    rw [hterm1, hterm2, CanonicalMAryHypergroup.zero_binAdd, Set.mem_singleton_iff] at hmem
    rw [finsetProd_insert ha, finsetProd_insert ha, ← binMul_assoc, ← binMul_assoc]
    exact hmem

/-- Exact finite-product perturbation identity: if `u i ∈ binAdd (r i) (q i)` on `A ⊆ s`,
`u i = r i` outside `A`, and every proper subset `B ⊂ A` produces a zero mixed product, then
`finsetProd s u` equals the pure perturbed product on `A`. -/
theorem finsetProd_eq_of_perturb_zero {ι : Type*} [DecidableEq ι]
    (s A : Finset ι) (hA : A ⊆ s) (r q u : ι → R)
    (huA : ∀ i ∈ A, u i ∈ binAdd (m := m) (r i) (q i))
    (huC : ∀ i ∈ s \ A, u i = r i)
    (hzero : ∀ B ⊂ A,
      finsetProd (m := m) (n := n) s (fun i ↦ if i ∈ B then q i else r i) = 0) :
    finsetProd (m := m) (n := n) s u =
      finsetProd (m := m) (n := n) s (fun i ↦ if i ∈ A then q i else r i) := by
  have hunion : (s \ A) ∪ A = s := Finset.sdiff_union_of_subset hA
  have hdisj : Disjoint (s \ A) A := Finset.sdiff_disjoint
  rw [← hunion, finsetProd_union hdisj, finsetProd_union hdisj]
  have hsu : finsetProd (m := m) (n := n) (s \ A) u = finsetProd (m := m) (n := n) (s \ A) r :=
    finsetProd_congr rfl huC
  have hsA : finsetProd (m := m) (n := n) (s \ A) (fun i ↦ if i ∈ A then q i else r i) =
      finsetProd (m := m) (n := n) (s \ A) r :=
    finsetProd_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
  have hAq : finsetProd (m := m) (n := n) A (fun i ↦ if i ∈ A then q i else r i) =
      finsetProd (m := m) (n := n) A q :=
    finsetProd_congr rfl fun i hi ↦ by simp [hi]
  rw [hsu, hsA, hAq]
  refine binMul_finsetProd_eq_of_perturb_zero A r q u
    (finsetProd (m := m) (n := n) (s \ A) r) huA fun B hB ↦ ?_
  have hsplit := hzero B hB
  rw [← hunion, finsetProd_union hdisj] at hsplit
  have hcr : finsetProd (m := m) (n := n) (s \ A) (fun i ↦ if i ∈ B then q i else r i) =
      finsetProd (m := m) (n := n) (s \ A) r :=
    finsetProd_congr rfl fun i hi ↦ by
      have hiB : i ∉ B := fun h ↦ (Finset.mem_sdiff.mp hi).2 (hB.subset h)
      simp [hiB]
  rwa [hcr] at hsplit

end Perturb

end CommKrasnerMNHyperring

end Hyperstructure
