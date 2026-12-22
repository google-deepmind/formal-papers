module

public import PaperLib.Algebra.NaryHyperstructure.Hyperideal
public import PaperLib.Algebra.NaryHyperstructure.Instances
public import Mathlib.RingTheory.Ideal.Maximal

import PaperLib.Algebra.NaryHyperstructure.Examples
import Mathlib.Algebra.Ring.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.NormNum

/-!
# Maximal and Prime Hyperideals, Jacobson Radical, Local Hyperrings, and Discrete Spectrum

This module builds maximal, local, prime, and hyperintegral-domain theory on top of
`NaryHyper.NaryHyperideal` (`PaperLib.Algebra.NaryHyperstructure.Hyperideal`):

1. **Invertibility, maximality, Jacobson radical, and local hyperrings**:
   `NaryHyper.CommKrasnerMnHyperring.IsInvertible`, `NaryHyper.NaryHyperideal.IsMaximal`, Zorn's
   theorem `NaryHyper.NaryHyperideal.exists_le_maximal`, `NaryHyper.NaryHyperideal.jacobson`, and
   `NaryHyper.NaryHyperideal.IsLocal` with the non-invertibility characterization
   `NaryHyper.NaryHyperideal.IsLocal.notMem_maximal_iff_isInvertible`.
2. **Prime hyperideals and `n`-ary hyperintegral domains**: `NaryHyper.NaryHyperideal.IsPrime`
   with elementwise, binary (`nmulBin`), and hyperideal characterizations,
   `NaryHyper.NaryHyperideal.IsMaximal.isPrime`, and `NaryHyper.IsNaryHyperdomain`
   (`↔ (⊥ : NaryHyperideal G m n).IsPrime`).
3. **Discrete correspondence and nontrivial witnesses**: order isomorphism
   `DiscreteHyper.idealOrderIso` preserving primality, maximality, and domains, together with
   nontrivial multivalued domain, proper hyperideal, and non-local hyperring witnesses.

## Main declarations
- `NaryHyper.CommKrasnerMnHyperring.IsInvertible`,
  `NaryHyper.CommKrasnerMnHyperring.isInvertible_iff_spanSingleton_eq_top`,
  `NaryHyper.CommKrasnerMnHyperring.isInvertible_nmulBin_iff`
- `NaryHyper.NaryHyperideal.IsMaximal`, `NaryHyper.NaryHyperideal.exists_le_maximal`,
  `NaryHyper.NaryHyperideal.jacobson`, `NaryHyper.NaryHyperideal.IsLocal`,
  `NaryHyper.NaryHyperideal.IsLocal.notMem_maximal_iff_isInvertible`
- `NaryHyper.NaryHyperideal.IsPrime`, `NaryHyper.NaryHyperideal.isPrime_iff_nmulBin`,
  `NaryHyper.NaryHyperideal.isPrime_iff_hyperideal`, `NaryHyper.NaryHyperideal.IsMaximal.isPrime`,
  `NaryHyper.IsNaryHyperdomain`, `NaryHyper.isNaryHyperdomain_iff_bot_isPrime`
- `DiscreteHyper.idealOrderIso`, `DiscreteHyper.idealOrderIso_isPrime_iff`,
  `DiscreteHyper.idealOrderIso_isMaximal_iff`, `DiscreteHyper.isNaryHyperdomain_iff`
- `NaryHyper.exists_naryHyperdomain`, `NaryHyper.exists_proper_nontrivial_hyperideal`,
  `NaryHyper.exists_not_isLocal`

## References

* Mahdi Anbarloei, *Merging N-hyperideals and J-hyperideals in one frame*, arXiv:2405.01294
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NaryHyper

/-! ### Section 1: Invertibility (`CommKrasnerMnHyperring.IsInvertible`) -/

namespace CommKrasnerMnHyperring

section Invertible
variable {G : Type*} {n : ℕ} [Zero G] [NaryMonoidWithZero G n]

/-- An element `x : G` is invertible if there exists `y : G` with `nmulBin x y = 1`. -/
@[expose] def IsInvertible (x : G) : Prop :=
  ∃ y : G, nmulBin (n := n) x y = 1

/-- Definitional unfolding of `CommKrasnerMnHyperring.IsInvertible`. -/
lemma isInvertible_def (x : G) :
    IsInvertible (n := n) x = ∃ y : G, nmulBin (n := n) x y = 1 := rfl

/-- Characterization of `CommKrasnerMnHyperring.IsInvertible`. -/
theorem isInvertible_iff {x : G} :
    IsInvertible (n := n) x ↔ ∃ y : G, nmulBin (n := n) x y = 1 := Iff.rfl

/-- `1` is invertible. -/
@[simp] theorem isInvertible_one : IsInvertible (n := n) (1 : G) :=
  ⟨1, nmulBin_one 1⟩

/-- Products of invertible elements under `nmulBin` are invertible, and conversely. -/
theorem isInvertible_nmulBin_iff [CommNarySemigroup G n] {x y : G} :
    IsInvertible (n := n) (nmulBin (n := n) x y) ↔
      IsInvertible (n := n) x ∧ IsInvertible (n := n) y := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨⟨nmulBin (n := n) y z, ?_⟩, ⟨nmulBin (n := n) x z, ?_⟩⟩
    · rwa [← nmulBin_assoc]
    · rw [← nmulBin_assoc, nmulBin_comm y x]
      exact hz
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨nmulBin (n := n) a b, ?_⟩
    calc nmulBin (n := n) (nmulBin (n := n) x y) (nmulBin (n := n) a b)
        = nmulBin (n := n) (nmulBin (n := n) x a) (nmulBin (n := n) y b) := by
          simp only [nmulBin_assoc]; congr 1
          rw [← nmulBin_assoc y a b, nmulBin_comm y a, nmulBin_assoc]
      _ = 1 := by rw [ha, hb, one_nmulBin]

end Invertible

section InvertibleSpan
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- In a nontrivial hyperring, `0` is not invertible. -/
@[simp] theorem not_isInvertible_zero [Nontrivial G] : ¬ IsInvertible (n := n) (0 : G) := by
  rintro ⟨y, hy⟩
  rw [zero_nmulBin] at hy
  exact (NaryHyperideal.bot_ne_top_iff_nontrivial (G := G) (m := m) (n := n)).mpr inferInstance
    (NaryHyperideal.eq_top_iff_one_mem.mpr (hy ▸ (⊥ : NaryHyperideal G m n).zero_mem))

/-- An element `x : G` is invertible if and only if `spanSingleton x = ⊤`. -/
theorem isInvertible_iff_spanSingleton_eq_top {x : G} :
    IsInvertible (n := n) x ↔ NaryHyperideal.spanSingleton (m := m) (n := n) x = ⊤ := by
  rw [NaryHyperideal.eq_top_iff_one_mem, NaryHyperideal.mem_spanSingleton, isInvertible_iff]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, (nmulBin_comm x y).symm.trans hy⟩
  · rintro ⟨r, hr⟩; exact ⟨r, (nmulBin_comm r x).symm.trans hr⟩

end InvertibleSpan
end CommKrasnerMnHyperring

/-! ### Section 2: Maximal Hyperideals, Jacobson Radical, and Local Hyperrings -/

namespace NaryHyperideal

section MaximalLocal
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- A hyperideal `M` is maximal if it is proper and no hyperideal lies strictly between `M` and `⊤`.
-/
@[expose] def IsMaximal (M : NaryHyperideal G m n) : Prop :=
  M ≠ ⊤ ∧ ∀ B : NaryHyperideal G m n, M ≤ B → B = M ∨ B = ⊤

/-- Definitional unfolding of `NaryHyperideal.IsMaximal`. -/
lemma isMaximal_def (M : NaryHyperideal G m n) :
    M.IsMaximal = (M ≠ ⊤ ∧ ∀ B : NaryHyperideal G m n, M ≤ B → B = M ∨ B = ⊤) := rfl

/-- Maximal hyperideals coincide with coatoms in the complete lattice `NaryHyperideal G m n`. -/
theorem isMaximal_iff_isCoatom {M : NaryHyperideal G m n} : M.IsMaximal ↔ IsCoatom M := by
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨hne, fun B hMB ↦ ?_⟩
    rcases hmax B hMB.le with rfl | rfl
    · exact absurd hMB (lt_irrefl _)
    · rfl
  · intro ⟨hne, hco⟩
    refine ⟨hne, fun B hMB ↦ ?_⟩
    rcases hMB.eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (hco B hlt)

/-- A maximal hyperideal is proper. -/
theorem IsMaximal.ne_top {M : NaryHyperideal G m n} (hM : M.IsMaximal) : M ≠ ⊤ := hM.1

/-- If `M` is maximal and `M ≤ B ≠ ⊤`, then `B = M`. -/
theorem IsMaximal.eq_of_le {M B : NaryHyperideal G m n} (hM : M.IsMaximal) (hMB : M ≤ B)
    (hB : B ≠ ⊤) : B = M := (hM.2 B hMB).resolve_right hB

/-- Zorn's lemma for hyperideals: every proper hyperideal `A ≠ ⊤` is contained in a maximal
hyperideal. -/
theorem exists_le_maximal (A : NaryHyperideal G m n) (hA : A ≠ ⊤) :
    ∃ M : NaryHyperideal G m n, M.IsMaximal ∧ A ≤ M := by
  let S : Set (NaryHyperideal G m n) := {B | A ≤ B ∧ B ≠ ⊤}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ B ∈ C, B ≤ ub := by
    intro C hCS hC y hy
    have hne : C.Nonempty := ⟨y, hy⟩
    refine ⟨sSup C, ⟨?_, ?_⟩, fun B hBC ↦ le_sSup hBC⟩
    · exact (hCS hy).1.trans (le_sSup hy)
    · intro htop
      have h1 : (1 : G) ∈ sSup C := htop ▸ mem_top 1
      rw [mem_sSup_of_directedOn hne hC.directedOn] at h1
      rcases h1 with ⟨B, hBC, h1B⟩
      exact (hCS hBC).2 (eq_top_iff_one_mem.mpr h1B)
  obtain ⟨M, hAM, ⟨_, hMtop⟩, hmax⟩ := zorn_le_nonempty₀ S hchain A ⟨le_rfl, hA⟩
  refine ⟨M, ⟨hMtop, fun B hMB ↦ ?_⟩, hAM⟩
  by_cases hB : B = ⊤
  · exact Or.inr hB
  · exact Or.inl (le_antisymm (hmax ⟨hAM.trans hMB, hB⟩ hMB) hMB)

end MaximalLocal

/-- The Jacobson radical `J(G)` of a Krasner `(m, n)`-hyperring: intersection of all maximal
hyperideals of `G` (equal to `⊤` when no maximal hyperideal exists). -/
@[expose] def jacobson (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    NaryHyperideal G m n :=
  sInf {M : NaryHyperideal G m n | M.IsMaximal}

/-- Definitional unfolding of `NaryHyperideal.jacobson`. -/
lemma jacobson_def (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    jacobson G m n = sInf {M : NaryHyperideal G m n | M.IsMaximal} := rfl

section JacobsonAPI
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Membership characterization for the Jacobson radical `jacobson G m n`. -/
@[simp] theorem mem_jacobson_iff {x : G} :
    x ∈ jacobson G m n ↔ ∀ M : NaryHyperideal G m n, M.IsMaximal → x ∈ M := by
  rw [jacobson_def, mem_sInf]; rfl

/-- Every maximal hyperideal contains `jacobson G m n`. -/
theorem jacobson_le_of_isMaximal {M : NaryHyperideal G m n} (hM : M.IsMaximal) :
    jacobson G m n ≤ M := sInf_le hM

end JacobsonAPI

/-- A commutative Krasner `(m, n)`-hyperring is local if it has a unique maximal hyperideal. -/
@[expose] def IsLocal (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] : Prop :=
  ∃! M : NaryHyperideal G m n, M.IsMaximal

/-- Definitional unfolding of `NaryHyperideal.IsLocal`. -/
lemma isLocal_def (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    IsLocal G m n = ∃! M : NaryHyperideal G m n, M.IsMaximal := rfl

section LocalAPI
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- In a local hyperring with unique maximal hyperideal `M`, every proper hyperideal is contained
in `M`. -/
theorem IsLocal.le_maximal {M B : NaryHyperideal G m n} (hloc : IsLocal G m n) (hM : M.IsMaximal)
    (hB : B ≠ ⊤) : B ≤ M := by
  obtain ⟨M', _, huniq⟩ := hloc
  obtain ⟨N, hN, hBN⟩ := exists_le_maximal B hB
  have h1 : M = M' := huniq M hM
  have h2 : N = M' := huniq N hN
  exact hBN.trans (h2.trans h1.symm).le

/-- In a local hyperring with maximal hyperideal `M`, `jacobson G m n = M`. -/
theorem IsLocal.jacobson_eq {M : NaryHyperideal G m n} (hloc : IsLocal G m n) (hM : M.IsMaximal) :
    jacobson G m n = M := by
  obtain ⟨M', _, huniq⟩ := hloc
  refine le_antisymm (jacobson_le_of_isMaximal hM) ?_
  intro x hx; rw [mem_jacobson_iff]
  intro N hN
  rw [huniq N hN, ← huniq M hM]
  exact hx

/-- In a local hyperring with maximal hyperideal `M`, an element is invertible if and only if it
does not lie in `M`. -/
theorem IsLocal.notMem_maximal_iff_isInvertible {M : NaryHyperideal G m n} (hloc : IsLocal G m n)
    (hM : M.IsMaximal) {x : G} : x ∉ M ↔ CommKrasnerMnHyperring.IsInvertible (n := n) x := by
  rw [CommKrasnerMnHyperring.isInvertible_iff_spanSingleton_eq_top (m := m)]
  constructor
  · intro hx
    by_contra hne
    exact hx ((hloc.le_maximal hM hne) (mem_spanSingleton_self x))
  · intro htop hx
    exact hM.ne_top (eq_top_iff_one_mem.mpr ((htop ▸ spanSingleton_le_iff.mpr hx) (mem_top 1)))

end LocalAPI

/-! ### Section 3: Prime Hyperideals and `n`-ary Hyperintegral Domains -/

section PrimeDomain
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- A proper hyperideal `P` is `n`-ary prime if `nmul v ∈ P` implies `v i ∈ P` for some `i`. -/
@[expose] def IsPrime (P : NaryHyperideal G m n) : Prop :=
  P ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ P → ∃ i : Fin n, v i ∈ P

/-- Definitional unfolding of `NaryHyperideal.IsPrime`. -/
lemma isPrime_def (P : NaryHyperideal G m n) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ P → ∃ i : Fin n, v i ∈ P) := rfl

/-- Properness of a prime hyperideal. -/
theorem IsPrime.ne_top {P : NaryHyperideal G m n} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- Elementwise prime property for `nmul`. -/
theorem IsPrime.mem_of_nmul_mem {P : NaryHyperideal G m n} (hP : P.IsPrime) {v : Fin n → G}
    (hv : NaryMul.nmul v ∈ P) : ∃ i : Fin n, v i ∈ P := hP.2 v hv

private lemma exists_mem_of_list_foldr_nmulBin_mem {P : NaryHyperideal G m n} (hP1 : (1 : G) ∉ P)
    (hbin : ∀ x y : G, CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ P → x ∈ P ∨ y ∈ P) :
    ∀ l : List G, l.foldr (CommKrasnerMnHyperring.nmulBin (n := n)) 1 ∈ P → ∃ a ∈ l, a ∈ P
  | [], h => absurd h hP1
  | a :: l, h => by
    rw [List.foldr_cons] at h
    rcases hbin _ _ h with ha | hl
    · exact ⟨a, by simp, ha⟩
    · rcases exists_mem_of_list_foldr_nmulBin_mem hP1 hbin l hl with ⟨b, hbl, hbP⟩
      exact ⟨b, by simp [hbl], hbP⟩

/-- Binary characterization of `n`-ary prime hyperideals via `nmulBin`. -/
theorem isPrime_iff_nmulBin {P : NaryHyperideal G m n} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ x y : G, CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ P →
      x ∈ P ∨ y ∈ P := by
  constructor
  · rintro ⟨hPtop, hP⟩
    refine ⟨hPtop, fun x y hxy ↦ ?_⟩
    rw [CommKrasnerMnHyperring.nmulBin_def] at hxy
    rcases hP _ hxy with ⟨i, hi⟩
    by_cases hi0 : i.val = 0
    · left; simpa [hi0] using hi
    · by_cases hi1 : i.val = 1
      · right; simpa [hi0, hi1] using hi
      · have h1 : (1 : G) ∈ P := by simpa [hi0, hi1] using hi
        exact absurd h1 (ne_top_iff_one_notMem.mp hPtop)
  · rintro ⟨hPtop, hbin⟩
    refine ⟨hPtop, fun v hv ↦ ?_⟩
    rw [CommKrasnerMnHyperring.nmul_eq_list_foldr] at hv
    rcases exists_mem_of_list_foldr_nmulBin_mem (ne_top_iff_one_notMem.mp hPtop) hbin
      (List.ofFn v) hv with ⟨a, ha, haP⟩
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    exact ⟨i, haP⟩

/-- Binary prime property for `IsPrime`. -/
theorem IsPrime.mem_or_mem {P : NaryHyperideal G m n} (hP : P.IsPrime) {x y : G}
    (hxy : CommKrasnerMnHyperring.nmulBin (n := n) x y ∈ P) : x ∈ P ∨ y ∈ P :=
  (isPrime_iff_nmulBin.mp hP).2 x y hxy

/-- Ideal-level characterization of `n`-ary prime hyperideals. -/
theorem isPrime_iff_hyperideal {P : NaryHyperideal G m n} :
    P.IsPrime ↔ P ≠ ⊤ ∧
      ∀ A : Fin n → NaryHyperideal G m n,
        nmulSet (fun i ↦ (A i : Set G)) ⊆ P → ∃ i : Fin n, A i ≤ P := by
  constructor
  · rintro ⟨hPtop, hP⟩
    refine ⟨hPtop, fun A hAP ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    choose v hvA hvP using fun i ↦ Set.not_subset.mp (hnot i)
    have hmem : NaryMul.nmul v ∈ P := hAP ⟨v, hvA, rfl⟩
    rcases hP v hmem with ⟨i, hi⟩
    exact hvP i hi
  · rintro ⟨hPtop, hA⟩
    refine ⟨hPtop, fun v hv ↦ ?_⟩
    let A : Fin n → NaryHyperideal G m n := fun i ↦ spanSingleton (v i)
    have hsub : nmulSet (fun i ↦ (A i : Set G)) ⊆ P := by
      rintro z ⟨w, hw, rfl⟩
      choose r hr using hw
      have hw_eq : w = fun i ↦ CommKrasnerMnHyperring.nmulBin (n := n) (r i) (v i) :=
        funext fun i ↦ (hr i).symm
      have hprod : NaryMul.nmul w =
          CommKrasnerMnHyperring.nmulBin (n := n) (NaryMul.nmul r) (NaryMul.nmul v) := by
        rw [← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul,
          ← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul,
          ← CommKrasnerMnHyperring.nmulFinset_univ_eq_nmul,
          CommKrasnerMnHyperring.nmulFinset_nmulBin, hw_eq]
      rw [hprod]
      exact nmulBin_mem_right _ hv
    rcases hA A hsub with ⟨i, hi⟩
    exact ⟨i, hi (mem_spanSingleton_self (v i))⟩

/-- Every maximal hyperideal is `n`-ary prime. -/
theorem IsMaximal.isPrime {M : NaryHyperideal G m n} (hM : M.IsMaximal) : M.IsPrime := by
  rw [isPrime_iff_nmulBin]
  refine ⟨hM.ne_top, fun x y hxy ↦ ?_⟩
  by_cases hx : x ∈ M
  · exact Or.inl hx
  · right
    have hlt : M < M ⊔ spanSingleton x :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hx (heq ▸ le_def.mp le_sup_right (mem_spanSingleton_self x))
    have htop : M ⊔ spanSingleton x = ⊤ :=
      (isMaximal_iff_isCoatom.mp hM).2 _ hlt
    have h1 : (1 : G) ∈ M ⊔ spanSingleton x := htop ▸ mem_top 1
    rw [mem_sup_iff] at h1
    rcases h1 with ⟨a, haM, b, ⟨r, rfl⟩, h1ab⟩
    have hy : y ∈ (CommKrasnerMnHyperring.nmulBin (n := n) · y) ''
        NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 a
          (CommKrasnerMnHyperring.nmulBin (n := n) r x)) :=
      ⟨1, h1ab, CommKrasnerMnHyperring.one_nmulBin y⟩
    rw [CommKrasnerMnHyperring.haddN_nmulBin] at hy
    have hpad : (fun j ↦ CommKrasnerMnHyperring.nmulBin (n := n)
        (NaryHyper.pairPad (n := m) 0 a (CommKrasnerMnHyperring.nmulBin (n := n) r x) j) y) =
        NaryHyper.pairPad (n := m) 0 (CommKrasnerMnHyperring.nmulBin (n := n) a y)
          (CommKrasnerMnHyperring.nmulBin (n := n) r
            (CommKrasnerMnHyperring.nmulBin (n := n) x y)) := by
      ext j; simp only [NaryHyper.pairPad_apply]
      split_ifs <;> simp [CommKrasnerMnHyperring.nmulBin_assoc]
    rw [hpad] at hy
    exact M.haddN_pairPad_mem (nmulBin_mem_left haM y) (nmulBin_mem_right r hxy) hy

end PrimeDomain
end NaryHyperideal

/-- A commutative Krasner `(m, n)`-hyperring is an `n`-ary hyperintegral domain if it is
nontrivial and has no `n`-ary zero divisors. -/
@[expose] def IsNaryHyperdomain (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] : Prop :=
  Nontrivial G ∧ ∀ v : Fin n → G, NaryMul.nmul v = 0 → ∃ i : Fin n, v i = 0

/-- Definitional unfolding of `IsNaryHyperdomain`. -/
lemma isNaryHyperdomain_def (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    IsNaryHyperdomain G m n =
      (Nontrivial G ∧ ∀ v : Fin n → G, NaryMul.nmul v = 0 → ∃ i : Fin n, v i = 0) := rfl

/-- `G` is an `n`-ary hyperintegral domain if and only if `(⊥ : NaryHyperideal G m n)` is prime. -/
theorem isNaryHyperdomain_iff_bot_isPrime (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    IsNaryHyperdomain G m n ↔ (⊥ : NaryHyperideal G m n).IsPrime := by
  simp only [isNaryHyperdomain_def, NaryHyperideal.isPrime_def,
    NaryHyperideal.bot_ne_top_iff_nontrivial, NaryHyperideal.mem_bot]

/-- Binary characterization of `n`-ary hyperintegral domains via `nmulBin`. -/
theorem isNaryHyperdomain_iff_nmulBin (G : Type*) (m n : ℕ) [CommKrasnerMnHyperring G m n] :
    IsNaryHyperdomain G m n ↔
      Nontrivial G ∧
        ∀ x y : G, CommKrasnerMnHyperring.nmulBin (n := n) x y = 0 → x = 0 ∨ y = 0 := by
  rw [isNaryHyperdomain_iff_bot_isPrime, NaryHyperideal.isPrime_iff_nmulBin,
    NaryHyperideal.bot_ne_top_iff_nontrivial]
  simp only [NaryHyperideal.mem_bot]

end NaryHyper

/-! ### Section 4: Discrete Correspondence (`DiscreteHyper.idealOrderIso`) and Witnesses -/

namespace DiscreteHyper
open NaryHyper
section IdealIso
variable (R : Type*) [CommRing R] (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo]

/-- Order isomorphism between hyperideals of `DiscreteHyper R` and ordinary ideals of `R`. -/
@[expose] def idealOrderIso : NaryHyperideal (DiscreteHyper R) m n ≃o Ideal R where
  toFun A :=
    { carrier := {r : R | (⟨r⟩ : DiscreteHyper R) ∈ A}
      zero_mem' := A.zero_mem
      add_mem' := fun {a b} ha hb ↦ by
        have hm : 2 ≤ m := Nat.AtLeastTwo.prop
        have h1m : 1 < m := by omega
        have h0m : 0 < m := by omega
        have hmem : (⟨a + b⟩ : DiscreteHyper R) ∈
            NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 ⟨a⟩ ⟨b⟩) := by
          rw [haddN_eq, Set.mem_singleton_iff]
          apply DiscreteHyper.ext
          have hcomp : (fun i : Fin m ↦
              (NaryHyper.pairPad (n := m) 0 (⟨a⟩ : DiscreteHyper R) ⟨b⟩ i).val) =
              NaryHyper.pairPad (n := m) 0 a b := by
            ext i; simp only [NaryHyper.pairPad_apply]; split_ifs <;> rfl
          rw [hcomp, Fin.sum_ofFn]
          have hne01 : (⟨1, h1m⟩ : Fin m) ≠ ⟨0, h0m⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [← Finset.add_sum_erase Finset.univ (NaryHyper.pairPad (n := m) 0 a b)
              (Finset.mem_univ ⟨0, h0m⟩),
            ← Finset.add_sum_erase (Finset.univ.erase ⟨0, h0m⟩)
              (NaryHyper.pairPad (n := m) 0 a b)
              (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ ⟨1, h1m⟩⟩)]
          have h0 : NaryHyper.pairPad (n := m) 0 a b ⟨0, h0m⟩ = a := by simp
          have h1 : NaryHyper.pairPad (n := m) 0 a b ⟨1, h1m⟩ = b := by simp
          have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, h0m⟩).erase ⟨1, h1m⟩,
              NaryHyper.pairPad (n := m) 0 a b i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hi1 : i ≠ ⟨1, h1m⟩ := (Finset.mem_erase.mp hi).1
              have hi0 : i ≠ ⟨0, h0m⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
                show i.val ≠ 1 from fun h ↦ hi1 (Fin.ext h)]
          rw [h0, h1, hrest, add_zero]
        exact A.haddN_pairPad_mem ha hb hmem
      smul_mem' := fun c {a} ha ↦ by
        change (⟨c * a⟩ : DiscreteHyper R) ∈ A
        have hmul : (⟨c * a⟩ : DiscreteHyper R) =
            CommKrasnerMnHyperring.nmulBin (n := n) ⟨c⟩ ⟨a⟩ := by simp [mk_mul]
        rw [hmul]
        exact NaryHyperideal.nmulBin_mem_right ⟨c⟩ ha }
  invFun I := NaryHyperideal.ofBinary {x : DiscreteHyper R | x.val ∈ I} I.zero_mem
    (fun {x} hx ↦ I.neg_mem hx)
    (fun {x y} hx hy z hz ↦ by
      change z ∈ NaryHyperAdd.haddN _ at hz
      rw [haddN_eq, Set.mem_singleton_iff] at hz
      change z.val ∈ I
      have hzval : z.val = (List.ofFn (fun i ↦
          (NaryHyper.pairPad (n := m) 0 x y i).val)).sum := congrArg DiscreteHyper.val hz
      rw [hzval]
      refine I.list_sum_mem fun a ha ↦ ?_
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      simp only [NaryHyper.pairPad_apply]; split_ifs
      · exact hx
      · exact hy
      · exact I.zero_mem)
    (fun r {x} hx ↦ by
      change (CommKrasnerMnHyperring.nmulBin (n := n) r x).val ∈ I
      rw [nmulBin_eq, val_mul]
      exact I.mul_mem_left r.val hx)
  left_inv A := by ext x; rfl
  right_inv I := by ext x; rfl
  map_rel_iff' := fun {A B} ↦ ⟨fun h ⟨r⟩ hr ↦ h hr, fun h r hr ↦ h hr⟩

/-- Membership in `idealOrderIso R m n A`. -/
@[simp] theorem mem_idealOrderIso {A : NaryHyperideal (DiscreteHyper R) m n} {r : R} :
    r ∈ idealOrderIso R m n A ↔ (⟨r⟩ : DiscreteHyper R) ∈ A := by
  rfl

/-- Membership in `(idealOrderIso R m n).symm I`. -/
@[simp] theorem mem_idealOrderIso_symm {I : Ideal R} {x : DiscreteHyper R} :
    x ∈ (idealOrderIso R m n).symm I ↔ x.val ∈ I := by
  rfl

/-- `idealOrderIso` matches `⊥`. -/
theorem idealOrderIso_bot :
    idealOrderIso R m n (⊥ : NaryHyperideal (DiscreteHyper R) m n) = ⊥ := by
  ext r; simp

/-- `idealOrderIso` matches `⊤`. -/
theorem idealOrderIso_top :
    idealOrderIso R m n (⊤ : NaryHyperideal (DiscreteHyper R) m n) = ⊤ := by
  ext r; simp

/-- `idealOrderIso` preserves primality. -/
theorem idealOrderIso_isPrime_iff {A : NaryHyperideal (DiscreteHyper R) m n} :
    A.IsPrime ↔ (idealOrderIso R m n A).IsPrime := by
  rw [NaryHyperideal.isPrime_iff_nmulBin, Ideal.isPrime_iff]
  constructor
  · rintro ⟨hA, hbin⟩
    refine ⟨fun h ↦ hA ((idealOrderIso R m n).injective (h.trans (idealOrderIso_top R m n).symm)),
      fun {x y} hxy ↦ ?_⟩
    have hxy' : CommKrasnerMnHyperring.nmulBin (n := n) (⟨x⟩ : DiscreteHyper R) ⟨y⟩ ∈ A := by
      simpa [nmulBin_eq] using hxy
    simpa [mem_idealOrderIso] using hbin ⟨x⟩ ⟨y⟩ hxy'
  · rintro ⟨hI, hmul⟩
    refine ⟨fun h ↦ hI (by rw [h, idealOrderIso_top]), fun ⟨x⟩ ⟨y⟩ hxy ↦ ?_⟩
    have hxy' : x * y ∈ idealOrderIso R m n A := by
      rw [mem_idealOrderIso]; simpa [nmulBin_eq, mk_mul] using hxy
    simpa [mem_idealOrderIso] using hmul hxy'

/-- `idealOrderIso` preserves maximality. -/
theorem idealOrderIso_isMaximal_iff {A : NaryHyperideal (DiscreteHyper R) m n} :
    A.IsMaximal ↔ (idealOrderIso R m n A).IsMaximal := by
  rw [NaryHyperideal.isMaximal_iff_isCoatom, Ideal.isMaximal_def]
  exact (OrderIso.isCoatom_iff (idealOrderIso R m n) A).symm

/-- `DiscreteHyper R` is an `n`-ary hyperintegral domain if and only if `R` is an integral domain.
-/
theorem isNaryHyperdomain_iff :
    IsNaryHyperdomain (DiscreteHyper R) m n ↔ IsDomain R := by
  rw [isNaryHyperdomain_iff_nmulBin, isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨fun ⟨hnt, hnz⟩ ↦ ⟨⟨fun {a b} hab ↦ ?_⟩, ?_⟩, fun ⟨hnz, hnt⟩ ↦ ⟨?_, fun x y hxy ↦ ?_⟩⟩
  · have h := hnz ⟨a⟩ ⟨b⟩ (by rw [nmulBin_eq, ← mk_mul, hab]; rfl)
    exact h.imp (congrArg val) (congrArg val)
  · obtain ⟨x, y, hxy⟩ := hnt
    exact ⟨x.val, y.val, fun h ↦ hxy (DiscreteHyper.ext h)⟩
  · obtain ⟨a, b, hab⟩ := hnt
    exact ⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩
  · rw [nmulBin_eq] at hxy
    have h0 : x.val * y.val = 0 := congrArg DiscreteHyper.val hxy
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with hx | hy
    · exact Or.inl (DiscreteHyper.ext hx)
    · exact Or.inr (DiscreteHyper.ext hy)

end IdealIso
end DiscreteHyper

namespace NaryHyper
section Witnesses

private lemma ideal_span_two_int_isMaximal : (Ideal.span {(2 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ by rw [Ideal.mem_span_singleton] at h1; omega, fun J x hIJ hx hxJ ↦ ?_⟩
  rw [Ideal.mem_span_singleton] at hx
  have h2J : (2 : ℤ) ∈ J := hIJ (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  have h1eq : (1 : ℤ) = x - (x / 2) • (2 : ℤ) := by
    change (1 : ℤ) = x - (x / 2) * 2
    omega
  rw [h1eq]
  exact J.sub_mem hxJ (J.smul_mem _ h2J)

private lemma ideal_span_three_int_isMaximal : (Ideal.span {(3 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ by rw [Ideal.mem_span_singleton] at h1; omega, fun J x hIJ hx hxJ ↦ ?_⟩
  rw [Ideal.mem_span_singleton] at hx
  have h3J : (3 : ℤ) ∈ J := hIJ (Ideal.subset_span (Set.mem_singleton (3 : ℤ)))
  have hmod : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have h1eq : (1 : ℤ) = x - (x / 3) • (3 : ℤ) := by
      change (1 : ℤ) = x - (x / 3) * 3
      omega
    rw [h1eq]
    exact J.sub_mem hxJ (J.smul_mem _ h3J)
  · have h1eq : (1 : ℤ) = (x / 3 + 1) • (3 : ℤ) - x := by
      change (1 : ℤ) = (x / 3 + 1) * 3 - x
      omega
    rw [h1eq]
    exact J.sub_mem (J.smul_mem _ h3J) hxJ

/-- Nontrivial multivalued `n`-ary hyperintegral domain witness via `IciOrZero 1`. -/
theorem exists_naryHyperdomain (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n),
      IsNaryHyperdomain G m n ∧
        (@NaryHyperAdd.haddN G m _ (fun _ : Fin m ↦ 1)).Nontrivial :=
  ⟨IciOrZero 1, inferInstance,
    ⟨⟨0, 1, IciOrZero.zero_ne_one⟩, fun v hv ↦ IciOrZero.nmul_one_eq_zero_iff v |>.mp hv⟩,
    IciOrZero.nontrivial_haddN_const_one⟩

/-- Nontrivial proper hyperideal witness in the multivalued hyperring `IccUnit 1`: `[0, 1/2]` is a
nonzero proper hyperideal. -/
theorem exists_proper_nontrivial_hyperideal (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (A : NaryHyperideal G m n),
      A ≠ ⊥ ∧ A ≠ ⊤ := by
  let _ : CommKrasnerMnHyperring (IccUnit 1) m n := IccUnit.instCommKrasnerMnHyperring
  let A : NaryHyperideal (IccUnit 1) m n :=
    NaryHyperideal.ofBinary {p : IccUnit 1 | p.val ≤ 1 / 2}
      (by change (0 : IccUnit 1).val ≤ 1 / 2; simp)
      (fun {p} hp ↦ hp)
      (fun {p q} hp hq z hz ↦ by
        change z ∈ @NaryHyperAdd.haddN (IccUnit 1) m IccUnit.instNaryHyperAdd _ at hz
        rw [IccUnit.haddN_eq] at hz
        suffices hlist : ∀ l : List (IccUnit 1), (∀ u ∈ l, u.val ≤ 1 / 2) →
            ∀ w ∈ @haddList (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero l, w.val ≤ 1 / 2 from
          hlist _ (fun u hu ↦ by
            rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
            simp only [NaryHyper.pairPad_apply]; split_ifs
            · exact hp
            · exact hq
            · change (0 : IccUnit 1).val ≤ 1 / 2; simp) z hz
        intro l hl
        induction l with
        | nil =>
          intro w hw
          rw [@haddList_nil (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero,
            Set.mem_singleton_iff] at hw
          rw [hw]; simp
        | cons u us ih =>
          intro w hw
          rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hw
          rcases hw with ⟨b, hb, hwb⟩
          have hu : u.val ≤ 1 / 2 := hl u (by simp)
          have hbus : b.val ≤ 1 / 2 := ih (fun v hv ↦ hl v (by simp [hv])) b hb
          rw [IccUnit.mem_hadd_iff] at hwb
          rcases hwb with ⟨_, hle⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact hle.trans hu
          · exact hbus
          · exact hu)
      (fun r {p} hp ↦ by
        change (CommKrasnerMnHyperring.nmulBin (n := n) r p).val ≤ 1 / 2
        rw [IccUnit.nmulBin_eq, IccUnit.val_mul_one]
        exact (mul_le_of_le_one_left p.nonneg r.le_bound).trans hp)
  refine ⟨IccUnit 1, inferInstance, A, ?_, ?_⟩
  · intro hbot
    have hmem : IccUnit.ofReal 1 (1 / 2) (by norm_num) (by norm_num) ∈ A := by
      change (1 / 2 : ℝ) ≤ 1 / 2; exact le_rfl
    rw [hbot, NaryHyperideal.mem_bot] at hmem
    have : (1 / 2 : ℝ) = 0 := congrArg IccUnit.val hmem
    norm_num at this
  · intro htop
    have h1 : (1 : IccUnit 1) ∈ A := htop ▸ NaryHyperideal.mem_top 1
    change (1 : IccUnit 1).val ≤ 1 / 2 at h1
    rw [IccUnit.val_one] at h1
    norm_num at h1

/-- Nontrivial non-local Krasner `(m, n)`-hyperring witness via `DiscreteHyper ℤ`. -/
theorem exists_not_isLocal (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n),
      Nontrivial G ∧ ¬ NaryHyperideal.IsLocal G m n := by
  refine ⟨DiscreteHyper ℤ, inferInstance, inferInstance, fun ⟨M, _, huniq⟩ ↦ ?_⟩
  let P₂ : NaryHyperideal (DiscreteHyper ℤ) m n :=
    (DiscreteHyper.idealOrderIso ℤ m n).symm (Ideal.span {(2 : ℤ)})
  let P₃ : NaryHyperideal (DiscreteHyper ℤ) m n :=
    (DiscreteHyper.idealOrderIso ℤ m n).symm (Ideal.span {(3 : ℤ)})
  have h2max : P₂.IsMaximal := by
    rw [DiscreteHyper.idealOrderIso_isMaximal_iff, OrderIso.apply_symm_apply]
    exact ideal_span_two_int_isMaximal
  have h3max : P₃.IsMaximal := by
    rw [DiscreteHyper.idealOrderIso_isMaximal_iff, OrderIso.apply_symm_apply]
    exact ideal_span_three_int_isMaximal
  have heq : P₂ = P₃ := (huniq P₂ h2max).trans (huniq P₃ h3max).symm
  have h2mem : (⟨2⟩ : DiscreteHyper ℤ) ∈ P₃ := by
    rw [← heq]
    exact (DiscreteHyper.mem_idealOrderIso_symm ℤ m n).mpr
      (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  have h2div : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
    (DiscreteHyper.mem_idealOrderIso_symm ℤ m n).mp h2mem
  rw [Ideal.mem_span_singleton] at h2div
  omega

end Witnesses
end NaryHyper

end
