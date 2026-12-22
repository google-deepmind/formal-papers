module

public import PaperLib.Algebra.EvolutionAlgebra.Automorphism
public import PaperLib.Algebra.EvolutionAlgebra.NilpotentPath
public import PaperLib.Algebra.EvolutionAlgebra.NilpotentStructure
public import PaperLib.Algebra.EvolutionAlgebra.QuadraticSystem

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Complete Evolution Algebras

Structure and classification theorems for finite-dimensional complete evolution algebras over an
algebraically closed field `K`:

1. **Existence of nonzero proper subalgebras**:
   - `EvolutionAlgebra.exists_proper_ne_bot_nonUnitalSubalgebra`: every finite-dimensional
     evolution algebra `E` of dimension at least `2` over an algebraically closed field `K` admits a
     nonzero proper non-unital `K`-subalgebra `S` (`S ≠ ⊥ ∧ S ≠ ⊤`).
2. **Non-completeness of higher-dimensional perfect evolution algebras**:
   - `EvolutionAlgebra.not_isComplete_of_isPerfect`: no finite-dimensional perfect evolution
     algebra of dimension at least `2` over an algebraically closed field `K` is complete.
3. **Completeness of basic models and non-nilpotent complete classification**:
   - `EvolutionAlgebra.isComplete_ofMatrix_one` and
     `EvolutionAlgebra.isComplete_ofMatrix_one_prod_zero` prove completeness of
     `OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)` and its direct products with zero evolution
     algebras.
   - `EvolutionAlgebra.exists_iso_idem_of_not_isNilpotent_of_isComplete` classifies every
     `n`-dimensional non-nilpotent complete evolution algebra over an algebraically closed field
     `K`.
4. **Full classification and pairwise non-isomorphism**:
   - `EvolutionAlgebra.exists_iso_complete_classification` and
     `EvolutionAlgebra.pairwise_nonIso_complete_families` classify every `n`-dimensional
     (`1 ≤ n`) complete evolution algebra over an algebraically closed field into four pairwise
     non-isomorphic families, distinguished by
     `(IsNilpotent K E, finrank K (squareSubmodule K E))`.

## Main declarations

- `EvolutionAlgebra.exists_proper_ne_bot_nonUnitalSubalgebra`
- `EvolutionAlgebra.not_isComplete_of_isPerfect`
- `EvolutionAlgebra.isComplete_ofMatrix_one`
- `EvolutionAlgebra.isComplete_ofMatrix_one_prod_zero`
- `EvolutionAlgebra.exists_iso_idem_of_not_isNilpotent_of_isComplete`
- `EvolutionAlgebra.exists_iso_complete_classification`
- `EvolutionAlgebra.pairwise_nonIso_complete_families`

## Source correspondence

- Camacho, L. M., Khudoyberdiyev, A. Kh., and Omirov, B. A., *On the property of subalgebras
  of evolution algebras*, Algebr. Represent. Theory 22 (2019), no. 2, 281–296 (Conjectures 5.2
  and 5.3).
- García-Martínez, X. and Pérez-Rodríguez, A., *A note on complete evolution algebras* (2025)
  (Theorems 3.1, 3.2, 3.3, and Corollary 3.4).
- Extends `PaperLib.Algebra.EvolutionAlgebra.NilpotentStructure`,
  `PaperLib.Algebra.EvolutionAlgebra.QuadraticSystem`, and
  `PaperLib.Algebra.EvolutionAlgebra.NaturalVector`.
-/

@[expose] public section

universe u v w
open scoped NonUnitalAlgEquiv

namespace EvolutionAlgebra

/-! ### 1. Existence of Nonzero Proper Subalgebras -/

section ProperSubalgebra

private lemma exists_proper_ne_bot_of_mul_self_eq_smul {K : Type u} {E : Type v} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hdim : 2 ≤ Module.finrank K E) {u : E} (hu : u ≠ 0) {c : K}
    (hsq : u * u = c • u) :
    ∃ S : NonUnitalSubalgebra K E, S ≠ ⊥ ∧ S ≠ ⊤ := by
  have hmul : ∀ x y : E, x ∈ Submodule.span K {u} → y ∈ Submodule.span K {u} →
      x * y ∈ Submodule.span K {u} := by
    intro x y hx hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  let S : NonUnitalSubalgebra K E := (Submodule.span K {u}).toNonUnitalSubalgebra hmul
  refine ⟨S, fun hbot ↦ hu ?_, fun htop ↦ ?_⟩
  · have hmem : u ∈ (⊥ : NonUnitalSubalgebra K E) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton u)
    exact NonUnitalAlgebra.mem_bot.mp hmem
  · have hfinS : Module.finrank K S = 1 :=
      finrank_span_singleton hu
    have hfinTop : Module.finrank K S = Module.finrank K E := by
      change Module.finrank K S.toSubmodule = Module.finrank K E
      rw [htop, NonUnitalAlgebra.top_toSubmodule, finrank_top]
    omega

/-- Every finite-dimensional evolution algebra of dimension at least `2` over an algebraically
closed field admits a nonzero proper non-unital subalgebra. -/
theorem exists_proper_ne_bot_nonUnitalSubalgebra {K : Type u} {E : Type v} [Field K]
    [IsAlgClosed K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E]
    [SMulCommClass K E E] [FiniteDimensional K E] (hE : IsEvolutionAlgebra K E)
    (hdim : 2 ≤ Module.finrank K E) :
    ∃ S : NonUnitalSubalgebra K E, S ≠ ⊥ ∧ S ≠ ⊤ := by
  by_cases hbot : NonAssocAlgebra.squareSubmodule K E = ⊥
  · have hpos : 0 < Module.finrank K E := by omega
    obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hsq : u * u = (0 : K) • u := by
      rw [zero_smul]
      exact (Submodule.mem_bot K).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule u u)
    exact exists_proper_ne_bot_of_mul_self_eq_smul hdim hu hsq
  · by_cases hperf : NonAssocAlgebra.IsPerfect K E
    · obtain ⟨s, b, hb⟩ := isEvolutionAlgebra_iff_exists_basis.mp hE
      have hfin : Finite s := Module.Finite.finite_basis b
      have hne : Nonempty s := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        let _ : Fintype s := Fintype.ofFinite s
        have h0 : Module.finrank K E = 0 := by
          rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero]
        omega
      obtain ⟨u, hu_ne, hu_sq⟩ := exists_isNonzeroIdempotent_of_isAlgClosed b hb hperf
      exact exists_proper_ne_bot_of_mul_self_eq_smul hdim hu_ne (c := 1) (by simpa using hu_sq)
    · have hmul : ∀ x y : E, x ∈ NonAssocAlgebra.squareSubmodule K E →
          y ∈ NonAssocAlgebra.squareSubmodule K E →
          x * y ∈ NonAssocAlgebra.squareSubmodule K E := fun x y _ _ ↦
        NonAssocAlgebra.mul_mem_squareSubmodule x y
      let S : NonUnitalSubalgebra K E :=
        (NonAssocAlgebra.squareSubmodule K E).toNonUnitalSubalgebra hmul
      refine ⟨S, fun hbot' ↦ hbot (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr ?_),
        fun htop' ↦ hperf ?_⟩
      · have hmem : x ∈ (⊥ : NonUnitalSubalgebra K E) := hbot' ▸ hx
        exact NonUnitalAlgebra.mem_bot.mp hmem
      · rw [NonAssocAlgebra.isPerfect_iff]
        exact (congrArg NonUnitalSubalgebra.toSubmodule htop').trans
          NonUnitalAlgebra.top_toSubmodule

end ProperSubalgebra

/-! ### 2. Non-Completeness of Higher-Dimensional Perfect Evolution Algebras -/

section PerfectNotComplete

/-- No finite-dimensional perfect evolution algebra of dimension at least `2` over an algebraically
closed field is complete. -/
theorem not_isComplete_of_isPerfect {K : Type u} {E : Type v} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hE : IsEvolutionAlgebra K E) (hperf : NonAssocAlgebra.IsPerfect K E)
    (hdim : 2 ≤ Module.finrank K E) :
    ¬ IsComplete K E := by
  intro hcomp
  obtain ⟨s, b₀, hb₀⟩ := isEvolutionAlgebra_iff_exists_basis.mp hE
  have hfin : Finite s := Module.Finite.finite_basis b₀
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : 2 ≤ Fintype.card s := by
    rw [← Module.finrank_eq_card_basis b₀]
    exact hdim
  obtain ⟨u, hu_idem, hu_card⟩ := exists_isNonzeroIdempotent_card_support_ge_two b₀ hb₀ hperf hcard
  have hu_nv : IsNaturalVector K E u :=
    hcomp.isNaturalVector_of_mul_self_eq hu_idem.1 (c := 1) (by simpa using hu_idem.2)
  have hli_all : LinearIndependent K (fun i : s ↦ b₀ i * b₀ i) :=
    linearIndependent_mul_self_of_isPerfect b₀ hb₀ hperf
  have hli_supp : LinearIndependent K (fun i : support b₀ u ↦ b₀ i.val * b₀ i.val) :=
    hli_all.comp Subtype.val Subtype.val_injective
  have hle : (support b₀ u).card ≤ 1 :=
    card_support_le_one_of_isNaturalVector_of_linearIndependent b₀ hb₀ hu_nv hli_supp
  omega

end PerfectNotComplete

section ModelCompletenessAndSplitting

private lemma coe_sum_nonUnitalSubalgebra {ι R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (S : NonUnitalSubalgebra R A)
    (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : A) = ∑ i ∈ s, (f i : A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg₂ (· + ·) rfl ih

private lemma ofMatrix_one_mul_apply_zero {K : Type*} [Field K]
    (x y : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) : (x * y) 0 = x 0 * y 0 := by
  rw [ofMatrix_mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.one_apply_eq, one_mul]

private lemma ofMatrix_one_eq_smul_stdBasis {K : Type*} [Field K]
    (x : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) :
    x = x 0 • stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 := by
  apply (ofMatrixEquiv _).injective
  ext j
  rw [Fin.eq_zero j, ofMatrixEquiv_apply, ofMatrixEquiv_apply, ofMatrix_smul_apply,
    stdBasis_apply]
  simp only [↓reduceIte, mul_one]

private lemma ofMatrix_fin0_eq_zero {K : Type*} [Field K]
    (x : OfMatrix (0 : Matrix (Fin 0) (Fin 0) K)) : x = 0 := by
  apply (ofMatrixEquiv _).injective
  ext i
  exact Fin.elim0 i

/-- The 1-dimensional idempotent evolution algebra `OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)`
over a field `K` is complete. -/
theorem isComplete_ofMatrix_one {K : Type u} [Field K] :
    IsComplete K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) := by
  classical
  let A₁ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)
  let b₀ := stdBasis (1 : Matrix (Fin 1) (Fin 1) K)
  have hb₀ : IsNaturalBasis b₀ := isNaturalBasis_stdBasis _
  have : FiniteDimensional K A₁ := Module.Finite.of_basis b₀
  refine ⟨isEvolutionAlgebra_ofMatrix 1, fun S ↦ ?_⟩
  by_cases hbot : S = ⊥
  · subst hbot
    let bS : Module.Basis (∅ : Set (⊥ : NonUnitalSubalgebra K A₁)) K
        (⊥ : NonUnitalSubalgebra K A₁) :=
      Module.Basis.mk (R := K) (M := (⊥ : NonUnitalSubalgebra K A₁))
        (v := fun x : (∅ : Set (⊥ : NonUnitalSubalgebra K A₁)) ↦ x.val)
        (fun _ _ _ ↦ Finsupp.ext fun x ↦ (Set.notMem_empty x.val x.property).elim)
        (fun x _ ↦ by
          have hx0 : x = 0 := Subtype.ext (NonUnitalAlgebra.mem_bot.mp x.property)
          rw [hx0]
          exact Submodule.zero_mem _)
    let eqT : Fin 1 ≃ Set.range b₀ := Equiv.ofInjective b₀ b₀.injective
    let b' : Module.Basis (Set.range b₀) K A₁ := b₀.reindex eqT
    refine ⟨(∅ : Set (⊥ : NonUnitalSubalgebra K A₁)), bS,
      fun x _ _ ↦ (Set.notMem_empty x.val x.property).elim,
      Set.range b₀, b', fun x ↦ (Set.notMem_empty x.val x.property).elim,
      fun t₁ t₂ ht ↦ ?_, fun x ↦ (Set.notMem_empty x.val x.property).elim,
      fun x ↦ (Set.notMem_empty x.val x.property).elim⟩
    simp only [b', Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff b₀).mp hb₀ _ _ (eqT.symm.injective.ne ht)
  · have hpos : 0 < Module.finrank K S.toSubmodule :=
      Nat.pos_of_ne_zero fun h0 ↦ hbot
        (NonUnitalSubalgebra.toSubmodule_injective
          ((Submodule.finrank_eq_zero.mp h0).trans (by ext x; exact NonUnitalAlgebra.mem_bot.symm)))
    have hle : Module.finrank K S.toSubmodule ≤ Module.finrank K A₁ :=
      Submodule.finrank_le S.toSubmodule
    have hfinA₁ : Module.finrank K A₁ = 1 := by
      rw [finrank_ofMatrix, Fintype.card_fin]
    rw [hfinA₁] at hle
    have htopS : S.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfinA₁]; omega)
    have htop : S = ⊤ := NonUnitalSubalgebra.toSubmodule_injective
      (htopS.trans NonUnitalAlgebra.top_toSubmodule.symm)
    subst htop
    let eTop : A₁ ≃ₙₐ[K] (⊤ : NonUnitalSubalgebra K A₁) :=
      { toFun := fun x ↦ ⟨x, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let bS₀ : Module.Basis (Fin 1) K (⊤ : NonUnitalSubalgebra K A₁) :=
      b₀.map (NonAssocAlgebra.toLinearEquiv eTop)
    have hbS₀ : IsNaturalBasis bS₀ := hb₀.map eTop
    let eqU : Fin 1 ≃ Set.range bS₀ := Equiv.ofInjective bS₀ bS₀.injective
    let eqT : Fin 1 ≃ Set.range b₀ := Equiv.ofInjective b₀ b₀.injective
    let bS : Module.Basis (Set.range bS₀) K (⊤ : NonUnitalSubalgebra K A₁) := bS₀.reindex eqU
    let b' : Module.Basis (Set.range b₀) K A₁ := b₀.reindex eqT
    let f : Set.range bS₀ → Set.range b₀ := fun u ↦ eqT (eqU.symm u)
    refine ⟨Set.range bS₀, bS, fun u₁ u₂ hu ↦ ?_, Set.range b₀, b', f, fun t₁ t₂ ht ↦ ?_,
      eqT.injective.comp eqU.symm.injective, fun u ↦ ?_⟩
    · simp only [bS, Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff bS₀).mp hbS₀ _ _ (eqU.symm.injective.ne hu)
    · simp only [b', Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff b₀).mp hb₀ _ _ (eqT.symm.injective.ne ht)
    · simp only [bS, b', f, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bS₀,
        Module.Basis.map_apply]
      rfl

/-- Every algebra
`OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × OfMatrix (0 : Matrix (Fin k) (Fin k) K)`
over a field `K` is complete. -/
theorem isComplete_ofMatrix_one_prod_zero {K : Type u} [Field K] (k : ℕ) :
    IsComplete K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
      OfMatrix (0 : Matrix (Fin k) (Fin k) K)) := by
  have : FiniteDimensional K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) :=
    Module.Finite.of_basis (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))
  exact isComplete_prod_zero isComplete_ofMatrix_one

private lemma isComplete_snd_of_ofMatrix_one_prod {K : Type u} {B : Type v} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [FiniteDimensional K B]
    (hcomp : IsComplete K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × B)) :
    IsComplete K B := by
  classical
  let A₁ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)
  have : FiniteDimensional K A₁ :=
    Module.Finite.of_basis (stdBasis (1 : Matrix (Fin 1) (Fin 1) K))
  let eA := stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0
  let e₁ : A₁ × B := (eA, 0)
  have heA_zero : eA 0 = 1 := by simp [eA, stdBasis_apply]
  have he₁_sq : e₁ * e₁ = e₁ := by
    apply Prod.ext
    · apply (ofMatrixEquiv _).injective
      ext j
      rw [Fin.eq_zero j, ofMatrixEquiv_apply, ofMatrixEquiv_apply, Prod.fst_mul,
        ofMatrix_one_mul_apply_zero]
      simp [e₁, heA_zero]
    · exact mul_zero 0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun p : A₁ × B ↦ p.1 0) h
    rw [Prod.fst_zero, ofMatrix_zero_apply] at h0
    simp [e₁, heA_zero] at h0
  have he₁_mul : ∀ p : A₁ × B, e₁ * p = p.1 0 • e₁ := fun p ↦ by
    apply Prod.ext
    · apply (ofMatrixEquiv _).injective
      ext j
      rw [Fin.eq_zero j, ofMatrixEquiv_apply, ofMatrixEquiv_apply, Prod.fst_mul,
        ofMatrix_one_mul_apply_zero, Prod.smul_fst, ofMatrix_smul_apply]
      change eA 0 * p.1 0 = p.1 0 * eA 0
      ring
    · rw [Prod.smul_snd]
      simp [e₁]
  have hB_evo : IsEvolutionAlgebra K B := by
    obtain ⟨U₀, b₀, hb₀⟩ := hcomp.isNaturalVector_of_mul_self_eq he₁_ne (c := 1)
      (by simpa using he₁_sq)
    have hfinU : Finite U₀ := Module.Finite.finite_basis b₀
    let _ : Fintype U₀ := Fintype.ofFinite U₀
    let u₀ : U₀ := ⟨e₁, hb₀.2.2⟩
    have hu₀_val : b₀ u₀ = e₁ := hb₀.2.1 u₀
    let U' := {u : U₀ // u ≠ u₀}
    let y : U' → B := fun u ↦ (b₀ u.val).2
    have hfst0 : ∀ u : U', (b₀ u.val).1 = 0 := by
      intro u
      have hmul0 : e₁ * b₀ u.val = 0 := by
        rw [← hu₀_val]
        exact (isNaturalBasis_iff b₀).mp hb₀.1 u₀ u.val u.property.symm
      have h0 : (b₀ u.val).1 0 = 0 := by
        have h1 := congrArg (fun p : A₁ × B ↦ p.1 0) (he₁_mul (b₀ u.val))
        rw [hmul0, Prod.fst_zero, ofMatrix_zero_apply, Prod.smul_fst, ofMatrix_smul_apply] at h1
        simpa [e₁, heA_zero] using h1.symm
      rw [ofMatrix_one_eq_smul_stdBasis (b₀ u.val).1, h0, zero_smul]
    have hy_li : LinearIndependent K y := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_all : (∑ u : U₀, (if h : u = u₀ then (0 : K) else g ⟨u, h⟩) • b₀ u) = 0 := by
        apply Prod.ext
        · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          split_ifs with hu
          · simp
          · rw [hfst0 ⟨u, hu⟩, smul_zero]
        · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
          rw [← Fintype.sum_subtype_add_sum_subtype (fun u : U₀ ↦ u ≠ u₀)
            (fun u ↦ (if h : u = u₀ then (0 : K) else g ⟨u, h⟩) • (b₀ u).2)]
          have hpart1 : (∑ u : U',
              (if h : u.val = u₀ then (0 : K) else g ⟨u.val, h⟩) • (b₀ u.val).2) = 0 := by
            refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) hg
            simp [y, u.property]
          have hpart2 : (∑ u : {u : U₀ // ¬ (u ≠ u₀)},
              (if h : u.val = u₀ then (0 : K) else g ⟨u.val, h⟩) • (b₀ u.val).2) = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have hu : u.val = u₀ := Classical.not_not.mp u.property
            simp [hu]
          rw [hpart1, hpart2, add_zero]
      have hcoef := (Fintype.linearIndependent_iff.mp b₀.linearIndependent) _ hg_all
      intro u
      have hu := hcoef u.val
      simpa [u.property] using hu
    have hy_card : Fintype.card U' = Module.finrank K B := by
      have hfin_prod : Fintype.card U₀ = Module.finrank K (A₁ × B) :=
        (Module.finrank_eq_card_basis b₀).symm
      have hcard_split : Fintype.card U' + 1 = Fintype.card U₀ := by
        have h := Fintype.card_subtype_compl (fun u : U₀ ↦ u = u₀)
        change Fintype.card U' =
          Fintype.card U₀ - Fintype.card {u : U₀ // u = u₀} at h
        have h1 : Fintype.card {u : U₀ // u = u₀} = 1 := Fintype.card_subtype_eq u₀
        have hpos : 0 < Fintype.card U₀ := Fintype.card_pos_iff.mpr ⟨u₀⟩
        omega
      have hfinA₁ : Module.finrank K A₁ = 1 := by rw [finrank_ofMatrix, Fintype.card_fin]
      rw [Module.finrank_prod, hfinA₁] at hfin_prod
      omega
    let bB : Module.Basis U' K B :=
      Module.Basis.mk hy_li
        (le_of_eq (Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hy_li).trans hy_card)).symm)
    refine IsEvolutionAlgebra.of_basis bB fun u₁ u₂ hne ↦ ?_
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    have hmul0 : b₀ u₁.val * b₀ u₂.val = 0 :=
      (isNaturalBasis_iff b₀).mp hb₀.1 u₁.val u₂.val (Subtype.coe_ne_coe.mpr hne)
    exact congrArg Prod.snd hmul0
  refine ⟨hB_evo, fun S' ↦ ?_⟩
  let S : NonUnitalSubalgebra K (A₁ × B) :=
    { carrier := {p : A₁ × B | p.2 ∈ S'}
      add_mem' := fun ha hb ↦ S'.add_mem ha hb
      zero_mem' := S'.zero_mem
      mul_mem' := fun ha hb ↦ S'.mul_mem ha hb
      smul_mem' := fun r {x} hx ↦ S'.smul_mem r hx }
  have : FiniteDimensional K S :=
    FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  obtain ⟨U, bS, hbS, T, c, f, hc, hf, hcompat⟩ := hcomp.exists_naturalBasis_extension S
  have hfinU : Finite U := Module.Finite.finite_basis bS
  have hfinT : Finite T := Module.Finite.finite_basis c
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype T := Fintype.ofFinite T
  let e₁S : S := ⟨e₁, S'.zero_mem⟩
  have he₁_sum : e₁ = ∑ u : U, bS.repr e₁S u • (bS u : A₁ × B) := by
    have h := congrArg Subtype.val (Module.Basis.sum_repr bS e₁S).symm
    rw [coe_sum_nonUnitalSubalgebra] at h
    exact h
  have hex_u₀ : ∃ u₀ : U, bS.repr e₁S u₀ ≠ 0 ∧ (bS u₀ : A₁ × B).1 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfst0 : e₁.1 0 = 0 := by
      have h1 := congrArg (fun p : A₁ × B ↦ p.1 0) he₁_sum
      rw [Prod.fst_sum, ofMatrix_sum_apply] at h1
      rw [h1]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [Prod.smul_fst, ofMatrix_smul_apply]
      by_cases hα : bS.repr e₁S u = 0
      · simp [hα]
      · simp [hall u hα]
    simp [e₁, heA_zero] at hfst0
  obtain ⟨u₀, _, hfst_u₀⟩ := hex_u₀
  have hfst_u_zero : ∀ u : U, u ≠ u₀ → (bS u : A₁ × B).1 = 0 := by
    intro u hu
    have hmul0 : (bS u₀ : A₁ × B) * (bS u : A₁ × B) = 0 :=
      congrArg Subtype.val ((isNaturalBasis_iff bS).mp hbS u₀ u hu.symm)
    have h0 : (bS u : A₁ × B).1 0 = 0 := by
      have h1 := congrArg (fun p : A₁ × B ↦ p.1 0) hmul0
      rw [Prod.fst_mul, ofMatrix_one_mul_apply_zero, Prod.fst_zero, ofMatrix_zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left hfst_u₀
    rw [ofMatrix_one_eq_smul_stdBasis (bS u : A₁ × B).1, h0, zero_smul]
  have hfst_t_zero : ∀ t : T, t ≠ f u₀ → (c t).1 = 0 := by
    intro t ht
    have hmul0 : c (f u₀) * c t = 0 :=
      (isNaturalBasis_iff c).mp hc (f u₀) t ht.symm
    have h0 : (c t).1 0 = 0 := by
      have h1 := congrArg (fun p : A₁ × B ↦ p.1 0) hmul0
      rw [Prod.fst_mul, ofMatrix_one_mul_apply_zero, Prod.fst_zero, ofMatrix_zero_apply,
        ← hcompat u₀] at h1
      exact (mul_eq_zero.mp h1).resolve_left hfst_u₀
    rw [ofMatrix_one_eq_smul_stdBasis (c t).1, h0, zero_smul]
  let U' := {u : U // u ≠ u₀}
  let T' := {t : T // t ≠ f u₀}
  let vS : U' → S' := fun u ↦ ⟨(bS u.val : A₁ × B).2, (bS u.val).property⟩
  let vT : T' → B := fun t ↦ (c t.val).2
  have hvS_li : LinearIndependent K vS := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_all : (∑ u : U, (if h : u = u₀ then (0 : K) else g ⟨u, h⟩) • bS u) = 0 := by
      apply Subtype.ext
      rw [coe_sum_nonUnitalSubalgebra]
      apply Prod.ext
      · rw [Prod.fst_sum, ZeroMemClass.coe_zero, Prod.fst_zero]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        change ((if h : u = u₀ then (0 : K) else g ⟨u, h⟩) • (bS u : A₁ × B)).1 = 0
        rw [Prod.smul_fst]
        split_ifs with hu
        · simp
        · rw [hfst_u_zero u hu, smul_zero]
      · rw [Prod.snd_sum, ZeroMemClass.coe_zero, Prod.snd_zero]
        change (∑ u : U, ((if h : u = u₀ then (0 : K) else g ⟨u, h⟩) • (bS u : A₁ × B)).2) = 0
        simp only [Prod.smul_snd]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun u : U ↦ u ≠ u₀)
          (fun u ↦ (if h : u = u₀ then (0 : K) else g ⟨u, h⟩) • (bS u : A₁ × B).2)]
        have h1 : (∑ u : U',
            (if h : u.val = u₀ then (0 : K) else g ⟨u.val, h⟩) • (bS u.val : A₁ × B).2) = 0 := by
          have hg' : (∑ u : U', g u • (vS u : B)) = 0 := by
            have h0 := congrArg Subtype.val hg
            rw [coe_sum_nonUnitalSubalgebra, ZeroMemClass.coe_zero] at h0
            exact h0
          refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) hg'
          simp [vS, u.property]
        have h2 : (∑ u : {u : U // ¬ (u ≠ u₀)},
            (if h : u.val = u₀ then (0 : K) else g ⟨u.val, h⟩) • (bS u.val : A₁ × B).2) = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          have hu : u.val = u₀ := Classical.not_not.mp u.property
          simp [hu]
        rw [h1, h2, add_zero]
    have hcoef := (Fintype.linearIndependent_iff.mp bS.linearIndependent) _ hg_all
    intro u
    simpa [u.property] using hcoef u.val
  have hvS_span : ⊤ ≤ Submodule.span K (Set.range vS) := by
    rintro ⟨y, hyS'⟩ _
    let pS : S := ⟨(0, y), hyS'⟩
    have hp_sum : pS = ∑ u : U, bS.repr pS u • bS u := (Module.Basis.sum_repr bS pS).symm
    have hcoef₀ : bS.repr pS u₀ = 0 := by
      have h1 := congrArg (fun q : S ↦ (q : A₁ × B).1 0) hp_sum
      rw [coe_sum_nonUnitalSubalgebra, Prod.fst_sum, ofMatrix_sum_apply] at h1
      change (0 : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) 0 =
        ∑ u : U, (bS.repr pS u • (bS u : A₁ × B)).1 0 at h1
      rw [Finset.sum_eq_single u₀] at h1
      · simp only [ofMatrix_zero_apply, Prod.smul_fst, ofMatrix_smul_apply] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hfst_u₀
      · intro u _ hu
        rw [Prod.smul_fst, ofMatrix_smul_apply, hfst_u_zero u hu, ofMatrix_zero_apply, mul_zero]
      · intro hni; exact (hni (Finset.mem_univ u₀)).elim
    have hy_eq : (⟨y, hyS'⟩ : S') = ∑ u : U', bS.repr pS u.val • vS u := by
      apply Subtype.ext
      dsimp only
      have h2 := congrArg (fun q : S ↦ (q : A₁ × B).2) hp_sum
      rw [coe_sum_nonUnitalSubalgebra, Prod.snd_sum] at h2
      change y = ∑ u : U, (bS.repr pS u • (bS u : A₁ × B)).2 at h2
      simp only [Prod.smul_snd] at h2
      rw [h2, ← Fintype.sum_subtype_add_sum_subtype (fun u : U ↦ u ≠ u₀)
        (fun u ↦ bS.repr pS u • (bS u : A₁ × B).2)]
      have hpart2 : (∑ u : {u : U // ¬ (u ≠ u₀)}, bS.repr pS u.val • (bS u.val : A₁ × B).2) =
          0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hu : u.val = u₀ := Classical.not_not.mp u.property
        rw [hu, hcoef₀, zero_smul]
      rw [hpart2, add_zero, coe_sum_nonUnitalSubalgebra]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rfl
    rw [hy_eq]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have hvT_li : LinearIndependent K vT := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_all : (∑ t : T, (if h : t = f u₀ then (0 : K) else g ⟨t, h⟩) • c t) = 0 := by
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        split_ifs with ht
        · simp
        · rw [hfst_t_zero t ht, smul_zero]
      · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun t : T ↦ t ≠ f u₀)
          (fun t ↦ (if h : t = f u₀ then (0 : K) else g ⟨t, h⟩) • (c t).2)]
        have h1 : (∑ t : T',
            (if h : t.val = f u₀ then (0 : K) else g ⟨t.val, h⟩) • (c t.val).2) = 0 := by
          refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_) hg
          simp [vT, t.property]
        have h2 : (∑ t : {t : T // ¬ (t ≠ f u₀)},
            (if h : t.val = f u₀ then (0 : K) else g ⟨t.val, h⟩) • (c t.val).2) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have ht : t.val = f u₀ := Classical.not_not.mp t.property
          simp [ht]
        rw [h1, h2, add_zero]
    have hcoef := (Fintype.linearIndependent_iff.mp c.linearIndependent) _ hg_all
    intro t
    simpa [t.property] using hcoef t.val
  have hvT_span : ⊤ ≤ Submodule.span K (Set.range vT) := by
    intro z _
    let p : A₁ × B := (0, z)
    have hp_sum : p = ∑ t : T, c.repr p t • c t := (Module.Basis.sum_repr c p).symm
    have hcoef₀ : c.repr p (f u₀) = 0 := by
      have h1 := congrArg (fun q : A₁ × B ↦ q.1 0) hp_sum
      rw [Prod.fst_sum, ofMatrix_sum_apply] at h1
      change (0 : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) 0 =
        ∑ t : T, (c.repr p t • c t).1 0 at h1
      rw [Finset.sum_eq_single (f u₀)] at h1
      · simp only [ofMatrix_zero_apply, Prod.smul_fst, ofMatrix_smul_apply] at h1
        rw [← hcompat u₀] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hfst_u₀
      · intro t _ ht
        rw [Prod.smul_fst, ofMatrix_smul_apply, hfst_t_zero t ht, ofMatrix_zero_apply, mul_zero]
      · intro hni; exact (hni (Finset.mem_univ (f u₀))).elim
    have hz_eq : z = ∑ t : T', c.repr p t.val • vT t := by
      have h2 := congrArg (fun q : A₁ × B ↦ q.2) hp_sum
      rw [Prod.snd_sum] at h2
      change z = ∑ t : T, (c.repr p t • c t).2 at h2
      simp only [Prod.smul_snd] at h2
      rw [h2, ← Fintype.sum_subtype_add_sum_subtype (fun t : T ↦ t ≠ f u₀)
        (fun t ↦ c.repr p t • (c t).2)]
      have hpart2 : (∑ t : {t : T // ¬ (t ≠ f u₀)}, c.repr p t.val • (c t.val).2) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have ht : t.val = f u₀ := Classical.not_not.mp t.property
        rw [ht, hcoef₀, zero_smul]
      rw [hpart2, add_zero]
    rw [hz_eq]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  let bS' : Module.Basis U' K S' := Module.Basis.mk hvS_li hvS_span
  let bT' : Module.Basis T' K B := Module.Basis.mk hvT_li hvT_span
  let f' : U' → T' := fun u ↦ ⟨f u.val, fun h ↦ u.property (hf h)⟩
  have hf' : Function.Injective f' := fun u₁ u₂ h ↦ Subtype.ext (hf (Subtype.mk.inj h))
  let eqU : U' ≃ Set.range bS' := Equiv.ofInjective bS' bS'.injective
  let eqT : T' ≃ Set.range bT' := Equiv.ofInjective bT' bT'.injective
  let bS'' : Module.Basis (Set.range bS') K S' := bS'.reindex eqU
  let bT'' : Module.Basis (Set.range bT') K B := bT'.reindex eqT
  let f'' : Set.range bS' → Set.range bT' := fun u ↦ eqT (f' (eqU.symm u))
  refine ⟨Set.range bS', bS'', fun u₁ u₂ hu ↦ ?_, Set.range bT', bT'', f'', fun t₁ t₂ ht ↦ ?_,
    eqT.injective.comp (hf'.comp eqU.symm.injective), fun u ↦ ?_⟩
  · apply Subtype.ext
    simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS'', Module.Basis.reindex_apply,
      bS', Module.Basis.coe_mk, vS]
    have hmul0 : (bS (eqU.symm u₁).val : A₁ × B) * (bS (eqU.symm u₂).val : A₁ × B) = 0 :=
      congrArg Subtype.val ((isNaturalBasis_iff bS).mp hbS _ _
        (Subtype.coe_ne_coe.mpr (eqU.symm.injective.ne hu)))
    exact congrArg Prod.snd hmul0
  · simp only [bT'', Module.Basis.reindex_apply, bT', Module.Basis.coe_mk, vT]
    have hmul0 : c (eqT.symm t₁).val * c (eqT.symm t₂).val = 0 :=
      (isNaturalBasis_iff c).mp hc _ _ (Subtype.coe_ne_coe.mpr (eqT.symm.injective.ne ht))
    exact congrArg Prod.snd hmul0
  · simp only [bS'', bT'', f'', Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      bS', bT', Module.Basis.coe_mk, vS, vT, f']
    exact congrArg Prod.snd (hcompat (eqU.symm u).val)

end ModelCompletenessAndSplitting

/-! ### 4. Classification of Non-Nilpotent and General Complete Evolution Algebras -/

section NonNilpotentAndFullClassification

private lemma lowerPower_map_projAnnihilator {ι K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) [Fintype {i : ι // b i * b i ≠ 0}] (r : ℕ) (hr : 1 ≤ r) :
    (NonAssocAlgebra.lowerPower K E r).map (projAnnihilator b hb :
      E →ₗ[K] OfMatrix (Matrix.of fun i j : {i : ι // b i * b i ≠ 0} ↦
        structureMatrix b i.val j.val)) ≤
      NonAssocAlgebra.lowerPower K
        (OfMatrix (Matrix.of fun i j : {i : ι // b i * b i ≠ 0} ↦
          structureMatrix b i.val j.val)) r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r
    · omega
    · intro y hy
      obtain ⟨w, _, rfl⟩ := hy
      rw [@NonAssocAlgebra.lowerPower_one K _]
      simp only [Submodule.mem_top]
    · rw [NonAssocAlgebra.lowerPower_eq_iSup K E (by omega),
        NonAssocAlgebra.lowerPower_eq_iSup K _ (by omega), Submodule.map_le_iff_le_comap]
      refine iSup₂_le fun i hi ↦ ?_
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro u hu v hv
      rw [Submodule.mem_comap]
      change projAnnihilator b hb (u * v) ∈ _
      rw [map_mul]
      have hi_ge : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_lt : i < r + 2 := (Finset.mem_Ico.mp hi).2
      have hri_lt : r + 2 - i < r + 2 := by omega
      have hu' : projAnnihilator b hb u ∈ NonAssocAlgebra.lowerPower K _ i :=
        ih i hi_lt hi_ge ⟨u, hu, rfl⟩
      have hv' : projAnnihilator b hb v ∈ NonAssocAlgebra.lowerPower K _ (r + 2 - i) :=
        ih (r + 2 - i) hri_lt (by omega) ⟨v, hv, rfl⟩
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (NonAssocAlgebra.mul_mem_mulSubmodule hu' hv'))

private lemma not_isNilpotent_projAnnihilator {ι K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] (hcomp : IsComplete K E)
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) [Fintype {i : ι // b i * b i ≠ 0}]
    (hnotnil : ¬ NonAssocAlgebra.IsNilpotent K E) :
    ¬ NonAssocAlgebra.IsNilpotent K
      (OfMatrix (Matrix.of fun i j : {i : ι // b i * b i ≠ 0} ↦ structureMatrix b i.val j.val)) :=
          by
  rintro ⟨k, hk, hbotF⟩
  apply hnotnil
  refine ⟨2 * k, by omega, le_bot_iff.mp ?_⟩
  rw [NonAssocAlgebra.lowerPower_eq_iSup K E (by omega)]
  refine iSup₂_le fun i hi ↦ ?_
  simp only [Finset.mem_Ico] at hi
  rw [NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx y hy
  have hle_ann : NonAssocAlgebra.lowerPower K E k ≤ NonAssocAlgebra.annihilator K E := by
    intro z hz
    rw [← hcomp.ker_projAnnihilator b hb, LinearMap.mem_ker]
    have hzF := lowerPower_map_projAnnihilator b hb k hk ⟨z, hz, rfl⟩
    rw [hbotF, Submodule.mem_bot] at hzF
    exact hzF
  by_cases hki : k ≤ i
  · have hx_ann : x ∈ NonAssocAlgebra.annihilator K E :=
      hle_ann (NonAssocAlgebra.lowerPower_antitone K E hk hki hx)
    rw [((NonAssocAlgebra.mem_annihilator_iff.mp hx_ann) y).1]
    exact Submodule.zero_mem ⊥
  · have hki' : k ≤ 2 * k - i := by omega
    have hy_ann : y ∈ NonAssocAlgebra.annihilator K E :=
      hle_ann (NonAssocAlgebra.lowerPower_antitone K E hk hki' hy)
    rw [((NonAssocAlgebra.mem_annihilator_iff.mp hy_ann) x).2]
    exact Submodule.zero_mem ⊥

private lemma eq_zero_of_isNilpotent_of_mul_self_eq {K A : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A]
    (hnil : NonAssocAlgebra.IsNilpotent K A) {y : A} (hy : y * y = y) : y = 0 := by
  have hmem : ∀ m : ℕ, 1 ≤ m → y ∈ NonAssocAlgebra.lowerPower K A m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | m
      · omega
      · rw [NonAssocAlgebra.lowerPower_one]
        exact Submodule.mem_top
      · rw [← hy]
        exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega)
          (ih (m + 1) (by omega) (by omega)) (ih 1 (by omega) le_rfl)
  obtain ⟨k, hk, hbot⟩ := hnil
  have hyk := hmem k hk
  rw [hbot, Submodule.mem_bot] at hyk
  exact hyk

private lemma eq_stdBasis_one_of_mul_self_eq_of_ne_zero {K : Type*} [Field K]
    {x : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)} (hx_sq : x * x = x) (hx_ne : x ≠ 0) :
    x = stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 := by
  have hx0_sq : x 0 * x 0 = x 0 := by
    rw [← ofMatrix_one_mul_apply_zero x x, hx_sq]
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    apply hx_ne
    rw [ofMatrix_one_eq_smul_stdBasis x, h0, zero_smul]
  have hx0_one : x 0 = 1 := mul_right_cancel₀ hx0_ne (hx0_sq.trans (one_mul _).symm)
  rw [ofMatrix_one_eq_smul_stdBasis x, hx0_one, one_smul]

private lemma exists_unique_nonzeroIdempotent_of_classification {K : Type u} [Field K] {m : ℕ}
    {F : Type*} [NonUnitalNonAssocRing F] [Module K F]
    (hclass :
      Nonempty (F ≃ₙₐ[K]
          OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
            OfMatrix (0 : Matrix (Fin (m - 1)) (Fin (m - 1)) K)) ∨
        ∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) K),
          2 ≤ s ∧ s + 1 ≤ m ∧
          NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
          Nonempty (F ≃ₙₐ[K]
            OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
              (OfMatrix ω ×
                OfMatrix (0 : Matrix (Fin (m - s - 1)) (Fin (m - s - 1)) K)))) :
    ∃ uBar : F, (uBar * uBar = uBar ∧ uBar ≠ 0) ∧
      ∀ q : F, q * q = q → q ≠ 0 → q = uBar := by
  have he1_sq : stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 *
      stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 =
      stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 := by
    apply (ofMatrixEquiv _).injective
    ext j
    rw [Fin.eq_zero j, ofMatrixEquiv_apply, ofMatrixEquiv_apply, ofMatrix_one_mul_apply_zero]
    simp [stdBasis_apply]
  rcases hclass with h1 | ⟨s, ω, _, _, hidx, h2⟩
  · obtain ⟨eF⟩ := h1
    refine ⟨eF.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, 0),
      ⟨?_, ?_⟩, fun q hq_sq hq_ne ↦ ?_⟩
    · rw [← map_mul]
      exact congrArg eF.symm (Prod.ext he1_sq (mul_zero 0))
    · intro h
      have h1 : (eF (eF.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, 0))).1 0 =
          (0 : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) 0 := by
        rw [h, map_zero, Prod.fst_zero]
      rw [eF.apply_symm_apply, ofMatrix_zero_apply] at h1
      simp [stdBasis_apply] at h1
    · have heq : eF q * eF q = eF q := by rw [← map_mul, hq_sq]
      have hx_sq : (eF q).1 * (eF q).1 = (eF q).1 := congrArg Prod.fst heq
      have hz_zero : (eF q).2 = 0 :=
        (congrArg Prod.snd heq).symm.trans (mul_eq_zero_ofMatrix_zero _ _)
      have hx_ne : (eF q).1 ≠ 0 := by
        intro hx0
        apply hq_ne
        apply eF.injective
        rw [map_zero]
        exact Prod.ext hx0 hz_zero
      apply eF.injective
      change eF q = eF (eF.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, 0))
      rw [eF.apply_symm_apply]
      exact Prod.ext (eq_stdBasis_one_of_mul_self_eq_of_ne_zero hx_sq hx_ne) hz_zero
  · obtain ⟨eF⟩ := h2
    refine ⟨eF.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, (0, 0)),
      ⟨?_, ?_⟩, fun q hq_sq hq_ne ↦ ?_⟩
    · rw [← map_mul]
      exact congrArg eF.symm (Prod.ext he1_sq (Prod.ext (mul_zero 0) (mul_zero 0)))
    · intro h
      have h1 : (eF (eF.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, (0, 0)))).1 0 =
          (0 : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) 0 := by
        rw [h, map_zero, Prod.fst_zero]
      rw [eF.apply_symm_apply, ofMatrix_zero_apply] at h1
      simp [stdBasis_apply] at h1
    · have heq : eF q * eF q = eF q := by rw [← map_mul, hq_sq]
      have hx_sq : (eF q).1 * (eF q).1 = (eF q).1 := congrArg Prod.fst heq
      have hy_sq : (eF q).2.1 * (eF q).2.1 = (eF q).2.1 :=
        congrArg (fun p ↦ p.2.1) heq
      have hnil_ω : NonAssocAlgebra.IsNilpotent K (OfMatrix ω) :=
        ⟨2 ^ (s - 1) + 1, Nat.le_add_left 1 _, hidx.2.1⟩
      have hy_zero : (eF q).2.1 = 0 := eq_zero_of_isNilpotent_of_mul_self_eq hnil_ω hy_sq
      have hz_zero : (eF q).2.2 = 0 :=
        (congrArg (fun p ↦ p.2.2) heq).symm.trans (mul_eq_zero_ofMatrix_zero _ _)
      have hx_ne : (eF q).1 ≠ 0 := by
        intro hx0
        apply hq_ne
        apply eF.injective
        rw [map_zero]
        exact Prod.ext hx0 (Prod.ext hy_zero hz_zero)
      apply eF.injective
      change eF q = eF (eF.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, (0, 0)))
      rw [eF.apply_symm_apply]
      exact Prod.ext (eq_stdBasis_one_of_mul_self_eq_of_ne_zero hx_sq hx_ne)
        (Prod.ext hy_zero hz_zero)

private theorem exists_iso_idem_ofMatrix {K : Type u} [Field K] [IsAlgClosed K]
    (n : ℕ) (ω₀ : Matrix (Fin n) (Fin n) K) (hcomp : IsComplete K (OfMatrix ω₀))
    (hnotnil : ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix ω₀)) :
    1 ≤ n ∧
      (Nonempty (OfMatrix ω₀ ≃ₙₐ[K]
          OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
            OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) K)) ∨
        ∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) K),
          2 ≤ s ∧ s + 1 ≤ n ∧
          NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
          Nonempty (OfMatrix ω₀ ≃ₙₐ[K]
            OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
              (OfMatrix ω ×
                OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) K)))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    let E := OfMatrix ω₀
    have : FiniteDimensional K E := Module.Finite.of_basis (stdBasis ω₀)
    have hdim : Module.finrank K E = n := by rw [finrank_ofMatrix, Fintype.card_fin]
    let b : Module.Basis (Fin n) K E := stdBasis ω₀
    have hb : IsNaturalBasis b := isNaturalBasis_stdBasis ω₀
    have hn_pos : 1 ≤ n := by
      by_contra hn0
      have hn_eq : n = 0 := by omega
      subst hn_eq
      have hmat0 : ω₀ = 0 := by ext i; exact Fin.elim0 i
      exact hnotnil ((NonAssocAlgebra.isNilpotent_congr (ofMatrixCastEquiv hmat0)).mpr
        isNilpotent_ofMatrix_zero)
    by_cases hann_bot : NonAssocAlgebra.annihilator K E = ⊥
    · have hsq_ne : ∀ i : Fin n, b i * b i ≠ 0 := by
        intro i hi
        have hmem : b i ∈ NonAssocAlgebra.annihilator K E :=
          hcomp.mem_annihilator_of_mul_self_eq_zero hi
        rw [hann_bot, Submodule.mem_bot] at hmem
        exact b.ne_zero i hmem
      let eqI : Fin n ≃ {i : Fin n // b i * b i ≠ 0} :=
        { toFun := fun i ↦ ⟨i, hsq_ne i⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hli_sq : LinearIndependent K (fun i : Fin n ↦ b i * b i) :=
        (hcomp.linearIndependent_mul_self_of_ne_zero b hb).comp eqI eqI.injective
      have hperf : NonAssocAlgebra.IsPerfect K E := by
        rw [NonAssocAlgebra.isPerfect_iff, squareSubmodule_eq_span_mul_self b hb]
        exact Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hli_sq).trans (by rw [Fintype.card_fin, hdim]))
      have hn_lt2 : n < 2 := by
        by_contra hn2
        exact not_isComplete_of_isPerfect hcomp.isEvolutionAlgebra hperf (by rw [hdim]; omega) hcomp
      have hn1 : n = 1 := by omega
      subst hn1
      have hα_ne : structureMatrix b 0 0 ≠ 0 := by
        intro h0
        apply hsq_ne 0
        rw [mul_self_eq_sum_structureMatrix b 0, Fintype.sum_unique, Fin.default_eq_zero,
          h0, zero_smul]
      let uUnit : Fin 1 → Kˣ := fun _ ↦ Units.mk0 (structureMatrix b 0 0)⁻¹ (inv_ne_zero hα_ne)
      let c : Module.Basis (Fin 1) K E := b.unitsSMul uUnit
      have hc : IsNaturalBasis c := fun i j hij ↦ by
        simp only [c, Module.Basis.unitsSMul_apply, smul_mul_assoc, mul_smul_comm,
          (isNaturalBasis_iff b).mp hb i j hij, smul_zero]
      have hc0_sq : c 0 * c 0 = c 0 := by
        simp only [c, Module.Basis.unitsSMul_apply, Units.smul_def, smul_mul_assoc, mul_smul_comm,
          uUnit, Units.val_mk0]
        rw [mul_self_eq_sum_structureMatrix b 0, Fintype.sum_unique, Fin.default_eq_zero,
          smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
      have hmat_c : structureMatrix c = (1 : Matrix (Fin 1) (Fin 1) K) := by
        ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j, structureMatrix_apply, Matrix.one_apply_eq,
          hc0_sq, Module.Basis.repr_self c 0, Finsupp.single_eq_same]
      let eProd : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ≃ₙₐ[K]
          OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × OfMatrix (0 : Matrix (Fin 0) (Fin 0) K) :=
        { toFun := fun x ↦ (x, 0)
          invFun := Prod.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Prod.ext rfl (ofMatrix_fin0_eq_zero p.2).symm
          map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
          map_smul' := fun r _ ↦ Prod.ext rfl (smul_zero r).symm
          map_mul' := fun _ _ ↦ Prod.ext rfl (mul_zero 0).symm }
      exact ⟨le_rfl, Or.inl ⟨((equivOfMatrix c hc).trans (ofMatrixCastEquiv hmat_c)).trans eProd⟩⟩
    · have hex_zero : ∃ j : Fin n, b j * b j = 0 := by
        by_contra hall
        push Not at hall
        apply hann_bot
        rw [annihilator_eq_span_mul_self_eq_zero hcomp b hb]
        have hemp : {i : Fin n | b i * b i = 0} = ∅ := by ext i; simp [hall i]
        rw [hemp, Set.image_empty, Submodule.span_empty]
      obtain ⟨j₀, hj₀⟩ := hex_zero
      let I := {i : Fin n // b i * b i ≠ 0}
      let p := Fintype.card I
      have hp_lt : p < n := by
        have hlt : Fintype.card I < Fintype.card (Fin n) :=
          Fintype.card_subtype_lt (p := fun i : Fin n ↦ b i * b i ≠ 0) (x := j₀) (by simp [hj₀])
        simpa [p] using hlt
      let eqP : I ≃ Fin p := Fintype.equivFin I
      let ωBarI : Matrix I I K := Matrix.of fun i j : I ↦ structureMatrix b i.val j.val
      let ωBar : Matrix (Fin p) (Fin p) K := ωBarI.submatrix eqP.symm eqP.symm
      let F := OfMatrix ωBar
      have hFI_comp : IsComplete K (OfMatrix ωBarI) :=
        isComplete_of_surjective_ker_eq_annihilator hcomp (projAnnihilator b hb)
          (surjective_projAnnihilator b hb) (hcomp.ker_projAnnihilator b hb)
      have hFI_notnil : ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix ωBarI) :=
        not_isNilpotent_projAnnihilator hcomp b hb hnotnil
      have hF_comp : IsComplete K F :=
        (isComplete_congr (ofMatrixReindexEquiv ωBarI eqP)).mp hFI_comp
      have hF_notnil : ¬ NonAssocAlgebra.IsNilpotent K F := fun hnilF ↦
        hFI_notnil ((NonAssocAlgebra.isNilpotent_congr (ofMatrixReindexEquiv ωBarI eqP)).mpr hnilF)
      obtain ⟨_, hF_class⟩ := ih p hp_lt ωBar hF_comp hF_notnil
      obtain ⟨uBar, ⟨huBar_sq, huBar_ne⟩, _⟩ :=
        exists_unique_nonzeroIdempotent_of_classification hF_class
      let π : E →ₙₐ[K] F :=
        (ofMatrixReindexEquiv ωBarI eqP).toNonUnitalAlgHom.comp (projAnnihilator b hb)
      have hπ_surj : Function.Surjective π :=
        (ofMatrixReindexEquiv ωBarI eqP).surjective.comp (surjective_projAnnihilator b hb)
      have hπ_ker : LinearMap.ker (π : E →ₗ[K] F) = NonAssocAlgebra.annihilator K E := by
        ext x
        rw [LinearMap.mem_ker, ← hcomp.ker_projAnnihilator b hb, LinearMap.mem_ker]
        change (ofMatrixReindexEquiv ωBarI eqP) (projAnnihilator b hb x) = 0 ↔
          projAnnihilator b hb x = 0
        exact EmbeddingLike.map_eq_zero_iff
      obtain ⟨u₀, hu₀⟩ := hπ_surj uBar
      have hz_ker : u₀ * u₀ - u₀ ∈ LinearMap.ker (π : E →ₗ[K] F) := by
        rw [LinearMap.mem_ker]
        change π (u₀ * u₀ - u₀) = 0
        rw [map_sub, map_mul, hu₀, huBar_sq, sub_self]
      have hz_ann : u₀ * u₀ - u₀ ∈ NonAssocAlgebra.annihilator K E := by
        rwa [hπ_ker] at hz_ker
      let z := u₀ * u₀ - u₀
      let v := u₀ * u₀
      have hv_eq : v = u₀ + z := (add_sub_cancel u₀ (u₀ * u₀)).symm
      have hv_sq : v * v = v := by
        have hz_prop := NonAssocAlgebra.mem_annihilator_iff.mp hz_ann
        calc v * v
            = (u₀ + z) * (u₀ + z) := by rw [hv_eq]
          _ = u₀ * u₀ + u₀ * z + z * u₀ + z * z := by rw [add_mul, mul_add, mul_add]; abel
          _ = v := by
            rw [(hz_prop u₀).2, (hz_prop u₀).1, (hz_prop z).1, add_zero, add_zero, add_zero]
      have hv_ne : v ≠ 0 := fun h ↦ huBar_ne (by
        have h1 := congrArg π h
        rw [map_mul, hu₀, huBar_sq, map_zero] at h1
        exact h1)
      obtain ⟨T, c₀, hc₀, hval, hvT⟩ := hcomp.isNaturalVector_of_mul_self_eq hv_ne (c := 1)
        (by simpa using hv_sq)
      have hfinT : Finite T := Module.Finite.finite_basis c₀
      let _ : Fintype T := Fintype.ofFinite T
      have hcardT : Fintype.card T = n := by rw [← Module.finrank_eq_card_basis c₀, hdim]
      let idx0 : Fin n := ⟨0, by omega⟩
      let eqT1 : Fin n ≃ T := (finCongr hcardT.symm).trans (Fintype.equivFin T).symm
      let eqT0 : Fin n ≃ T := eqT1.trans (Equiv.swap (eqT1 idx0) ⟨v, hvT⟩)
      have heqT0_zero : eqT0 idx0 = ⟨v, hvT⟩ := by simp [eqT0]
      let c : Module.Basis (Fin n) K E := c₀.reindex eqT0.symm
      have hc : IsNaturalBasis c := fun i j hij ↦ by
        simp only [c, Module.Basis.reindex_apply, Equiv.symm_symm]
        exact (isNaturalBasis_iff c₀).mp hc₀ _ _ (eqT0.injective.ne hij)
      have hc0 : c idx0 = v := by
        simp only [c, Module.Basis.reindex_apply, Equiv.symm_symm, heqT0_zero, hval]
      let ω' : Matrix (Fin (n - 1)) (Fin (n - 1)) K := Matrix.of fun r s : Fin (n - 1) ↦
        structureMatrix c ⟨r.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩
      let eqSum : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
        (finSumFinEquiv (m := 1) (n := n - 1)).trans (finCongr (by omega))
      have hblock : structureMatrix c =
          (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 ω').submatrix
            eqSum.symm eqSum.symm := by
        ext i j
        rw [Matrix.submatrix_apply, structureMatrix_apply]
        rcases eq_or_ne i.val 0 with hi0 | hi0 <;> rcases eq_or_ne j.val 0 with hj0 | hj0
        · have hi_eq : i = idx0 := Fin.ext hi0
          have hj_eq : j = idx0 := Fin.ext hj0
          subst hi_eq hj_eq
          have hsymm0 : eqSum.symm idx0 = Sum.inl 0 := by
            apply eqSum.injective; simp [eqSum, idx0, Fin.ext_iff]
          rw [hsymm0, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, hc0, hv_sq, ← hc0,
            c.repr_self, Finsupp.single_eq_same]
        · have hi_eq : i = idx0 := Fin.ext hi0
          subst hi_eq
          have hsymm0 : eqSum.symm idx0 = Sum.inl 0 := by
            apply eqSum.injective; simp [eqSum, idx0, Fin.ext_iff]
          have hsymmj : eqSum.symm j = Sum.inr ⟨j.val - 1, by omega⟩ := by
            apply eqSum.injective; simp [eqSum, Fin.ext_iff]; omega
          rw [hsymm0, hsymmj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hc0, hv_sq, ← hc0,
            c.repr_self, Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp [idx0]; omega))]
        · have hj_eq : j = idx0 := Fin.ext hj0
          subst hj_eq
          have hsymmi : eqSum.symm i = Sum.inr ⟨i.val - 1, by omega⟩ := by
            apply eqSum.injective; simp [eqSum, Fin.ext_iff]; omega
          have hsymm0 : eqSum.symm idx0 = Sum.inl 0 := by
            apply eqSum.injective; simp [eqSum, idx0, Fin.ext_iff]
          rw [hsymmi, hsymm0, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          let Ic := {k : Fin n // c k * c k ≠ 0}
          let pc := Fintype.card Ic
          have hpc_lt : pc < n := by
            have hnot_all : ¬ ∀ k : Fin n, c k * c k ≠ 0 := by
              intro hall
              apply hann_bot
              rw [annihilator_eq_span_mul_self_eq_zero hcomp c hc]
              have hemp : {k : Fin n | c k * c k = 0} = ∅ := by ext k; simp [hall k]
              rw [hemp, Set.image_empty, Submodule.span_empty]
            push Not at hnot_all
            obtain ⟨k₀, hk₀⟩ := hnot_all
            have hlt : Fintype.card Ic < Fintype.card (Fin n) :=
              Fintype.card_subtype_lt (p := fun k : Fin n ↦ c k * c k ≠ 0) (x := k₀) (by simp [hk₀])
            simpa [pc] using hlt
          let eqPc : Ic ≃ Fin pc := Fintype.equivFin Ic
          let ωBarCI : Matrix Ic Ic K := Matrix.of fun r s : Ic ↦ structureMatrix c r.val s.val
          let ωBarC : Matrix (Fin pc) (Fin pc) K := ωBarCI.submatrix eqPc.symm eqPc.symm
          let Fc := OfMatrix ωBarC
          have hFcI_comp : IsComplete K (OfMatrix ωBarCI) :=
            isComplete_of_surjective_ker_eq_annihilator hcomp (projAnnihilator c hc)
              (surjective_projAnnihilator c hc) (hcomp.ker_projAnnihilator c hc)
          have hFcI_notnil : ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix ωBarCI) :=
            not_isNilpotent_projAnnihilator hcomp c hc hnotnil
          have hFc_comp : IsComplete K Fc :=
            (isComplete_congr (ofMatrixReindexEquiv ωBarCI eqPc)).mp hFcI_comp
          have hFc_notnil : ¬ NonAssocAlgebra.IsNilpotent K Fc := fun hnilFc ↦
            hFcI_notnil ((NonAssocAlgebra.isNilpotent_congr (ofMatrixReindexEquiv ωBarCI eqPc)).mpr
              hnilFc)
          obtain ⟨_, hFc_class⟩ := ih pc hpc_lt ωBarC hFc_comp hFc_notnil
          obtain ⟨wBar, ⟨hwBar_sq, hwBar_ne⟩, hwBar_uniq⟩ :=
            exists_unique_nonzeroIdempotent_of_classification hFc_class
          let πc : E →ₙₐ[K] Fc :=
            (ofMatrixReindexEquiv ωBarCI eqPc).toNonUnitalAlgHom.comp (projAnnihilator c hc)
          have hπc_c0_sq : πc (c idx0) * πc (c idx0) = πc (c idx0) := by
            rw [← map_mul, hc0, hv_sq, ← hc0]
          have hπc_c0_ne : πc (c idx0) ≠ 0 := by
            intro h0
            have hker :
                c idx0 ∈ LinearMap.ker (projAnnihilator c hc : E →ₗ[K] OfMatrix ωBarCI) := by
              rw [LinearMap.mem_ker]
              change projAnnihilator c hc (c idx0) = 0
              apply (ofMatrixReindexEquiv ωBarCI eqPc).injective
              rw [map_zero]
              exact h0
            rw [hcomp.ker_projAnnihilator c hc] at hker
            have hzero : c idx0 * c idx0 = 0 :=
              ((NonAssocAlgebra.mem_annihilator_iff.mp hker) (c idx0)).1
            rw [hc0, hv_sq] at hzero
            exact hv_ne hzero
          have hπc_c0_eq : πc (c idx0) = wBar := hwBar_uniq _ hπc_c0_sq hπc_c0_ne
          have hci_mul_wBar : πc (c i) * wBar = 0 := by
            rw [← hπc_c0_eq, ← map_mul, hc i idx0 (Fin.ne_of_val_ne (by dsimp [idx0]; omega)),
              map_zero]
          have hci_sq_wBar : πc (c i * c i) * wBar = 0 := by
            have he1_sq : stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 *
                stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 =
                stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0 := by
              apply (ofMatrixEquiv _).injective
              ext j
              rw [Fin.eq_zero j, ofMatrixEquiv_apply, ofMatrixEquiv_apply,
                ofMatrix_one_mul_apply_zero]
              simp [stdBasis_apply]
            rw [map_mul]
            rcases hFc_class with h1Fc | ⟨_, _, _, _, _, h2Fc⟩
            · obtain ⟨eFc⟩ := h1Fc
              have hw_eq : eFc.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, 0) = wBar := by
                refine hwBar_uniq _ ?_ ?_
                · rw [← map_mul]
                  exact congrArg eFc.symm (Prod.ext he1_sq (mul_zero 0))
                · intro h
                  have h1 := congrArg (fun q ↦ (eFc q).1 0) h
                  rw [eFc.apply_symm_apply, map_zero eFc] at h1
                  dsimp only at h1
                  rw [Prod.fst_zero, ofMatrix_zero_apply, stdBasis_apply] at h1
                  simp only [↓reduceIte, one_ne_zero] at h1
              have hfst0 : (eFc (πc (c i))).1 = 0 := by
                have hm := congrArg (fun q ↦ (eFc q).1 0) hci_mul_wBar
                rw [map_mul, map_zero, Prod.fst_zero, ofMatrix_zero_apply, Prod.fst_mul,
                  ofMatrix_one_mul_apply_zero, ← hw_eq, eFc.apply_symm_apply] at hm
                dsimp only at hm
                rw [stdBasis_apply] at hm
                simp only [↓reduceIte, mul_one] at hm
                rw [ofMatrix_one_eq_smul_stdBasis (eFc (πc (c i))).1, hm, zero_smul]
              apply eFc.injective
              rw [map_mul, map_mul, map_zero, ← hw_eq]
              change eFc (πc (c i)) * eFc (πc (c i)) *
                eFc (eFc.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, 0)) = 0
              rw [eFc.apply_symm_apply]
              apply Prod.ext
              · rw [Prod.fst_mul, Prod.fst_mul, hfst0, zero_mul, zero_mul, Prod.fst_zero]
              · rw [Prod.snd_mul, mul_eq_zero_ofMatrix_zero, Prod.snd_zero]
            · obtain ⟨eFc⟩ := h2Fc
              have hw_eq :
                  eFc.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, (0, 0)) = wBar := by
                refine hwBar_uniq _ ?_ ?_
                · rw [← map_mul]
                  exact congrArg eFc.symm (Prod.ext he1_sq (Prod.ext (mul_zero 0) (mul_zero 0)))
                · intro h
                  have h1 := congrArg (fun q ↦ (eFc q).1 0) h
                  rw [eFc.apply_symm_apply, map_zero eFc] at h1
                  dsimp only at h1
                  rw [Prod.fst_zero, ofMatrix_zero_apply, stdBasis_apply] at h1
                  simp only [↓reduceIte, one_ne_zero] at h1
              have hfst0 : (eFc (πc (c i))).1 = 0 := by
                have hm := congrArg (fun q ↦ (eFc q).1 0) hci_mul_wBar
                rw [map_mul, map_zero, Prod.fst_zero, ofMatrix_zero_apply, Prod.fst_mul,
                  ofMatrix_one_mul_apply_zero, ← hw_eq, eFc.apply_symm_apply] at hm
                dsimp only at hm
                rw [stdBasis_apply] at hm
                simp only [↓reduceIte, mul_one] at hm
                rw [ofMatrix_one_eq_smul_stdBasis (eFc (πc (c i))).1, hm, zero_smul]
              apply eFc.injective
              rw [map_mul, map_mul, map_zero, ← hw_eq]
              change eFc (πc (c i)) * eFc (πc (c i)) *
                eFc (eFc.symm (stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0, (0, 0))) = 0
              rw [eFc.apply_symm_apply]
              apply Prod.ext
              · rw [Prod.fst_mul, Prod.fst_mul, hfst0, zero_mul, zero_mul, Prod.fst_zero]
              · rw [Prod.snd_mul, Prod.snd_zero]
                exact Prod.ext (mul_zero _) (mul_eq_zero_ofMatrix_zero _ _)
          have hrel : (c i * c i) * c idx0 = structureMatrix c i idx0 • c idx0 := by
            rw [hc.mul_basis_eq_smul_mul_self (c i * c i) idx0, hc0, hv_sq, ← hc0,
              structureMatrix_apply]
          have hsmul0 : structureMatrix c i idx0 • wBar = 0 := by
            have h1 := congrArg πc hrel
            rw [map_mul, hπc_c0_eq, hci_sq_wBar, map_smul, hπc_c0_eq] at h1
            exact h1.symm
          exact (smul_eq_zero.mp hsmul0).resolve_right hwBar_ne
        · have hsymmi : eqSum.symm i = Sum.inr ⟨i.val - 1, by omega⟩ := by
            apply eqSum.injective; simp [eqSum, Fin.ext_iff]; omega
          have hsymmj : eqSum.symm j = Sum.inr ⟨j.val - 1, by omega⟩ := by
            apply eqSum.injective; simp [eqSum, Fin.ext_iff]; omega
          rw [hsymmi, hsymmj, Matrix.fromBlocks_apply₂₂]
          simp only [ω', Matrix.of_apply, structureMatrix_apply]
          have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
          have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp; omega
          rw [hi_eq, hj_eq]
      let E' := OfMatrix ω'
      have : FiniteDimensional K E' := Module.Finite.of_basis (stdBasis ω')
      let isoSplit : E ≃ₙₐ[K] OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × E' :=
        ((equivOfMatrix c hc).trans (ofMatrixCastEquiv hblock)).trans
          ((ofMatrixReindexEquiv (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) K) 0 0 ω')
            eqSum).symm.trans
            (ofMatrixSumEquivProd (1 : Matrix (Fin 1) (Fin 1) K) ω'))
      have hE'_comp : IsComplete K E' :=
        isComplete_snd_of_ofMatrix_one_prod ((isComplete_congr isoSplit).mp hcomp)
      have hE'_nil : NonAssocAlgebra.IsNilpotent K E' := by
        by_contra hE'_notnil
        obtain ⟨_, hE'_class⟩ := ih (n - 1) (by omega) ω' hE'_comp hE'_notnil
        obtain ⟨u', ⟨hu'_sq, hu'_ne⟩, _⟩ :=
          exists_unique_nonzeroIdempotent_of_classification hE'_class
        let e1 := stdBasis (1 : Matrix (Fin 1) (Fin 1) K) 0
        let u : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × E' := (e1, u')
        have he1_fst0 : e1 0 = 1 := by simp [e1, stdBasis_apply]
        have he1_sq : e1 * e1 = e1 := by
          apply (ofMatrixEquiv _).injective
          ext j
          rw [Fin.eq_zero j, ofMatrixEquiv_apply, ofMatrixEquiv_apply, ofMatrix_one_mul_apply_zero]
          simp [he1_fst0]
        have hu_sq : u * u = u := Prod.ext he1_sq hu'_sq
        have hu_ne : u ≠ 0 := fun h ↦ hu'_ne (congrArg Prod.snd h)
        have hcomp_prod := (isComplete_congr isoSplit).mp hcomp
        have hu_nv :=
          hcomp_prod.isNaturalVector_of_mul_self_eq hu_ne (c := 1) (by simpa using hu_sq)
        let bE' : Module.Basis (Fin (n - 1)) K E' := stdBasis ω'
        have hbE' : IsNaturalBasis bE' := isNaturalBasis_stdBasis ω'
        let bProd := (stdBasis (1 : Matrix (Fin 1) (Fin 1) K)).prod bE'
        have hbProd : IsNaturalBasis bProd := by
          rintro (a₁ | k₁) (a₂ | k₂) hne
          · exact (hne (congrArg Sum.inl (Subsingleton.elim a₁ a₂))).elim
          · simp [bProd]
          · simp [bProd]
          · simp only [bProd, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
              LinearMap.inr_apply, Prod.mk_mul_mk, mul_zero]
            exact Prod.ext rfl (hbE' k₁ k₂ (fun h ↦ hne (congrArg Sum.inr h)))
        have hex_k : ∃ k : Fin (n - 1), bE'.repr u' k ≠ 0 ∧ bE' k * bE' k ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hu'_ne
          have hu'_sum : u' = ∑ k : Fin (n - 1), bE'.repr u' k • bE' k :=
            (Module.Basis.sum_repr bE' u').symm
          rw [← hu'_sq]
          conv_lhs => rw [hu'_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm]
          by_cases h12 : k₁ = k₂
          · subst h12
            by_cases hc0 : bE'.repr u' k₁ = 0
            · simp [hc0]
            · rw [hall k₁ hc0, smul_zero, smul_zero]
          · rw [(isNaturalBasis_iff bE').mp hbE' k₁ k₂ h12, smul_zero, smul_zero]
        obtain ⟨k₀, hk₀_repr, hk₀_sq⟩ := hex_k
        have hfin_le := finrank_span_mul_self_le_one_of_isNaturalVector bProd hbProd hu_nv
        have hbProd_inl : bProd (Sum.inl 0) = (e1, 0) := by simp [bProd, e1]
        have hbProd_inr : bProd (Sum.inr k₀) = (0, bE' k₀) := by simp [bProd]
        let v2 : Fin 2 → OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × E' :=
          ![bProd (Sum.inl 0) * bProd (Sum.inl 0), bProd (Sum.inr k₀) * bProd (Sum.inr k₀)]
        have hv2_li : LinearIndependent K v2 := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_two] at hg
          have hg0 : g 0 = 0 := by
            have h1 := congrArg (fun p ↦ p.1 0) hg
            simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              hbProd_inl, hbProd_inr, Prod.mk_mul_mk, mul_zero, he1_sq, Prod.fst_add,
              Prod.smul_fst, ofMatrix_add_apply, ofMatrix_smul_apply, he1_fst0,
              ofMatrix_zero_apply, mul_one, add_zero, Prod.fst_zero] at h1
            exact h1
          have hg1 : g 1 = 0 := by
            have h2 := congrArg Prod.snd hg
            simp only [hg0, zero_smul, zero_add, v2, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              hbProd_inr, Prod.mk_mul_mk, Prod.smul_snd, Prod.snd_zero] at h2
            exact (smul_eq_zero.mp h2).resolve_right hk₀_sq
          intro i
          fin_cases i
          · exact hg0
          · exact hg1
        have hv2_sub : Set.range v2 ⊆
            (fun idx ↦ bProd idx * bProd idx) '' (support bProd u : Set (Fin 1 ⊕ Fin (n - 1))) := by
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · refine ⟨Sum.inl 0, Finset.mem_coe.mpr ?_, rfl⟩
            rw [mem_support_iff]
            simp [bProd, u, e1, Module.Basis.repr_self]
          · refine ⟨Sum.inr k₀, Finset.mem_coe.mpr ?_, rfl⟩
            rw [mem_support_iff]; simp [bProd, u, hk₀_repr]
        have : FiniteDimensional K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)) :=
          Module.Finite.of_basis (stdBasis _)
        have : FiniteDimensional K (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × E') :=
          inferInstance
        have hfin_ge : 2 ≤ Module.finrank K
            (Submodule.span K ((fun idx ↦ bProd idx * bProd idx) ''
              (support bProd u : Set (Fin 1 ⊕ Fin (n - 1))))) := by
          calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
            _ = Module.finrank K (Submodule.span K (Set.range v2)) :=
                (finrank_span_eq_card hv2_li).symm
            _ ≤ Module.finrank K
                  (Submodule.span K ((fun idx ↦ bProd idx * bProd idx) ''
                    (support bProd u : Set (Fin 1 ⊕ Fin (n - 1))))) :=
                Submodule.finrank_mono (Submodule.span_mono hv2_sub)
        omega
      rcases exists_iso_zero_or_nilMax_of_isNilpotent_of_isComplete hE'_comp hE'_nil
        (by rw [finrank_ofMatrix, Fintype.card_fin] : Module.finrank K E' = n - 1) with
        hZero | ⟨s, ω, hs2, hsn, hnilIdx, hNil⟩
      · obtain ⟨isoZero⟩ := hZero
        exact ⟨hn_pos, Or.inl ⟨isoSplit.trans (prodAlgEquiv (NonUnitalAlgEquiv.refl K _) isoZero)⟩⟩
      · obtain ⟨isoNil⟩ := hNil
        have hs1n : s + 1 ≤ n := by omega
        have hsub : n - 1 - s = n - s - 1 := by omega
        have h0eq :
            (0 : Matrix (Fin (n - 1 - s)) (Fin (n - 1 - s)) K).submatrix
              (finCongr hsub).symm (finCongr hsub).symm =
            (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) K) := rfl
        let eZeroCast : OfMatrix (0 : Matrix (Fin (n - 1 - s)) (Fin (n - 1 - s)) K) ≃ₙₐ[K]
            OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) K) :=
          (ofMatrixReindexEquiv (0 : Matrix (Fin (n - 1 - s)) (Fin (n - 1 - s)) K)
            (finCongr hsub)).trans (ofMatrixCastEquiv h0eq)
        refine ⟨hn_pos, Or.inr ⟨s, ω, hs2, hs1n, hnilIdx,
          ⟨isoSplit.trans (prodAlgEquiv (NonUnitalAlgEquiv.refl K _)
            (isoNil.trans (prodAlgEquiv (NonUnitalAlgEquiv.refl K _) eZeroCast)))⟩⟩⟩

/-- **Classification of non-nilpotent complete evolution algebras**: every `n`-dimensional
non-nilpotent complete evolution algebra `E` over an algebraically closed field `K` is isomorphic
to `OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) × OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) K)`
or to
`OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×`
`  (OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) K))`
where `2 ≤ s`, `s + 1 ≤ n`, and `OfMatrix ω` is nilpotent of maximal index `2 ^ (s - 1) + 1`. -/
theorem exists_iso_idem_of_not_isNilpotent_of_isComplete {K : Type u} {E : Type v}
    [Field K] [IsAlgClosed K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E]
    [SMulCommClass K E E] [FiniteDimensional K E] (hcomp : IsComplete K E)
    (hnotnil : ¬ NonAssocAlgebra.IsNilpotent K E) {n : ℕ} (hdim : Module.finrank K E = n) :
    Nonempty (E ≃ₙₐ[K]
        OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
          OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) K)) ∨
      ∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) K),
        2 ≤ s ∧ s + 1 ≤ n ∧
        NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
        Nonempty (E ≃ₙₐ[K]
          OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
            (OfMatrix ω ×
              OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) K))) := by
  classical
  obtain ⟨ι, b₀, hb₀⟩ := isEvolutionAlgebra_iff_exists_basis.mp hcomp.isEvolutionAlgebra
  have hfin : Finite ι := Module.Finite.finite_basis b₀
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = n := by rw [← Module.finrank_eq_card_basis b₀, hdim]
  let b : Module.Basis (Fin n) K E := b₀.reindex ((Fintype.equivFin ι).trans (finCongr hcard))
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]
    exact hb₀ _ _ fun h ↦ hij (((Fintype.equivFin ι).trans (finCongr hcard)).symm.injective h)
  let eMat : E ≃ₙₐ[K] OfMatrix (structureMatrix b) := equivOfMatrix b hb
  have hcompMat : IsComplete K (OfMatrix (structureMatrix b)) :=
    (isComplete_congr eMat).mp hcomp
  have hnotnilMat : ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix (structureMatrix b)) := fun hn ↦
    hnotnil ((NonAssocAlgebra.isNilpotent_congr eMat).mpr hn)
  obtain ⟨_, hclass⟩ := exists_iso_idem_ofMatrix n (structureMatrix b) hcompMat hnotnilMat
  rcases hclass with h1 | ⟨s, ω, hs2, hs1n, hidx, h2⟩
  · obtain ⟨iso1⟩ := h1
    exact Or.inl ⟨eMat.trans iso1⟩
  · obtain ⟨iso2⟩ := h2
    exact Or.inr ⟨s, ω, hs2, hs1n, hidx, ⟨eMat.trans iso2⟩⟩

/-- **Full classification of complete evolution algebras**: every `n`-dimensional (`1 ≤ n`)
complete evolution algebra `E` over an algebraically closed field `K` belongs to one of four
families:
1. `n = 1` and `E ≃ₙₐ[K] OfMatrix (1 : Matrix (Fin 1) (Fin 1) K)`;
2. `E ≃ₙₐ[K] OfMatrix (0 : Matrix (Fin n) (Fin n) K)` or
   `E ≃ₙₐ[K] OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - s)) (Fin (n - s)) K)` with `2 ≤ s ≤ n`
   and `OfMatrix ω` nilpotent of maximal index `2 ^ (s - 1) + 1`;
3. `E ≃ₙₐ[K] OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×`
   `OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) K)`;
4. `E ≃ₙₐ[K] OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×`
   `(OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) K))`
   with `2 ≤ s`, `s + 1 ≤ n`, and `OfMatrix ω` nilpotent of maximal index `2 ^ (s - 1) + 1`. -/
theorem exists_iso_complete_classification {K : Type u} {E : Type v} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hcomp : IsComplete K E) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank K E = n) :
    (n = 1 ∧ Nonempty (E ≃ₙₐ[K] OfMatrix (1 : Matrix (Fin 1) (Fin 1) K))) ∨
    (Nonempty (E ≃ₙₐ[K] OfMatrix (0 : Matrix (Fin n) (Fin n) K)) ∨
      ∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) K),
        2 ≤ s ∧ s ≤ n ∧
        NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
        Nonempty (E ≃ₙₐ[K]
          OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - s)) (Fin (n - s)) K))) ∨
    Nonempty (E ≃ₙₐ[K]
      OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
        OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) K)) ∨
    (∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) K),
      2 ≤ s ∧ s + 1 ≤ n ∧
      NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
      Nonempty (E ≃ₙₐ[K]
        OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
          (OfMatrix ω ×
            OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) K)))) := by
  by_cases hnil : NonAssocAlgebra.IsNilpotent K E
  · exact Or.inr (Or.inl (exists_iso_zero_or_nilMax_of_isNilpotent_of_isComplete hcomp hnil hdim))
  · rcases exists_iso_idem_of_not_isNilpotent_of_isComplete hcomp hnil hdim with h3 | h4
    · rcases eq_or_lt_of_le hn with rfl | hn2
      · obtain ⟨iso⟩ := h3
        let eDrop : OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
            OfMatrix (0 : Matrix (Fin 0) (Fin 0) K) ≃ₙₐ[K]
            OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) :=
          { toFun := Prod.fst
            invFun := fun x ↦ (x, 0)
            left_inv := fun p ↦ Prod.ext rfl (ofMatrix_fin0_eq_zero p.2).symm
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        exact Or.inl ⟨rfl, ⟨iso.trans eDrop⟩⟩
      · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- **Pairwise non-isomorphism of the complete evolution algebra families**: for `2 ≤ n` over any
field `K`, algebras in the nilpotent zero family, the nilpotent maximal-index family (`2 ≤ s ≤ n`),
the non-nilpotent single-idempotent family, and the non-nilpotent mixed family
(`2 ≤ s`, `s + 1 ≤ n`) are pairwise non-isomorphic (including across distinct nilpotent block
sizes `s`), distinguished by
`(IsNilpotent K E, Module.finrank K (NonAssocAlgebra.squareSubmodule K E))`. -/
theorem pairwise_nonIso_complete_families {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {s₁ s₂ : ℕ} (hs₁ : 2 ≤ s₁) (hs₁n : s₁ ≤ n) (ω₁ : Matrix (Fin s₁) (Fin s₁) K)
    (hidx₁ : NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω₁) (2 ^ (s₁ - 1) + 1))
    (hs₂ : 2 ≤ s₂) (hs₂n : s₂ + 1 ≤ n) (ω₂ : Matrix (Fin s₂) (Fin s₂) K)
    (hidx₂ : NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω₂) (2 ^ (s₂ - 1) + 1)) :
    let E₂₀ := OfMatrix (0 : Matrix (Fin n) (Fin n) K)
    let E₂ := OfMatrix ω₁ × OfMatrix (0 : Matrix (Fin (n - s₁)) (Fin (n - s₁)) K)
    let E₃ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
      OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) K)
    let E₄ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
      (OfMatrix ω₂ × OfMatrix (0 : Matrix (Fin (n - s₂ - 1)) (Fin (n - s₂ - 1)) K))
    IsEmpty (E₂₀ ≃ₙₐ[K] E₂) ∧
    IsEmpty (E₂₀ ≃ₙₐ[K] E₃) ∧
    IsEmpty (E₂₀ ≃ₙₐ[K] E₄) ∧
    IsEmpty (E₂ ≃ₙₐ[K] E₃) ∧
    IsEmpty (E₂ ≃ₙₐ[K] E₄) ∧
    IsEmpty (E₃ ≃ₙₐ[K] E₄) := by
  dsimp only
  have : ∀ {m} (M : Matrix (Fin m) (Fin m) K), FiniteDimensional K (OfMatrix M) :=
    fun M ↦ Module.Finite.of_basis (stdBasis M)
  have hnil_E₂ : NonAssocAlgebra.IsNilpotent K
      (OfMatrix ω₁ × OfMatrix (0 : Matrix (Fin (n - s₁)) (Fin (n - s₁)) K)) :=
    isNilpotent_prod ⟨2 ^ (s₁ - 1) + 1, Nat.le_add_left 1 _, hidx₁.2.1⟩ isNilpotent_ofMatrix_zero
  have hsq_E₂₀ : Module.finrank K
      (NonAssocAlgebra.squareSubmodule K (OfMatrix (0 : Matrix (Fin n) (Fin n) K))) = 0 := by
    rw [squareSubmodule_ofMatrix_zero, finrank_bot]
  have hsq_E₂ : Module.finrank K (NonAssocAlgebra.squareSubmodule K
      (OfMatrix ω₁ × OfMatrix (0 : Matrix (Fin (n - s₁)) (Fin (n - s₁)) K))) = s₁ - 1 := by
    rw [finrank_squareSubmodule_prod,
      finrank_squareSubmodule_eq_of_isNilpotentOfIndex (by omega)
        (isEvolutionAlgebra_ofMatrix ω₁) (by rw [finrank_ofMatrix, Fintype.card_fin]) hidx₁,
      squareSubmodule_ofMatrix_zero, finrank_bot, add_zero]
  have hsq_E₃ : Module.finrank K (NonAssocAlgebra.squareSubmodule K
      (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
        OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) K))) = 1 := by
    rw [finrank_squareSubmodule_prod, finrank_squareSubmodule_ofMatrix_one,
      squareSubmodule_ofMatrix_zero, finrank_bot, add_zero]
  have hsq_E₄ : Module.finrank K (NonAssocAlgebra.squareSubmodule K
      (OfMatrix (1 : Matrix (Fin 1) (Fin 1) K) ×
        (OfMatrix ω₂ × OfMatrix (0 : Matrix (Fin (n - s₂ - 1)) (Fin (n - s₂ - 1)) K)))) =
      s₂ := by
    rw [finrank_squareSubmodule_prod, finrank_squareSubmodule_ofMatrix_one,
      finrank_squareSubmodule_prod,
      finrank_squareSubmodule_eq_of_isNilpotentOfIndex (by omega)
        (isEvolutionAlgebra_ofMatrix ω₂) (by rw [finrank_ofMatrix, Fintype.card_fin]) hidx₂,
      squareSubmodule_ofMatrix_zero, finrank_bot, add_zero]
    omega
  have hbounds : 1 ≤ n ∧ s₁ ≤ n ∧ s₂ + 1 ≤ n := ⟨by omega, hs₁n, hs₂n⟩
  refine ⟨⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have h := finrank_squareSubmodule_eq_of_equiv e; omega
  · exact not_isNilpotent_ofMatrix_one_prod
      ((NonAssocAlgebra.isNilpotent_congr e).mp isNilpotent_ofMatrix_zero)
  · exact not_isNilpotent_ofMatrix_one_prod
      ((NonAssocAlgebra.isNilpotent_congr e).mp isNilpotent_ofMatrix_zero)
  · exact not_isNilpotent_ofMatrix_one_prod ((NonAssocAlgebra.isNilpotent_congr e).mp hnil_E₂)
  · exact not_isNilpotent_ofMatrix_one_prod ((NonAssocAlgebra.isNilpotent_congr e).mp hnil_E₂)
  · have h := finrank_squareSubmodule_eq_of_equiv e; omega

end NonNilpotentAndFullClassification

end EvolutionAlgebra
