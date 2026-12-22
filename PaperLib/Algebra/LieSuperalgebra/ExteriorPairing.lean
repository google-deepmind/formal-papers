module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Basis-Free Interior Contraction, Natural Exterior Pairing, and Adjoint Operators

This module develops the duality theory between multivectors `ExteriorAlgebra R V` and exterior
forms `ExteriorAlgebra R (Module.Dual R V)` over an arbitrary commutative ring `R`, proved under
standard Lean axioms:

1. **Basis-free interior contraction** (`ExteriorAlgebra.interiorContract`):
   for any `R`-module `V`, left Clifford contraction along the evaluation map
   `Module.Dual.eval R V` squares to zero and therefore lifts by the universal property of the
   exterior algebra to an `R`-algebra homomorphism into
   `(Module.End R (ExteriorAlgebra R (Module.Dual R V)))ᵐᵒᵖ`. Contraction by a `k`-vector lowers
   exterior form degree by `k`.
2. **Natural exterior duality pairing** (`ExteriorAlgebra.exteriorPairing`):
   applying the degree-zero augmentation `ExteriorAlgebra.algebraMapInv` to `U ⌟ Ω` defines a
   canonical `R`-bilinear pairing `⟨Ω, U⟩` under which exterior powers of distinct degrees are
   orthogonal without any basis assumption (`exteriorPairing_eq_zero_of_mem_exteriorPower_ne`).
   Over a finite ordered basis `b`, the induced exterior bases `b.dualBasis.ExteriorAlgebra` and
   `b.ExteriorAlgebra` are biorthogonal (`exteriorPairing_basis`), contraction against the top
   volume form yields a signed complementary basis form (`interiorContract_basis_univ`), and the
   pairing is nondegenerate on both sides.
3. **Adjoint operators and degree reversal** (`ExteriorAlgebra.dualOp`):
   associated to any `R`-linear endomorphism `Φ` of `ExteriorAlgebra R V` over a finite ordered
   basis `b` is the unique adjoint operator `dualOp b Φ` satisfying `⟨dualOp b Φ Ω, U⟩ = ⟨Ω, Φ U⟩`,
   contravariant functoriality `(Φ₁ ∘ Φ₂)* = Φ₂* ∘ Φ₁*`, preservation of the square-zero property
   `Φ ∘ Φ = 0`, and reversal of homogeneous degree transitions between `⋀[R]^m V → ⋀[R]^n V` and
   `⋀[R]^n (Module.Dual R V) → ⋀[R]^m (Module.Dual R V)`.

## Main declarations

* `ExteriorAlgebra.interiorContract`, `ExteriorAlgebra.interiorContract_one`,
  `ExteriorAlgebra.interiorContract_ι`, `ExteriorAlgebra.interiorContract_mul`,
  `ExteriorAlgebra.interiorContract_mem_integerGrading`,
  `ExteriorAlgebra.interiorContract_mem_exteriorPower`.
* `ExteriorAlgebra.exteriorPairing`, `ExteriorAlgebra.exteriorPairing_apply`,
  `ExteriorAlgebra.exteriorPairing_one_one`, `ExteriorAlgebra.exteriorPairing_ι_ι`,
  `ExteriorAlgebra.exteriorPairing_eq_zero_of_mem_exteriorPower_ne`,
  `ExteriorAlgebra.exteriorPairing_basis`, `ExteriorAlgebra.interiorContract_basis_univ`,
  `ExteriorAlgebra.exteriorPairing_of_mem_exteriorPower_ne`,
  `ExteriorAlgebra.exteriorPairing_left_nondegenerate`,
  `ExteriorAlgebra.exteriorPairing_right_nondegenerate`.
* `ExteriorAlgebra.dualOp`, `ExteriorAlgebra.dualOp_apply`, `ExteriorAlgebra.dualOp_pairing`,
  `ExteriorAlgebra.dualOp_unique`, `ExteriorAlgebra.dualOp_comp`,
  `ExteriorAlgebra.dualOp_comp_self_eq_zero`,
  `ExteriorAlgebra.dualOp_mem_exteriorPower_of_degree`,
  `ExteriorAlgebra.dualOp_mem_exteriorPower_add`,
  `ExteriorAlgebra.dualOp_mem_integerGrading`.

## References

* Kentaro Mikami, Tadayoshi Mizutani, Hajime Sato, *Poisson-like cohomologies associated with
  some Lie superalgebras*, arXiv:2306.17409 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ExteriorAlgebra

namespace ExteriorAlgebra

/-! ### 1. Basis-free interior contraction and degree shift -/

section InteriorContract

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

private def interiorContractAux :
    V →ₗ[R] (Module.End R (ExteriorAlgebra R (Module.Dual R V)))ᵐᵒᵖ where
  toFun v := MulOpposite.op
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Module.Dual R V)))
      (Module.Dual.eval R V v))
  map_add' v w := by simp only [map_add, MulOpposite.op_add]
  map_smul' r v := by simp only [map_smul, MulOpposite.op_smul, RingHom.id_apply]

private def interiorContractAlgHom :
    ExteriorAlgebra R V →ₐ[R] (Module.End R (ExteriorAlgebra R (Module.Dual R V)))ᵐᵒᵖ :=
  ExteriorAlgebra.lift R ⟨interiorContractAux R V, fun v ↦ by
    apply MulOpposite.unop_injective
    refine LinearMap.ext fun Ω ↦ ?_
    exact CliffordAlgebra.contractLeft_contractLeft
      (Q := (0 : QuadraticForm R (Module.Dual R V))) (Module.Dual.eval R V v) Ω⟩

/-- Basis-free interior contraction `U ⌟ Ω` of a multivector `U : ExteriorAlgebra R V` against an
exterior form `Ω : ExteriorAlgebra R (Module.Dual R V)`, extending left interior contraction by
evaluation functionals on `V` via the universal property of `ExteriorAlgebra R V`. -/
def interiorContract :
    ExteriorAlgebra R V →ₗ[R]
      ExteriorAlgebra R (Module.Dual R V) →ₗ[R] ExteriorAlgebra R (Module.Dual R V) where
  toFun U := (interiorContractAlgHom R V U).unop
  map_add' U₁ U₂ := by simp
  map_smul' r U := by simp

end InteriorContract

section InteriorAndPairing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Interior contraction by `1 : ExteriorAlgebra R V` acts as the identity on exterior forms. -/
@[simp, grind =]
theorem interiorContract_one (Ω : ExteriorAlgebra R (Module.Dual R V)) :
    interiorContract R V 1 Ω = Ω := by
  simp [interiorContract]

/-- Interior contraction by a vector `ι R v` coincides with left Clifford contraction by the
evaluation functional `Module.Dual.eval R V v`. -/
@[simp, grind =]
theorem interiorContract_ι (v : V) (Ω : ExteriorAlgebra R (Module.Dual R V)) :
    interiorContract R V (ExteriorAlgebra.ι R v) Ω =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Module.Dual R V)))
        (Module.Dual.eval R V v) Ω := by
  simp [interiorContract, interiorContractAlgHom, interiorContractAux]

/-- Interior contraction reverses multiplication order:
`(U₁ * U₂) ⌟ Ω = U₂ ⌟ (U₁ ⌟ Ω)`. -/
theorem interiorContract_mul (U₁ U₂ : ExteriorAlgebra R V)
    (Ω : ExteriorAlgebra R (Module.Dual R V)) :
    interiorContract R V (U₁ * U₂) Ω =
      interiorContract R V U₂ (interiorContract R V U₁ Ω) := by
  simp [interiorContract]

private lemma interiorContract_ιMulti_mem_integerGrading :
    ∀ (k : ℕ) (v : Fin k → V) {p : ℤ} {Ω : ExteriorAlgebra R (Module.Dual R V)},
      Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) p →
      interiorContract R V (ExteriorAlgebra.ιMulti R k v) Ω ∈
        TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) (p - k)
  | 0, v, _, _, hΩ => by
    simp only [ExteriorAlgebra.ιMulti_zero_apply, interiorContract_one, Nat.cast_zero, sub_zero]
    exact hΩ
  | m + 1, v, p, _, hΩ => by
    rw [ExteriorAlgebra.ιMulti_succ_apply, interiorContract_mul, interiorContract_ι,
      show p - ((m + 1 : ℕ) : ℤ) = p - 1 - (m : ℤ) by omega]
    exact interiorContract_ιMulti_mem_integerGrading m (Matrix.vecTail v)
      (TauCeti.ExteriorAlgebra.contractLeft_mem_integerGrading (Module.Dual.eval R V (v 0)) hΩ)

/-- Contracting an exterior form of integer grade `p` by a homogeneous `k`-vector produces an
exterior form of integer grade `p - k`. -/
theorem interiorContract_mem_integerGrading {k : ℕ} {U : ExteriorAlgebra R V}
    (hU : U ∈ ⋀[R]^k V) {p : ℤ} {Ω : ExteriorAlgebra R (Module.Dual R V)}
    (hΩ : Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) p) :
    interiorContract R V U Ω ∈
      TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) (p - k) := by
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact interiorContract_ιMulti_mem_integerGrading k v hΩ
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, zero_mem]
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hx

/-- Contracting a homogeneous `n`-form by a homogeneous `k`-vector with `k ≤ n` yields a
homogeneous `(n - k)`-form. -/
theorem interiorContract_mem_exteriorPower {k n : ℕ} (hkn : k ≤ n)
    {U : ExteriorAlgebra R V} (hU : U ∈ ⋀[R]^k V)
    {Ω : ExteriorAlgebra R (Module.Dual R V)} (hΩ : Ω ∈ ⋀[R]^n (Module.Dual R V)) :
    interiorContract R V U Ω ∈ ⋀[R]^(n - k) (Module.Dual R V) := by
  have hΩ' : Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) n := by
    rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast]
  have hmem := interiorContract_mem_integerGrading hU hΩ'
  rwa [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega,
    TauCeti.ExteriorAlgebra.integerGrading_natCast] at hmem

/-- Contracting a homogeneous `n`-form by a homogeneous `k`-vector with `n < k` vanishes. -/
theorem interiorContract_eq_zero_of_lt {k n : ℕ} (hnk : n < k)
    {U : ExteriorAlgebra R V} (hU : U ∈ ⋀[R]^k V)
    {Ω : ExteriorAlgebra R (Module.Dual R V)} (hΩ : Ω ∈ ⋀[R]^n (Module.Dual R V)) :
    interiorContract R V U Ω = 0 := by
  have hΩ' : Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) n := by
    rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast]
  have hmem := interiorContract_mem_integerGrading hU hΩ'
  rwa [TauCeti.ExteriorAlgebra.integerGrading_of_neg (by omega), Submodule.mem_bot] at hmem

private lemma algebraMapInv_eq_zero_of_mem_exteriorPower_ne_zero {W : Type*}
    [AddCommGroup W] [Module R W] {d : ℕ} (hd : d ≠ 0) {x : ExteriorAlgebra R W}
    (hx : x ∈ ⋀[R]^d W) :
    ExteriorAlgebra.algebraMapInv x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [← _root_.exteriorPower.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, ExteriorAlgebra.algebraMapInv_ι, zero_mul]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

/-! ### 2. Natural exterior duality pairing -/

variable (R V) in
/-- Natural duality pairing `⟨Ω, U⟩ := algebraMapInv (U ⌟ Ω)` between exterior forms
`Ω : ExteriorAlgebra R (Module.Dual R V)` and multivectors `U : ExteriorAlgebra R V`. -/
def exteriorPairing :
    ExteriorAlgebra R (Module.Dual R V) →ₗ[R] ExteriorAlgebra R V →ₗ[R] R where
  toFun Ω :=
    { toFun := fun U ↦ ExteriorAlgebra.algebraMapInv (interiorContract R V U Ω)
      map_add' := fun U₁ U₂ ↦ by simp
      map_smul' := fun r U ↦ by simp }
  map_add' Ω₁ Ω₂ := by ext U; simp
  map_smul' r Ω := by ext U; simp

/-- Defining evaluation formula `exteriorPairing R V Ω U = algebraMapInv (U ⌟ Ω)`. -/
theorem exteriorPairing_apply (Ω : ExteriorAlgebra R (Module.Dual R V))
    (U : ExteriorAlgebra R V) :
    exteriorPairing R V Ω U = ExteriorAlgebra.algebraMapInv (interiorContract R V U Ω) := by
  rfl

/-- Pairing the unit `0`-form `1` with the unit `0`-vector `1` yields `1`. -/
@[simp, grind =]
theorem exteriorPairing_one_one :
    exteriorPairing R V (1 : ExteriorAlgebra R (Module.Dual R V)) (1 : ExteriorAlgebra R V) =
      1 := by
  simp [exteriorPairing_apply]

/-- Pairing a `1`-form `ι R α` with a `1`-vector `ι R v` recovers `α v`. -/
@[simp, grind =]
theorem exteriorPairing_ι_ι (α : Module.Dual R V) (v : V) :
    exteriorPairing R V (ExteriorAlgebra.ι R α) (ExteriorAlgebra.ι R v) = α v := by
  simp [exteriorPairing_apply, CliffordAlgebra.contractLeft_ι]

/-- Basis-free degree orthogonality: any homogeneous `n`-form and homogeneous `m`-vector of
distinct degrees `n ≠ m` pair to zero. -/
theorem exteriorPairing_eq_zero_of_mem_exteriorPower_ne {n m : ℕ} (hnm : n ≠ m)
    {Ω : ExteriorAlgebra R (Module.Dual R V)} (hΩ : Ω ∈ ⋀[R]^n (Module.Dual R V))
    {U : ExteriorAlgebra R V} (hU : U ∈ ⋀[R]^m V) :
    exteriorPairing R V Ω U = 0 := by
  rw [exteriorPairing_apply]
  rcases lt_trichotomy n m with hlt | heq | hgt
  · rw [interiorContract_eq_zero_of_lt hlt hU hΩ, map_zero]
  · exact absurd heq hnm
  · exact algebraMapInv_eq_zero_of_mem_exteriorPower_ne_zero (by omega)
      (interiorContract_mem_exteriorPower (le_of_lt hgt) hU hΩ)

end InteriorAndPairing

/-! ### 3. Biorthogonality, nondegeneracy, adjoint operators, and degree reversal -/

section BasisPairingAndDualOp

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma dualBasis_coord_eq_eval [Finite ι] [DecidableEq ι] (b : Module.Basis ι R V)
    (i : ι) :
    b.dualBasis.coord i = Module.Dual.eval R V (b i) := by
  let : Fintype ι := Fintype.ofFinite ι
  refine b.dualBasis.ext fun j ↦ ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Module.Dual.eval_apply, b.dualBasis_apply]
  split_ifs with h <;> simp [h]

private def listEraseSign [LinearOrder ι] : List ι → Finset ι → ℤˣ
  | [], _ => 1
  | i :: is, t =>
      if i ∈ t then TauCeti.ExteriorAlgebra.basisEraseSign i t * listEraseSign is (t.erase i)
      else 1

private lemma interiorContract_list_prod_basis [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) (l : List ι) (hl : l.Nodup) (t : Finset ι) :
    interiorContract R V ((l.map (fun i ↦ ExteriorAlgebra.ι R (b i))).prod)
        (b.dualBasis.ExteriorAlgebra t) =
      if l.toFinset ⊆ t then
        (listEraseSign l t : ℤˣ) • b.dualBasis.ExteriorAlgebra (t \ l.toFinset)
      else 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  induction l generalizing t with
  | nil =>
    simp [listEraseSign]
  | cons i is ih =>
    rcases List.nodup_cons.mp hl with ⟨his, hnodup⟩
    simp only [List.map_cons, List.prod_cons, interiorContract_mul, interiorContract_ι,
      ← dualBasis_coord_eq_eval, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
    by_cases hit : i ∈ t
    · simp only [hit, ↓reduceIte, map_zsmul_unit, ih hnodup (t.erase i)]
      by_cases hisub : is.toFinset ⊆ t.erase i
      · have hsub : (i :: is).toFinset ⊆ t := by
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hit
          · exact Finset.erase_subset i t (hisub hx)
        simp only [hisub, ↓reduceIte, hsub, smul_smul]
        congr 1
        · simp only [listEraseSign, hit, ↓reduceIte]
        · congr 1
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
          tauto
      · have hnsub : ¬ ((i :: is).toFinset ⊆ t) := by
          intro hsub
          apply hisub
          intro x hx
          have hxt : x ∈ t := hsub (by simp [hx])
          have hxi : x ≠ i := fun h ↦ his (h ▸ List.mem_toFinset.mp hx)
          exact Finset.mem_erase.mpr ⟨hxi, hxt⟩
        simp only [hisub, ↓reduceIte, hnsub, smul_zero]
    · have hnsub : ¬ ((i :: is).toFinset ⊆ t) := fun h ↦ hit (h (by simp))
      simp only [hit, ↓reduceIte, map_zero, hnsub]

private lemma listEraseSign_sort_self [LinearOrder ι] (s : Finset ι) :
    listEraseSign (s.sort (· ≤ ·)) s = 1 := by
  have haux : ∀ (l : List ι) (t : Finset ι), l.Pairwise (· < ·) → l.toFinset = t →
      listEraseSign l t = 1 := by
    intro l
    induction l with
    | nil => intro t _ _; rfl
    | cons i is ih =>
      intro t hsort hto
      obtain ⟨hrel, htail⟩ := List.pairwise_cons.mp hsort
      have hit : i ∈ t := by rw [← hto]; simp
      rw [listEraseSign]
      simp only [hit, ↓reduceIte]
      have hfilt : t.filter (fun j ↦ j < i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [Finset.mem_filter, ← hto, List.mem_toFinset, List.mem_cons] at hj
        rcases hj.1 with rfl | hjis
        · exact lt_irrefl _ hj.2
        · exact absurd hj.2 (not_lt_of_gt (hrel j hjis))
      have hb : TauCeti.ExteriorAlgebra.basisEraseSign i t = 1 := by
        rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilt,
          Finset.card_empty, pow_zero]
      have his_not : i ∉ is := fun h ↦ lt_irrefl i (hrel i h)
      have hto' : is.toFinset = t.erase i := by
        rw [← hto, List.toFinset_cons, Finset.erase_insert (by simpa using his_not)]
      rw [hb, one_mul, ih (t.erase i) htail hto']
  have hle := s.pairwise_sort (· ≤ ·)
  have hnd := s.sort_nodup (· ≤ ·)
  have hlt : (s.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    rw [List.nodup_iff_injective_getElem] at hnd
    intro i j hi hj hij
    refine lt_of_le_of_ne (hle i j hi hj hij) ?_
    intro heq
    have hfin : (⟨i, hi⟩ : Fin (s.sort (· ≤ ·)).length) = ⟨j, hj⟩ := hnd heq
    exact absurd (Fin.mk.inj hfin) (by omega)
  exact haux (s.sort (· ≤ ·)) s hlt (s.sort_toFinset (· ≤ ·))

/-- Biorthogonality of the exterior basis `b.ExteriorAlgebra` and dual exterior basis
`b.dualBasis.ExteriorAlgebra` under `exteriorPairing`. -/
@[simp, grind =]
theorem exteriorPairing_basis [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) (t s : Finset ι) :
    exteriorPairing R V (b.dualBasis.ExteriorAlgebra t) (b.ExteriorAlgebra s) =
      if t = s then 1 else 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [exteriorPairing_apply, b.exteriorAlgebra_eq_prod_map_sort, List.map_map, Function.comp_def]
  rw [interiorContract_list_prod_basis b (s.sort (· ≤ ·)) (s.sort_nodup (· ≤ ·)) t,
    s.sort_toFinset (· ≤ ·)]
  by_cases hst : s ⊆ t <;> by_cases hts : t = s
  · subst hts
    simp only [Finset.Subset.refl, ↓reduceIte, sdiff_self, Finset.bot_eq_empty]
    rw [listEraseSign_sort_self, one_smul, b.dualBasis.exteriorAlgebra_eq_prod_map_sort,
      Finset.sort_empty]
    simp only [List.map_nil, List.prod_nil, map_one]
  · simp only [hst, hts, ↓reduceIte]
    obtain ⟨i, hi⟩ : (t \ s).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hts (Finset.Subset.antisymm h hst)
    rw [map_zsmul_unit, b.dualBasis.exteriorAlgebra_eq_prod_map_sort, map_list_prod]
    simp only [List.map_map]
    have hprod0 :
        (((t \ s).sort (· ≤ ·)).map (ExteriorAlgebra.algebraMapInv ∘
          (ExteriorAlgebra.ι R ∘ b.dualBasis))).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨i, ((t \ s).mem_sort _).mpr hi, by simp⟩)
    rw [hprod0, smul_zero]
  · subst hts
    exact absurd (Finset.Subset.refl t) hst
  · simp only [hst, hts, ↓reduceIte, map_zero]

/-- Contracting the top volume element `b.dualBasis.ExteriorAlgebra Finset.univ` by a basis
multivector `b.ExteriorAlgebra s` produces a unit multiple of the complementary basis form
`b.dualBasis.ExteriorAlgebra (Finset.univ \ s)`. -/
theorem interiorContract_basis_univ [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R V) (s : Finset ι) :
    ∃ u : ℤˣ,
      interiorContract R V (b.ExteriorAlgebra s)
          (b.dualBasis.ExteriorAlgebra Finset.univ) =
        u • b.dualBasis.ExteriorAlgebra (Finset.univ \ s) := by
  rw [b.exteriorAlgebra_eq_prod_map_sort, List.map_map, Function.comp_def,
    interiorContract_list_prod_basis b (s.sort (· ≤ ·)) (s.sort_nodup (· ≤ ·)) Finset.univ,
    s.sort_toFinset (· ≤ ·),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.subset_univ s) h)]
  exact ⟨_, rfl⟩

/-- Any `k`-form pairs to zero against any basis multivector `b.ExteriorAlgebra s` with
`s.card ≠ k`. -/
theorem exteriorPairing_of_mem_exteriorPower_ne [LinearOrder ι]
    (b : Module.Basis ι R V) {k : ℕ}
    {Ω : ExteriorAlgebra R (Module.Dual R V)}
    (hΩ : Ω ∈ ⋀[R]^k (Module.Dual R V))
    {s : Finset ι} (hs : s.card ≠ k) :
    exteriorPairing R V Ω (b.ExteriorAlgebra s) = 0 :=
  exteriorPairing_eq_zero_of_mem_exteriorPower_ne hs.symm hΩ (basis_mem_exteriorPower b s)

/-- Any `k`-vector pairs to zero against any dual basis form `b.dualBasis.ExteriorAlgebra t`
with `t.card ≠ k`. -/
theorem exteriorPairing_basis_of_mem_exteriorPower_ne [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) {k : ℕ}
    {t : Finset ι} (ht : t.card ≠ k)
    {U : ExteriorAlgebra R V} (hU : U ∈ ⋀[R]^k V) :
    exteriorPairing R V (b.dualBasis.ExteriorAlgebra t) U = 0 :=
  exteriorPairing_eq_zero_of_mem_exteriorPower_ne ht (basis_mem_exteriorPower b.dualBasis t) hU

/-- Left nondegeneracy of `exteriorPairing` when `V` admits a finite ordered basis. -/
theorem exteriorPairing_left_nondegenerate [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) {Ω : ExteriorAlgebra R (Module.Dual R V)}
    (hΩ : ∀ U : ExteriorAlgebra R V, exteriorPairing R V Ω U = 0) : Ω = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  have hrep : Ω = ∑ s : Finset ι, b.dualBasis.ExteriorAlgebra.repr Ω s •
      b.dualBasis.ExteriorAlgebra s := by
    simp
  rw [hrep]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hs := hΩ (b.ExteriorAlgebra s)
  rw [hrep, map_sum, LinearMap.sum_apply, Finset.sum_eq_single s] at hs
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, exteriorPairing_basis, ↓reduceIte,
      mul_one] at hs
    simp [hs]
  · intro t _ hts
    rw [map_smul, LinearMap.smul_apply, exteriorPairing_basis,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hts), smul_zero]
  · simp

/-- Right nondegeneracy of `exteriorPairing` when `V` admits a finite ordered basis. -/
theorem exteriorPairing_right_nondegenerate [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι R V) {U : ExteriorAlgebra R V}
    (hU : ∀ Ω : ExteriorAlgebra R (Module.Dual R V), exteriorPairing R V Ω U = 0) : U = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  have hrep : U = ∑ s : Finset ι, b.ExteriorAlgebra.repr U s • b.ExteriorAlgebra s := by
    simp
  rw [hrep]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hs := hU (b.dualBasis.ExteriorAlgebra s)
  rw [hrep, map_sum, Finset.sum_eq_single s] at hs
  · simp only [map_smul, smul_eq_mul, exteriorPairing_basis, ↓reduceIte, mul_one] at hs
    simp [hs]
  · intro t _ hts
    rw [map_smul, exteriorPairing_basis,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hts), smul_zero]
  · simp

/-- The adjoint (dual) operator `Φ*` on `ExteriorAlgebra R (Module.Dual R V)` associated to a
linear operator `Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V` over a finite ordered basis
`b` of `V`. -/
noncomputable def dualOp [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V)
    (Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V) :
    ExteriorAlgebra R (Module.Dual R V) →ₗ[R] ExteriorAlgebra R (Module.Dual R V) where
  toFun Ω := ∑ s : Finset ι,
    exteriorPairing R V Ω (Φ (b.ExteriorAlgebra s)) • b.dualBasis.ExteriorAlgebra s
  map_add' Ω₁ Ω₂ := by
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r Ω := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
      RingHom.id_apply]

/-- Explicit basis expansion of `dualOp b Φ Ω`. -/
theorem dualOp_apply [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V)
    (Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V)
    (Ω : ExteriorAlgebra R (Module.Dual R V)) :
    dualOp b Φ Ω = ∑ s : Finset ι,
      exteriorPairing R V Ω (Φ (b.ExteriorAlgebra s)) • b.dualBasis.ExteriorAlgebra s := by
  rfl

/-- Defining adjunction `⟨dualOp b Φ Ω, U⟩ = ⟨Ω, Φ U⟩`. -/
@[simp, grind =]
theorem dualOp_pairing [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V)
    (Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V)
    (Ω : ExteriorAlgebra R (Module.Dual R V)) (U : ExteriorAlgebra R V) :
    exteriorPairing R V (dualOp b Φ Ω) U = exteriorPairing R V Ω (Φ U) := by
  have hrep : U = ∑ s : Finset ι, b.ExteriorAlgebra.repr U s • b.ExteriorAlgebra s := by
    simp
  rw [hrep, dualOp_apply]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    exteriorPairing_basis]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [hts]
  · simp

/-- Uniqueness (and hence basis-independence) of the adjoint operator `dualOp b Φ`. -/
theorem dualOp_unique [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V)
    (Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V)
    (Ψ : ExteriorAlgebra R (Module.Dual R V) →ₗ[R] ExteriorAlgebra R (Module.Dual R V))
    (hΨ : ∀ Ω U, exteriorPairing R V (Ψ Ω) U = exteriorPairing R V Ω (Φ U)) :
    Ψ = dualOp b Φ := by
  refine LinearMap.ext fun Ω ↦ sub_eq_zero.mp (exteriorPairing_left_nondegenerate b fun U ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, hΨ Ω U, dualOp_pairing, sub_self]

/-- The adjoint of the identity operator is the identity operator. -/
@[simp]
theorem dualOp_id [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V) :
    dualOp b LinearMap.id = LinearMap.id :=
  (dualOp_unique b LinearMap.id LinearMap.id fun _ _ ↦ rfl).symm

/-- The adjoint of the zero operator is the zero operator. -/
@[simp]
theorem dualOp_zero [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V) :
    dualOp b 0 = 0 :=
  (dualOp_unique b 0 0 fun Ω U ↦ by simp).symm

/-- Contravariant functoriality `(Φ₁ ∘ Φ₂)* = Φ₂* ∘ Φ₁*`. -/
theorem dualOp_comp [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V)
    (Φ₁ Φ₂ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V) :
    dualOp b (Φ₁ ∘ₗ Φ₂) = dualOp b Φ₂ ∘ₗ dualOp b Φ₁ :=
  (dualOp_unique b (Φ₁ ∘ₗ Φ₂) (dualOp b Φ₂ ∘ₗ dualOp b Φ₁) fun Ω U ↦ by
    simp only [LinearMap.comp_apply, dualOp_pairing]).symm

/-- If `Φ ∘ Φ = 0`, then its dual operator also satisfies `dualOp b Φ ∘ dualOp b Φ = 0`. -/
theorem dualOp_comp_self_eq_zero [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V)
    (Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V) (hΦ : Φ ∘ₗ Φ = 0) :
    dualOp b Φ ∘ₗ dualOp b Φ = 0 := by
  rw [← dualOp_comp, hΦ, dualOp_zero]

/-- Degree reversal for homogeneous exterior operators: if `Φ` has integer degree `p` (so that
`m + p = n` and `Φ` maps `⋀[R]^k V` into grade `k + p` for every `k : ℕ`, in particular mapping
`⋀[R]^m V` into `⋀[R]^n V`), then `dualOp b Φ` maps `⋀[R]^n (Module.Dual R V)` into
`⋀[R]^m (Module.Dual R V)`. -/
theorem dualOp_mem_exteriorPower_of_degree [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R V)
    {Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V} {m n : ℕ} {p : ℤ}
    (hmn : (m : ℤ) + p = n)
    (hΦ : ∀ (k : ℕ) {U : ExteriorAlgebra R V},
      U ∈ ⋀[R]^k V → Φ U ∈ TauCeti.ExteriorAlgebra.integerGrading R V (k + p))
    {Ω : ExteriorAlgebra R (Module.Dual R V)}
    (hΩ : Ω ∈ ⋀[R]^n (Module.Dual R V)) :
    dualOp b Φ Ω ∈ ⋀[R]^m (Module.Dual R V) := by
  rw [dualOp_apply]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  by_cases hsm : s.card = m
  · exact Submodule.smul_mem _ _ (hsm ▸ basis_mem_exteriorPower b.dualBasis s)
  · have hmem := hΦ s.card (basis_mem_exteriorPower b s)
    rcases lt_or_ge ((s.card : ℤ) + p) 0 with hneg | hnonneg
    · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hneg, Submodule.mem_bot] at hmem
      rw [hmem, map_zero, zero_smul]
      exact zero_mem _
    · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hnonneg
      rw [hl, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hmem
      have hnl : n ≠ l := by omega
      rw [exteriorPairing_eq_zero_of_mem_exteriorPower_ne hnl hΩ hmem, zero_smul]
      exact zero_mem _

/-- Degree reversal for operators shifting exterior degree by `d : ℕ`: if `Φ` maps `⋀[R]^k V`
into `⋀[R]^(k + d) V` for every `k : ℕ`, then `dualOp b Φ` maps `⋀[R]^(m + d) (Module.Dual R V)`
into `⋀[R]^m (Module.Dual R V)`. -/
theorem dualOp_mem_exteriorPower_add [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R V)
    {Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V} {m d : ℕ}
    (hΦ : ∀ (k : ℕ) {U : ExteriorAlgebra R V}, U ∈ ⋀[R]^k V → Φ U ∈ ⋀[R]^(k + d) V)
    {Ω : ExteriorAlgebra R (Module.Dual R V)}
    (hΩ : Ω ∈ ⋀[R]^(m + d) (Module.Dual R V)) :
    dualOp b Φ Ω ∈ ⋀[R]^m (Module.Dual R V) := by
  refine dualOp_mem_exteriorPower_of_degree (p := d) b (by omega) (fun k {U} hU ↦ ?_) hΩ
  rw [show (k : ℤ) + (d : ℤ) = ((k + d : ℕ) : ℤ) by omega,
    TauCeti.ExteriorAlgebra.integerGrading_natCast]
  exact hΦ k hU

/-- Degree reversal on the full `ℤ`-grading: if `Φ` has integer degree `p` on
`TauCeti.ExteriorAlgebra.integerGrading R V`, then `dualOp b Φ` has integer degree `-p` on
`TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V)`. -/
theorem dualOp_mem_integerGrading [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R V)
    {Φ : ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V} {p : ℤ}
    (hΦ : ∀ (i : ℤ) {U : ExteriorAlgebra R V},
      U ∈ TauCeti.ExteriorAlgebra.integerGrading R V i →
      Φ U ∈ TauCeti.ExteriorAlgebra.integerGrading R V (i + p))
    {j : ℤ} {Ω : ExteriorAlgebra R (Module.Dual R V)}
    (hΩ : Ω ∈ TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) j) :
    dualOp b Φ Ω ∈
      TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R V) (j - p) := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hj, Submodule.mem_bot] at hΩ
    subst hΩ
    simp only [map_zero, zero_mem]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hΩ
    rcases lt_or_ge ((n : ℤ) - p) 0 with hnp | hnp
    · rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hnp, Submodule.mem_bot, dualOp_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hbs : b.ExteriorAlgebra s ∈ TauCeti.ExteriorAlgebra.integerGrading R V s.card := by
        rw [TauCeti.ExteriorAlgebra.integerGrading_natCast]
        exact basis_mem_exteriorPower b s
      have hmem := hΦ s.card hbs
      obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (s.card : ℤ) + p by omega)
      rw [hl, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hmem
      have hnl : n ≠ l := by omega
      rw [exteriorPairing_eq_zero_of_mem_exteriorPower_ne hnl hΩ hmem, zero_smul]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnp
      rw [hm, TauCeti.ExteriorAlgebra.integerGrading_natCast]
      refine dualOp_mem_exteriorPower_of_degree (p := p) b (by omega) (fun k {U} hU ↦ ?_) hΩ
      apply hΦ k
      rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast]

end BasisPairingAndDualOp

end ExteriorAlgebra

end
