module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import TauCeti.Algebra.Lie.Sl2.HighestWeight

import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.Sl2.Associative
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Submodule.LocallyFinite
import TauCeti.Algebra.Lie.Weights.Basic

/-!
# Dichotomy and Finite-Dimensionality Criterion for Locally Nilpotent Root Actions

Let `K` be a field of characteristic zero, `L` a finite-dimensional Lie algebra over `K` with
non-degenerate Killing form (`LieAlgebra.IsKilling K L`), `H` a splitting Cartan subalgebra of `L`,
and `M` an irreducible `L`-module (with no finite-dimensionality assumption on `M`).

We establish two fundamental structural results for the action of root vectors of `L` on `M`
(cf. Mazorchuk–Zhao 2013, Liu–Zhao 2015):

1. **Injective vs. locally nilpotent dichotomy**: Every root vector `x ∈ rootSpace H α` acts on `M`
   either injectively or locally nilpotently. Equivalently, if a single nonzero vector of `M` is
   annihilated by a power of `toEnd K L M x`, then every vector of `M` is annihilated by a power of
   `toEnd K L M x`.
2. **Finite-dimensionality criterion**: The irreducible module `M` is finite-dimensional over `K` if
   and only if every root vector of `L` acts locally nilpotently on `M`. When this holds, for any
   base `b` of `LieAlgebra.IsKilling.rootSystem H`, `M` contains a highest weight vector of dominant
   integral weight. Contrapositively, every infinite-dimensional irreducible `L`-module admits a
   root vector acting injectively on `M`.

We also provide base-free and algebraically closed specializations together with concrete nontrivial
witnesses for `sl₂(ℚ)`: the standard `2`-dimensional irreducible module `TauCeti.Sl2Std ℚ 1` (where
every root vector acts locally nilpotently) and the infinite-dimensional irreducible highest weight
quotient `TauCeti.irreducibleQuotient (TauCeti.slTwoPositiveBase ℚ) (TauCeti.slTwoWeight (-1))`
(where a root vector acts injectively).

## Main declarations

* `LieModule.forall_exists_pow_toEnd_eq_zero_of_exists_ne_zero_of_mem_rootSpace`
* `LieModule.injective_or_forall_exists_pow_toEnd_eq_zero_of_mem_rootSpace`
* Dominant integral highest weight vector existence:
`LieModule.exists_isHighestWeightVector_and_isDominantIntegral_of_forall_rootSpace_locallyNilpotent`
* `LieModule.finiteDimensional_iff_forall_rootSpace_locallyNilpotent_of_base`
* `LieModule.finiteDimensional_iff_forall_rootSpace_locallyNilpotent`
* `LieModule.finiteDimensional_iff_forall_rootSpace_locallyNilpotent_of_isAlgClosed`
* `LieModule.exists_rootSpace_injective_of_not_finiteDimensional`
* `LieModule.exists_rootSpace_injective_of_not_finiteDimensional_of_isAlgClosed`
* `LieModule.slTwoStd_one_forall_rootSpace_locallyNilpotent`
* `LieModule.slTwo_neg_one_not_finiteDimensional_and_exists_rootSpace_injective`

## References

* Vyacheslav Futorny, Santanu Tantubay, *Representations of Hamiltonian Lie algebras*,
  arXiv:2503.00749 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LieModule

open LieAlgebra LieAlgebra.IsKilling Module TauCeti

universe u v w

/-! ### 1. Elementary operator and `sl₂` helper lemmas -/

section Helpers

variable {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V]

/-- The product `∏_{r = 0}^{m - 1} (T - r • id)` in `Module.End K V`. -/
private def shiftedProd (T : Module.End K V) (m : ℕ) : Module.End K V :=
  ((List.range m).map fun r : ℕ ↦ (T - (r : K) • LinearMap.id : Module.End K V)).prod

private lemma shiftedProd_zero (T : Module.End K V) : shiftedProd T 0 = 1 := rfl

private lemma shiftedProd_succ (T : Module.End K V) (m : ℕ) :
    shiftedProd T (m + 1) = shiftedProd T m * (T - (m : K) • LinearMap.id) := by
  simp only [shiftedProd, List.range_succ, List.map_append, List.map_singleton, List.prod_append,
    List.prod_singleton]

/-- If a composition of linear endomorphisms annihilates a nonzero vector `v`, then one of the
endomorphisms in the list annihilates a nonzero vector. -/
private lemma exists_mem_ker_of_list_prod_apply_eq_zero :
    ∀ (l : List (Module.End K V)) {v : V}, v ≠ 0 → l.prod v = 0 →
      ∃ T ∈ l, ∃ w : V, w ≠ 0 ∧ T w = 0
  | [], _, hv, hprod => absurd (by simpa using hprod) hv
  | T :: l, v, hv, hprod => by
      rw [List.prod_cons, mul_apply_eq_comp] at hprod
      by_cases hl : l.prod v = 0
      · obtain ⟨S, hS, w, hw, hSw⟩ := exists_mem_ker_of_list_prod_apply_eq_zero l hv hl
        exact ⟨S, List.mem_cons_of_mem T hS, w, hw, hSw⟩
      · exact ⟨T, List.mem_cons_self, l.prod v, hl, hprod⟩

/-- If `∏_{r < m} (T - r • id)` annihilates a nonzero vector `v`, then `T` has a natural-number
eigenvalue on `V`. -/
private lemma exists_nat_eigenvector_of_shiftedProd_eq_zero (T : Module.End K V)
    (m : ℕ) {v : V} (hv : v ≠ 0) (hprod : shiftedProd T m v = 0) :
    ∃ r : ℕ, ∃ w : V, w ≠ 0 ∧ T w = (r : K) • w := by
  obtain ⟨S, hS, w, hw, hSw⟩ := exists_mem_ker_of_list_prod_apply_eq_zero _ hv hprod
  rw [List.mem_map] at hS
  obtain ⟨r, -, rfl⟩ := hS
  exact ⟨r, w, hw, sub_eq_zero.mp (by simpa using hSw)⟩

/-- If a linear operator `T` satisfies `(T ^ k) v = 0` for some `k` and `v ≠ 0`, then there exists
`r : ℕ` such that `(T ^ r) v ≠ 0` and `T ((T ^ r) v) = 0`. -/
private lemma exists_pow_ne_zero_and_apply_eq_zero (T : Module.End K V) {v : V} (hv : v ≠ 0)
    (h : ∃ k : ℕ, (T ^ k) v = 0) :
    ∃ r : ℕ, (T ^ r) v ≠ 0 ∧ T ((T ^ r) v) = 0 := by
  classical
  let k := Nat.find h
  have hk : (T ^ k) v = 0 := Nat.find_spec h
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_apply_eq_self] at hk
    exact hv hk
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hrlt : r < k := by omega
  have hrne : (T ^ r) v ≠ 0 := Nat.find_min h hrlt
  refine ⟨r, hrne, ?_⟩
  rw [hr, pow_succ', mul_apply_eq_comp] at hk
  exact hk

end Helpers

section Sl2Annihilator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

omit [CharZero K] in
/-- In any `L`-module, for an `sl₂`-triple `(h, e, f)` and a vector `u` annihilated by `e`,
the raising operator commutes past `f^{k + 1}` according to
`⁅e, f^{k + 1} u⁆ = (k + 1) • f^k (⁅h, u⁆ - k • u)`. -/
private lemma lie_e_pow_succ_toEnd_f_of_lie_e_eq_zero {h e f : L} (t : IsSl2Triple h e f)
    {u : M} (hu : ⁅e, u⁆ = 0) (k : ℕ) :
    ⁅e, ((toEnd K L M f) ^ (k + 1)) u⁆ =
      ((k + 1 : ℕ) : K) • ((toEnd K L M f) ^ k) (⁅h, u⁆ - (k : K) • u) := by
  have hef : toEnd K L M e * toEnd K L M f - toEnd K L M f * toEnd K L M e = toEnd K L M h := by
    rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_e_f]
  have hhf : toEnd K L M h * toEnd K L M f - toEnd K L M f * toEnd K L M h =
      -(2 • toEnd K L M f) := by
    rw [← Ring.lie_def, ← LieHom.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]
  have hrel := congr($(TauCeti.Sl2.e_mul_f_pow_succ hef hhf k) u)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, toEnd_apply_apply, hu, map_zero, zero_add,
    natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul K] at hrel
  exact hrel

/-- If `W` is an `h`-invariant subspace of `M` annihilated by `e` for an `sl₂`-triple `(h, e, f)`,
and `f^m v = 0` for `v ∈ W`, then `∏_{r < m} (toEnd h - r • id)` annihilates `v`. -/
private lemma shiftedProd_toEnd_h_eq_zero_of_pow_toEnd_f_eq_zero
    {h e f : L} (t : IsSl2Triple h e f) (W : Submodule K M)
    (hWh : ∀ u ∈ W, ⁅h, u⁆ ∈ W) (hWe : ∀ u ∈ W, ⁅e, u⁆ = 0) :
    ∀ (m : ℕ) {v : M}, v ∈ W → ((toEnd K L M f) ^ m) v = 0 →
      shiftedProd (toEnd K L M h) m v = 0 := by
  intro m
  induction m with
  | zero =>
      intro v _ hv
      simpa [shiftedProd_zero] using hv
  | succ m ih =>
      intro v hv hfv
      have hcomm : ((toEnd K L M f) ^ m) (⁅h, v⁆ - (m : K) • v) = 0 := by
        have hstep := lie_e_pow_succ_toEnd_f_of_lie_e_eq_zero (K := K) (M := M) t (hWe v hv) m
        rw [hfv, lie_zero] at hstep
        exact (smul_eq_zero.mp hstep.symm).resolve_left (Nat.cast_ne_zero.mpr m.succ_ne_zero)
      have hv' : ⁅h, v⁆ - (m : K) • v ∈ W :=
        W.sub_mem (hWh v hv) (W.smul_mem _ hv)
      rw [shiftedProd_succ, mul_apply_eq_comp]
      simpa only [LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply,
        LinearMap.id_apply] using ih hv' hcomm

end Sl2Annihilator

/-! ### 2. Injective vs. locally nilpotent dichotomy for root vectors -/

section Dichotomy

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable [FiniteDimensional K L]
variable {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable [LieModule.IsIrreducible K L M]

/-- If a root vector `x ∈ rootSpace H α` annihilates some nonzero vector of an irreducible
`L`-module `M` after some power, then `x` acts locally nilpotently on all of `M`. -/
theorem forall_exists_pow_toEnd_eq_zero_of_exists_ne_zero_of_mem_rootSpace
    {α : H.root} {x : L} (hx : x ∈ rootSpace H (α : H → K))
    (h : ∃ v : M, v ≠ 0 ∧ ∃ k : ℕ, ((toEnd K L M x) ^ k) v = 0) :
    ∀ m : M, ∃ k : ℕ, ((toEnd K L M x) ^ k) m = 0 := by
  obtain ⟨v, hv, k₀, hk₀⟩ := h
  have hnil : _root_.IsNilpotent (LieAlgebra.ad K L x) :=
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (H.isNonZero_coe_root α) hx
  have hloc : ∀ y : L, ∃ k : ℕ, ((LieAlgebra.ad K L x) ^ k) y = 0 := by
    obtain ⟨n, hn⟩ := hnil
    exact fun y ↦ ⟨n, by rw [hn, LinearMap.zero_apply]⟩
  exact TauCeti.exists_pow_toEnd_eq_zero_of_isIrreducible hloc hv hk₀

/-- **Injective vs. locally nilpotent dichotomy for root vectors**: on an irreducible `L`-module
`M`, every root vector `x ∈ rootSpace H α` acts either injectively or locally nilpotently. -/
theorem injective_or_forall_exists_pow_toEnd_eq_zero_of_mem_rootSpace
    {α : H.root} {x : L} (hx : x ∈ rootSpace H (α : H → K)) :
    Function.Injective (toEnd K L M x) ∨ ∀ m : M, ∃ k : ℕ, ((toEnd K L M x) ^ k) m = 0 := by
  by_cases hinj : Function.Injective (toEnd K L M x)
  · exact Or.inl hinj
  · right
    rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨v, hv0, hvne⟩ := hinj
    exact forall_exists_pow_toEnd_eq_zero_of_exists_ne_zero_of_mem_rootSpace hx
      ⟨v, hvne, 1, by simpa using hv0⟩

end Dichotomy

/-! ### 3. Existence of a highest weight vector and finite-dimensionality criterion -/

section FiniteDimensionalCriterion

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable [IsKilling K L] [FiniteDimensional K L]
variable {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- In a finite-dimensional `L`-module over a field of characteristic zero, every root vector acts
nilpotently, and in particular locally nilpotently. -/
private lemma forall_exists_pow_toEnd_eq_zero_of_finiteDimensional [FiniteDimensional K M]
    (α : H.root) {x : L} (hx : x ∈ rootSpace H (α : H → K)) (v : M) :
    ∃ k : ℕ, ((toEnd K L M x) ^ k) v = 0 := by
  have hα : (α : Weight K H L).IsNonZero := H.isNonZero_coe_root α
  obtain ⟨h, e, f, t, he, -⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hspan : (rootSpace H (α : Weight K H L)).toSubmodule = K ∙ e :=
    IsKilling.toSubmodule_rootSpace_eq_span (α : Weight K H L) hα e t.e_ne_zero he
  have hx' : x ∈ (rootSpace H (α : Weight K H L)).toSubmodule := by
    change x ∈ rootSpace H (α : Weight K H L)
    simpa only [Weight.coe_coe] using hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx')
  obtain ⟨n, hn⟩ := t.isNilpotent_toEnd_e (K := K) (M := M)
  refine ⟨n, ?_⟩
  rw [map_smul, smul_pow, hn, smul_zero, LinearMap.zero_apply]

/-- For positive roots `α, β` and root vectors `e ∈ L_α`, `y ∈ L_β`, either `⁅y, e⁆ = 0` or there
exists a positive root `γ` of strictly larger height than `max (height α) (height β)` with
`⁅y, e⁆ ∈ L_γ`. -/
private lemma bracket_mem_posRoot_higher (b : (IsKilling.rootSystem H).Base)
    {α β : H.root} (hα : α ∈ posRoots (IsKilling.rootSystem H) b)
    (hβ : β ∈ posRoots (IsKilling.rootSystem H) b)
    {e y : L} (he : e ∈ rootSpace H (α : H → K)) (hy : y ∈ rootSpace H (β : H → K)) :
    ⁅y, e⁆ = 0 ∨ ∃ γ ∈ posRoots (IsKilling.rootSystem H) b,
      b.height α < b.height γ ∧ b.height β < b.height γ ∧
      ⁅y, e⁆ ∈ rootSpace H (γ : H → K) := by
  have hmem : ⁅y, e⁆ ∈ rootSpace H ((β : H → K) + (α : H → K)) :=
    lie_mem_genWeightSpace_of_mem_genWeightSpace hy he
  by_cases hbot : rootSpace H ((β : H → K) + (α : H → K)) = ⊥
  · left
    rw [hbot] at hmem
    exact (LieSubmodule.mem_bot _).mp hmem
  · right
    have hnz : (⟨(β : H → K) + (α : H → K), hbot⟩ : Weight K H L).IsNonZero := by
      intro hz
      have hβα : β = -α := Subtype.ext <| by
        rw [IsKilling.val_neg_root]
        exact Weight.ext fun z ↦ eq_neg_of_add_eq_zero_left (congrFun hz z)
      exact Set.disjoint_left.mp (disjoint_posRoots_negRoots (IsKilling.rootSystem H) b) hβ
        (hβα ▸ neg_mem_negRoots_of_mem_posRoots b hα)
    let γ : H.root := ⟨⟨(β : H → K) + (α : H → K), hbot⟩, by simpa [LieSubalgebra.root] using hnz⟩
    have hγeq : (IsKilling.rootSystem H).root γ =
        (IsKilling.rootSystem H).root β + (IsKilling.rootSystem H).root α := by
      ext z
      rfl
    have hγpos : γ ∈ posRoots (IsKilling.rootSystem H) b :=
      add_mem_posRoots (IsKilling.rootSystem H) b hβ hα hγeq
    have hht : b.height γ = b.height β + b.height α := b.height_add hγeq
    have hαpos : 0 < b.height α := (mem_posRoots (IsKilling.rootSystem H) b α).mp hα
    have hβpos : 0 < b.height β := (mem_posRoots (IsKilling.rootSystem H) b β).mp hβ
    exact ⟨γ, hγpos, by omega, by omega, hmem⟩

/-- Step 1 of the converse: if every positive root vector acts locally nilpotently on a nontrivial
`L`-module `M`, then `M` contains a nonzero vector annihilated by every positive root space. -/
private lemma exists_ne_zero_forall_posRoots_lie_eq_zero [Nontrivial M]
    (b : (IsKilling.rootSystem H).Base)
    (hloc : ∀ (α : H.root) (x : L), x ∈ rootSpace H (α : H → K) →
      ∀ v : M, ∃ k : ℕ, ((toEnd K L M x) ^ k) v = 0) :
    ∃ v : M, v ≠ 0 ∧ ∀ α ∈ posRoots (IsKilling.rootSystem H) b,
      ∀ x ∈ rootSpace H (α : H → K), ⁅x, v⁆ = 0 := by
  classical
  set P : Finset H.root := posRootsFinset (IsKilling.rootSystem H) b
  -- Build by induction on `n = S.card` a nonzero vector annihilated by all root spaces in `S`,
  -- for any upward-closed (in height) subset `S ⊆ P`.
  have hind : ∀ n : ℕ, ∀ S : Finset H.root, S ⊆ P →
      (∀ β ∈ S, ∀ γ ∈ P, b.height β < b.height γ → γ ∈ S) →
      S.card = n →
      ∃ v : M, v ≠ 0 ∧ ∀ β ∈ S, ∀ y ∈ rootSpace H (β : H → K), ⁅y, v⁆ = 0 := by
    intro n
    induction n with
    | zero =>
        intro S _ _ hcard
        obtain ⟨v, hv⟩ := exists_ne (0 : M)
        refine ⟨v, hv, fun β hβ ↦ ?_⟩
        rw [Finset.card_eq_zero.mp hcard] at hβ
        exact False.elim (Finset.notMem_empty β hβ)
    | succ n ih =>
        intro S hSP hup hcard
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        -- Pick a root `α ∈ S` of minimal height in `S`; then `S' = S.erase α` is still
        -- upward-closed in `P`.
        obtain ⟨α, hαS, hαmin⟩ := S.exists_min_image b.height hSne
        set S' : Finset H.root := S.erase α
        have hS'sub : S' ⊆ P := (Finset.erase_subset α S).trans hSP
        have hS'up : ∀ β ∈ S', ∀ γ ∈ P, b.height β < b.height γ → γ ∈ S' := by
          intro β hβ γ hγ hlt
          have hβS : β ∈ S := Finset.mem_of_mem_erase hβ
          have hγS : γ ∈ S := hup β hβS γ hγ hlt
          have hγα : γ ≠ α := by
            intro heq
            subst heq
            have hle : b.height γ ≤ b.height β := hαmin β hβS
            omega
          exact Finset.mem_erase.mpr ⟨hγα, hγS⟩
        have hS'card : S'.card = n := by
          rw [Finset.card_erase_of_mem hαS, hcard]
          omega
        obtain ⟨u, hu0, huS'⟩ := ih S' hS'sub hS'up hS'card
        -- Pick a nonzero root vector `e ∈ rootSpace H α` spanning the 1-dimensional root space.
        have hαnz : (α : Weight K H L).IsNonZero := H.isNonZero_coe_root α
        obtain ⟨e, hemem, he0⟩ := (α : Weight K H L).exists_ne_zero
        have hespan : (rootSpace H (α : Weight K H L)).toSubmodule = K ∙ e :=
          IsKilling.toSubmodule_rootSpace_eq_span (α : Weight K H L) hαnz e he0 hemem
        have hαpos : α ∈ posRoots (IsKilling.rootSystem H) b :=
          (mem_posRootsFinset (IsKilling.rootSystem H) b α).mp (hSP hαS)
        -- The subspace annihilated by `S'` is preserved by `toEnd K L M e`.
        have hpres : ∀ w : M,
            (∀ β ∈ S', ∀ y ∈ rootSpace H (β : H → K), ⁅y, w⁆ = 0) →
            ∀ β ∈ S', ∀ y ∈ rootSpace H (β : H → K), ⁅y, ⁅e, w⁆⁆ = 0 := by
          intro w hw β hβS' y hy
          rw [leibniz_lie, hw β hβS' y hy, lie_zero, add_zero]
          have hβpos : β ∈ posRoots (IsKilling.rootSystem H) b :=
            (mem_posRootsFinset (IsKilling.rootSystem H) b β).mp (hS'sub hβS')
          rcases bracket_mem_posRoot_higher b hαpos hβpos hemem hy with
            h0 | ⟨γ, hγpos, _, hlt, hγmem⟩
          · rw [h0, zero_lie]
          · have hγP : γ ∈ P := (mem_posRootsFinset (IsKilling.rootSystem H) b γ).mpr hγpos
            exact hw γ (hS'up β hβS' γ hγP hlt) ⁅y, e⁆ hγmem
        have hpresPow : ∀ r : ℕ,
            ∀ β ∈ S', ∀ y ∈ rootSpace H (β : H → K), ⁅y, ((toEnd K L M e) ^ r) u⁆ = 0 := by
          intro r
          induction r with
          | zero => simpa using huS'
          | succ r ihr =>
              rw [pow_succ', mul_apply_eq_comp]
              simpa only [toEnd_apply_apply] using hpres _ ihr
        -- Choose `r` with `w = e^r u ≠ 0` and `e w = 0`.
        obtain ⟨r, hwr0, hwer⟩ := exists_pow_ne_zero_and_apply_eq_zero (toEnd K L M e) hu0
          (hloc α e hemem u)
        refine ⟨((toEnd K L M e) ^ r) u, hwr0, fun β hβS y hy ↦ ?_⟩
        by_cases hβα : β = α
        · subst hβα
          have hy' : y ∈ (rootSpace H (β : Weight K H L)).toSubmodule := by
            change y ∈ rootSpace H (β : Weight K H L)
            simpa only [Weight.coe_coe] using hy
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hespan ▸ hy')
          rw [smul_lie]
          have hwer' : ⁅e, ((toEnd K L M e) ^ r) u⁆ = 0 := by
            simpa only [toEnd_apply_apply] using hwer
          rw [hwer', smul_zero]
        · exact hpresPow r β (Finset.mem_erase.mpr ⟨hβα, hβS⟩) y hy
  obtain ⟨v, hv0, hvP⟩ := hind P.card P (Finset.Subset.refl P) (fun _ _ _ hγ _ ↦ hγ) rfl
  exact ⟨v, hv0, fun α hα x hx ↦
    hvP α ((mem_posRootsFinset (IsKilling.rootSystem H) b α).mpr hα) x hx⟩

/-- **Existence of a dominant integral highest weight vector**: if every root vector of `L` acts
locally nilpotently on a nontrivial `L`-module `M`, then relative to any base `b` of
`LieAlgebra.IsKilling.rootSystem H`, `M` carries a highest weight vector `v` of dominant integral
weight `lam`. -/
theorem exists_isHighestWeightVector_and_isDominantIntegral_of_forall_rootSpace_locallyNilpotent
    [Nontrivial M] (b : (IsKilling.rootSystem H).Base)
    (hloc : ∀ (α : H.root) (x : L), x ∈ rootSpace H (α : H → K) →
      ∀ v : M, ∃ k : ℕ, ((toEnd K L M x) ^ k) v = 0) :
    ∃ (lam : Dual K H) (v : M), IsHighestWeightVector b lam v ∧ IsDominantIntegral b lam := by
  classical
  -- Step 1: find a nonzero vector annihilated by the positive nilradical `n⁺`.
  obtain ⟨v₀, hv₀ne, hv₀pos⟩ := exists_ne_zero_forall_posRoots_lie_eq_zero b hloc
  have hv₀nil : ∀ x ∈ positiveNilradical H b, ⁅x, v₀⁆ = 0 := by
    intro x hx
    rw [mem_positiveNilradical, rootSpaceSpan_eq_iSup] at hx
    exact LieSubmodule.iSup_induction _ (motive := fun x ↦ ⁅x, v₀⁆ = 0) hx
      (fun α _ hy ↦ hv₀pos α α.property _ hy) (by simp)
      (fun y z hy hz ↦ by rw [add_lie, hy, hz, add_zero])
  -- Define `V₀ = {v ∈ M | ∀ x ∈ n⁺, ⁅x, v⁆ = 0}` and show it is `H`-invariant.
  let V₀ : Submodule K M :=
    { carrier := {v : M | ∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0}
      zero_mem' := fun _ _ ↦ lie_zero _
      add_mem' := fun ha hc x hx ↦ by rw [lie_add, ha x hx, hc x hx, add_zero]
      smul_mem' := fun c _ ha x hx ↦ by rw [lie_smul, ha x hx, smul_zero] }
  have hV₀_H : ∀ (h : H) (u : M), u ∈ V₀ → ⁅(h : L), u⁆ ∈ V₀ := by
    intro h u hu x hx
    rw [leibniz_lie, hu x hx, lie_zero, add_zero]
    have hxh : ⁅x, (h : L)⁆ ∈ positiveNilradical H b := by
      rw [← lie_skew]
      exact neg_mem (lie_mem_positiveNilradical_of_mem_borelSubalgebra H b
        (le_borelSubalgebra H b h.property) hx)
    exact hu ⁅x, (h : L)⁆ hxh
  -- Step 2: for every simple root `i ∈ b.support`, any `u ∈ V₀` is annihilated by
  -- `shiftedProd (toEnd (coroot i)) m` for some `m : ℕ`.
  have hpoly : ∀ i ∈ b.support, ∀ u ∈ V₀, ∃ m : ℕ,
      shiftedProd (toEnd K L M ((IsKilling.rootSystem H).coroot i : L)) m u = 0 := by
    intro i hi u hu
    have hα : (i : Weight K H L).IsNonZero := H.isNonZero_coe_root i
    obtain ⟨h, e, f, t, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    obtain rfl := t.h_eq_coroot hα he hf
    have hipos : i ∈ posRoots (IsKilling.rootSystem H) b :=
      support_subset_posRoots (IsKilling.rootSystem H) b hi
    have hWe : ∀ w ∈ V₀, ⁅e, w⁆ = 0 := fun w hw ↦
      hw e (mem_positiveNilradical_of_mem_rootSpace H b hipos he)
    have hWh : ∀ w ∈ V₀, ⁅(IsKilling.coroot (i : Weight K H L) : L), w⁆ ∈ V₀ := fun w hw ↦
      hV₀_H (IsKilling.coroot (i : Weight K H L)) w hw
    have hfmem : f ∈ rootSpace H ((-i : H.root) : H → K) := by
      simpa only [IsKilling.val_neg_root, Weight.coe_coe, Weight.coe_neg] using hf
    obtain ⟨m, hm⟩ := hloc (-i) f hfmem u
    refine ⟨m, ?_⟩
    simpa only [IsKilling.rootSystem_coroot_apply] using
      shiftedProd_toEnd_h_eq_zero_of_pow_toEnd_f_eq_zero t V₀ hWh hWe m hu hm
  -- Step 3: induct over subsets `T ⊆ b.support` to find a simultaneous eigenvector in `V₀`
  -- with natural-number eigenvalues on all simple coroots.
  have hsimult : ∀ T : Finset H.root, T ⊆ b.support →
      ∃ (n : H.root → ℕ) (v : M), v ∈ V₀ ∧ v ≠ 0 ∧
        ∀ j ∈ T, ⁅((IsKilling.rootSystem H).coroot j : L), v⁆ = (n j : K) • v := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨fun _ ↦ 0, v₀, hv₀nil, hv₀ne, fun _ hj ↦ False.elim (Finset.notMem_empty _ hj)⟩
    | insert i T hiT ih =>
        intro hsub
        have hiSupp : i ∈ b.support := hsub (Finset.mem_insert_self i T)
        have hTsub : T ⊆ b.support := (Finset.subset_insert i T).trans hsub
        obtain ⟨n, u, huV₀, hu0, huT⟩ := ih hTsub
        -- Define the simultaneous eigenspace `W ⊆ V₀` for the coroots in `T`.
        let W : Submodule K M :=
          { carrier := {w : M | w ∈ V₀ ∧
              ∀ j ∈ T, ⁅((IsKilling.rootSystem H).coroot j : L), w⁆ = (n j : K) • w}
            zero_mem' := ⟨V₀.zero_mem, fun _ _ ↦ by simp⟩
            add_mem' := fun ha hc ↦ ⟨V₀.add_mem ha.1 hc.1, fun j hj ↦ by
              rw [lie_add, ha.2 j hj, hc.2 j hj, smul_add]⟩
            smul_mem' := fun c _ ha ↦ ⟨V₀.smul_mem c ha.1, fun j hj ↦ by
              rw [lie_smul, ha.2 j hj, smul_comm]⟩ }
        -- Since `H` is abelian, `coroot i` preserves `W`.
        have hW_inv : ∀ w ∈ W, ⁅((IsKilling.rootSystem H).coroot i : L), w⁆ ∈ W := by
          intro w hw
          refine ⟨hV₀_H ((IsKilling.rootSystem H).coroot i) w hw.1, fun j hj ↦ ?_⟩
          have hcomm : ⁅((IsKilling.rootSystem H).coroot j : L),
              ((IsKilling.rootSystem H).coroot i : L)⁆ = 0 :=
            LieSubalgebra.lie_eq_zero_of_mem ((IsKilling.rootSystem H).coroot j).property
              ((IsKilling.rootSystem H).coroot i).property
          rw [leibniz_lie, hcomm, zero_lie, zero_add, hw.2 j hj, lie_smul]
        let A : Module.End K W :=
          LinearMap.restrict (toEnd K L M ((IsKilling.rootSystem H).coroot i : L)) hW_inv
        have hA_apply : ∀ w : W, (A w : M) = ⁅((IsKilling.rootSystem H).coroot i : L), (w : M)⁆ :=
          fun _ ↦ rfl
        have hprod_coe : ∀ (m : ℕ) (w : W),
            (shiftedProd A m w : M) =
              shiftedProd (toEnd K L M ((IsKilling.rootSystem H).coroot i : L)) m (w : M) := by
          intro m
          induction m with
          | zero => intro w; rfl
          | succ m ihm =>
              intro w
              rw [shiftedProd_succ, shiftedProd_succ, mul_apply_eq_comp, mul_apply_eq_comp, ihm]
              rfl
        obtain ⟨m, hm⟩ := hpoly i hiSupp u huV₀
        let uW : W := ⟨u, huV₀, huT⟩
        have huW0 : uW ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
        have hprodW : shiftedProd A m uW = 0 := Subtype.ext (by rw [hprod_coe, hm]; rfl)
        obtain ⟨r, w, hw0, hAw⟩ := exists_nat_eigenvector_of_shiftedProd_eq_zero A m huW0 hprodW
        refine ⟨Function.update n i r, (w : M), w.property.1, fun h ↦ hw0 (Subtype.ext h),
          fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · rw [Function.update_self]
          have := congrArg Subtype.val hAw
          simpa only [hA_apply, SetLike.val_smul] using this
        · have hji : j ≠ i := fun heq ↦ hiT (heq ▸ hjT)
          rw [Function.update_of_ne hji]
          exact w.property.2 j hjT
  obtain ⟨n, v, hvV₀, hv0, hvCoroot⟩ := hsimult b.support (Finset.Subset.refl _)
  -- Step 4: define `lam : Dual K H` via the simple coroot basis `b.toCoweightBasis`.
  let cBasis : Module.Basis b.support K H := b.toCoweightBasis
  let lam : Dual K H := cBasis.constr K fun i : b.support ↦ (n i : K)
  have hlam_coroot : ∀ i ∈ b.support, lam ((IsKilling.rootSystem H).coroot i) = (n i : K) := by
    intro i hi
    have hi' : cBasis ⟨i, hi⟩ = (IsKilling.rootSystem H).coroot i := b.toCoweightBasis_apply ⟨i, hi⟩
    rw [← hi', Module.Basis.constr_basis]
  have hcartan : ∀ x : H, ⁅(x : L), v⁆ = lam x • v := by
    intro x
    have hmem : v ∈ weightSpace M (lam : H → K) := by
      rw [cBasis.mem_weightSpace_iff_forall_basis lam v]
      intro i
      rw [b.toCoweightBasis_apply i, hlam_coroot i.val i.property]
      exact hvCoroot i.val i.property
    exact (mem_weightSpace (lam : H → K) v).mp hmem x
  refine ⟨lam, v, ?_, ?_⟩
  · exact isHighestWeightVector_iff.mpr ⟨hv0, hcartan, hvV₀⟩
  · exact isDominantIntegral_iff.mpr fun i hi ↦ ⟨n i, hlam_coroot i hi⟩

/-- **Finite-dimensionality criterion (with an explicit base `b`)**: an irreducible `L`-module `M`
is finite-dimensional over `K` if and only if every root vector of `L` acts locally nilpotently on
`M`. -/
theorem finiteDimensional_iff_forall_rootSpace_locallyNilpotent_of_base
    [LieModule.IsIrreducible K L M] (b : (IsKilling.rootSystem H).Base) :
    FiniteDimensional K M ↔
      ∀ (α : H.root) (x : L), x ∈ rootSpace H (α : H → K) →
        ∀ v : M, ∃ k : ℕ, ((toEnd K L M x) ^ k) v = 0 := by
  constructor
  · intro hfd α x hx v
    let _ := hfd
    exact forall_exists_pow_toEnd_eq_zero_of_finiteDimensional α hx v
  · intro hloc
    have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
    obtain ⟨lam, v, hv, hlam⟩ :=
      exists_isHighestWeightVector_and_isDominantIntegral_of_forall_rootSpace_locallyNilpotent b
        hloc
    exact finiteDimensional_of_isHighestWeightVector_of_isDominantIntegral hv hlam

/-- **Finite-dimensionality criterion for irreducible modules**: an irreducible `L`-module `M` over
a finite-dimensional Killing Lie algebra with splitting Cartan subalgebra `H` is finite-dimensional
if and only if every root vector of `L` acts locally nilpotently on `M`. -/
theorem finiteDimensional_iff_forall_rootSpace_locallyNilpotent
    [LieModule.IsIrreducible K L M] :
    FiniteDimensional K M ↔
      ∀ (α : H.root) (x : L), x ∈ rootSpace H (α : H → K) →
        ∀ v : M, ∃ k : ℕ, ((toEnd K L M x) ^ k) v = 0 := by
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  exact finiteDimensional_iff_forall_rootSpace_locallyNilpotent_of_base b

/-- **Existence of an injective root vector on infinite-dimensional irreducible modules**: if an
irreducible `L`-module `M` is not finite-dimensional over `K`, then there exists a root `α : H.root`
and a root vector `x ∈ rootSpace H α` whose action `toEnd K L M x` is injective on `M`. -/
theorem exists_rootSpace_injective_of_not_finiteDimensional
    [LieModule.IsIrreducible K L M] (hinf : ¬ FiniteDimensional K M) :
    ∃ (α : H.root) (x : L), x ∈ rootSpace H (α : H → K) ∧ Function.Injective (toEnd K L M x) := by
  rw [finiteDimensional_iff_forall_rootSpace_locallyNilpotent (H := H)] at hinf
  push Not at hinf
  obtain ⟨α, x, hx, v, hv⟩ := hinf
  refine ⟨α, x, hx, ?_⟩
  rcases injective_or_forall_exists_pow_toEnd_eq_zero_of_mem_rootSpace (M := M) hx with hinj | hloc
  · exact hinj
  · obtain ⟨k, hk⟩ := hloc v
    exact False.elim (hv k hk)

end FiniteDimensionalCriterion

/-! ### 4. Algebraically closed specializations -/

section AlgClosed

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
variable [IsKilling K L] [FiniteDimensional K L]
variable {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable [LieModule.IsIrreducible K L M]

/-- Over an algebraically closed field of characteristic zero, any Cartan subalgebra `H` of a
finite-dimensional Killing Lie algebra `L` is automatically splitting, and an irreducible
`L`-module `M` is finite-dimensional if and only if every root vector of `L` acts locally
nilpotently on `M`. -/
theorem finiteDimensional_iff_forall_rootSpace_locallyNilpotent_of_isAlgClosed :
    FiniteDimensional K M ↔
      ∀ (α : H.root) (x : L), x ∈ rootSpace H (α : H → K) →
        ∀ v : M, ∃ k : ℕ, ((toEnd K L M x) ^ k) v = 0 :=
  finiteDimensional_iff_forall_rootSpace_locallyNilpotent (H := H)

/-- Over an algebraically closed field of characteristic zero, any infinite-dimensional irreducible
`L`-module admits a root `α : H.root` and a root vector `x ∈ rootSpace H α` acting injectively on
`M`. -/
theorem exists_rootSpace_injective_of_not_finiteDimensional_of_isAlgClosed
    (hinf : ¬ FiniteDimensional K M) :
    ∃ (α : H.root) (x : L), x ∈ rootSpace H (α : H → K) ∧ Function.Injective (toEnd K L M x) :=
  exists_rootSpace_injective_of_not_finiteDimensional (H := H) hinf

end AlgClosed

/-! ### 5. Concrete nontrivial witnesses on `sl₂(ℚ)` -/

section Witnesses

/-- **Finite-dimensional witness on `sl₂(ℚ)`**: on the `2`-dimensional standard irreducible module
`TauCeti.Sl2Std ℚ 1`, every root vector of `sl₂(ℚ)` relative to the diagonal Cartan subalgebra acts
locally nilpotently. -/
theorem slTwoStd_one_forall_rootSpace_locallyNilpotent :
    ∀ (α : (slTwoDiagonalCartan ℚ).root) (x : SpecialLinear.sl (Fin 2) ℚ),
      x ∈ rootSpace (slTwoDiagonalCartan ℚ) (α : slTwoDiagonalCartan ℚ → ℚ) →
      ∀ v : Sl2Std ℚ 1, ∃ k : ℕ, ((toEnd ℚ (SpecialLinear.sl (Fin 2) ℚ) (Sl2Std ℚ 1) x) ^ k) v =
        0 :=
  (finiteDimensional_iff_forall_rootSpace_locallyNilpotent
    (H := slTwoDiagonalCartan ℚ) (M := Sl2Std ℚ 1)).mp inferInstance

/-- **Infinite-dimensional sharpness witness on `sl₂(ℚ)`**: the irreducible highest weight module
`L(-1)` for `sl₂(ℚ)` (with non-dominant weight `-1`) is infinite-dimensional and therefore admits a
root vector acting injectively on `L(-1)`. -/
theorem slTwo_neg_one_not_finiteDimensional_and_exists_rootSpace_injective :
    ¬ FiniteDimensional ℚ
        (irreducibleQuotient (slTwoPositiveBase ℚ) (slTwoWeight (-1 : ℚ))) ∧
      ∃ (α : (slTwoDiagonalCartan ℚ).root) (x : SpecialLinear.sl (Fin 2) ℚ),
        x ∈ rootSpace (slTwoDiagonalCartan ℚ) (α : slTwoDiagonalCartan ℚ → ℚ) ∧
        Function.Injective
          (toEnd ℚ (SpecialLinear.sl (Fin 2) ℚ)
            (irreducibleQuotient (slTwoPositiveBase ℚ) (slTwoWeight (-1 : ℚ))) x) := by
  have hnotdom : ¬ IsDominantIntegral (slTwoPositiveBase ℚ) (slTwoWeight (-1 : ℚ)) := by
    intro hdom
    have hmem : slTwoRootIndex ℚ ∈ (slTwoPositiveBase ℚ).support := by
      have _ : Nonempty (slTwoDiagonalCartan ℚ).root := ⟨slTwoRootIndex ℚ⟩
      obtain ⟨j, hj⟩ := (slTwoPositiveBase ℚ).support_nonempty
      have hjpos : j ∈ posRootsFinset (IsKilling.rootSystem (slTwoDiagonalCartan ℚ))
          (slTwoPositiveBase ℚ) :=
        (mem_posRootsFinset _ _ _).mpr (support_subset_posRoots _ _ hj)
      rw [posRootsFinset_slTwoPositiveBase, Finset.mem_singleton] at hjpos
      exact hjpos ▸ hj
    obtain ⟨n, hn⟩ := isDominantIntegral_iff.mp hdom (slTwoRootIndex ℚ) hmem
    rw [IsKilling.rootSystem_coroot_apply, coe_slTwoRootIndex, coroot_slTwoRoot,
      slTwoWeight_slTwoCartanGenerator] at hn
    have : ((n : ℚ) + 1) = 0 := by linarith
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    linarith
  have hinf : ¬ FiniteDimensional ℚ
      (irreducibleQuotient (slTwoPositiveBase ℚ) (slTwoWeight (-1 : ℚ))) := by
    rw [finiteDimensional_iff_isDominantIntegral_of_isHighestWeightVector
      (isHighestWeightVector_irreducibleQuotientGenerator (slTwoPositiveBase ℚ)
        (slTwoWeight (-1 : ℚ)))]
    exact hnotdom
  exact ⟨hinf, exists_rootSpace_injective_of_not_finiteDimensional hinf⟩

end Witnesses

end LieModule
