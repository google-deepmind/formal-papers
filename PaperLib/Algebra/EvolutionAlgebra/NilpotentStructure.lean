module

public import PaperLib.Algebra.EvolutionAlgebra.NilpotentComplete

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Nilpotent Complete Evolution Algebras

Structural classification of finite-dimensional nilpotent complete evolution algebras over an
algebraically closed field `K`:

1. **Superdiagonal nonvanishing
   (`EvolutionAlgebra.superdiag_ne_zero_of_isNilpotent_of_isComplete`)**:
   In any strictly upper-triangular natural basis of a finite-dimensional nilpotent complete
   evolution algebra over an algebraically closed field, adjacent nonzero-square basis vectors have
   nonzero transition coefficients.
2. **Nilpotent classification
   (`EvolutionAlgebra.exists_iso_zero_or_nilMax_of_isNilpotent_of_isComplete`)**:
   Every `n`-dimensional nilpotent complete evolution algebra over an algebraically closed field `K`
   is isomorphic either to the `n`-dimensional zero evolution algebra `OfMatrix 0` or to
   `OfMatrix ω × OfMatrix 0`, where `ω` is `s × s` (`2 ≤ s ≤ n`) and `OfMatrix ω` is nilpotent of
   maximal index `2 ^ (s - 1) + 1`.

## Main declarations

- `EvolutionAlgebra.superdiag_ne_zero_of_isNilpotent_of_isComplete`
- `EvolutionAlgebra.exists_iso_zero_or_nilMax_of_isNilpotent_of_isComplete`

## Source correspondence

- Camacho, L. M., Khudoyberdiyev, A. Kh., and Omirov, B. A., *On the property of subalgebras
  of evolution algebras*, Algebr. Represent. Theory 22 (2019), no. 2, 281–296 (Theorem 4.2).
- García-Martínez, X. and Pérez-Rodríguez, A., *A note on complete evolution algebras* (2025).
- Extends `PaperLib.Algebra.EvolutionAlgebra.NilpotentComplete`.
-/

@[expose] public section

universe u v w
open scoped NonUnitalAlgEquiv

namespace EvolutionAlgebra

section NilpotentComplete

private noncomputable def shiftVecAux {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (m : ℕ) (α : ℕ → ℕ → K) (y : ℕ → NonAssocAlgebra.annihilator K E) :
    ℕ → NonAssocAlgebra.annihilator K E :=
  (measure (fun k : ℕ ↦ m - k)).wf.fix fun k ih ↦
    match k with
    | 0 => 0
    | r + 1 =>
      if hr : r + 1 < m then
        (α r (r + 1))⁻¹ •
          (y r - ∑ ⟨t, ht⟩ ∈ (Finset.Ico (r + 2) m).attach,
            α r t • ih t (Nat.sub_lt_sub_left hr
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.mem_Ico.mp ht).1)))
      else 0

private lemma shiftVecAux_spec {K E : Type*} [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (m : ℕ) (α : ℕ → ℕ → K) (y : ℕ → NonAssocAlgebra.annihilator K E)
    (hα : ∀ r : ℕ, r + 1 < m → α r (r + 1) ≠ 0) {r : ℕ} (hr : r + 1 < m) :
    ∑ t ∈ Finset.Ico (r + 1) m, α r t • shiftVecAux m α y t = y r := by
  have hsplit : Finset.Ico (r + 1) m = insert (r + 1) (Finset.Ico (r + 2) m) := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hunfold : shiftVecAux m α y (r + 1) =
      (α r (r + 1))⁻¹ •
        (y r - ∑ t ∈ Finset.Ico (r + 2) m, α r t • shiftVecAux m α y t) := by
    rw [shiftVecAux, WellFounded.fix_eq]
    simp only [hr, ↓reduceDIte]
    congr 2
    exact Finset.sum_attach (Finset.Ico (r + 2) m) (fun t ↦ α r t • shiftVecAux m α y t)
  rw [hunfold, smul_smul, mul_inv_cancel₀ (hα r hr), one_smul, sub_add_cancel]

private noncomputable def annihilatorBasisWithFirst {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] {w₀ : E} (hw₀_mem : w₀ ∈ NonAssocAlgebra.annihilator K E)
    (hw₀_ne : w₀ ≠ 0) :
    Σ d : ℕ, {w : Module.Basis (Fin (1 + d)) K (NonAssocAlgebra.annihilator K E) //
      (w 0 : E) = w₀} := by
  classical
  let A := NonAssocAlgebra.annihilator K E
  let v₀ : A := ⟨w₀, hw₀_mem⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ hw₀_ne (congrArg Subtype.val h)
  let L : Submodule K A := Submodule.span K {v₀}
  have hex : ∃ Q : Submodule K A, IsCompl L Q := Submodule.exists_isCompl L
  let Q := Classical.choose hex
  have hcompl : IsCompl L Q := Classical.choose_spec hex
  let eL : K ≃ₗ[K] L := LinearEquiv.toSpanNonzeroSingleton K A v₀ hv₀
  let bL : Module.Basis (Fin 1) K L :=
    (Pi.basisFun K (Fin 1)).map ((LinearEquiv.funUnique (Fin 1) K K).trans eL)
  let d := Module.finrank K Q
  let bQ : Module.Basis (Fin d) K Q := Module.finBasis K Q
  let w : Module.Basis (Fin (1 + d)) K A :=
    ((bL.prod bQ).map (Submodule.prodEquivOfIsCompl L Q hcompl)).reindex finSumFinEquiv
  refine ⟨d, ⟨w, ?_⟩⟩
  have hsymm0 : (finSumFinEquiv (m := 1) (n := d)).symm
      ⟨0, Nat.add_pos_left Nat.zero_lt_one d⟩ = Sum.inl 0 := by
    apply finSumFinEquiv.injective
    simp [Fin.ext_iff]
  have hcop := DFunLike.congr_fun (Submodule.coe_prodEquivOfIsCompl L Q hcompl)
    (LinearMap.inl K L Q (eL (LinearEquiv.funUnique (Fin 1) K K (Pi.basisFun K (Fin 1) 0))))
  have h0eq : (0 : Fin (1 + d)) = ⟨0, Nat.add_pos_left Nat.zero_lt_one d⟩ := Fin.ext rfl
  simp only [w, h0eq, Module.Basis.reindex_apply, hsymm0, Module.Basis.map_apply,
    Module.Basis.prod_apply]
  have h1 : (LinearEquiv.funUnique (Fin 1) K K) (Pi.basisFun K (Fin 1) 0) = (1 : K) := by simp
  refine Eq.trans (congrArg Subtype.val hcop) ?_
  rw [h1, LinearEquiv.toSpanNonzeroSingleton_apply]
  simp [v₀]

private noncomputable def upperElimCoeff {K : Type*} [Field K]
    (m r : ℕ) (α : ℕ → ℕ → K) : ℕ → K :=
  Nat.lt_wfRel.wf.fix fun k ih ↦
    if k = 0 then 1
    else if r + k + 1 < m then
      - (α (r + k) (r + k + 1))⁻¹ *
        ∑ s ∈ (Finset.range k).attach,
          ih s.val (Finset.mem_range.mp s.property) * α (r + s.val) (r + k + 1)
    else 0

private lemma upperElimCoeff_zero {K : Type*} [Field K] (m r : ℕ) (α : ℕ → ℕ → K) :
    upperElimCoeff m r α 0 = 1 := by
  rw [upperElimCoeff, WellFounded.fix_eq]
  simp

private lemma upperElimCoeff_succ {K : Type*} [Field K] (m r : ℕ) (α : ℕ → ℕ → K)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : r + k + 1 < m) :
    upperElimCoeff m r α k =
      - (α (r + k) (r + k + 1))⁻¹ *
        ∑ s ∈ Finset.range k, upperElimCoeff m r α s * α (r + s) (r + k + 1) := by
  rw [upperElimCoeff, WellFounded.fix_eq]
  have hne : k ≠ 0 := by omega
  simp only [hne, ↓reduceIte, hk]
  congr 1
  exact Finset.sum_attach (Finset.range k) (fun s ↦ upperElimCoeff m r α s * α (r + s) (r + k + 1))

private lemma span_image_subset_not_set {ι K E : Type*} [Field K] [NonUnitalNonAssocSemiring E]
    [Module K E] (b : Module.Basis ι K E) (S : Finset ι) {z : E}
    (hz : z ∈ Submodule.span K ((fun i : ι ↦ b i * b i) '' {i : ι | i ∉ S})) :
    ∃ (s : Finset {i : ι // b i * b i ≠ 0}) (coeff : {i : ι // b i * b i ≠ 0} → K),
      (∀ j ∈ s, j.val ∉ S) ∧ z = ∑ j ∈ s, coeff j • (b j.val * b j.val) := by
  classical
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hiS, hiw⟩ := hw
    rw [← hiw]
    by_cases h0 : b i * b i = 0
    · exact ⟨∅, fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [h0]⟩
    · refine ⟨{⟨i, h0⟩}, fun _ ↦ 1, fun j hj ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hj
      subst hj
      exact hiS
  | zero =>
    exact ⟨∅, fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨s₁, c₁, hs₁, rfl⟩ := ihx
    obtain ⟨s₂, c₂, hs₂, rfl⟩ := ihy
    refine ⟨s₁ ∪ s₂, fun j ↦ (if j ∈ s₁ then c₁ j else 0) + (if j ∈ s₂ then c₂ j else 0),
      fun j hj ↦ (Finset.mem_union.mp hj).elim (hs₁ j) (hs₂ j), ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left fun j _ hnj ↦ by simp [hnj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    · rw [← Finset.sum_subset Finset.subset_union_right fun j _ hnj ↦ by simp [hnj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  | smul r x _ ihx =>
    obtain ⟨s, c, hs, rfl⟩ := ihx
    exact ⟨s, fun j ↦ r * c j, hs, by rw [Finset.smul_sum]; simp_rw [smul_smul]⟩

private theorem not_sum_mul_self_mem_annihilator {ι K E : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hcomp : IsComplete K E) (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) (S : Finset ι) (hcard : 2 ≤ S.card) (coeff : ι → K)
    (hcoeff : ∀ i ∈ S, coeff i ≠ 0) (hsq : ∀ i ∈ S, b i * b i ≠ 0) :
    (∑ i ∈ S, coeff i • (b i * b i)) ∉ NonAssocAlgebra.annihilator K E := by
  classical
  intro hv
  have hsqrt : ∀ i : ι, ∃ d : K, d ^ 2 = coeff i :=
    fun i ↦ IsAlgClosed.exists_pow_nat_eq (coeff i) (by decide : 0 < 2)
  choose d hd using hsqrt
  let u : E := ∑ i ∈ S, d i • b i
  let v : E := ∑ i ∈ S, coeff i • (b i * b i)
  have huv : u * u = v := by
    calc u * u
        = ∑ i ∈ S, (d i • b i) * (∑ j ∈ S, d j • b j) := Finset.sum_mul _ _ _
      _ = v := by
        refine Finset.sum_congr rfl fun i hiS ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hd i]
        · intro j _ hji
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, hb i j hji.symm, smul_zero]
        · intro hni; exact (hni hiS).elim
  have hv_ann := NonAssocAlgebra.mem_annihilator_iff.mp hv
  have huv_ann : u * v = 0 := (hv_ann u).2
  have hvu_ann : v * u = 0 := (hv_ann u).1
  have hvv_ann : v * v = 0 := (hv_ann v).1
  have hmul_span : ∀ x y : E, x ∈ Submodule.span K ({u, v} : Set E) →
      y ∈ Submodule.span K ({u, v} : Set E) → x * y ∈ Submodule.span K ({v} : Set E) := by
    intro x y hx hy
    obtain ⟨a₁, c₁, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨a₂, c₂, rfl⟩ := Submodule.mem_span_pair.mp hy
    have hprod : (a₁ • u + c₁ • v) * (a₂ • u + c₂ • v) = (a₁ * a₂) • v := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, huv,
        smul_mul_assoc, mul_smul_comm, huv_ann, smul_zero,
        smul_mul_assoc, mul_smul_comm, hvu_ann, smul_zero,
        smul_mul_assoc, mul_smul_comm, hvv_ann, smul_zero]
      simp
    rw [hprod]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hmul : ∀ x y : E, x ∈ Submodule.span K ({u, v} : Set E) →
      y ∈ Submodule.span K ({u, v} : Set E) → x * y ∈ Submodule.span K ({u, v} : Set E) :=
    fun x y hx hy ↦ Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem u rfl))
      (hmul_span x y hx hy)
  let SubAlg : NonUnitalSubalgebra K E :=
    (Submodule.span K ({u, v} : Set E)).toNonUnitalSubalgebra hmul
  obtain ⟨U, bS, _, T, c, f, hc, _, hcompat⟩ := hcomp.exists_naturalBasis_extension SubAlg
  let W : Submodule K E := Submodule.span K ({v} : Set E) ⊔
    Submodule.span K ((fun i : ι ↦ b i * b i) '' {i : ι | i ∉ S})
  have hli := hcomp.linearIndependent_mul_self_of_ne_zero b hb
  let fS : {i : ι // i ∈ S} → {i : ι // b i * b i ≠ 0} := fun i ↦ ⟨i.val, hsq i.val i.property⟩
  have hfS : Function.Injective fS := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  let S' : Finset {i : ι // b i * b i ≠ 0} := S.attach.map ⟨fS, hfS⟩
  have hu_repr : ∀ i : ι, b.repr u i = if i ∈ S then d i else 0 := fun i ↦ by
    change FunLike.evalAddMonoidHom (ι →₀ K) i (b.repr (∑ k ∈ S, d k • b k)) = _
    rw [map_sum, map_sum]
    simp only [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul,
      b.repr_self]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        rw [Finsupp.single_eq_of_ne hki.symm, mul_zero]
      · intro hni
        exact (hni hi).elim
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ i := fun h ↦ hi (h ▸ hk)
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  have hct_mem : ∀ t : T, c t * c t ∈ W := by
    intro t
    by_cases ht : ∃ x : U, f x = t
    · obtain ⟨x, rfl⟩ := ht
      rw [← hcompat x]
      exact Submodule.mem_sup_left (hmul_span _ _ (bS x).property (bS x).property)
    · push Not at ht
      let uS : SubAlg := ⟨u, Submodule.subset_span (Set.mem_insert u {v})⟩
      have hu_sum : u = ∑ x ∈ support bS uS, bS.repr uS x • c (f x) := by
        have h := congrArg Subtype.val (sum_support_smul_basis bS uS).symm
        simpa [uS, hcompat] using h
      have huct : u * c t = 0 := by
        rw [hu_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [smul_mul_assoc, hc (f x) t (ht x), smul_zero]
      have huct_b : u * c t =
          ∑ j ∈ S', (d j.val * b.repr (c t) j.val) • (b j.val * b j.val) := by
        rw [hb.mul_eq_sum_repr]
        have hsub : (b.repr u).support ⊆ S := by
          intro i hi
          rw [Finsupp.mem_support_iff, hu_repr] at hi
          by_contra hni
          simp [hni] at hi
        have hsumS : (∑ i ∈ (b.repr u).support, (b.repr u i * b.repr (c t) i) • (b i * b i)) =
            ∑ i ∈ S, (d i * b.repr (c t) i) • (b i * b i) := by
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [hu_repr i, hi]
          · intro i _ hni
            rw [Finsupp.notMem_support_iff.mp hni, zero_mul, zero_smul]
        rw [hsumS, Finset.sum_map, ← Finset.sum_attach S]
        rfl
      have hS_sum : ∑ j ∈ S', (d j.val * b.repr (c t) j.val) • (b j.val * b j.val) = 0 :=
        huct_b.symm.trans huct
      have hct_zero : ∀ i ∈ S, b.repr (c t) i = 0 := by
        intro i hi
        have hi' : (⟨i, hsq i hi⟩ : {k : ι // b k * b k ≠ 0}) ∈ S' :=
          Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_attach S ⟨i, hi⟩, rfl⟩
        have hmul0 := linearIndependent_iff'.mp hli S' (fun j ↦ d j.val * b.repr (c t) j.val)
          hS_sum ⟨i, hsq i hi⟩ hi'
        have hd0 : d i ≠ 0 := fun h ↦ hcoeff i hi (by simpa [h] using (hd i).symm)
        exact (mul_eq_zero.mp hmul0).resolve_left hd0
      refine Submodule.mem_sup_right ?_
      rw [hb.mul_eq_sum_repr]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hi0 : b.repr (c t) i ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact ⟨i, fun h ↦ hi0 (hct_zero i h), rfl⟩
  have hsq_le : NonAssocAlgebra.squareSubmodule K E ≤ W := by
    rw [squareSubmodule_eq_span_mul_self c hc, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact hct_mem t
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hbi₁_mem : b i₁ * b i₁ ∈ W :=
    hsq_le (NonAssocAlgebra.mul_mem_squareSubmodule (b i₁) (b i₁))
  obtain ⟨z₁, hz₁, z₂, hz₂, hsum_eq⟩ := Submodule.mem_sup.mp hbi₁_mem
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
  obtain ⟨s, coeff', hs, rfl⟩ := span_image_subset_not_set b S hz₂
  let j₁ : {i : ι // b i * b i ≠ 0} := ⟨i₁, hsq i₁ hi₁⟩
  let j₂ : {i : ι // b i * b i ≠ 0} := ⟨i₂, hsq i₂ hi₂⟩
  have hj₁₂ : j₁ ≠ j₂ := Subtype.coe_ne_coe.mp hne
  let sAll : Finset {i : ι // b i * b i ≠ 0} := s ∪ S'
  let cAll : {i : ι // b i * b i ≠ 0} → K := fun j ↦
    (if j = j₁ then 1 else 0) - lam * (if j.val ∈ S then coeff j.val else 0) -
      (if j ∈ s then coeff' j else 0)
  have hj₁_mem : j₁ ∈ sAll :=
    Finset.mem_union_right s (Finset.mem_map.mpr ⟨⟨i₁, hi₁⟩, Finset.mem_attach S _, rfl⟩)
  have hj₂_mem : j₂ ∈ sAll :=
    Finset.mem_union_right s (Finset.mem_map.mpr ⟨⟨i₂, hi₂⟩, Finset.mem_attach S _, rfl⟩)
  have hzero_comb : ∑ j ∈ sAll, cAll j • (b j.val * b j.val) = 0 := by
    have hsplit : ∑ j ∈ sAll, cAll j • (b j.val * b j.val) =
        (∑ j ∈ sAll, (if j = j₁ then (1 : K) else 0) • (b j.val * b j.val)) -
        (∑ j ∈ sAll, (lam * (if j.val ∈ S then coeff j.val else 0)) • (b j.val * b j.val)) -
        (∑ j ∈ sAll, (if j ∈ s then coeff' j else 0) • (b j.val * b j.val)) := by
      simp_rw [cAll, sub_smul, Finset.sum_sub_distrib]
    have hterm1 : (∑ j ∈ sAll, (if j = j₁ then (1 : K) else 0) • (b j.val * b j.val)) =
        b i₁ * b i₁ := by
      rw [Finset.sum_eq_single j₁]
      · simp [j₁]
      · intro j _ hjj₁; simp [hjj₁]
      · intro hnj₁; exact (hnj₁ hj₁_mem).elim
    have hterm2 : (∑ j ∈ sAll, (lam * (if j.val ∈ S then coeff j.val else 0)) •
        (b j.val * b j.val)) =
        lam • v := by
      have hsub2 :
          (∑ j ∈ sAll, (lam * (if j.val ∈ S then coeff j.val else 0)) • (b j.val * b j.val)) =
          ∑ j ∈ S', (lam * (if j.val ∈ S then coeff j.val else 0)) • (b j.val * b j.val) := by
        refine (Finset.sum_subset Finset.subset_union_right fun j _ hnj ↦ ?_).symm
        have hns : j.val ∉ S := fun hjS ↦
          hnj (Finset.mem_map.mpr ⟨⟨j.val, hjS⟩, Finset.mem_attach S _, Subtype.ext rfl⟩)
        simp [hns]
      rw [hsub2]
      have hv_eq : v = ∑ j ∈ S', coeff j.val • (b j.val * b j.val) := by
        rw [Finset.sum_map]
        simpa [fS] using (Finset.sum_attach S fun i ↦ coeff i • (b i * b i)).symm
      rw [hv_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨⟨i, hiS⟩, _, rfl⟩ := Finset.mem_map.mp hj
      simp [fS, hiS, smul_smul]
    have hterm3 : (∑ j ∈ sAll, (if j ∈ s then coeff' j else 0) • (b j.val * b j.val)) =
        ∑ j ∈ s, coeff' j • (b j.val * b j.val) := by
      rw [← Finset.sum_subset Finset.subset_union_left fun j _ hnj ↦ by simp [hnj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    rw [hsplit, hterm1, hterm2, hterm3, ← hsum_eq, sub_sub, add_comm (lam • v), sub_self]
  have hj₁_ns : j₁ ∉ s := fun h ↦ hs j₁ h hi₁
  have hj₂_ns : j₂ ∉ s := fun h ↦ hs j₂ h hi₂
  have hcoef₁ := linearIndependent_iff'.mp hli sAll cAll hzero_comb j₁ hj₁_mem
  have hcoef₂ := linearIndependent_iff'.mp hli sAll cAll hzero_comb j₂ hj₂_mem
  simp only [cAll, ↓reduceIte, hj₁_ns, hj₂_ns, hj₁₂.symm, j₁, j₂, hi₁, hi₂, sub_zero,
    zero_sub, neg_eq_zero, mul_eq_zero] at hcoef₁ hcoef₂
  rcases hcoef₂ with hlam | hci₂
  · rw [hlam, zero_mul, sub_zero] at hcoef₁
    exact one_ne_zero hcoef₁
  · exact hcoeff i₂ hi₂ hci₂

/-- For any complete evolution algebra `E` over an algebraically closed field `K` with a natural
basis `b₀ : Module.Basis (Fin n) K E` whose structure matrix is strictly upper-triangular,
adjacent nonzero-square basis vectors have nonzero transition coefficients. -/
theorem superdiag_ne_zero_of_isNilpotent_of_isComplete {K E : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hcomp : IsComplete K E) {n : ℕ} (b₀ : Module.Basis (Fin n) K E)
    [DecidablePred fun i : Fin n ↦ b₀ i * b₀ i ≠ 0]
    (hb₀ : IsNaturalBasis b₀) (hupper : ∀ i j : Fin n, structureMatrix b₀ i j ≠ 0 → i < j)
    {r : ℕ} (hr : r + 1 < (Finset.univ.filter (fun i : Fin n ↦ b₀ i * b₀ i ≠ 0)).card) :
    let sI := Finset.univ.filter (fun i : Fin n ↦ b₀ i * b₀ i ≠ 0)
    let ord := sI.orderEmbOfFin rfl
    structureMatrix b₀
      (ord ⟨r, show r < (Finset.univ.filter (fun i : Fin n ↦ b₀ i * b₀ i ≠ 0)).card by omega⟩)
      (ord ⟨r + 1, hr⟩) ≠ 0 := by
  dsimp only
  classical
  set sI := Finset.univ.filter (fun i : Fin n ↦ b₀ i * b₀ i ≠ 0)
  set m := sI.card
  let ord := sI.orderEmbOfFin rfl
  let α : ℕ → ℕ → K := fun t q ↦
    if ht : t < m then
      if hq : q < m then structureMatrix b₀ (ord ⟨t, ht⟩) (ord ⟨q, hq⟩) else 0
    else 0
  have hα_upper : ∀ t q : ℕ, q ≤ t → α t q = 0 := by
    intro t q hqt
    dsimp only [α]
    split_ifs with ht hq
    · by_contra hne
      have hlt : ord ⟨t, ht⟩ < ord ⟨q, hq⟩ := hupper _ _ hne
      have hlt' : (⟨t, ht⟩ : Fin m) < ⟨q, hq⟩ := ord.lt_iff_lt.mp hlt
      have hlt'' : t < q := Fin.lt_def.mp hlt'
      omega
    · rfl
    · rfl
  let sZ := Finset.univ.filter (fun j : Fin n ↦ b₀ j * b₀ j = 0)
  let y : ℕ → E := fun t ↦
    if ht : t < m then ∑ j ∈ sZ, structureMatrix b₀ (ord ⟨t, ht⟩) j • b₀ j else 0
  have hy_ann : ∀ t : ℕ, y t ∈ NonAssocAlgebra.annihilator K E := by
    intro t
    dsimp only [y]
    split_ifs with ht
    · rw [annihilator_eq_span_mul_self_eq_zero hcomp b₀ hb₀]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
    · exact Submodule.zero_mem _
  have hmul_expand : ∀ t : ℕ, (ht : t < m) →
      b₀ (ord ⟨t, ht⟩) * b₀ (ord ⟨t, ht⟩) =
        (∑ q ∈ Finset.Ico (t + 1) m,
          α t q • (if hq : q < m then b₀ (ord ⟨q, hq⟩) else 0)) + y t := by
    intro t ht
    rw [mul_self_eq_sum_structureMatrix b₀ (ord ⟨t, ht⟩)]
    have hpart : (∑ j : Fin n, structureMatrix b₀ (ord ⟨t, ht⟩) j • b₀ j) =
        (∑ j ∈ sI, structureMatrix b₀ (ord ⟨t, ht⟩) j • b₀ j) +
        ∑ j ∈ sZ, structureMatrix b₀ (ord ⟨t, ht⟩) j • b₀ j := by
      have hsZ_eq : sZ = Finset.univ.filter (fun j : Fin n ↦ ¬ (b₀ j * b₀ j ≠ 0)) := by
        ext j; simp [sZ]
      rw [hsZ_eq]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ b₀ j * b₀ j ≠ 0) _).symm
    have hyt : y t = ∑ j ∈ sZ, structureMatrix b₀ (ord ⟨t, ht⟩) j • b₀ j := by
      simp only [y, dite_eq_left ht]
    rw [hpart, hyt]
    congr 1
    have hsum_sI : (∑ j ∈ sI, structureMatrix b₀ (ord ⟨t, ht⟩) j • b₀ j) =
        ∑ q : Fin m, structureMatrix b₀ (ord ⟨t, ht⟩) (ord q) • b₀ (ord q) :=
      (Finset.sum_bij (fun (q : Fin m) _ ↦ ord q)
        (fun q _ ↦ Finset.orderEmbOfFin_mem sI rfl q)
        (fun q₁ _ q₂ _ h ↦ ord.injective h)
        (fun j hj ↦ by
          have hj_rng : j ∈ Set.range ord := by
            rw [Finset.range_orderEmbOfFin sI rfl]
            exact hj
          obtain ⟨q, rfl⟩ := hj_rng
          exact ⟨q, Finset.mem_univ q, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hsum_sI]
    have hfin_eq : (∑ q : Fin m, structureMatrix b₀ (ord ⟨t, ht⟩) (ord q) • b₀ (ord q)) =
        ∑ q ∈ Finset.range m, if hq : q < m then α t q • b₀ (ord ⟨q, hq⟩) else 0 := by
      symm
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqm : q < m := Finset.mem_range.mp hq
      simp [hqm, α, ht]
    rw [hfin_eq]
    have hsub : Finset.Ico (t + 1) m ⊆ Finset.range m := by
      intro q hq
      rw [Finset.mem_Ico] at hq
      exact Finset.mem_range.mpr hq.2
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqm : q < m := (Finset.mem_Ico.mp hq).2
      simp [hqm]
    · intro q hq hnq
      have hqm : q < m := Finset.mem_range.mp hq
      rw [Finset.mem_Ico, not_and_or] at hnq
      have hqt : q ≤ t := by omega
      simp [hqm, hα_upper t q hqt]
  have hmain : ∀ d : ℕ, ∀ r₀ : ℕ, m - r₀ = d → (hr₀ : r₀ + 1 < m) → α r₀ (r₀ + 1) ≠ 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r₀ hdr hr₀ hzero
      let c := upperElimCoeff m r₀ α
      have hcol_zero : ∀ q ∈ Finset.Ico (r₀ + 2) m,
          ∑ s ∈ Finset.range (m - r₀), c s * α (r₀ + s) q = 0 := by
        intro q hq
        rw [Finset.mem_Ico] at hq
        obtain ⟨k, hk_ge, hqk⟩ : ∃ k : ℕ, 1 ≤ k ∧ q = r₀ + k + 1 := ⟨q - r₀ - 1, by omega, by omega⟩
        subst hqk
        have hkm : k + 1 ≤ m - r₀ := by omega
        have hsub : Finset.range (k + 1) ⊆ Finset.range (m - r₀) :=
          Finset.range_mono hkm
        rw [← Finset.sum_subset hsub (fun s hs hns ↦ ?_)]
        · dsimp only [c]
          rw [Finset.sum_range_succ, upperElimCoeff_succ m r₀ α hk_ge hq.2]
          have hdiag : α (r₀ + k) (r₀ + k + 1) ≠ 0 :=
            ih (m - (r₀ + k)) (by omega) (r₀ + k) rfl hq.2
          simp only [neg_mul]
          rw [mul_right_comm, inv_mul_cancel₀ hdiag, one_mul, add_neg_cancel]
        · rw [Finset.mem_range] at hns
          rw [hα_upper (r₀ + s) (r₀ + k + 1) (by omega), mul_zero]
      let v : E := ∑ s ∈ Finset.range (m - r₀),
        c s • (if hrs : r₀ + s < m then b₀ (ord ⟨r₀ + s, hrs⟩) * b₀ (ord ⟨r₀ + s, hrs⟩) else 0)
      have hv_ann : v ∈ NonAssocAlgebra.annihilator K E := by
        have hv_eq : v = (∑ q ∈ Finset.Ico (r₀ + 2) m,
            (∑ s ∈ Finset.range (m - r₀), c s * α (r₀ + s) q) •
              (if hq : q < m then b₀ (ord ⟨q, hq⟩) else 0)) +
            ∑ s ∈ Finset.range (m - r₀), c s • y (r₀ + s) := by
          have hterm : ∀ s ∈ Finset.range (m - r₀),
              c s • (if hrs : r₀ + s < m then
                b₀ (ord ⟨r₀ + s, hrs⟩) * b₀ (ord ⟨r₀ + s, hrs⟩) else 0) =
                (∑ q ∈ Finset.Ico (r₀ + 2) m,
                  (c s * α (r₀ + s) q) • (if hq : q < m then b₀ (ord ⟨q, hq⟩) else 0)) +
                c s • y (r₀ + s) := by
            intro s hs
            have hrs : r₀ + s < m := by rw [Finset.mem_range] at hs; omega
            simp only [dite_eq_left hrs]
            rw [hmul_expand (r₀ + s) hrs, smul_add]
            congr 1
            rw [Finset.smul_sum]
            simp_rw [smul_smul]
            rcases eq_or_ne s 0 with rfl | hs0
            · have hsplit_ico : Finset.Ico (r₀ + 1) m =
                  insert (r₀ + 1) (Finset.Ico (r₀ + 2) m) := by
                ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [add_zero, hsplit_ico, Finset.sum_insert (by simp), hzero, mul_zero, zero_smul,
                zero_add]
            · have hsub_ico : Finset.Ico (r₀ + s + 1) m ⊆ Finset.Ico (r₀ + 2) m := by
                intro q hq
                simp only [Finset.mem_Ico] at hq ⊢
                omega
              refine Finset.sum_subset hsub_ico fun q hq hnq ↦ ?_
              simp only [Finset.mem_Ico] at hq hnq
              have hqs : q ≤ r₀ + s := by omega
              rw [hα_upper (r₀ + s) q hqs, mul_zero, zero_smul]
          calc v
              = ∑ s ∈ Finset.range (m - r₀),
                  ((∑ q ∈ Finset.Ico (r₀ + 2) m,
                    (c s * α (r₀ + s) q) • (if hq : q < m then b₀ (ord ⟨q, hq⟩) else 0)) +
                  c s • y (r₀ + s)) := Finset.sum_congr rfl hterm
            _ = (∑ s ∈ Finset.range (m - r₀),
                  ∑ q ∈ Finset.Ico (r₀ + 2) m,
                    (c s * α (r₀ + s) q) • (if hq : q < m then b₀ (ord ⟨q, hq⟩) else 0)) +
                  ∑ s ∈ Finset.range (m - r₀), c s • y (r₀ + s) := Finset.sum_add_distrib
            _ = _ := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              rw [Finset.sum_smul]
        rw [hv_eq]
        have hfirst0 : (∑ q ∈ Finset.Ico (r₀ + 2) m,
            (∑ s ∈ Finset.range (m - r₀), c s * α (r₀ + s) q) •
              (if hq : q < m then b₀ (ord ⟨q, hq⟩) else 0)) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by rw [hcol_zero q hq, zero_smul]
        rw [hfirst0, zero_add]
        exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hy_ann (r₀ + s))
      let T_nz := (Finset.range (m - r₀)).filter (fun s ↦ c s ≠ 0)
      have h0_mem : 0 ∈ T_nz :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          dsimp only [c]
          rw [upperElimCoeff_zero]
          exact one_ne_zero⟩
      by_cases hcard2 : 2 ≤ T_nz.card
      · let fT : {s : ℕ // s ∈ T_nz} → Fin n := fun s ↦
          ord ⟨r₀ + s.val, by
            have hmem := Finset.mem_range.mp (Finset.mem_filter.mp s.property).1
            omega⟩
        have hfT : Function.Injective fT := fun s₁ s₂ hs ↦ Subtype.ext (by
          have := Fin.mk.inj (ord.injective hs)
          omega)
        let S : Finset (Fin n) := T_nz.attach.map ⟨fT, hfT⟩
        have hS_card : 2 ≤ S.card := by
          rw [Finset.card_map, Finset.card_attach]
          exact hcard2
        let coeff : Fin n → K := fun j ↦ ∑ s ∈ T_nz.attach, if fT s = j then c s.val else 0
        have hcoeff_val : ∀ s : {s : ℕ // s ∈ T_nz}, coeff (fT s) = c s.val := fun s ↦ by
          dsimp only [coeff]
          rw [Finset.sum_eq_single s]
          · simp
          · intro s' _ hs'
            have hne : fT s' ≠ fT s := fun h ↦ hs' (hfT h)
            simp [hne]
          · intro hni
            exact (hni (Finset.mem_attach T_nz s)).elim
        have hcoeff_ne : ∀ j ∈ S, coeff j ≠ 0 := by
          intro j hj
          dsimp only [S] at hj
          obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj
          change coeff (fT s) ≠ 0
          rw [hcoeff_val s]
          exact (Finset.mem_filter.mp s.property).2
        have hsq_ne : ∀ j ∈ S, b₀ j * b₀ j ≠ 0 := by
          intro j hj
          dsimp only [S] at hj
          obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj
          exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sI rfl _)).2
        have hsum_v : ∑ j ∈ S, coeff j • (b₀ j * b₀ j) = v := by
          dsimp only [S]
          rw [Finset.sum_map]
          have h1 : (∑ s ∈ T_nz.attach,
              coeff (fT s) • (b₀ (fT s) * b₀ (fT s))) =
              ∑ s ∈ T_nz.attach, c s.val • (b₀ (fT s) * b₀ (fT s)) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hcoeff_val s]
          change (∑ s ∈ T_nz.attach, coeff (fT s) • (b₀ (fT s) * b₀ (fT s))) = v
          rw [h1]
          have h2 : (∑ s ∈ T_nz.attach, c s.val • (b₀ (fT s) * b₀ (fT s))) =
              ∑ s ∈ T_nz, c s • (if hrs : r₀ + s < m then
                b₀ (ord ⟨r₀ + s, hrs⟩) * b₀ (ord ⟨r₀ + s, hrs⟩) else 0) := by
            refine Finset.sum_bij (fun s _ ↦ s.val) (fun s _ ↦ s.property)
              (fun a _ b _ h ↦ Subtype.ext h) (fun s hs ↦ ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
              (fun s _ ↦ ?_)
            have hrs : r₀ + s.val < m := by
              have := Finset.mem_range.mp (Finset.mem_filter.mp s.property).1
              omega
            simp [fT, dite_eq_left hrs]
          rw [h2]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hns ↦ ?_
          have hcs : c s = 0 := by
            by_contra hne
            exact hns (Finset.mem_filter.mpr ⟨hs, hne⟩)
          rw [hcs, zero_smul]
        exact not_sum_mul_self_mem_annihilator hcomp b₀ hb₀ S hS_card coeff hcoeff_ne hsq_ne
          (hsum_v ▸ hv_ann)
      · have hv_single : v = b₀ (ord ⟨r₀, by omega⟩) * b₀ (ord ⟨r₀, by omega⟩) := by
          have hsub0 : {0} ⊆ Finset.range (m - r₀) :=
            Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))
          have hr₀m : r₀ < m := by omega
          dsimp only [v]
          rw [← Finset.sum_subset hsub0]
          · simp [c, upperElimCoeff_zero, hr₀m]
          · intro s hs hns
            rw [Finset.mem_singleton] at hns
            have hcs : c s = 0 := by
              by_contra hne
              have hsT : s ∈ T_nz := Finset.mem_filter.mpr ⟨hs, hne⟩
              exact hns (Finset.card_le_one.mp (by omega) s hsT 0 h0_mem)
            rw [hcs, zero_smul]
        have hr₀_ann : b₀ (ord ⟨r₀, by omega⟩) * b₀ (ord ⟨r₀, by omega⟩) ∈
            NonAssocAlgebra.annihilator K E := hv_single ▸ hv_ann
        have hm1_ann : b₀ (ord ⟨m - 1, by omega⟩) * b₀ (ord ⟨m - 1, by omega⟩) ∈
            NonAssocAlgebra.annihilator K E := by
          have hexp := hmul_expand (m - 1) (by omega)
          have hico : Finset.Ico ((m - 1) + 1) m = ∅ := by
            ext q; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
          rw [hico, Finset.sum_empty, zero_add] at hexp
          rw [hexp]
          exact hy_ann (m - 1)
        have hne_ord : ord ⟨r₀, by omega⟩ ≠ ord ⟨m - 1, by omega⟩ := fun h ↦ by
          have := Fin.mk.inj (ord.injective h)
          omega
        exact not_exists_pair_mul_self_mem_annihilator hcomp b₀ hb₀ hne_ord
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sI rfl ⟨r₀, by omega⟩)).2
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sI rfl ⟨m - 1, by omega⟩)).2
          ((NonAssocAlgebra.annihilator K E).add_mem hr₀_ann hm1_ann)
  have hres := hmain (m - r) r rfl hr
  simpa [α, show r < m by omega, hr] using hres

/-- **Classification of nilpotent complete evolution algebras**: every `n`-dimensional nilpotent
complete evolution algebra `E` over an algebraically closed field `K` is isomorphic either to the
`n`-dimensional zero evolution algebra `OfMatrix 0` or to `OfMatrix ω × OfMatrix 0`, where `ω` is
an `s × s` matrix (`2 ≤ s ≤ n`) such that `OfMatrix ω` is nilpotent of maximal index
`2 ^ (s - 1) + 1`. -/
theorem exists_iso_zero_or_nilMax_of_isNilpotent_of_isComplete {K : Type u} {E : Type v}
    [Field K] [IsAlgClosed K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E]
    [SMulCommClass K E E] [FiniteDimensional K E] (hcomp : IsComplete K E)
    (hnil : NonAssocAlgebra.IsNilpotent K E) {n : ℕ} (hdim : Module.finrank K E = n) :
    Nonempty (E ≃ₙₐ[K] OfMatrix (0 : Matrix (Fin n) (Fin n) K)) ∨
      ∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) K),
        2 ≤ s ∧ s ≤ n ∧
        NonAssocAlgebra.IsNilpotentOfIndex K (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
        Nonempty (E ≃ₙₐ[K]
          OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - s)) (Fin (n - s)) K)) := by
  classical
  obtain ⟨ι, b₀, hb₀⟩ := isEvolutionAlgebra_iff_exists_basis.mp hcomp.isEvolutionAlgebra
  have hfin : Finite ι := Module.Finite.finite_basis b₀
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = n := by rw [← Module.finrank_eq_card_basis b₀, hdim]
  let b₁ : Module.Basis (Fin n) K E := b₀.reindex ((Fintype.equivFin ι).trans (finCongr hcard))
  have hb₁ : IsNaturalBasis b₁ := fun i j hij ↦ by
    simp only [b₁, Module.Basis.reindex_apply]
    exact hb₀ _ _ fun h ↦ hij (((Fintype.equivFin ι).trans (finCongr hcard)).symm.injective h)
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b₁ hb₁).mp hnil
  let b : Module.Basis (Fin n) K E := b₁.reindex (e.trans (finCongr (Fintype.card_fin n)))
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]
    exact hb₁ _ _ fun h ↦ hij ((e.trans (finCongr (Fintype.card_fin n))).symm.injective h)
  have hupper : ∀ i j : Fin n, structureMatrix b i j ≠ 0 → i < j := fun i j hij ↦ by
    simp only [b, structureMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.repr_reindex_apply] at hij
    have hlt := Fin.lt_def.mp (he _ _ hij)
    rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_trans_apply, Equiv.apply_symm_apply] at hlt
    exact Fin.lt_def.mpr hlt
  let sI := Finset.univ.filter (fun i : Fin n ↦ b i * b i ≠ 0)
  let m := sI.card
  by_cases hm0 : m = 0
  · refine Or.inl ⟨?_⟩
    have hmat0 : structureMatrix b = 0 := by
      ext i j
      rw [structureMatrix_apply, Matrix.zero_apply]
      have hbi0 : b i * b i = 0 := by
        by_contra hne
        have hmem : i ∈ sI := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hpos : 0 < m := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [hbi0, map_zero, zero_apply]
    exact (equivOfMatrix b hb).trans (ofMatrixCastEquiv hmat0)
  · refine Or.inr ?_
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_lt : m < n := by
      have hn_pos : 1 ≤ n := by
        have hle : sI.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      let last : Fin n := ⟨n - 1, by omega⟩
      have hlast0 : b last * b last = 0 := by
        apply b.repr.injective
        ext j
        rw [map_zero, zero_apply]
        by_contra hne0
        have hlt : last.val < j.val := Fin.lt_def.mp (hupper last j hne0)
        have hlast_val : last.val = n - 1 := rfl
        omega
      have hnot_mem : last ∉ sI := by simp [sI, hlast0]
      have hsub : sI ⊆ Finset.univ.erase last :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ sI, hnot_mem⟩
      have hcard_le := Finset.card_le_card hsub
      simp only [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
        Fintype.card_fin] at hcard_le
      omega
    let ord := sI.orderEmbOfFin rfl
    have hlast_mem : ord ⟨m - 1, by omega⟩ ∈ sI :=
      Finset.orderEmbOfFin_mem sI rfl ⟨m - 1, by omega⟩
    have hw₀_ne : b (ord ⟨m - 1, by omega⟩) * b (ord ⟨m - 1, by omega⟩) ≠ 0 :=
      (Finset.mem_filter.mp hlast_mem).2
    have hw₀_mem : b (ord ⟨m - 1, by omega⟩) * b (ord ⟨m - 1, by omega⟩) ∈
        NonAssocAlgebra.annihilator K E := by
      rw [annihilator_eq_span_mul_self_eq_zero hcomp b hb,
        mul_self_eq_sum_structureMatrix b (ord ⟨m - 1, by omega⟩)]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : structureMatrix b (ord ⟨m - 1, by omega⟩) j = 0
      · rw [hj, zero_smul]
        exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
        have hlt : ord ⟨m - 1, by omega⟩ < j := hupper _ _ hj
        by_contra hne0
        have hj_rng : j ∈ Set.range ord := by
          rw [Finset.range_orderEmbOfFin sI rfl]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩
        obtain ⟨q, rfl⟩ := hj_rng
        have hq : m - 1 < q.val := Fin.lt_def.mp (ord.lt_iff_lt.mp hlt)
        omega
    obtain ⟨d, ⟨w, hw0⟩⟩ := annihilatorBasisWithFirst hw₀_mem hw₀_ne
    let s := m + 1
    have hs2 : 2 ≤ s := by omega
    have hsn : s ≤ n := by omega
    have hd_eq : 1 + d = n - m := by
      have hfin_ann : Module.finrank K (NonAssocAlgebra.annihilator K E) = 1 + d := by
        simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis w
      let sZ := Finset.univ.filter (fun j : Fin n ↦ b j * b j = 0)
      have hspan_ann : NonAssocAlgebra.annihilator K E =
          Submodule.span K (Set.range fun j : sZ ↦ b j.val) := by
        rw [annihilator_eq_span_mul_self_eq_zero hcomp b hb]
        congr 1
        ext x
        simp [sZ]
      have hli_ann : LinearIndependent K (fun j : sZ ↦ b j.val) :=
        b.linearIndependent.comp Subtype.val Subtype.val_injective
      let bAnn := Module.Basis.span hli_ann
      have hfin_sZ : Module.finrank K (NonAssocAlgebra.annihilator K E) = sZ.card := by
        rw [hspan_ann, Module.finrank_eq_card_basis bAnn, Fintype.card_coe]
      have hunion : sI ∪ sZ = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sI, sZ]
        exact ne_or_eq (b j * b j) 0
      have hdisj : Disjoint sI sZ := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ h1 h2
      have hpart_card : sI.card + sZ.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    have hd_ns : d = n - s := by omega
    let α : ℕ → ℕ → K := fun r t ↦
      if hr : r < m then
        if ht : t < m then structureMatrix b (ord ⟨r, hr⟩) (ord ⟨t, ht⟩) else 0
      else 0
    let sZ := Finset.univ.filter (fun j : Fin n ↦ b j * b j = 0)
    have hy_mem_ann : ∀ r : ℕ, (hr : r < m) →
        (∑ j ∈ sZ, structureMatrix b (ord ⟨r, hr⟩) j • b j) ∈
          NonAssocAlgebra.annihilator K E := by
      intro r hr
      rw [annihilator_eq_span_mul_self_eq_zero hcomp b hb]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
    let y : ℕ → NonAssocAlgebra.annihilator K E := fun r ↦
      if hr : r < m then ⟨∑ j ∈ sZ, structureMatrix b (ord ⟨r, hr⟩) j • b j, hy_mem_ann r hr⟩
      else 0
    have hy_last : (y (m - 1) : E) =
        b (ord ⟨m - 1, by omega⟩) * b (ord ⟨m - 1, by omega⟩) := by
      have hm1 : m - 1 < m := by omega
      simp only [y, hm1, ↓reduceDIte]
      symm
      rw [mul_self_eq_sum_structureMatrix b (ord ⟨m - 1, by omega⟩)]
      have hsZ_eq : sZ = Finset.univ.filter (fun j : Fin n ↦ ¬ (b j * b j ≠ 0)) := by
        ext j; simp [sZ]
      rw [hsZ_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ b j * b j ≠ 0)]
      have hsI0 : (∑ j ∈ sI, structureMatrix b (ord ⟨m - 1, by omega⟩) j • b j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        by_cases h0 : structureMatrix b (ord ⟨m - 1, by omega⟩) j = 0
        · rw [h0, zero_smul]
        · exfalso
          have hlt := hupper _ _ h0
          have hj_rng : j ∈ Set.range ord := by
            rw [Finset.range_orderEmbOfFin sI rfl]
            exact hj
          obtain ⟨q, rfl⟩ := hj_rng
          have hq : m - 1 < q.val := Fin.lt_def.mp (ord.lt_iff_lt.mp hlt)
          omega
      rw [hsI0, zero_add]
    have hmul_b_expand : ∀ r : ℕ, (hr : r < m) →
        b (ord ⟨r, hr⟩) * b (ord ⟨r, hr⟩) =
          (∑ t ∈ Finset.Ico (r + 1) m,
            α r t • (if ht : t < m then b (ord ⟨t, ht⟩) else 0)) + (y r : E) := by
      intro r hr
      rw [mul_self_eq_sum_structureMatrix b (ord ⟨r, hr⟩)]
      simp only [y, hr, ↓reduceDIte]
      have hsZ_eq : sZ = Finset.univ.filter (fun j : Fin n ↦ ¬ (b j * b j ≠ 0)) := by
        ext j; simp [sZ]
      rw [hsZ_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ b j * b j ≠ 0)]
      congr 1
      have hsum_sI : (∑ j ∈ sI, structureMatrix b (ord ⟨r, hr⟩) j • b j) =
          ∑ t : Fin m, structureMatrix b (ord ⟨r, hr⟩) (ord t) • b (ord t) :=
        (Finset.sum_bij (fun (t : Fin m) _ ↦ ord t)
          (fun t _ ↦ Finset.orderEmbOfFin_mem sI rfl t)
          (fun t₁ _ t₂ _ h ↦ ord.injective h)
          (fun j hj ↦ by
            have hj_rng : j ∈ Set.range ord := by
              rw [Finset.range_orderEmbOfFin sI rfl]
              exact hj
            obtain ⟨t, rfl⟩ := hj_rng
            exact ⟨t, Finset.mem_univ t, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hsum_sI]
      have hfin_eq : (∑ t : Fin m, structureMatrix b (ord ⟨r, hr⟩) (ord t) • b (ord t)) =
          ∑ t ∈ Finset.range m, if ht : t < m then α r t • b (ord ⟨t, ht⟩) else 0 := by
        symm
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t < m := Finset.mem_range.mp ht
        simp [htm, α, hr]
      rw [hfin_eq]
      have hsub : Finset.Ico (r + 1) m ⊆ Finset.range m := fun t ht ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t < m := (Finset.mem_Ico.mp ht).2
        simp [htm]
      · intro t ht hnt
        have htm : t < m := Finset.mem_range.mp ht
        rw [Finset.mem_Ico, not_and_or] at hnt
        have htr : t ≤ r := by omega
        have h0 : α r t = 0 := by
          dsimp only [α]
          rw [dite_eq_left hr, dite_eq_left htm]
          by_contra hne
          have hlt : (⟨r, hr⟩ : Fin m) < ⟨t, htm⟩ := ord.lt_iff_lt.mp (hupper _ _ hne)
          have hlt' : r < t := Fin.lt_def.mp hlt
          omega
        simp [htm, h0]
    have hα_super : ∀ r : ℕ, r + 1 < m → α r (r + 1) ≠ 0 := fun r hr ↦ by
      dsimp only [α]
      rw [dite_eq_left (by omega : r < m), dite_eq_left hr]
      exact superdiag_ne_zero_of_isNilpotent_of_isComplete hcomp b hb hupper hr
    let z := shiftVecAux m α y
    let c : Fin s ⊕ Fin d → E := Sum.elim
      (fun r ↦ if hr : r.val < m then b (ord ⟨r.val, hr⟩) + (z r.val : E) else (w 0 : E))
      (fun j ↦ (w ⟨1 + j.val, by omega⟩ : E))
    have hc_span : ⊤ ≤ Submodule.span K (Set.range c) := by
      have hann_le : NonAssocAlgebra.annihilator K E ≤ Submodule.span K (Set.range c) := by
        intro x hx
        have hsub : Submodule.span K (Set.range fun i : Fin (1 + d) ↦ (w i : E)) ≤
            Submodule.span K (Set.range c) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rcases eq_or_ne i.val 0 with hi0 | hi0
          · have hi_eq : i = 0 := Fin.ext hi0
            rw [hi_eq]
            refine Submodule.subset_span ⟨Sum.inl ⟨m, by omega⟩, ?_⟩
            simp [c]
          · refine Submodule.subset_span ⟨Sum.inr ⟨i.val - 1, by omega⟩, ?_⟩
            simp only [c, Sum.elim_inr]
            congr 2
            ext
            simp
            omega
        have hx_map : x ∈ (⊤ : Submodule K (NonAssocAlgebra.annihilator K E)).map
            (NonAssocAlgebra.annihilator K E).subtype := ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩
        rw [← w.span_eq, Submodule.map_span] at hx_map
        have himg : ((NonAssocAlgebra.annihilator K E).subtype '' Set.range w) =
            Set.range (fun i : Fin (1 + d) ↦ (w i : E)) := by
          ext u; simp
        rw [himg] at hx_map
        exact hsub hx_map
      intro x _
      have hx_top : x ∈ (⊤ : Submodule K E) := Submodule.mem_top
      rw [← b.span_eq] at hx_top
      refine Submodule.span_le.mpr ?_ hx_top
      rintro _ ⟨j, rfl⟩
      by_cases hj0 : b j * b j = 0
      · exact hann_le (by
          rw [annihilator_eq_span_mul_self_eq_zero hcomp b hb]
          exact Submodule.subset_span ⟨j, hj0, rfl⟩)
      · have hj_rng : j ∈ Set.range ord := by
          rw [Finset.range_orderEmbOfFin sI rfl]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
        obtain ⟨q, rfl⟩ := hj_rng
        have hsum_b : b (ord q) = c (Sum.inl ⟨q.val, by omega⟩) - (z q.val : E) := by
          have hq_lt : (⟨q.val, by omega⟩ : Fin s).val < m := q.isLt
          simp only [c, Sum.elim_inl, dite_eq_left hq_lt]
          exact (add_sub_cancel_right _ _).symm
        rw [hsum_b]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inl ⟨q.val, by omega⟩, rfl⟩)
          (hann_le (z q.val).property)
    have hc_card : Fintype.card (Fin s ⊕ Fin d) = Module.finrank K E := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim]
      omega
    let bNew : Module.Basis (Fin s ⊕ Fin d) K E :=
      basisOfTopLeSpanOfCardEqFinrank c hc_span hc_card
    have hbNew_apply : ∀ idx : Fin s ⊕ Fin d, bNew idx = c idx :=
      congrFun (coe_basisOfTopLeSpanOfCardEqFinrank c hc_span hc_card)
    have hc_nat : IsNaturalBasis bNew := by
      intro idx₁ idx₂ hne
      rw [hbNew_apply, hbNew_apply]
      rcases idx₁ with r₁ | j₁ <;> rcases idx₂ with r₂ | j₂
      · by_cases hr₁ : r₁.val < m <;> by_cases hr₂ : r₂.val < m
        · simp only [c, Sum.elim_inl, dite_eq_left hr₁, dite_eq_left hr₂]
          have hz₁ := NonAssocAlgebra.mem_annihilator_iff.mp (z r₁.val).property
          have hz₂ := NonAssocAlgebra.mem_annihilator_iff.mp (z r₂.val).property
          have hord_ne : ord ⟨r₁.val, hr₁⟩ ≠ ord ⟨r₂.val, hr₂⟩ := fun h ↦
            hne (congrArg Sum.inl (Fin.ext (Fin.mk.inj (ord.injective h))))
          rw [add_mul, mul_add, mul_add, hb _ _ hord_ne, (hz₂ _).2, (hz₁ _).1, (hz₁ _).1,
            add_zero, add_zero]
        · simp only [c, Sum.elim_inl, dite_eq_left hr₁, dite_eq_right hr₂]
          exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w 0).property) _).2
        · simp only [c, Sum.elim_inl, dite_eq_right hr₁, dite_eq_left hr₂]
          exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w 0).property) _).1
        · exfalso
          exact hne (congrArg Sum.inl (Fin.ext (by omega)))
      · simp only [c, Sum.elim_inl, Sum.elim_inr]
        exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w ⟨1 + j₂.val, by omega⟩).property) _).2
      · simp only [c, Sum.elim_inr, Sum.elim_inl]
        exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w ⟨1 + j₁.val, by omega⟩).property) _).1
      · simp only [c, Sum.elim_inr]
        exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w ⟨1 + j₁.val, by omega⟩).property) _).1
    let ω : Matrix (Fin s) (Fin s) K := Matrix.of fun r t ↦
      if hr : r.val < m then
        if ht : t.val < m then
          if r.val < t.val then α r.val t.val else 0
        else if r.val + 1 = m ∧ t.val = m then 1 else 0
      else 0
    have hblock : structureMatrix bNew = Matrix.fromBlocks ω 0 0 0 := by
      ext idx₁ idx₂
      rw [structureMatrix_apply, hbNew_apply]
      rcases idx₁ with r₁ | j₁ <;> rcases idx₂ with r₂ | j₂
      · rw [Matrix.fromBlocks_apply₁₁]
        by_cases hr₁ : r₁.val < m
        · have hsq_r₁ : c (Sum.inl r₁) * c (Sum.inl r₁) =
              b (ord ⟨r₁.val, hr₁⟩) * b (ord ⟨r₁.val, hr₁⟩) := by
            simp only [c, Sum.elim_inl, dite_eq_left hr₁]
            have hz := NonAssocAlgebra.mem_annihilator_iff.mp (z r₁.val).property
            rw [add_mul, mul_add, mul_add, (hz _).2, (hz _).1, (hz _).1,
              add_zero, add_zero, add_zero]
          have hsum_ω : (∑ t : Fin s, ω r₁ t • c (Sum.inl t)) =
              c (Sum.inl r₁) * c (Sum.inl r₁) := by
            rw [hsq_r₁, hmul_b_expand r₁.val hr₁]
            by_cases hr₁_last : r₁.val + 1 < m
            · have hspec := congrArg Subtype.val (shiftVecAux_spec m α y hα_super hr₁_last)
              rw [Submodule.coe_sum (NonAssocAlgebra.annihilator K E)] at hspec
              simp only [SetLike.val_smul] at hspec
              have h_ωm : ω r₁ ⟨m, by omega⟩ = 0 := by
                simp only [ω, Matrix.of_apply, dite_eq_left hr₁, lt_irrefl m, ↓reduceDIte,
                  ite_eq_right_iff]
                intro h
                omega
              rw [Finset.sum_fin_eq_sum_range,
                ← Finset.sum_filter_add_sum_filter_not (Finset.range s) (fun t ↦ t < m)]
              have hpart2 : (∑ t ∈ (Finset.range s).filter (fun t ↦ ¬ (t < m)),
                  if ht : t < s then ω r₁ ⟨t, ht⟩ • c (Sum.inl ⟨t, ht⟩) else 0) = 0 := by
                refine Finset.sum_eq_zero fun t ht ↦ ?_
                rw [Finset.mem_filter, Finset.mem_range] at ht
                have htm : t = m := by omega
                subst htm
                simp [ht.1, h_ωm]
              rw [hpart2, add_zero]
              have hfilt_eq : (Finset.range s).filter (fun t ↦ t < m) = Finset.range m := by
                ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfilt_eq]
              have hsub_ico : Finset.Ico (r₁.val + 1) m ⊆ Finset.range m := fun t ht ↦
                Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
              rw [← Finset.sum_subset hsub_ico (fun t ht hnt ↦ by
                have htm : t < m := Finset.mem_range.mp ht
                have hts : t < s := by omega
                rw [Finset.mem_Ico, not_and_or] at hnt
                have hnot_lt : ¬ (r₁.val < t) := by omega
                have hω0 : ω r₁ ⟨t, hts⟩ = 0 := by
                  simp only [ω, Matrix.of_apply, dite_eq_left hr₁, dite_eq_left htm,
                    ite_eq_right_iff]
                  intro hlt
                  exact False.elim (hnot_lt hlt)
                simp [hts, hω0])]
              have h_lhs : (∑ t ∈ Finset.Ico (r₁.val + 1) m,
                  if ht : t < s then ω r₁ ⟨t, ht⟩ • c (Sum.inl ⟨t, ht⟩) else 0) =
                  ∑ t ∈ Finset.Ico (r₁.val + 1) m,
                    (α r₁.val t • (if ht : t < m then b (ord ⟨t, ht⟩) else 0) +
                      α r₁.val t • (z t : E)) := by
                refine Finset.sum_congr rfl fun t ht ↦ ?_
                have htm : t < m := (Finset.mem_Ico.mp ht).2
                have hrt : r₁.val < t := (Finset.mem_Ico.mp ht).1
                have hts : t < s := by omega
                have hω_eq : ω r₁ ⟨t, hts⟩ = α r₁.val t := by
                  simp only [ω, Matrix.of_apply, dite_eq_left hr₁, dite_eq_left htm,
                    ite_eq_left hrt]
                simp [hts, hω_eq, htm, c, smul_add]
              rw [h_lhs, Finset.sum_add_distrib, hspec]
            · have hr₁_eq : r₁.val = m - 1 := by omega
              have hico_empty : Finset.Ico (r₁.val + 1) m = ∅ := by
                ext t; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
              rw [hico_empty, Finset.sum_empty, zero_add, hr₁_eq, hy_last]
              rw [Finset.sum_eq_single ⟨m, by omega⟩]
              · have h_ω1 : ω r₁ ⟨m, by omega⟩ = 1 := by
                  simp only [ω, Matrix.of_apply, dite_eq_left hr₁, lt_irrefl m, ↓reduceDIte]
                  exact ite_eq_left ⟨by omega, trivial⟩
                have hcm : c (Sum.inl ⟨m, by omega⟩) = (w 0 : E) := by
                  simp [c]
                rw [h_ω1, one_smul, hcm, hw0]
              · intro t _ htm
                by_cases ht_lt : t.val < m
                · have h_ω0 : ω r₁ t = 0 := by
                    simp only [ω, Matrix.of_apply, dite_eq_left hr₁, dite_eq_left ht_lt]
                    have hnot_lt : ¬ (r₁.val < t.val) := by omega
                    simp [hnot_lt]
                  rw [h_ω0, zero_smul]
                · exfalso
                  have htm_ne : t.val ≠ m := fun h ↦ htm (Fin.ext h)
                  omega
              · intro hni; exact (hni (Finset.mem_univ _)).elim
          have hsum_bNew : c (Sum.inl r₁) * c (Sum.inl r₁) =
              ∑ idx : Fin s ⊕ Fin d, (Sum.elim (ω r₁) 0 idx) • bNew idx := by
            rw [Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
              add_zero, hbNew_apply]
            exact hsum_ω.symm
          change bNew.coord (Sum.inl r₂) (c (Sum.inl r₁) * c (Sum.inl r₁)) = ω r₁ r₂
          rw [hsum_bNew, map_sum]
          rw [Finset.sum_eq_single (Sum.inl r₂)]
          · simp
          · intro idx _ hidx
            simp [hidx]
          · intro hni; exact (hni (Finset.mem_univ _)).elim
        · have hr₁_eq : r₁.val = m := by omega
          have hsq0 : c (Sum.inl r₁) * c (Sum.inl r₁) = 0 := by
            simp only [c, Sum.elim_inl, dite_eq_right hr₁]
            exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w 0).property) _).1
          rw [hsq0, map_zero, zero_apply]
          simp [ω, hr₁]
      · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hmem_span : c (Sum.inl r₁) * c (Sum.inl r₁) ∈
            Submodule.span K (Set.range fun t : Fin s ↦ bNew (Sum.inl t)) := by
          by_cases hr₁ : r₁.val < m
          · have hsq_r₁ : c (Sum.inl r₁) * c (Sum.inl r₁) =
                b (ord ⟨r₁.val, hr₁⟩) * b (ord ⟨r₁.val, hr₁⟩) := by
              simp only [c, Sum.elim_inl, dite_eq_left hr₁]
              have hz := NonAssocAlgebra.mem_annihilator_iff.mp (z r₁.val).property
              rw [add_mul, mul_add, mul_add, (hz _).2, (hz _).1, (hz _).1,
                add_zero, add_zero, add_zero]
            have hsum_ω : (∑ t : Fin s, ω r₁ t • c (Sum.inl t)) =
                c (Sum.inl r₁) * c (Sum.inl r₁) := by
              rw [hsq_r₁, hmul_b_expand r₁.val hr₁]
              by_cases hr₁_last : r₁.val + 1 < m
              · have hspec := congrArg Subtype.val (shiftVecAux_spec m α y hα_super hr₁_last)
                rw [Submodule.coe_sum (NonAssocAlgebra.annihilator K E)] at hspec
                simp only [SetLike.val_smul] at hspec
                have h_ωm : ω r₁ ⟨m, by omega⟩ = 0 := by
                  simp only [ω, Matrix.of_apply, dite_eq_left hr₁, lt_irrefl m, ↓reduceDIte,
                    ite_eq_right_iff]
                  intro h
                  omega
                rw [Finset.sum_fin_eq_sum_range,
                  ← Finset.sum_filter_add_sum_filter_not (Finset.range s) (fun t ↦ t < m)]
                have hpart2 : (∑ t ∈ (Finset.range s).filter (fun t ↦ ¬ (t < m)),
                    if ht : t < s then ω r₁ ⟨t, ht⟩ • c (Sum.inl ⟨t, ht⟩) else 0) = 0 := by
                  refine Finset.sum_eq_zero fun t ht ↦ ?_
                  rw [Finset.mem_filter, Finset.mem_range] at ht
                  have htm : t = m := by omega
                  subst htm
                  simp [ht.1, h_ωm]
                rw [hpart2, add_zero]
                have hfilt_eq : (Finset.range s).filter (fun t ↦ t < m) = Finset.range m := by
                  ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
                rw [hfilt_eq]
                have hsub_ico : Finset.Ico (r₁.val + 1) m ⊆ Finset.range m := fun t ht ↦
                  Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
                rw [← Finset.sum_subset hsub_ico (fun t ht hnt ↦ by
                  have htm : t < m := Finset.mem_range.mp ht
                  have hts : t < s := by omega
                  rw [Finset.mem_Ico, not_and_or] at hnt
                  have hnot_lt : ¬ (r₁.val < t) := by omega
                  have hω0 : ω r₁ ⟨t, hts⟩ = 0 := by
                    simp only [ω, Matrix.of_apply, dite_eq_left hr₁, dite_eq_left htm,
                      ite_eq_right_iff]
                    intro hlt
                    exact False.elim (hnot_lt hlt)
                  simp [hts, hω0])]
                have h_lhs : (∑ t ∈ Finset.Ico (r₁.val + 1) m,
                    if ht : t < s then ω r₁ ⟨t, ht⟩ • c (Sum.inl ⟨t, ht⟩) else 0) =
                    ∑ t ∈ Finset.Ico (r₁.val + 1) m,
                      (α r₁.val t • (if ht : t < m then b (ord ⟨t, ht⟩) else 0) +
                        α r₁.val t • (z t : E)) := by
                  refine Finset.sum_congr rfl fun t ht ↦ ?_
                  have htm : t < m := (Finset.mem_Ico.mp ht).2
                  have hrt : r₁.val < t := (Finset.mem_Ico.mp ht).1
                  have hts : t < s := by omega
                  have hω_eq : ω r₁ ⟨t, hts⟩ = α r₁.val t := by
                    simp only [ω, Matrix.of_apply, dite_eq_left hr₁, dite_eq_left htm,
                      ite_eq_left hrt]
                  simp [hts, hω_eq, htm, c, smul_add]
                rw [h_lhs, Finset.sum_add_distrib, hspec]
              · have hr₁_eq : r₁.val = m - 1 := by omega
                have hico_empty : Finset.Ico (r₁.val + 1) m = ∅ := by
                  ext t; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
                rw [hico_empty, Finset.sum_empty, zero_add, hr₁_eq, hy_last]
                rw [Finset.sum_eq_single ⟨m, by omega⟩]
                · have h_ω1 : ω r₁ ⟨m, by omega⟩ = 1 := by
                    simp only [ω, Matrix.of_apply, dite_eq_left hr₁, lt_irrefl m, ↓reduceDIte]
                    exact ite_eq_left ⟨by omega, trivial⟩
                  have hcm : c (Sum.inl ⟨m, by omega⟩) = (w 0 : E) := by simp [c]
                  rw [h_ω1, one_smul, hcm, hw0]
                · intro t _ htm
                  by_cases ht_lt : t.val < m
                  · have h_ω0 : ω r₁ t = 0 := by
                      simp only [ω, Matrix.of_apply, dite_eq_left hr₁, dite_eq_left ht_lt]
                      have hnot_lt : ¬ (r₁.val < t.val) := by omega
                      simp [hnot_lt]
                    rw [h_ω0, zero_smul]
                  · exfalso
                    have htm_ne : t.val ≠ m := fun h ↦ htm (Fin.ext h)
                    omega
                · intro hni; exact (hni (Finset.mem_univ _)).elim
            rw [← hsum_ω]
            exact Submodule.sum_mem _ fun t _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, hbNew_apply (Sum.inl t)⟩)
          · have hsq0 : c (Sum.inl r₁) * c (Sum.inl r₁) = 0 := by
              simp only [c, Sum.elim_inl, dite_eq_right hr₁]
              exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w 0).property) _).1
            rw [hsq0]
            exact Submodule.zero_mem _
        by_contra hne0
        have hsupp : Sum.inr j₂ ∈ support bNew (c (Sum.inl r₁) * c (Sum.inl r₁)) :=
          mem_support_iff.mpr hne0
        have himg : Set.range (fun t : Fin s ↦ bNew (Sum.inl t)) =
            bNew '' Set.range (Sum.inl : Fin s → Fin s ⊕ Fin d) := by
          ext x; simp
        rw [himg] at hmem_span
        have hsub := (mem_span_image_iff_support_subset bNew
          (Set.range (Sum.inl : Fin s → Fin s ⊕ Fin d)) _).mp hmem_span hsupp
        simp at hsub
      · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hsq0 : c (Sum.inr j₁) * c (Sum.inr j₁) = 0 := by
          simp only [c, Sum.elim_inr]
          exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w ⟨1 + j₁.val, by omega⟩).property) _).1
        rw [hsq0, map_zero, zero_apply]
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have hsq0 : c (Sum.inr j₁) * c (Sum.inr j₁) = 0 := by
          simp only [c, Sum.elim_inr]
          exact ((NonAssocAlgebra.mem_annihilator_iff.mp (w ⟨1 + j₁.val, by omega⟩).property) _).1
        rw [hsq0, map_zero, zero_apply]
    have hω_upper : ∀ i j : Fin s, ω i j ≠ 0 → i < j := by
      intro i j hij
      simp only [ω, Matrix.of_apply] at hij
      split_ifs at hij with hi hj hij_lt hjm
      · exact Fin.lt_def.mpr hij_lt
      · exact False.elim (hij rfl)
      · exact Fin.lt_def.mpr (by omega)
      · exact False.elim (hij rfl)
      · exact False.elim (hij rfl)
    have hω_super : ∀ (i : Fin s) (hi : i.val + 1 < s), ω i ⟨i.val + 1, hi⟩ ≠ 0 := by
      intro i hi
      have him : i.val < m := by omega
      simp only [ω, Matrix.of_apply, dite_eq_left him]
      by_cases hi1m : i.val + 1 < m
      · rw [dite_eq_left hi1m, ite_eq_left (Nat.lt_succ_self i.val)]
        exact hα_super i.val hi1m
      · have hm_eq : i.val + 1 = m := by omega
        rw [dite_eq_right hi1m, ite_eq_left ⟨hm_eq, hm_eq⟩]
        exact one_ne_zero
    have hnilIdx := isNilpotentOfIndex_of_strictlyUpperTriangular_superdiag
      (by omega : 1 ≤ s) ω hω_upper hω_super
    let eFin : Fin d ≃ Fin (n - s) := finCongr hd_ns
    have h0_eq : (0 : Matrix (Fin d) (Fin d) K).submatrix eFin.symm eFin.symm =
        (0 : Matrix (Fin (n - s)) (Fin (n - s)) K) := by
      ext i j; rfl
    let iso : E ≃ₙₐ[K] OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - s)) (Fin (n - s)) K) :=
      ((equivOfMatrix bNew hc_nat).trans (ofMatrixCastEquiv hblock)).trans
        ((ofMatrixSumEquivProd ω (0 : Matrix (Fin d) (Fin d) K)).trans
          (prodAlgEquiv (NonUnitalAlgEquiv.refl K (OfMatrix ω))
            ((ofMatrixReindexEquiv (0 : Matrix (Fin d) (Fin d) K) eFin).trans
              (ofMatrixCastEquiv h0_eq))))
    exact ⟨s, ω, hs2, hsn, hnilIdx, ⟨iso⟩⟩

end NilpotentComplete

end EvolutionAlgebra
